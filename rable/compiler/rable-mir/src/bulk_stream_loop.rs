//! Separate staged cyclic CFG for bounded variable-length reads into an owned
//! byte prefix. Existing scalar stream plans and their admission are unchanged.
use crate::LocalId;
use crate::byte_buffer::{Exit, LocalType, Op, Operand};
use crate::stream_loop::{LoopCutpoint, PlanError, StreamOp};

mod source;
pub use source::lower_source;

pub const MAX_BULK_BYTES: u64 = 4096;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BulkIds {
    pub owner: LocalId,
    pub reserved: LocalId,
    pub total: LocalId,
    pub actual: LocalId,
    pub requested: LocalId,
    pub status: LocalId,
    pub good: LocalId,
    pub length: LocalId,
    pub guard: LocalId,
}

impl BulkIds {
    fn canonical() -> Self {
        Self {
            owner: 0,
            reserved: 1,
            total: 2,
            actual: 3,
            requested: 4,
            status: 5,
            good: 6,
            length: 7,
            guard: 8,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BulkStreamOp {
    /// Only the exact canonical existing scalar/owner operations are allowed.
    Base(StreamOp),
    CheckedSubU64 {
        dest: LocalId,
        left: Operand,
        right: Operand,
    },
    CheckedAddU64 {
        dest: LocalId,
        left: Operand,
        right: Operand,
    },
    /// Requires positive requested <= logical spare capacity of the live
    /// byte owner. Status 0: exact arbitrary nonempty chunk of length actual
    /// (<=requested) appended; 1 EOF/2 error: actual=0, prefix unchanged.
    /// Both scalar outputs are written on every ordinary return.
    ReadBulkStdin {
        owner: LocalId,
        requested: Operand,
        actual: LocalId,
        status: LocalId,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BulkStreamBlock {
    pub ops: Vec<BulkStreamOp>,
    pub exit: Exit,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum BulkInvariant {
    TotalBound { total: LocalId, limit: u64 },
    TotalReadByteCount { total: LocalId },
    RequestsWithinTotal { total: LocalId },
    TotalLen { total: LocalId, owner: LocalId },
    CapExact { owner: LocalId, limit: u64 },
    PrefixMatches { owner: LocalId },
    NoNondata,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum BulkPostcondition {
    ResultReadByteCount,
    ReadBound { limit: u64 },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BulkVariant {
    pub total: LocalId,
    pub limit: u64,
}

/// Inspectable candidate only; all fields must pass check. No codegen or
/// proof admission follows merely from its construction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BulkStreamPlan {
    pub limit: u64,
    pub locals: Vec<LocalType>,
    pub ids: BulkIds,
    pub blocks: Vec<BulkStreamBlock>,
    pub cutpoint: LoopCutpoint,
    pub invariants: Vec<BulkInvariant>,
    pub postconditions: Vec<BulkPostcondition>,
    pub variant: BulkVariant,
}

impl BulkStreamPlan {
    pub fn canonical(limit: u64) -> Result<Self, PlanError> {
        if limit > MAX_BULK_BYTES {
            return Err(PlanError::Bound);
        }
        let ids = BulkIds::canonical();
        let BulkIds {
            owner,
            reserved,
            total,
            actual,
            requested,
            status,
            good,
            length,
            guard,
        } = ids;
        let op = |op| BulkStreamOp::Base(StreamOp::Buffer(op));
        let block = |ops, exit| BulkStreamBlock { ops, exit };
        let branch = |condition, then_block, else_block| Exit::Branch {
            condition: Operand::Local(condition),
            then_block,
            else_block,
        };
        let drop = || op(Op::Drop { owner });
        let blocks = vec![
            // 0: exact pre-reserve, denial path performs no read.
            block(
                vec![
                    op(Op::Empty { owner }),
                    op(Op::ReserveTo {
                        owner,
                        capacity: Operand::U64(limit),
                        success: reserved,
                    }),
                ],
                branch(reserved, 1, 7),
            ),
            // 1: both progress and actual-count slots initialized.
            block(
                vec![
                    op(Op::Assign {
                        dest: total,
                        value: Operand::U64(0),
                    }),
                    op(Op::Assign {
                        dest: actual,
                        value: Operand::U64(0),
                    }),
                ],
                Exit::Goto(2),
            ),
            // 2: one header cutpoint, including zero iteration.
            block(
                vec![BulkStreamOp::Base(StreamOp::LtU64 {
                    dest: guard,
                    left: Operand::Local(total),
                    right: Operand::U64(limit),
                })],
                branch(guard, 3, 6),
            ),
            // 3: positive exact remaining request; test actual read status.
            block(
                vec![
                    BulkStreamOp::CheckedSubU64 {
                        dest: requested,
                        left: Operand::U64(limit),
                        right: Operand::Local(total),
                    },
                    BulkStreamOp::ReadBulkStdin {
                        owner,
                        requested: Operand::Local(requested),
                        actual,
                        status,
                    },
                    op(Op::Eq {
                        dest: good,
                        left: Operand::Local(status),
                        right: Operand::U8(0),
                    }),
                ],
                branch(good, 4, 6),
            ),
            // 4: Data only; increment by the exact returned positive count.
            block(
                vec![BulkStreamOp::CheckedAddU64 {
                    dest: total,
                    left: Operand::Local(total),
                    right: Operand::Local(actual),
                }],
                Exit::Goto(5),
            ),
            // 5: unique latch.
            block(vec![], Exit::Goto(2)),
            // 6: guard false or terminal nondata; capture prefix len and drop.
            block(
                vec![
                    op(Op::Len {
                        owner,
                        dest: length,
                    }),
                    drop(),
                ],
                Exit::Return(Some(Operand::Local(length))),
            ),
            // 7: reserve denied, empty owner cleanup.
            block(vec![drop()], Exit::Return(Some(Operand::U64(0)))),
        ];
        Ok(Self {
            limit,
            ids,
            blocks,
            locals: vec![
                LocalType::Owner,
                LocalType::Bool,
                LocalType::U64,
                LocalType::U64,
                LocalType::U64,
                LocalType::U8,
                LocalType::Bool,
                LocalType::U64,
                LocalType::Bool,
            ],
            cutpoint: LoopCutpoint {
                header: 2,
                latch: 5,
                body: 3,
                break_from: 3,
                exit: 6,
            },
            invariants: vec![
                BulkInvariant::TotalBound { total, limit },
                BulkInvariant::TotalReadByteCount { total },
                BulkInvariant::RequestsWithinTotal { total },
                BulkInvariant::TotalLen { total, owner },
                BulkInvariant::CapExact { owner, limit },
                BulkInvariant::PrefixMatches { owner },
                BulkInvariant::NoNondata,
            ],
            postconditions: vec![
                BulkPostcondition::ResultReadByteCount,
                BulkPostcondition::ReadBound { limit },
            ],
            variant: BulkVariant { total, limit },
        })
    }
}

/// Check the entire typed canonical shape, role IDs and typed proof clauses.
/// This does not prove requested bounds, chunk/trace equality or progress;
/// these remain subsequent symbolic obligations. An arbitrary cyclic graph
/// cannot be admitted merely by supplying a purported cutpoint.
pub fn check(plan: &BulkStreamPlan) -> Result<(), PlanError> {
    let want = BulkStreamPlan::canonical(plan.limit)?;
    if plan.locals != want.locals || plan.ids != want.ids {
        return Err(PlanError::Locals);
    }
    if plan.cutpoint != want.cutpoint {
        return Err(PlanError::Cutpoint);
    }
    if plan.blocks != want.blocks {
        return Err(PlanError::Graph);
    }
    if plan.invariants != want.invariants {
        return Err(PlanError::Invariants);
    }
    if plan.postconditions != want.postconditions {
        return Err(PlanError::Postconditions);
    }
    if plan.variant != want.variant {
        return Err(PlanError::Variant);
    }
    Ok(())
}

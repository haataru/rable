//! Separate, staged typed CFG for the first canonical bounded stream loop.
//! The existing acyclic effect profile is unchanged. This structural gate
//! is not a proof of the invariant, a native admission token, or execution.
use crate::byte_buffer::{Exit, LocalType, Op, Operand};
use crate::{BlockId, LocalId};

mod source;
pub use source::lower_source;

pub const MAX_READS: u64 = 64;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StreamIds {
    pub owner: LocalId,
    pub reserved: LocalId,
    pub attempts: LocalId,
    pub byte: LocalId,
    pub status: LocalId,
    pub good: LocalId,
    pub pushed: LocalId,
    pub length: LocalId,
    pub guard: LocalId,
}

impl StreamIds {
    fn canonical() -> Self {
        Self {
            owner: 0,
            reserved: 1,
            attempts: 2,
            byte: 3,
            status: 4,
            good: 5,
            pushed: 6,
            length: 7,
            guard: 8,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StreamOp {
    Buffer(Op),
    LtU64 {
        dest: LocalId,
        left: Operand,
        right: Operand,
    },
    CheckedIncU64 {
        dest: LocalId,
        value: Operand,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StreamBlock {
    pub ops: Vec<StreamOp>,
    pub exit: Exit,
}

/// Each clause denotes a typed property of the symbolic header state.
/// Their truth is a proof obligation, not a structural-check result.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Invariant {
    AttemptsBound { attempts: LocalId, limit: u64 },
    AttemptsReadCount { attempts: LocalId },
    AttemptsReadOkCount { attempts: LocalId },
    AttemptsLen { attempts: LocalId, owner: LocalId },
    CapExact { owner: LocalId, limit: u64 },
    PrefixMatches { owner: LocalId },
    NoNondata,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Postcondition {
    ResultReadOkCount,
    ReadBound { limit: u64 },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Variant {
    pub attempts: LocalId,
    pub limit: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LoopCutpoint {
    pub header: BlockId,
    pub latch: BlockId,
    pub body: BlockId,
    pub break_from: BlockId,
    pub exit: BlockId,
}

/// Public fields permit independent consumers to inspect this candidate.
/// Always call check before using any metadata or issuing a proof token.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StreamLoopPlan {
    pub limit: u64,
    pub locals: Vec<LocalType>,
    pub ids: StreamIds,
    pub blocks: Vec<StreamBlock>,
    pub cutpoint: LoopCutpoint,
    pub invariants: Vec<Invariant>,
    pub postconditions: Vec<Postcondition>,
    pub variant: Variant,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanError {
    Bound,
    Locals,
    Cutpoint,
    Graph,
    Invariants,
    Postconditions,
    Variant,
}

impl StreamLoopPlan {
    /// Construct just the canonical typed candidate, for tooling and tests.
    /// The caller still needs the invariant/proof gate before machine code.
    pub fn canonical(limit: u64) -> Result<Self, PlanError> {
        if limit > MAX_READS {
            return Err(PlanError::Bound);
        }
        let ids = StreamIds::canonical();
        let StreamIds {
            owner,
            reserved,
            attempts,
            byte,
            status,
            good,
            pushed,
            length,
            guard,
        } = ids;
        let op = StreamOp::Buffer;
        let block = |ops, exit| StreamBlock { ops, exit };
        let branch = |condition, then_block, else_block| Exit::Branch {
            condition: Operand::Local(condition),
            then_block,
            else_block,
        };
        let drop = || op(Op::Drop { owner });
        let ret0 = || Exit::Return(Some(Operand::U64(0)));
        let blocks = vec![
            // 0: empty owner and fallible pre-reservation.
            block(
                vec![
                    op(Op::Empty { owner }),
                    op(Op::ReserveTo {
                        owner,
                        capacity: Operand::U64(limit),
                        success: reserved,
                    }),
                ],
                branch(reserved, 1, 8),
            ),
            // 1: initial scalar state; initialized byte for read-by-reference.
            block(
                vec![
                    op(Op::Assign {
                        dest: attempts,
                        value: Operand::U64(0),
                    }),
                    op(Op::Assign {
                        dest: byte,
                        value: Operand::U8(0),
                    }),
                ],
                Exit::Goto(2),
            ),
            // 2: cutpoint and guard (including zero iteration).
            block(
                vec![StreamOp::LtU64 {
                    dest: guard,
                    left: Operand::Local(attempts),
                    right: Operand::U64(limit),
                }],
                branch(guard, 3, 7),
            ),
            // 3: exactly one read, exactly one checked increment on ALL
            // outcomes, then explicit nondata break.
            block(
                vec![
                    op(Op::ReadStdinByte { byte, status }),
                    StreamOp::CheckedIncU64 {
                        dest: attempts,
                        value: Operand::Local(attempts),
                    },
                    op(Op::Eq {
                        dest: good,
                        left: Operand::Local(status),
                        right: Operand::U8(0),
                    }),
                ],
                branch(good, 4, 7),
            ),
            // 4: append current arbitrary byte; false push is ordinary but
            // must be shown infeasible in the proof.
            block(
                vec![op(Op::Push {
                    owner,
                    byte: Operand::Local(byte),
                    success: pushed,
                })],
                branch(pushed, 5, 6),
            ),
            // 5: unique latch.
            block(vec![], Exit::Goto(2)),
            // 6: source's explicit false-push handler.
            block(vec![drop()], ret0()),
            // 7: both guard-false and EOF/error break exits.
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
            // 8: reserve denial, no read and no latch.
            block(vec![drop()], ret0()),
        ];
        Ok(Self {
            limit,
            ids,
            blocks,
            locals: vec![
                LocalType::Owner,
                LocalType::Bool,
                LocalType::U64,
                LocalType::U8,
                LocalType::U8,
                LocalType::Bool,
                LocalType::Bool,
                LocalType::U64,
                LocalType::Bool,
            ],
            cutpoint: LoopCutpoint {
                header: 2,
                latch: 5,
                body: 3,
                break_from: 3,
                exit: 7,
            },
            invariants: vec![
                Invariant::AttemptsBound { attempts, limit },
                Invariant::AttemptsReadCount { attempts },
                Invariant::AttemptsReadOkCount { attempts },
                Invariant::AttemptsLen { attempts, owner },
                Invariant::CapExact { owner, limit },
                Invariant::PrefixMatches { owner },
                Invariant::NoNondata,
            ],
            postconditions: vec![
                Postcondition::ResultReadOkCount,
                Postcondition::ReadBound { limit },
            ],
            variant: Variant { attempts, limit },
        })
    }
}

/// Validate the complete candidate. The intentionally narrow pilot accepts
/// exactly the canonical graph schema, exact local IDs and all typed
/// clauses. Thus malformed metadata, extra operations, arbitrary cycles,
/// aliasing, status tests, and skipped cleanup cannot hide behind a claimed
/// invariant. A subsequent proof must still prove the claimed properties
/// and the infeasibility of the ordinary false-push branch.
pub fn check(plan: &StreamLoopPlan) -> Result<(), PlanError> {
    let want = StreamLoopPlan::canonical(plan.limit)?;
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

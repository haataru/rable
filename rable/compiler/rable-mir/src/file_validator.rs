//! Separate typed graph for a canonical bounded read-only UTF-8 file validator.
//! Construction and structural checking are not proof or native admission.
//! Ordinary acyclic file and scalar/bulk stdin profiles remain unchanged.
use crate::byte_buffer::{Exit, LocalType, Op, Operand};
use crate::{BlockId, LocalId};
pub use rable_syntax::Effect;

pub(crate) mod source;
pub use source::lower_source;

pub const MAX_PATH_BYTES: usize = 32;
pub const MAX_VALIDATOR_BYTES: u64 = 4096;
pub const CORE_BLOCKS: usize = 28;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FileValidatorIds {
    pub path: LocalId,
    pub file: LocalId,
    pub main: LocalId,
    pub probe: LocalId,
    pub error: LocalId,
    pub path_reserved: LocalId,
    pub path_ok: LocalId,
    pub main_reserved: LocalId,
    pub probe_reserved: LocalId,
    pub primary: LocalId,
    pub complete: LocalId,
    pub total: LocalId,
    pub actual: LocalId,
    pub requested: LocalId,
    pub status: LocalId,
    pub got_data: LocalId,
    pub main_eof: LocalId,
    pub guard: LocalId,
    pub full: LocalId,
    pub probe_status: LocalId,
    pub probe_data: LocalId,
    pub probe_eof: LocalId,
    pub valid: LocalId,
    pub closed: LocalId,
    pub denied_closed: LocalId,
    pub path_pushes: Vec<LocalId>,
}

impl FileValidatorIds {
    fn canonical(path_len: usize) -> Self {
        Self {
            path: 0,
            file: 1,
            main: 2,
            probe: 3,
            error: 4,
            path_reserved: 5,
            path_ok: 6,
            main_reserved: 7,
            probe_reserved: 8,
            primary: 9,
            complete: 10,
            total: 11,
            actual: 12,
            requested: 13,
            status: 14,
            got_data: 15,
            main_eof: 16,
            guard: 17,
            full: 18,
            probe_status: 19,
            probe_data: 20,
            probe_eof: 21,
            valid: 22,
            closed: 23,
            denied_closed: 24,
            path_pushes: (25..25 + path_len).collect(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FileValidatorOp {
    Base(Op),
    LtU64 {
        dest: LocalId,
        left: Operand,
        right: Operand,
    },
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
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FileValidatorBlock {
    pub ops: Vec<FileValidatorOp>,
    pub exit: Exit,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FileValidatorCutpoint {
    pub header: BlockId,
    pub read: BlockId,
    pub back_edge: BlockId,
    pub loop_exit: BlockId,
    pub probe: BlockId,
    pub cleanup: BlockId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum FileValidatorInvariant {
    TotalBound { total: LocalId, limit: u64 },
    TotalLen { total: LocalId, owner: LocalId },
    CapExact { owner: LocalId, capacity: u64 },
    ReadByteCount { file: LocalId, total: LocalId },
    RequestsWithinTotal { file: LocalId, total: LocalId },
    PrefixMatches { file: LocalId, owner: LocalId },
    FileLiveReadonly { file: LocalId },
    NoNondata { file: LocalId },
    LenZero { owner: LocalId },
    FlagFalse { local: LocalId },
    Primary { local: LocalId, value: u8 },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum FileValidatorPostcondition {
    ExactResult,
    AllResourcesClosed,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FileValidatorVariant {
    pub total: LocalId,
    pub limit: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FileValidatorPlan {
    pub path: Vec<u8>,
    pub limit: u64,
    pub locals: Vec<LocalType>,
    pub ids: FileValidatorIds,
    pub blocks: Vec<FileValidatorBlock>,
    pub cutpoint: FileValidatorCutpoint,
    pub invariants: Vec<FileValidatorInvariant>,
    pub postconditions: Vec<FileValidatorPostcondition>,
    pub variant: FileValidatorVariant,
    pub effects: [Effect; 2],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FileValidatorError {
    PathBound,
    Bound,
    Effects,
    Locals,
    Cutpoint,
    Graph,
    Invariants,
    Postconditions,
    Variant,
}

impl FileValidatorPlan {
    /// Entry 0, fixed 28 core blocks and one bounded acyclic path-push block per
    /// literal byte. One recurrent edge (Data, 12 -> 10), one disjoint positive
    /// probe on the full path, and explicit cleanup on every normal return.
    pub fn canonical(path: &[u8], limit: u64) -> Result<Self, FileValidatorError> {
        if path.len() > MAX_PATH_BYTES {
            return Err(FileValidatorError::PathBound);
        }
        if limit > MAX_VALIDATOR_BYTES {
            return Err(FileValidatorError::Bound);
        }
        let ids = FileValidatorIds::canonical(path.len());
        let FileValidatorIds {
            path: p,
            file,
            main,
            probe,
            error,
            path_reserved,
            path_ok,
            main_reserved,
            probe_reserved,
            primary,
            complete,
            total,
            actual,
            requested,
            status,
            got_data,
            main_eof,
            guard,
            full,
            probe_status,
            probe_data,
            probe_eof,
            valid,
            closed,
            denied_closed,
            ref path_pushes,
        } = ids;
        use FileValidatorOp::Base;
        use Operand::{Bool, Local, U8, U64};
        let block = |ops, exit| FileValidatorBlock { ops, exit };
        let branch = |condition, then_block, else_block| Exit::Branch {
            condition: Local(condition),
            then_block,
            else_block,
        };
        let empty = |owner| Base(Op::Empty { owner });
        let reserve = |owner, capacity, success| {
            Base(Op::ReserveTo {
                owner,
                capacity: U64(capacity),
                success,
            })
        };
        let drop = |owner| Base(Op::Drop { owner });
        let assign = |dest, value| Base(Op::Assign { dest, value });
        let eq = |dest, left, right| Base(Op::Eq { dest, left, right });
        let close = |success| Base(Op::FileClose { file, success });
        let ret = |value| Exit::Return(Some(U8(value)));
        let first_push = if path.is_empty() { 1 } else { CORE_BLOCKS };
        let mut blocks = vec![
            // 0: exact capacity for literal construction, including zero.
            block(
                vec![empty(p), reserve(p, path.len() as u64, path_reserved)],
                branch(path_reserved, first_push, 2),
            ),
            // 1: the exact completed prefix is checked immediately before open.
            block(
                vec![Base(Op::PathValid {
                    path: p,
                    dest: path_ok,
                })],
                branch(path_ok, 3, 4),
            ),
            // 2: path reserve or checked-push failure; no host file opened.
            block(vec![drop(p)], ret(5)),
            // 3: variant-dependent owner publication, path is borrowed.
            block(
                vec![],
                Exit::TryOpenReadonly {
                    path: p,
                    file,
                    error,
                    ok_block: 5,
                    err_block: 6,
                },
            ),
            // 4: application-invalid path.
            block(vec![drop(p)], ret(6)),
            // 5: success consumes the now-independent path and reserves main.
            block(
                vec![drop(p), empty(main), reserve(main, limit, main_reserved)],
                branch(main_reserved, 7, 8),
            ),
            // 6: open denial creates no File; path still independently dropped.
            block(vec![drop(p)], ret(3)),
            // 7: prepare probe before any reads. Primary defaults to AllocError.
            block(
                vec![
                    empty(probe),
                    reserve(probe, 1, probe_reserved),
                    assign(primary, U8(5)),
                ],
                branch(probe_reserved, 9, 24),
            ),
            // 8: main reserve failed; probe was never created.
            block(
                vec![close(denied_closed), drop(main)],
                branch(denied_closed, 27, 26),
            ),
            // 9: initialize every progress and classification variable.
            block(
                vec![
                    assign(primary, U8(2)),
                    assign(complete, Bool(false)),
                    assign(total, U64(0)),
                    assign(actual, U64(0)),
                ],
                Exit::Goto(10),
            ),
            // 10: actual loop header, including the zero-iteration path.
            block(
                vec![FileValidatorOp::LtU64 {
                    dest: guard,
                    left: Local(total),
                    right: U64(limit),
                }],
                branch(guard, 11, 15),
            ),
            // 11: positive exact remaining-byte request into main spare prefix.
            block(
                vec![
                    FileValidatorOp::CheckedSubU64 {
                        dest: requested,
                        left: U64(limit),
                        right: Local(total),
                    },
                    Base(Op::FileReadInto {
                        file,
                        owner: main,
                        requested: Local(requested),
                        actual,
                        status,
                    }),
                    eq(got_data, Local(status), U8(0)),
                ],
                branch(got_data, 12, 13),
            ),
            // 12: Data only, exact actual count, sole recurrent edge.
            block(
                vec![FileValidatorOp::CheckedAddU64 {
                    dest: total,
                    left: Local(total),
                    right: Local(actual),
                }],
                Exit::Goto(10),
            ),
            // 13: EOF and error terminate; only EOF marks completion.
            block(
                vec![eq(main_eof, Local(status), U8(1))],
                branch(main_eof, 14, 15),
            ),
            // 14: main EOF, no post-terminal read permitted by proof.
            block(vec![assign(complete, Bool(true))], Exit::Goto(15)),
            // 15: full-prefix path needs a positive probe, not a zero read.
            block(
                vec![eq(full, Local(total), U64(limit))],
                branch(full, 16, 19),
            ),
            // 16: exactly one positive request into disjoint empty probe.
            block(
                vec![
                    Base(Op::FileReadInto {
                        file,
                        owner: probe,
                        requested: U64(1),
                        actual,
                        status: probe_status,
                    }),
                    eq(probe_data, Local(probe_status), U8(0)),
                ],
                branch(probe_data, 17, 18),
            ),
            // 17: oversize overrides encoding classification.
            block(vec![assign(primary, U8(4))], Exit::Goto(19)),
            // 18: probe EOF/error branch; error keeps primary=2.
            block(
                vec![eq(probe_eof, Local(probe_status), U8(1))],
                branch(probe_eof, 20, 19),
            ),
            // 19: classify strictly only after observed EOF.
            block(vec![], branch(complete, 21, 24)),
            // 20: probe EOF; no further reads.
            block(vec![assign(complete, Bool(true))], Exit::Goto(19)),
            // 21: strict UTF-8 predicate on the entire initialized main prefix.
            block(
                vec![Base(Op::Utf8Valid {
                    owner: main,
                    dest: valid,
                })],
                branch(valid, 22, 23),
            ),
            // 22/23: valid/invalid classification.
            block(vec![assign(primary, U8(0))], Exit::Goto(24)),
            block(vec![assign(primary, U8(1))], Exit::Goto(24)),
            // 24: consuming close exactly once, ordinary error still consumes.
            block(
                vec![close(closed), drop(probe), drop(main)],
                branch(closed, 25, 26),
            ),
            block(vec![], Exit::Return(Some(Local(primary)))), // 25
            block(vec![], ret(7)),                             // 26: close error precedence
            block(vec![], ret(5)), // 27: main reserve denial, close succeeded
        ];
        for (i, (&byte, &success)) in path.iter().zip(path_pushes).enumerate() {
            let next = if i + 1 == path.len() {
                1
            } else {
                CORE_BLOCKS + i + 1
            };
            blocks.push(block(
                vec![Base(Op::Push {
                    owner: p,
                    byte: U8(byte),
                    success,
                })],
                branch(success, next, 2),
            ));
        }
        let mut locals = vec![
            LocalType::Owner,
            LocalType::File,
            LocalType::Owner,
            LocalType::Owner,
            LocalType::U8,
            LocalType::Bool,
            LocalType::Bool,
            LocalType::Bool,
            LocalType::Bool,
            LocalType::U8,
            LocalType::Bool,
            LocalType::U64,
            LocalType::U64,
            LocalType::U64,
            LocalType::U8,
            LocalType::Bool,
            LocalType::Bool,
            LocalType::Bool,
            LocalType::Bool,
            LocalType::U8,
            LocalType::Bool,
            LocalType::Bool,
            LocalType::Bool,
            LocalType::Bool,
            LocalType::Bool,
        ];
        locals.extend(std::iter::repeat_n(LocalType::Bool, path.len()));
        use FileValidatorInvariant::*;
        Ok(Self {
            path: path.to_vec(),
            limit,
            ids,
            blocks,
            locals,
            cutpoint: FileValidatorCutpoint {
                header: 10,
                read: 11,
                back_edge: 12,
                loop_exit: 15,
                probe: 16,
                cleanup: 24,
            },
            invariants: vec![
                TotalBound { total, limit },
                TotalLen { total, owner: main },
                CapExact {
                    owner: main,
                    capacity: limit,
                },
                ReadByteCount { file, total },
                RequestsWithinTotal { file, total },
                PrefixMatches { file, owner: main },
                FileLiveReadonly { file },
                NoNondata { file },
                LenZero { owner: probe },
                CapExact {
                    owner: probe,
                    capacity: 1,
                },
                FlagFalse { local: complete },
                Primary {
                    local: primary,
                    value: 2,
                },
            ],
            postconditions: vec![
                FileValidatorPostcondition::ExactResult,
                FileValidatorPostcondition::AllResourcesClosed,
            ],
            variant: FileValidatorVariant { total, limit },
            effects: [Effect::Alloc, Effect::Io],
        })
    }
}

/// All role types, block/edge operations, literal bytes, effect and logical
/// clauses are fixed by the narrow profile. Proof and reference consumers
/// must independently establish the interpretation of this actual checked
/// graph, not admit an arbitrary graph carrying only matching metadata.
pub fn check(plan: &FileValidatorPlan) -> Result<(), FileValidatorError> {
    let want = FileValidatorPlan::canonical(&plan.path, plan.limit)?;
    use FileValidatorError::*;
    if plan.effects != want.effects {
        return Err(Effects);
    }
    if plan.locals != want.locals || plan.ids != want.ids {
        return Err(Locals);
    }
    if plan.cutpoint != want.cutpoint {
        return Err(Cutpoint);
    }
    if plan.blocks != want.blocks {
        return Err(Graph);
    }
    if plan.invariants != want.invariants {
        return Err(Invariants);
    }
    if plan.postconditions != want.postconditions {
        return Err(Postconditions);
    }
    if plan.variant != want.variant {
        return Err(Variant);
    }
    Ok(())
}

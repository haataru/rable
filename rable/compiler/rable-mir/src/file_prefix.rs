//! Staged typed graph for acquiring a bounded, ordinary Copy prefix from one
//! fixed trusted file. The dedicated source matcher checks this staged shape;
//! neither source nor structural checking establishes proof, executable
//! admission or a public file API.
use crate::byte_buffer::{Exit, LocalType, Op, Operand};
use crate::file_validator::{
    CORE_BLOCKS, FileValidatorCutpoint, FileValidatorIds, FileValidatorInvariant, FileValidatorOp,
    FileValidatorPlan, FileValidatorVariant,
};
use crate::{BlockId, LocalId};
use rable_syntax::Effect;

pub use crate::file_validator::source::prefix::lower_file_prefix_source;

pub const MAX_PREFIX_BYTES: u64 = 16;
pub const FIXED_PATH: [u8; 9] = *b"input.txt";

const SNAPSHOT: BlockId = 21;
const READY: BlockId = 22;
const FAILED: BlockId = 23;
const CLEANUP: BlockId = 24;
const POST_CLOSE: BlockId = 25;
const CLOSE_ERROR: BlockId = 26;
const MAIN_DENIED: BlockId = 27;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FilePrefixIds {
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
    pub ready: LocalId,
    pub closed: LocalId,
    pub denied_closed: LocalId,
    pub path_pushes: Vec<LocalId>,
}

impl From<FileValidatorIds> for FilePrefixIds {
    fn from(i: FileValidatorIds) -> Self {
        Self {
            path: i.path,
            file: i.file,
            main: i.main,
            probe: i.probe,
            error: i.error,
            path_reserved: i.path_reserved,
            path_ok: i.path_ok,
            main_reserved: i.main_reserved,
            probe_reserved: i.probe_reserved,
            primary: i.primary,
            complete: i.complete,
            total: i.total,
            actual: i.actual,
            requested: i.requested,
            status: i.status,
            got_data: i.got_data,
            main_eof: i.main_eof,
            guard: i.guard,
            full: i.full,
            probe_status: i.probe_status,
            probe_data: i.probe_data,
            probe_eof: i.probe_eof,
            // Same physical Bool slot as the old validator's classification
            // result; the new graph never consults a UTF-8 predicate.
            ready: i.valid,
            closed: i.closed,
            denied_closed: i.denied_closed,
            path_pushes: i.path_pushes,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CopyPrefixIds {
    pub lo: LocalId,
    pub hi: LocalId,
    pub used: LocalId,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FilePrefixOp {
    Acquisition(FileValidatorOp),
    /// Copy the exact initialized main prefix into independent u64 lanes.
    /// This operation has a separate, not-yet-implemented proof/semantic
    /// obligation: observed EOF, len <= 16, little-endian bytes and zero
    /// inactive lanes. It is not a native load or an arbitrary pointer read.
    SnapshotPrefix {
        owner: LocalId,
        lo: LocalId,
        hi: LocalId,
        used: LocalId,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FilePrefixExit {
    Goto(BlockId),
    Branch {
        condition: Operand,
        then_block: BlockId,
        else_block: BlockId,
    },
    TryOpenReadonly {
        path: LocalId,
        file: LocalId,
        error: LocalId,
        ok_block: BlockId,
        err_block: BlockId,
    },
    /// A snapshot can escape only after successful close and all drops.
    Ready {
        lo: LocalId,
        hi: LocalId,
        used: LocalId,
    },
    /// Transport failure (2, 3, 4, 5, 6, 7), never a published prefix.
    Failed {
        code: Operand,
    },
}

impl TryFrom<Exit> for FilePrefixExit {
    type Error = FilePrefixError;

    fn try_from(exit: Exit) -> Result<Self, Self::Error> {
        Ok(match exit {
            Exit::Goto(next) => Self::Goto(next),
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => Self::Branch {
                condition,
                then_block,
                else_block,
            },
            Exit::TryOpenReadonly {
                path,
                file,
                error,
                ok_block,
                err_block,
            } => Self::TryOpenReadonly {
                path,
                file,
                error,
                ok_block,
                err_block,
            },
            Exit::Return(Some(code)) => Self::Failed { code },
            Exit::Return(None) | Exit::TryIntoText { .. } => {
                return Err(FilePrefixError::SharedShape);
            }
        })
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FilePrefixBlock {
    pub ops: Vec<FilePrefixOp>,
    pub exit: FilePrefixExit,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FilePrefixCutpoints {
    pub acquisition: FileValidatorCutpoint,
    pub snapshot: BlockId,
    pub post_close: BlockId,
    pub ready: BlockId,
    pub failed: BlockId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FilePrefixPostcondition {
    ExactOutcome,
    AllResourcesClosed,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FilePrefixPlan {
    pub path: [u8; FIXED_PATH.len()],
    pub limit: u64,
    pub locals: Vec<LocalType>,
    pub ids: FilePrefixIds,
    pub copy: CopyPrefixIds,
    pub blocks: Vec<FilePrefixBlock>,
    pub cutpoints: FilePrefixCutpoints,
    pub invariants: Vec<FileValidatorInvariant>,
    pub postconditions: Vec<FilePrefixPostcondition>,
    pub variant: FileValidatorVariant,
    pub effects: [Effect; 2],
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FilePrefixError {
    Bound,
    Path,
    SharedShape,
    Effects,
    Locals,
    Cutpoints,
    Graph,
    Invariants,
    Postconditions,
    Variant,
}

fn assign(dest: LocalId, value: Operand) -> FilePrefixOp {
    FilePrefixOp::Acquisition(FileValidatorOp::Base(Op::Assign { dest, value }))
}

impl FilePrefixPlan {
    /// Share the existing compiler-owned bounded acquisition skeleton, not
    /// the UTF-8 validator proof or its old exit classification. The new
    /// finisher is checked independently. No caller-supplied path, graph,
    /// snapshot, helper or host reply can construct this canonical candidate.
    pub fn canonical(limit: u64) -> Result<Self, FilePrefixError> {
        use FilePrefixExit::{Branch, Failed, Goto, Ready};
        use Operand::{Local, U8, U64};

        if limit > MAX_PREFIX_BYTES {
            return Err(FilePrefixError::Bound);
        }

        let base = FileValidatorPlan::canonical(&FIXED_PATH, limit)
            .map_err(|_| FilePrefixError::SharedShape)?;
        // Explicitly check the old finisher layout before replacing it. The
        // main acquisition builder may be refactored later; silently
        // replacing a different classifier/edge would not be acceptable.
        let i = &base.ids;
        let old_cutpoint = FileValidatorCutpoint {
            header: 10,
            read: 11,
            back_edge: 12,
            loop_exit: 15,
            probe: 16,
            cleanup: CLEANUP,
        };
        if base.blocks.len() <= MAIN_DENIED
            || base.blocks.len() != CORE_BLOCKS + FIXED_PATH.len()
            || base.cutpoint != old_cutpoint
            || base.blocks[19].exit
                != (Exit::Branch {
                    condition: Local(i.complete),
                    then_block: SNAPSHOT,
                    else_block: CLEANUP,
                })
            || base.blocks[SNAPSHOT].ops
                != [FileValidatorOp::Base(Op::Utf8Valid {
                    owner: i.main,
                    dest: i.valid,
                })]
            || base.blocks[SNAPSHOT].exit
                != (Exit::Branch {
                    condition: Local(i.valid),
                    then_block: READY,
                    else_block: FAILED,
                })
            || base.blocks[CLEANUP].ops
                != [
                    FileValidatorOp::Base(Op::FileClose {
                        file: i.file,
                        success: i.closed,
                    }),
                    FileValidatorOp::Base(Op::Drop { owner: i.probe }),
                    FileValidatorOp::Base(Op::Drop { owner: i.main }),
                ]
            || base.blocks[CLEANUP].exit
                != (Exit::Branch {
                    condition: Local(i.closed),
                    then_block: POST_CLOSE,
                    else_block: CLOSE_ERROR,
                })
            || base.blocks[POST_CLOSE].exit != Exit::Return(Some(Local(i.primary)))
            || base.blocks[CLOSE_ERROR].exit != Exit::Return(Some(U8(7)))
            || base.blocks[MAIN_DENIED].exit != Exit::Return(Some(U8(5)))
        {
            return Err(FilePrefixError::SharedShape);
        }

        let FileValidatorPlan {
            ids,
            mut locals,
            blocks,
            cutpoint,
            invariants,
            variant,
            effects,
            ..
        } = base;
        let ids = FilePrefixIds::from(ids);
        let copy = CopyPrefixIds {
            lo: locals.len(),
            hi: locals.len() + 1,
            used: locals.len() + 2,
        };
        locals.extend([LocalType::U64; 3]);

        let mut blocks: Vec<FilePrefixBlock> = blocks
            .into_iter()
            .map(|block| {
                Ok(FilePrefixBlock {
                    ops: block
                        .ops
                        .into_iter()
                        .map(FilePrefixOp::Acquisition)
                        .collect(),
                    exit: FilePrefixExit::try_from(block.exit)?,
                })
            })
            .collect::<Result<_, FilePrefixError>>()?;

        // Initialize independent ordinary values alongside the probe. A
        // failed acquisition never exposes these sentinel values as Ready.
        blocks[7].ops.extend([
            assign(copy.lo, U64(0)),
            assign(copy.hi, U64(0)),
            assign(copy.used, U64(0)),
        ]);
        // The sole incoming edge of SNAPSHOT is the completed EOF branch.
        // Oversize and read failure retain their distinct primary code and
        // go directly to cleanup without copying a successful prefix.
        blocks[SNAPSHOT] = FilePrefixBlock {
            ops: vec![
                FilePrefixOp::SnapshotPrefix {
                    owner: ids.main,
                    lo: copy.lo,
                    hi: copy.hi,
                    used: copy.used,
                },
                assign(ids.primary, U8(0)),
            ],
            exit: Goto(CLEANUP),
        };
        blocks[READY] = FilePrefixBlock {
            ops: vec![],
            exit: Ready {
                lo: copy.lo,
                hi: copy.hi,
                used: copy.used,
            },
        };
        blocks[FAILED] = FilePrefixBlock {
            ops: vec![],
            exit: Failed {
                code: Local(ids.primary),
            },
        };
        // CLOSE_ERROR still takes precedence, regardless of earlier EOF,
        // oversize, read error or allocation denial. Only the successful
        // close branch reaches POST_CLOSE, after both explicit drops.
        blocks[POST_CLOSE] = FilePrefixBlock {
            ops: vec![FilePrefixOp::Acquisition(FileValidatorOp::Base(Op::Eq {
                dest: ids.ready,
                left: Local(ids.primary),
                right: U8(0),
            }))],
            exit: Branch {
                condition: Local(ids.ready),
                then_block: READY,
                else_block: FAILED,
            },
        };
        if blocks.iter().flat_map(|b| &b.ops).any(|op| {
            matches!(
                op,
                FilePrefixOp::Acquisition(FileValidatorOp::Base(Op::Utf8Valid { .. }))
            )
        }) {
            return Err(FilePrefixError::SharedShape);
        }

        Ok(Self {
            path: FIXED_PATH,
            limit,
            locals,
            ids,
            copy,
            blocks,
            cutpoints: FilePrefixCutpoints {
                acquisition: cutpoint,
                snapshot: SNAPSHOT,
                post_close: POST_CLOSE,
                ready: READY,
                failed: FAILED,
            },
            invariants,
            postconditions: vec![
                FilePrefixPostcondition::ExactOutcome,
                FilePrefixPostcondition::AllResourcesClosed,
            ],
            variant,
            effects,
        })
    }
}

/// Check this actual typed graph's exact operations, roles, edges and logical
/// clauses. This is structural matching only, not a proof of the new snapshot
/// operation or an authorization to emit or execute a binary.
pub fn check(plan: &FilePrefixPlan) -> Result<(), FilePrefixError> {
    use FilePrefixError::*;
    if plan.path != FIXED_PATH {
        return Err(Path);
    }
    let want = FilePrefixPlan::canonical(plan.limit)?;
    if plan.effects != want.effects {
        return Err(Effects);
    }
    if plan.locals != want.locals || plan.ids != want.ids || plan.copy != want.copy {
        return Err(Locals);
    }
    if plan.cutpoints != want.cutpoints {
        return Err(Cutpoints);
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

/// Sealed evidence that the actual parsed source matched the dedicated
/// prefix-source boundary. Its exact staged graph is immutable; neither
/// this token nor the raw plan establishes a symbolic proof or admission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedFilePrefixSource {
    source: rable_syntax::Program,
    plan: FilePrefixPlan,
}

/// Only an exhaustive structured source match can construct the source
/// binding. A caller cannot submit an already constructed graph or replace
/// a checked plan in this binding.
pub fn check_file_prefix_source(
    program: &rable_syntax::Program,
) -> Result<CheckedFilePrefixSource, Vec<rable_syntax::Diagnostic>> {
    let plan = lower_file_prefix_source(program)?;
    Ok(CheckedFilePrefixSource {
        source: program.clone(),
        plan,
    })
}

impl CheckedFilePrefixSource {
    pub fn plan(&self) -> &FilePrefixPlan {
        &self.plan
    }

    /// Reconstruct the exact staged graph from the retained parsed source
    /// before passing the binding to an independent proof checker.
    pub fn recheck(&self) -> Result<(), Vec<rable_syntax::Diagnostic>> {
        if lower_file_prefix_source(&self.source)? != self.plan {
            return Err(vec![rable_syntax::Diagnostic {
                span: rable_syntax::Span::default(),
                message: "checked file-prefix source binding changed".into(),
            }]);
        }
        Ok(())
    }
}

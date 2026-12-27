//! Source-bound symbolic check for the staged fixed-file prefix acquisition.
//! The token is not an ordinary, native, machine or public CLI admission.
use crate::file_prefix_rule::{self, FilePrefixRule, Reason};
use rable_mir::Diagnostic;
use rable_mir::byte_buffer::{LocalType as T, Op, Operand as V};
use rable_mir::file_prefix::{
    self, CheckedFilePrefixSource, FilePrefixCutpoints, FilePrefixError, FilePrefixExit as E,
    FilePrefixOp as F, FilePrefixPlan, FilePrefixPostcondition as P,
};
use rable_mir::file_validator::{
    Effect, FileValidatorCutpoint, FileValidatorInvariant as I, FileValidatorOp,
    FileValidatorVariant,
};
use std::collections::BTreeSet;

mod lifecycle;
mod packing;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FilePrefixBindingStage {
    Roles,
    PathAndOpen,
    Reservation,
    Main,
    Probe,
    Snapshot,
    Cleanup,
    Clauses,
    Lifecycle,
    Packing,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FilePrefixProofError {
    Source(Vec<Diagnostic>),
    Structural(FilePrefixError),
    Binding(FilePrefixBindingStage),
    Rule(file_prefix_rule::Failure),
}

/// A proof of the exact checked source's abstract ordinary-return relation.
/// It binds no native artifact, callable helper, host response, address or
/// executable admission. Construction is restricted to the independent
/// symbolic checker below.
#[derive(Debug)]
pub struct VerifiedFilePrefix {
    source: CheckedFilePrefixSource,
    max_read_requests: u64,
    possible_reasons: Vec<Reason>,
}

impl VerifiedFilePrefix {
    pub fn plan(&self) -> &FilePrefixPlan {
        self.source.plan()
    }

    /// Includes the terminal main request or the disjoint positive probe.
    /// Conditional on returned normal host responses; not wall-clock totality.
    pub fn max_read_requests(&self) -> u64 {
        self.max_read_requests
    }

    /// Structural reason families not excluded by the fixed path and bound.
    /// This is a symbolic reachability distinction, not observed host events.
    pub fn possible_reasons(&self) -> &[Reason] {
        &self.possible_reasons
    }
}

fn require(ok: bool, stage: FilePrefixBindingStage) -> Result<(), FilePrefixProofError> {
    if ok {
        Ok(())
    } else {
        Err(FilePrefixProofError::Binding(stage))
    }
}
fn block(plan: &FilePrefixPlan, id: usize, ops: &[F], exit: E) -> bool {
    plan.blocks
        .get(id)
        .is_some_and(|b| b.ops == ops && b.exit == exit)
}
fn branch(condition: usize, yes: usize, no: usize) -> E {
    E::Branch {
        condition: V::Local(condition),
        then_block: yes,
        else_block: no,
    }
}
fn failed(n: u8) -> E {
    E::Failed { code: V::U8(n) }
}
fn base(op: Op) -> F {
    F::Acquisition(FileValidatorOp::Base(op))
}
fn assign(dest: usize, value: V) -> F {
    base(Op::Assign { dest, value })
}
fn eq(dest: usize, left: V, right: V) -> F {
    base(Op::Eq { dest, left, right })
}
fn reserve(owner: usize, capacity: u64, success: usize) -> F {
    base(Op::ReserveTo {
        owner,
        capacity: V::U64(capacity),
        success,
    })
}
fn drop(owner: usize) -> F {
    base(Op::Drop { owner })
}
fn close(file: usize, success: usize) -> F {
    base(Op::FileClose { file, success })
}

fn roles(p: &FilePrefixPlan) -> Result<(), FilePrefixProofError> {
    let i = &p.ids;
    let c = p.copy;
    let mut typed = vec![
        (i.path, T::Owner),
        (i.file, T::File),
        (i.main, T::Owner),
        (i.probe, T::Owner),
        (i.error, T::U8),
        (i.path_reserved, T::Bool),
        (i.path_ok, T::Bool),
        (i.main_reserved, T::Bool),
        (i.probe_reserved, T::Bool),
        (i.primary, T::U8),
        (i.complete, T::Bool),
        (i.total, T::U64),
        (i.actual, T::U64),
        (i.requested, T::U64),
        (i.status, T::U8),
        (i.got_data, T::Bool),
        (i.main_eof, T::Bool),
        (i.guard, T::Bool),
        (i.full, T::Bool),
        (i.probe_status, T::U8),
        (i.probe_data, T::Bool),
        (i.probe_eof, T::Bool),
        (i.ready, T::Bool),
        (i.closed, T::Bool),
        (i.denied_closed, T::Bool),
        (c.lo, T::U64),
        (c.hi, T::U64),
        (c.used, T::U64),
    ];
    typed.extend(i.path_pushes.iter().map(|id| (*id, T::Bool)));
    let distinct: BTreeSet<_> = typed.iter().map(|(id, _)| *id).collect();
    require(
        p.path == *file_prefix_rule::FIXED_PATH
            && p.limit <= file_prefix_rule::MAX_COPY_PREFIX_BYTES
            && p.limit <= crate::bulk_prefix_rule::MAX_BULK_BOUND
            && p.locals.len() == typed.len()
            && distinct.len() == typed.len()
            && typed.iter().all(|(id, t)| p.locals.get(*id) == Some(t))
            && i.path_pushes.len() == p.path.len()
            && p.effects == [Effect::Alloc, Effect::Io]
            && p.blocks.len() == 28 + p.path.len()
            && p.cutpoints
                == FilePrefixCutpoints {
                    acquisition: FileValidatorCutpoint {
                        header: 10,
                        read: 11,
                        back_edge: 12,
                        loop_exit: 15,
                        probe: 16,
                        cleanup: 24,
                    },
                    snapshot: 21,
                    post_close: 25,
                    ready: 22,
                    failed: 23,
                },
        FilePrefixBindingStage::Roles,
    )
}

fn path_and_open(p: &FilePrefixPlan) -> Result<(), FilePrefixProofError> {
    let i = &p.ids;
    let stage = FilePrefixBindingStage::PathAndOpen;
    require(
        block(
            p,
            0,
            &[
                base(Op::Empty { owner: i.path }),
                reserve(i.path, p.path.len() as u64, i.path_reserved),
            ],
            branch(i.path_reserved, 28, 2),
        ) && block(
            p,
            1,
            &[base(Op::PathValid {
                path: i.path,
                dest: i.path_ok,
            })],
            branch(i.path_ok, 3, 4),
        ) && block(p, 2, &[drop(i.path)], failed(5))
            && block(
                p,
                3,
                &[],
                E::TryOpenReadonly {
                    path: i.path,
                    file: i.file,
                    error: i.error,
                    ok_block: 5,
                    err_block: 6,
                },
            )
            && block(p, 4, &[drop(i.path)], failed(6))
            && block(p, 6, &[drop(i.path)], failed(3)),
        stage,
    )?;
    // The path construction is the literal itself, not just a successful
    // path-validation flag. Every push is to a strictly available position
    // of its exactly reserved capacity and every structural denial drops it.
    for (index, (&byte, &status)) in p.path.iter().zip(&i.path_pushes).enumerate() {
        let next = if index + 1 == p.path.len() {
            1
        } else {
            28 + index + 1
        };
        require(
            block(
                p,
                28 + index,
                &[base(Op::Push {
                    owner: i.path,
                    byte: V::U8(byte),
                    success: status,
                })],
                branch(status, next, 2),
            ),
            stage,
        )?;
    }
    Ok(())
}

fn reservation(p: &FilePrefixPlan) -> Result<(), FilePrefixProofError> {
    let i = &p.ids;
    let c = p.copy;
    require(
        block(
            p,
            5,
            &[
                drop(i.path),
                base(Op::Empty { owner: i.main }),
                reserve(i.main, p.limit, i.main_reserved),
            ],
            branch(i.main_reserved, 7, 8),
        ) && block(
            p,
            7,
            &[
                base(Op::Empty { owner: i.probe }),
                reserve(i.probe, 1, i.probe_reserved),
                assign(i.primary, V::U8(5)),
                assign(c.lo, V::U64(0)),
                assign(c.hi, V::U64(0)),
                assign(c.used, V::U64(0)),
            ],
            branch(i.probe_reserved, 9, 24),
        ) && block(
            p,
            8,
            &[close(i.file, i.denied_closed), drop(i.main)],
            branch(i.denied_closed, 27, 26),
        ) && block(
            p,
            9,
            &[
                assign(i.primary, V::U8(2)),
                assign(i.complete, V::Bool(false)),
                assign(i.total, V::U64(0)),
                assign(i.actual, V::U64(0)),
            ],
            E::Goto(10),
        ) && block(p, 27, &[], failed(5)),
        FilePrefixBindingStage::Reservation,
    )
}

fn main_loop(p: &FilePrefixPlan) -> Result<(), FilePrefixProofError> {
    let i = &p.ids;
    // The only recurrent edge binds the exact remaining request and
    // acknowledged count to the already checked bulk induction theorem.
    require(
        block(
            p,
            10,
            &[F::Acquisition(FileValidatorOp::LtU64 {
                dest: i.guard,
                left: V::Local(i.total),
                right: V::U64(p.limit),
            })],
            branch(i.guard, 11, 15),
        ) && block(
            p,
            11,
            &[
                F::Acquisition(FileValidatorOp::CheckedSubU64 {
                    dest: i.requested,
                    left: V::U64(p.limit),
                    right: V::Local(i.total),
                }),
                base(Op::FileReadInto {
                    file: i.file,
                    owner: i.main,
                    requested: V::Local(i.requested),
                    actual: i.actual,
                    status: i.status,
                }),
                eq(i.got_data, V::Local(i.status), V::U8(0)),
            ],
            branch(i.got_data, 12, 13),
        ) && block(
            p,
            12,
            &[F::Acquisition(FileValidatorOp::CheckedAddU64 {
                dest: i.total,
                left: V::Local(i.total),
                right: V::Local(i.actual),
            })],
            E::Goto(10),
        ) && block(
            p,
            13,
            &[eq(i.main_eof, V::Local(i.status), V::U8(1))],
            branch(i.main_eof, 14, 15),
        ) && block(p, 14, &[assign(i.complete, V::Bool(true))], E::Goto(15)),
        FilePrefixBindingStage::Main,
    )
}

fn probe(p: &FilePrefixPlan) -> Result<(), FilePrefixProofError> {
    let i = &p.ids;
    require(
        block(
            p,
            15,
            &[eq(i.full, V::Local(i.total), V::U64(p.limit))],
            branch(i.full, 16, 19),
        ) && block(
            p,
            16,
            &[
                base(Op::FileReadInto {
                    file: i.file,
                    owner: i.probe,
                    requested: V::U64(1),
                    actual: i.actual,
                    status: i.probe_status,
                }),
                eq(i.probe_data, V::Local(i.probe_status), V::U8(0)),
            ],
            branch(i.probe_data, 17, 18),
        ) && block(p, 17, &[assign(i.primary, V::U8(4))], E::Goto(19))
            && block(
                p,
                18,
                &[eq(i.probe_eof, V::Local(i.probe_status), V::U8(1))],
                branch(i.probe_eof, 20, 19),
            )
            && block(p, 20, &[assign(i.complete, V::Bool(true))], E::Goto(19)),
        FilePrefixBindingStage::Probe,
    )
}

fn snapshot(p: &FilePrefixPlan) -> Result<(), FilePrefixProofError> {
    let i = &p.ids;
    let c = p.copy;
    require(
        block(p, 19, &[], branch(i.complete, 21, 24))
            && block(
                p,
                21,
                &[
                    F::SnapshotPrefix {
                        owner: i.main,
                        lo: c.lo,
                        hi: c.hi,
                        used: c.used,
                    },
                    assign(i.primary, V::U8(0)),
                ],
                E::Goto(24),
            ),
        FilePrefixBindingStage::Snapshot,
    )
}

fn cleanup(p: &FilePrefixPlan) -> Result<(), FilePrefixProofError> {
    let i = &p.ids;
    let c = p.copy;
    require(
        block(
            p,
            24,
            &[close(i.file, i.closed), drop(i.probe), drop(i.main)],
            branch(i.closed, 25, 26),
        ) && block(
            p,
            25,
            &[eq(i.ready, V::Local(i.primary), V::U8(0))],
            branch(i.ready, 22, 23),
        ) && block(
            p,
            22,
            &[],
            E::Ready {
                lo: c.lo,
                hi: c.hi,
                used: c.used,
            },
        ) && block(
            p,
            23,
            &[],
            E::Failed {
                code: V::Local(i.primary),
            },
        ) && block(p, 26, &[], failed(7)),
        FilePrefixBindingStage::Cleanup,
    )
}

fn clauses(p: &FilePrefixPlan) -> Result<(), FilePrefixProofError> {
    let i = &p.ids;
    let inv = [
        I::TotalBound {
            total: i.total,
            limit: p.limit,
        },
        I::TotalLen {
            total: i.total,
            owner: i.main,
        },
        I::CapExact {
            owner: i.main,
            capacity: p.limit,
        },
        I::ReadByteCount {
            file: i.file,
            total: i.total,
        },
        I::RequestsWithinTotal {
            file: i.file,
            total: i.total,
        },
        I::PrefixMatches {
            file: i.file,
            owner: i.main,
        },
        I::FileLiveReadonly { file: i.file },
        I::NoNondata { file: i.file },
        I::LenZero { owner: i.probe },
        I::CapExact {
            owner: i.probe,
            capacity: 1,
        },
        I::FlagFalse { local: i.complete },
        I::Primary {
            local: i.primary,
            value: 2,
        },
    ];
    let post = [P::ExactOutcome, P::AllResourcesClosed];
    require(
        p.invariants.len() == inv.len()
            && inv.iter().all(|x| p.invariants.contains(x))
            && p.postconditions.len() == post.len()
            && post.iter().all(|x| p.postconditions.contains(x))
            && p.variant
                == (FileValidatorVariant {
                    total: i.total,
                    limit: p.limit,
                }),
        FilePrefixBindingStage::Clauses,
    )
}

/// Independent exact binding, not a reconstruction of the old validator's
/// application graph, nor an assumption that structural matching proves
/// primitive or snapshot behavior.
fn bind(p: &FilePrefixPlan) -> Result<FilePrefixRule, FilePrefixProofError> {
    roles(p)?;
    path_and_open(p)?;
    reservation(p)?;
    main_loop(p)?;
    probe(p)?;
    snapshot(p)?;
    cleanup(p)?;
    clauses(p)?;
    let rule = file_prefix_rule::bounded_file_prefix(p.limit);
    file_prefix_rule::check_rule(&rule).map_err(FilePrefixProofError::Rule)?;
    Ok(rule)
}

/// Symbolic check of the actual retained parsed source, shared acquisition
/// induction, typed finite terminal cases, and arbitrary-octet packing.
/// Neither concrete reference executions nor a caller-supplied rule/plan
/// can create this proof. No public/native operation is authorized.
pub fn verify_file_prefix(
    source: &CheckedFilePrefixSource,
) -> Result<VerifiedFilePrefix, FilePrefixProofError> {
    source.recheck().map_err(FilePrefixProofError::Source)?;
    let p = source.plan();
    file_prefix::check(p).map_err(FilePrefixProofError::Structural)?;
    let rule = bind(p)?;
    packing::check_packing(p.limit).ok_or(FilePrefixProofError::Binding(
        FilePrefixBindingStage::Packing,
    ))?;
    let possible_reasons = lifecycle::check_lifecycle(p, &rule).ok_or(
        FilePrefixProofError::Binding(FilePrefixBindingStage::Lifecycle),
    )?;
    let max_read_requests = p
        .limit
        .checked_add(1)
        .ok_or(FilePrefixProofError::Binding(FilePrefixBindingStage::Probe))?;
    Ok(VerifiedFilePrefix {
        source: source.clone(),
        max_read_requests,
        possible_reasons,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn independent_graph_binding_rejects_mutations_without_structural_precheck() {
        let p = FilePrefixPlan::canonical(16).unwrap();
        bind(&p).unwrap();

        let mut bad = p.clone();
        bad.copy.used = p.copy.lo;
        assert!(matches!(
            bind(&bad),
            Err(FilePrefixProofError::Binding(FilePrefixBindingStage::Roles))
        ));
        let mut bad = p.clone();
        bad.blocks[28].ops[0] = base(Op::Push {
            owner: p.ids.path,
            byte: V::U8(b'z'),
            success: p.ids.path_pushes[0],
        });
        assert!(matches!(
            bind(&bad),
            Err(FilePrefixProofError::Binding(
                FilePrefixBindingStage::PathAndOpen
            ))
        ));
        let mut bad = p.clone();
        bad.blocks[12].ops[0] = F::Acquisition(FileValidatorOp::CheckedAddU64 {
            dest: p.ids.total,
            left: V::Local(p.ids.total),
            right: V::Local(p.ids.requested),
        });
        assert!(matches!(
            bind(&bad),
            Err(FilePrefixProofError::Binding(FilePrefixBindingStage::Main))
        ));
        let mut bad = p.clone();
        bad.blocks[16].ops[0] = base(Op::FileReadInto {
            file: p.ids.file,
            owner: p.ids.main,
            requested: V::U64(1),
            actual: p.ids.actual,
            status: p.ids.probe_status,
        });
        assert!(matches!(
            bind(&bad),
            Err(FilePrefixProofError::Binding(FilePrefixBindingStage::Probe))
        ));
        let mut bad = p.clone();
        bad.blocks[21].ops[0] = F::SnapshotPrefix {
            owner: p.ids.probe,
            lo: p.copy.lo,
            hi: p.copy.hi,
            used: p.copy.used,
        };
        assert!(matches!(
            bind(&bad),
            Err(FilePrefixProofError::Binding(
                FilePrefixBindingStage::Snapshot
            ))
        ));
        let mut bad = p.clone();
        bad.blocks[24].ops.remove(1);
        assert!(matches!(
            bind(&bad),
            Err(FilePrefixProofError::Binding(
                FilePrefixBindingStage::Cleanup
            ))
        ));
        let mut bad = p;
        bad.postconditions.pop();
        assert!(matches!(
            bind(&bad),
            Err(FilePrefixProofError::Binding(
                FilePrefixBindingStage::Clauses
            ))
        ));
    }
}

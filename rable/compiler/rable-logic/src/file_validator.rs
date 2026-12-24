//! Admission bridge for the exact canonical bounded read-only validator.
//! Verify the actual typed graph and contracts before applying the symbolic
//! rule. No enumeration of arbitrary file contents, and no reuse of the
//! closed one-byte or stdin proof tokens.
use crate::file_validator_rule::{self, Failure, ValidatorRule};
use rable_mir::byte_buffer::{Exit, LocalType as T, Op, Operand as V};
use rable_mir::file_validator::Effect;
use rable_mir::file_validator::{
    self, FileValidatorCutpoint, FileValidatorError, FileValidatorInvariant as I,
    FileValidatorOp as F, FileValidatorPlan, FileValidatorPostcondition as P, FileValidatorVariant,
};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileBindingStage {
    Roles,
    PathAndOpen,
    Reservations,
    Main,
    Probe,
    Classification,
    Cleanup,
    Clauses,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FileValidatorProofError {
    Structural(FileValidatorError),
    Binding(FileBindingStage),
    Rule(Failure),
}

#[derive(Clone, Debug)]
pub struct VerifiedFileValidator {
    plan: FileValidatorPlan,
    max_read_requests: u64,
}

impl VerifiedFileValidator {
    pub fn plan(&self) -> &FileValidatorPlan {
        &self.plan
    }
    /// Conditional on returned normal host responses; not a wall-clock
    /// termination claim. Includes the terminal main request or probe.
    pub fn max_read_requests(&self) -> u64 {
        self.max_read_requests
    }
}

fn block(plan: &FileValidatorPlan, id: usize, ops: &[F], exit: Exit) -> bool {
    plan.blocks
        .get(id)
        .is_some_and(|b| b.ops == ops && b.exit == exit)
}
fn branch(condition: usize, yes: usize, no: usize) -> Exit {
    Exit::Branch {
        condition: V::Local(condition),
        then_block: yes,
        else_block: no,
    }
}
fn ret(n: u8) -> Exit {
    Exit::Return(Some(V::U8(n)))
}
fn assign(dest: usize, value: V) -> F {
    F::Base(Op::Assign { dest, value })
}
fn eq(dest: usize, left: V, right: V) -> F {
    F::Base(Op::Eq { dest, left, right })
}
fn empty(owner: usize) -> F {
    F::Base(Op::Empty { owner })
}
fn reserve(owner: usize, capacity: u64, success: usize) -> F {
    F::Base(Op::ReserveTo {
        owner,
        capacity: V::U64(capacity),
        success,
    })
}
fn drop(owner: usize) -> F {
    F::Base(Op::Drop { owner })
}
fn close(file: usize, success: usize) -> F {
    F::Base(Op::FileClose { file, success })
}

fn require(ok: bool, stage: FileBindingStage) -> Result<(), FileValidatorProofError> {
    if ok {
        Ok(())
    } else {
        Err(FileValidatorProofError::Binding(stage))
    }
}

fn roles(plan: &FileValidatorPlan) -> Result<(), FileValidatorProofError> {
    let i = &plan.ids;
    let mut types = vec![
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
        (i.valid, T::Bool),
        (i.closed, T::Bool),
        (i.denied_closed, T::Bool),
    ];
    types.extend(i.path_pushes.iter().map(|id| (*id, T::Bool)));
    let distinct: BTreeSet<_> = types.iter().map(|(id, _)| *id).collect();
    require(
        plan.path.len() <= file_validator::MAX_PATH_BYTES
            && plan.limit <= file_validator::MAX_VALIDATOR_BYTES
            && plan.limit <= crate::bulk_prefix_rule::MAX_BULK_BOUND
            && plan.locals.len() == types.len()
            && distinct.len() == types.len()
            && i.path_pushes.len() == plan.path.len()
            && types
                .iter()
                .all(|(id, ty)| plan.locals.get(*id) == Some(ty))
            && plan.effects == [Effect::Alloc, Effect::Io]
            && plan.blocks.len() == 28 + plan.path.len()
            && plan.cutpoint
                == FileValidatorCutpoint {
                    header: 10,
                    read: 11,
                    back_edge: 12,
                    loop_exit: 15,
                    probe: 16,
                    cleanup: 24,
                },
        FileBindingStage::Roles,
    )
}

fn path_and_open(p: &FileValidatorPlan) -> Result<(), FileValidatorProofError> {
    let i = &p.ids;
    let first = if p.path.is_empty() { 1 } else { 28 };
    require(
        block(
            p,
            0,
            &[
                empty(i.path),
                reserve(i.path, p.path.len() as u64, i.path_reserved),
            ],
            branch(i.path_reserved, first, 2),
        ) && block(
            p,
            1,
            &[F::Base(Op::PathValid {
                path: i.path,
                dest: i.path_ok,
            })],
            branch(i.path_ok, 3, 4),
        ) && block(p, 2, &[drop(i.path)], ret(5))
            && block(
                p,
                3,
                &[],
                Exit::TryOpenReadonly {
                    path: i.path,
                    file: i.file,
                    error: i.error,
                    ok_block: 5,
                    err_block: 6,
                },
            )
            && block(p, 4, &[drop(i.path)], ret(6))
            && block(p, 6, &[drop(i.path)], ret(3)),
        FileBindingStage::PathAndOpen,
    )?;
    // The exact reserve fixes capacity to the literal length; at each next
    // successful push the prior initialized length is its index, strictly
    // smaller than capacity. Failed reserve creates no bytes; each
    // structural push failure leads to cleanup rather than a partial path
    // being opened. Exact bytes (including NUL/raw malformed UTF-8) are
    // checked by PathValid before TryOpen; the raw-invalid Err3 is infeasible
    // on that application-valid branch. Open only produces a File on Ok.
    for (index, (&byte, &status)) in p.path.iter().zip(&i.path_pushes).enumerate() {
        let next = if index + 1 == p.path.len() {
            1
        } else {
            28 + index + 1
        };
        require(
            index < p.path.len()
                && block(
                    p,
                    28 + index,
                    &[F::Base(Op::Push {
                        owner: i.path,
                        byte: V::U8(byte),
                        success: status,
                    })],
                    branch(status, next, 2),
                ),
            FileBindingStage::PathAndOpen,
        )?;
    }
    Ok(())
}

fn reservations(p: &FileValidatorPlan) -> Result<(), FileValidatorProofError> {
    let i = &p.ids;
    require(
        block(
            p,
            5,
            &[
                drop(i.path),
                empty(i.main),
                reserve(i.main, p.limit, i.main_reserved),
            ],
            branch(i.main_reserved, 7, 8),
        ) && block(
            p,
            7,
            &[
                empty(i.probe),
                reserve(i.probe, 1, i.probe_reserved),
                assign(i.primary, V::U8(5)),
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
            Exit::Goto(10),
        ) && block(p, 27, &[], ret(5)),
        FileBindingStage::Reservations,
    )
}

fn main_loop(p: &FileValidatorPlan) -> Result<(), FileValidatorProofError> {
    let i = &p.ids;
    // The actual FileReadInto is bound to the exact initialized-prefix
    // primitive relation. No capacity change, extra call or unrelated
    // owner effect occurs on the only recurrent edge. Current total is
    // actual acknowledged bytes, not the requested maximum.
    require(
        block(
            p,
            10,
            &[F::LtU64 {
                dest: i.guard,
                left: V::Local(i.total),
                right: V::U64(p.limit),
            }],
            branch(i.guard, 11, 15),
        ) && block(
            p,
            11,
            &[
                F::CheckedSubU64 {
                    dest: i.requested,
                    left: V::U64(p.limit),
                    right: V::Local(i.total),
                },
                F::Base(Op::FileReadInto {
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
            &[F::CheckedAddU64 {
                dest: i.total,
                left: V::Local(i.total),
                right: V::Local(i.actual),
            }],
            Exit::Goto(10),
        ) && block(
            p,
            13,
            &[eq(i.main_eof, V::Local(i.status), V::U8(1))],
            branch(i.main_eof, 14, 15),
        ) && block(p, 14, &[assign(i.complete, V::Bool(true))], Exit::Goto(15)),
        FileBindingStage::Main,
    )
}

fn terminal(p: &FileValidatorPlan) -> Result<(), FileValidatorProofError> {
    let i = &p.ids;
    // Only the exhausted main header has total=N. Main EOF/error is
    // terminal at total<N; the full equality cannot spuriously probe there.
    // The probe is a different owner, initialized empty with capacity one.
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
                F::Base(Op::FileReadInto {
                    file: i.file,
                    owner: i.probe,
                    requested: V::U64(1),
                    actual: i.actual,
                    status: i.probe_status,
                }),
                eq(i.probe_data, V::Local(i.probe_status), V::U8(0)),
            ],
            branch(i.probe_data, 17, 18),
        ) && block(p, 17, &[assign(i.primary, V::U8(4))], Exit::Goto(19))
            && block(
                p,
                18,
                &[eq(i.probe_eof, V::Local(i.probe_status), V::U8(1))],
                branch(i.probe_eof, 20, 19),
            )
            && block(p, 20, &[assign(i.complete, V::Bool(true))], Exit::Goto(19)),
        FileBindingStage::Probe,
    )?;
    // Exactly the observed EOF branches assign complete=true. Only then
    // call the strict full-prefix predicate. Its abstract truth partition
    // on arbitrary P determines the two exact exit codes.
    require(
        block(p, 19, &[], branch(i.complete, 21, 24))
            && block(
                p,
                21,
                &[F::Base(Op::Utf8Valid {
                    owner: i.main,
                    dest: i.valid,
                })],
                branch(i.valid, 22, 23),
            )
            && block(p, 22, &[assign(i.primary, V::U8(0))], Exit::Goto(24))
            && block(p, 23, &[assign(i.primary, V::U8(1))], Exit::Goto(24)),
        FileBindingStage::Classification,
    )
}

fn cleanup(p: &FileValidatorPlan) -> Result<(), FileValidatorProofError> {
    let i = &p.ids;
    require(
        block(
            p,
            24,
            &[close(i.file, i.closed), drop(i.probe), drop(i.main)],
            branch(i.closed, 25, 26),
        ) && block(p, 25, &[], Exit::Return(Some(V::Local(i.primary))))
            && block(p, 26, &[], ret(7)),
        FileBindingStage::Cleanup,
    )
}

fn clauses(p: &FileValidatorPlan) -> Result<(), FileValidatorProofError> {
    let i = &p.ids;
    let invariants = [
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
    let posts = [P::ExactResult, P::AllResourcesClosed];
    require(
        p.invariants.len() == invariants.len()
            && invariants.iter().all(|inv| p.invariants.contains(inv))
            && p.postconditions.len() == posts.len()
            && posts.iter().all(|post| p.postconditions.contains(post))
            && p.variant
                == FileValidatorVariant {
                    total: i.total,
                    limit: p.limit,
                },
        FileBindingStage::Clauses,
    )
}

fn bind_rule(plan: &FileValidatorPlan) -> Result<ValidatorRule, FileValidatorProofError> {
    // All operations and edges, including structurally infeasible failure
    // successors, are checked. Roles are distinct and typed; no unbound
    // graph blocks, variables, contracts or external effects remain.
    roles(plan)?;
    path_and_open(plan)?;
    reservations(plan)?;
    main_loop(plan)?;
    terminal(plan)?;
    cleanup(plan)?;
    clauses(plan)?;
    Ok(file_validator_rule::bounded_validator())
}

/// Verify exactly the typed validator graph against its symbolic read-prefix,
/// path lifecycle, probe, classification and close/cleanup relation. The
/// replayed proof covers all permitted returned host schedules; no claim
/// of stable contents, sandboxing, wall-clock totality or native equivalence.
pub fn verify_file_validator(
    plan: &FileValidatorPlan,
) -> Result<VerifiedFileValidator, FileValidatorProofError> {
    file_validator::check(plan).map_err(FileValidatorProofError::Structural)?;
    let rule = bind_rule(plan)?;
    file_validator_rule::check_rule(&rule).map_err(FileValidatorProofError::Rule)?;
    let max_read_requests = plan
        .limit
        .checked_add(1)
        .ok_or(FileValidatorProofError::Binding(FileBindingStage::Probe))?;
    Ok(VerifiedFileValidator {
        plan: plan.clone(),
        max_read_requests,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_graph_binding_is_independent_of_the_structural_gate() {
        let good = FileValidatorPlan::canonical(b"abc", 64).unwrap();
        bind_rule(&good).unwrap();
        let mut p = good.clone();
        p.ids.probe = p.ids.main;
        assert!(matches!(
            bind_rule(&p),
            Err(FileValidatorProofError::Binding(FileBindingStage::Roles))
        ));
        let mut p = good.clone();
        p.blocks[28].ops[0] = F::Base(Op::Push {
            owner: p.ids.path,
            byte: V::U8(b'z'),
            success: p.ids.path_pushes[0],
        });
        assert!(matches!(
            bind_rule(&p),
            Err(FileValidatorProofError::Binding(
                FileBindingStage::PathAndOpen
            ))
        ));
        let mut p = good.clone();
        p.blocks[5].ops[2] = reserve(p.ids.main, 65, p.ids.main_reserved);
        assert!(matches!(
            bind_rule(&p),
            Err(FileValidatorProofError::Binding(
                FileBindingStage::Reservations
            ))
        ));
        let mut p = good.clone();
        p.blocks[12].ops[0] = F::CheckedAddU64 {
            dest: p.ids.total,
            left: V::Local(p.ids.total),
            right: V::Local(p.ids.requested),
        };
        assert!(matches!(
            bind_rule(&p),
            Err(FileValidatorProofError::Binding(FileBindingStage::Main))
        ));
        let mut p = good.clone();
        p.blocks[16].ops[0] = F::Base(Op::FileReadInto {
            file: p.ids.file,
            owner: p.ids.main,
            requested: V::U64(1),
            actual: p.ids.actual,
            status: p.ids.probe_status,
        });
        assert!(matches!(
            bind_rule(&p),
            Err(FileValidatorProofError::Binding(FileBindingStage::Probe))
        ));
        let mut p = good.clone();
        p.blocks[21].ops[0] = F::Base(Op::Utf8Valid {
            owner: p.ids.probe,
            dest: p.ids.valid,
        });
        assert!(matches!(
            bind_rule(&p),
            Err(FileValidatorProofError::Binding(
                FileBindingStage::Classification
            ))
        ));
        let mut p = good.clone();
        p.blocks[24].ops.remove(0);
        assert!(matches!(
            bind_rule(&p),
            Err(FileValidatorProofError::Binding(FileBindingStage::Cleanup))
        ));
        let mut p = good;
        p.postconditions.pop();
        assert!(matches!(
            bind_rule(&p),
            Err(FileValidatorProofError::Binding(FileBindingStage::Clauses))
        ));
    }
}

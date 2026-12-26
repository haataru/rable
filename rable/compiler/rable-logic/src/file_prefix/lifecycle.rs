//! Symbolic terminal-path audit of the actual bound CFG. The only recurrent
//! edge is discharged by the independently checked bulk-prefix induction;
//! each remaining acquisition/cleanup family is walked with abstract role
//! contents and the primitive response class, never concrete file bytes.
use crate::file_prefix_rule::{
    Acquisition, CloseOutcome, ExitRule, FilePrefixRule, ReadPhase, Reason, RoleSnapshot,
    TransportFailure,
};
use rable_mir::byte_buffer::{LocalType, Op, Operand as V};
use rable_mir::file_prefix::{FilePrefixExit as E, FilePrefixOp as F, FilePrefixPlan};
use rable_mir::file_validator::FileValidatorOp;
use std::collections::BTreeSet;

const REASONS: [Reason; 11] = [
    Reason::PathReserveDenied,
    Reason::PathPushDenied,
    Reason::InvalidPath,
    Reason::OpenDenied,
    Reason::MainReserveDenied,
    Reason::ProbeReserveDenied,
    Reason::MainEof,
    Reason::MainError,
    Reason::ProbeData,
    Reason::ProbeEof,
    Reason::ProbeError,
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum Scalar {
    Bool(bool),
    U8(u8),
    U64(u64),
    // Arbitrary acknowledged prefix at the inductive header. Its length
    // is symbolic: either < N or = N, not an enumerated concrete count.
    Total { full: bool },
    Remaining,
    ExactLo,
    ExactHi,
    ExactUsed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ResultShape {
    Ready,
    Failed(u8),
}

struct Case<'a> {
    plan: &'a FilePrefixPlan,
    reason: Reason,
    close_response: Option<CloseOutcome>,
    denied_push: Option<usize>,
    roles: [Option<RoleSnapshot>; 3],
    created: [u8; 3],
    dropped: [u8; 3],
    snapshots: [RoleSnapshot; 3],
    path_len: usize,
    file_live: bool,
    open_attempted: bool,
    file_opened: bool,
    close_attempts: u8,
    closed: Option<CloseOutcome>,
    read_phase: ReadPhase,
    acquisition: Option<Acquisition>,
    copied: bool,
    loop_summary: bool,
    scalars: Vec<Option<Scalar>>,
}

impl<'a> Case<'a> {
    fn new(
        plan: &'a FilePrefixPlan,
        reason: Reason,
        close_response: Option<CloseOutcome>,
        denied_push: Option<usize>,
    ) -> Self {
        Self {
            plan,
            reason,
            close_response,
            denied_push,
            roles: [None; 3],
            created: [0; 3],
            dropped: [0; 3],
            snapshots: [RoleSnapshot::Absent; 3],
            path_len: 0,
            file_live: false,
            open_attempted: false,
            file_opened: false,
            close_attempts: 0,
            closed: None,
            read_phase: ReadPhase::None,
            acquisition: None,
            copied: false,
            loop_summary: false,
            scalars: vec![None; plan.locals.len()],
        }
    }

    fn scalar(&self, operand: V) -> Option<Scalar> {
        Some(match operand {
            V::U8(v) => Scalar::U8(v),
            V::U64(v) => Scalar::U64(v),
            V::Bool(v) => Scalar::Bool(v),
            V::Local(id) => self.scalars.get(id).copied().flatten()?,
        })
    }

    fn set(&mut self, local: usize, value: Scalar) -> Option<()> {
        if !matches!(
            (self.plan.locals.get(local)?, value),
            (LocalType::Bool, Scalar::Bool(_))
                | (LocalType::U8, Scalar::U8(_))
                | (
                    LocalType::U64,
                    Scalar::U64(_)
                        | Scalar::Total { .. }
                        | Scalar::Remaining
                        | Scalar::ExactLo
                        | Scalar::ExactHi
                        | Scalar::ExactUsed
                )
        ) {
            return None;
        }
        *self.scalars.get_mut(local)? = Some(value);
        Some(())
    }

    fn boolean(&self, operand: V) -> Option<bool> {
        match self.scalar(operand)? {
            Scalar::Bool(v) => Some(v),
            _ => None,
        }
    }

    fn u8(&self, operand: V) -> Option<u8> {
        match self.scalar(operand)? {
            Scalar::U8(v) => Some(v),
            _ => None,
        }
    }

    fn role(&self, id: usize) -> Option<usize> {
        let i = &self.plan.ids;
        if id == i.path {
            Some(0)
        } else if id == i.main {
            Some(1)
        } else if id == i.probe {
            Some(2)
        } else {
            None
        }
    }

    fn outcome(&mut self, value: Acquisition) -> Option<()> {
        if self.acquisition.replace(value).is_some() {
            return None;
        }
        Some(())
    }

    fn primitive(&mut self, op: &Op) -> Option<()> {
        let i = &self.plan.ids;
        use Acquisition::{CompletePrefix, Failed};
        use RoleSnapshot::{
            Empty, LiteralPath, LiteralPathPrefix, MainAcknowledgedPrefix, ProbeByte,
        };
        use Scalar::{Bool, U8, U64};
        use TransportFailure::{AllocationDenied, InvalidPath, Oversize, ReadError};

        match *op {
            Op::Assign { dest, value } => self.set(dest, self.scalar(value)?),
            Op::Eq { dest, left, right } => {
                let left = self.scalar(left)?;
                let right = self.scalar(right)?;
                let value = match (left, right) {
                    (Scalar::Total { full }, U64(n)) if n == self.plan.limit => full,
                    (Bool(a), Bool(b)) => a == b,
                    (U8(a), U8(b)) => a == b,
                    (U64(a), U64(b)) => a == b,
                    _ => return None,
                };
                self.set(dest, Bool(value))
            }
            Op::Empty { owner } => {
                let r = self.role(owner)?;
                if self.roles[r].is_some() || self.created[r] != 0 {
                    return None;
                }
                self.roles[r] = Some(Empty);
                self.created[r] = 1;
                Some(())
            }
            Op::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                let r = self.role(owner)?;
                let (want, denied) = match r {
                    0 => (self.plan.path.len() as u64, Reason::PathReserveDenied),
                    1 => (self.plan.limit, Reason::MainReserveDenied),
                    2 => (1, Reason::ProbeReserveDenied),
                    _ => return None,
                };
                if self.roles[r] != Some(Empty)
                    || self.scalar(capacity)? != U64(want)
                    || (r != 0 && !self.file_live)
                {
                    return None;
                }
                let reserved = self.reason != denied;
                if !reserved {
                    self.outcome(Failed(AllocationDenied))?;
                }
                self.set(success, Bool(reserved))
            }
            Op::Push {
                owner,
                byte,
                success,
            } => {
                if self.role(owner)? != 0
                    || !matches!(self.roles[0], Some(Empty | LiteralPathPrefix))
                    || self.scalar(byte)? != U8(*self.plan.path.get(self.path_len)?)
                {
                    return None;
                }
                let pushed = self.denied_push != Some(self.path_len);
                if pushed {
                    self.path_len += 1;
                } else {
                    // This is a structurally checked but infeasible push
                    // denial after a successful exact reservation. Still
                    // audit its cleanup of the acknowledged literal prefix.
                    self.outcome(Failed(AllocationDenied))?;
                }
                self.roles[0] = Some(if self.path_len == self.plan.path.len() {
                    LiteralPath
                } else {
                    LiteralPathPrefix
                });
                self.set(success, Bool(pushed))
            }
            Op::PathValid { path, dest } => {
                if self.role(path)? != 0 || self.roles[0] != Some(LiteralPath) {
                    return None;
                }
                // InvalidPath is another structural but infeasible fixed
                // path branch; audit its cleanup without claiming a host case.
                let valid = self.reason != Reason::InvalidPath;
                if !valid {
                    self.outcome(Failed(InvalidPath))?;
                }
                self.set(dest, Bool(valid))
            }
            Op::FileReadInto {
                file,
                owner,
                requested,
                actual,
                status,
            } => {
                if file != i.file
                    || !self.file_live
                    || !self.loop_summary
                    || self.acquisition.is_some()
                    || self.read_phase != ReadPhase::None
                {
                    return None;
                }
                let r = self.role(owner)?;
                let (s, n, outcome, phase) = match (r, self.reason) {
                    (1, Reason::MainEof | Reason::MainError)
                        if self.roles[1] == Some(MainAcknowledgedPrefix)
                            && self.scalar(requested)? == Scalar::Remaining =>
                    {
                        let eof = self.reason == Reason::MainEof;
                        (
                            if eof { 1 } else { 2 },
                            0,
                            if eof {
                                CompletePrefix
                            } else {
                                Failed(ReadError)
                            },
                            ReadPhase::MainTerminal,
                        )
                    }
                    (2, Reason::ProbeData | Reason::ProbeEof | Reason::ProbeError)
                        if self.roles[2] == Some(Empty)
                            && self.scalar(requested)? == U64(1)
                            && self.scalar(V::Local(i.total))?
                                == (Scalar::Total { full: true }) =>
                    {
                        let (status, count, outcome) = match self.reason {
                            Reason::ProbeData => {
                                self.roles[2] = Some(ProbeByte);
                                (0, 1, Failed(Oversize))
                            }
                            Reason::ProbeEof => (1, 0, CompletePrefix),
                            Reason::ProbeError => (2, 0, Failed(ReadError)),
                            _ => return None,
                        };
                        (status, count, outcome, ReadPhase::FullThenProbe)
                    }
                    _ => return None,
                };
                self.read_phase = phase;
                self.outcome(outcome)?;
                self.set(actual, U64(n))?;
                self.set(status, U8(s))
            }
            Op::FileClose { file, success } => {
                if file != i.file || !self.file_live || self.close_attempts != 0 {
                    return None;
                }
                let outcome = self.close_response?;
                // Either normal close result irrevocably consumes File.
                self.file_live = false;
                self.close_attempts = 1;
                self.closed = Some(outcome);
                self.set(success, Bool(outcome == CloseOutcome::Closed))
            }
            Op::Drop { owner } => {
                let r = self.role(owner)?;
                let snapshot = self.roles[r].take()?;
                if self.dropped[r] != 0 {
                    return None;
                }
                self.snapshots[r] = snapshot;
                self.dropped[r] = 1;
                Some(())
            }
            _ => None,
        }
    }

    fn operation(&mut self, op: &F) -> Option<()> {
        let i = &self.plan.ids;
        match op {
            F::Acquisition(FileValidatorOp::Base(op)) => self.primitive(op),
            F::Acquisition(FileValidatorOp::LtU64 { dest, left, right }) => {
                // Reach the checked inductive header with exactly the
                // initialized entry roles/scalars. The bulk proof covers an
                // arbitrary number of successful Data back edges. Its
                // summary is an arbitrary acknowledged P of length <N
                // (terminal main) or =N (probe), never an invented byte value.
                if self.loop_summary
                    || *dest != i.guard
                    || *left != V::Local(i.total)
                    || *right != V::U64(self.plan.limit)
                    || self.roles != [None, Some(RoleSnapshot::Empty), Some(RoleSnapshot::Empty)]
                    || !self.file_live
                    || self.acquisition.is_some()
                    || self.scalar(V::Local(i.total))? != Scalar::U64(0)
                    || self.scalar(V::Local(i.actual))? != Scalar::U64(0)
                    || self.scalar(V::Local(i.primary))? != Scalar::U8(2)
                    || self.scalar(V::Local(i.complete))? != Scalar::Bool(false)
                {
                    return None;
                }
                let full = match self.reason {
                    Reason::MainEof | Reason::MainError => false,
                    Reason::ProbeData | Reason::ProbeEof | Reason::ProbeError => true,
                    _ => return None,
                };
                // N=0 nonfull cases are syntactically audited, not marked
                // feasible. All genuinely feasible cases have the induction
                // theorem's exact bound and positive-request precondition.
                self.loop_summary = true;
                self.roles[1] = Some(RoleSnapshot::MainAcknowledgedPrefix);
                self.set(i.total, Scalar::Total { full })?;
                self.set(*dest, Scalar::Bool(!full))
            }
            F::Acquisition(FileValidatorOp::CheckedSubU64 { dest, left, right }) => {
                if *dest != i.requested
                    || *left != V::U64(self.plan.limit)
                    || *right != V::Local(i.total)
                    || self.scalar(*right)? != (Scalar::Total { full: false })
                {
                    return None;
                }
                self.set(*dest, Scalar::Remaining)
            }
            // The recurrent Data edge is checked by the separate bound
            // induction and exact CFG binder, not by an unrolled byte trace.
            F::Acquisition(FileValidatorOp::CheckedAddU64 { .. }) => None,
            F::SnapshotPrefix {
                owner,
                lo,
                hi,
                used,
            } => {
                if *owner != i.main
                    || self.roles[1] != Some(RoleSnapshot::MainAcknowledgedPrefix)
                    || self.acquisition != Some(Acquisition::CompletePrefix)
                    || self.scalar(V::Local(i.complete))? != Scalar::Bool(true)
                    || !self.file_live
                    || self.copied
                    || self.scalar(V::Local(*lo))? != Scalar::U64(0)
                    || self.scalar(V::Local(*hi))? != Scalar::U64(0)
                    || self.scalar(V::Local(*used))? != Scalar::U64(0)
                {
                    return None;
                }
                // check_packing separately proves the precise arbitrary-byte
                // expression of these lanes; all three refer to the same P.
                self.set(*lo, Scalar::ExactLo)?;
                self.set(*hi, Scalar::ExactHi)?;
                self.set(*used, Scalar::ExactUsed)?;
                self.copied = true;
                Some(())
            }
        }
    }

    fn open(
        &mut self,
        path: usize,
        file: usize,
        error: usize,
        ok: usize,
        err: usize,
    ) -> Option<usize> {
        if self.role(path)? != 0
            || file != self.plan.ids.file
            || self.open_attempted
            || self.roles[0] != Some(RoleSnapshot::LiteralPath)
            || !self.boolean(V::Local(self.plan.ids.path_ok))?
        {
            return None;
        }
        self.open_attempted = true;
        if self.reason == Reason::OpenDenied {
            self.outcome(Acquisition::Failed(TransportFailure::OpenDenied))?;
            self.set(error, Scalar::U8(1))?;
            Some(err)
        } else {
            self.file_live = true;
            self.file_opened = true;
            Some(ok)
        }
    }

    fn terminal(&self, actual: ResultShape, edge: &ExitRule) -> Option<()> {
        let acquisition = self.acquisition?;
        if self.roles.iter().any(Option::is_some)
            || self.file_live
            || self.file_opened != self.closed.is_some()
            || self.created != self.dropped
            || self.reason != edge.reason
            || acquisition != edge.acquisition
            || self.open_attempted != edge.open_attempted
            || self.file_opened != edge.file_opened
            || self.read_phase != edge.read_phase
            || self.close_attempts != edge.close_attempts
            || self.created != edge.created
            || self.dropped != edge.dropped
            || self.snapshots != edge.snapshots
            || self.copied != edge.copy_prefix_before_drop
            || self.copied != (acquisition == Acquisition::CompletePrefix)
        {
            return None;
        }
        // Independent ordinary numeric result projection after walking
        // actual graph/lifecycle. Do not use the local rule's finish() to
        // manufacture success or close/cleanup observations.
        let expected = if self.closed == Some(CloseOutcome::Error) {
            ResultShape::Failed(7)
        } else {
            match acquisition {
                Acquisition::CompletePrefix => {
                    if self.closed != Some(CloseOutcome::Closed)
                        || !self.copied
                        || self.u8(V::Local(self.plan.ids.primary))? != 0
                    {
                        return None;
                    }
                    ResultShape::Ready
                }
                Acquisition::Failed(why) => ResultShape::Failed(match why {
                    TransportFailure::ReadError => 2,
                    TransportFailure::OpenDenied => 3,
                    TransportFailure::Oversize => 4,
                    TransportFailure::AllocationDenied => 5,
                    TransportFailure::InvalidPath => 6,
                }),
            }
        };
        (expected == actual).then_some(())
    }

    fn walk(mut self, edge: &ExitRule, covered: &mut BTreeSet<usize>) -> Option<()> {
        let p = self.plan;
        let mut visited = BTreeSet::new();
        let mut at = 0;
        loop {
            let block = p.blocks.get(at)?;
            if !visited.insert(at) {
                return None;
            }
            covered.insert(at);
            for op in &block.ops {
                self.operation(op)?;
            }
            at = match block.exit {
                E::Goto(next) => next,
                E::Branch {
                    condition,
                    then_block,
                    else_block,
                } => {
                    if self.boolean(condition)? {
                        then_block
                    } else {
                        else_block
                    }
                }
                E::TryOpenReadonly {
                    path,
                    file,
                    error,
                    ok_block,
                    err_block,
                } => self.open(path, file, error, ok_block, err_block)?,
                E::Ready { lo, hi, used } => {
                    for (id, expected) in [
                        (lo, Scalar::ExactLo),
                        (hi, Scalar::ExactHi),
                        (used, Scalar::ExactUsed),
                    ] {
                        if self.scalar(V::Local(id))? != expected {
                            return None;
                        }
                    }
                    return self.terminal(ResultShape::Ready, edge);
                }
                E::Failed { code } => {
                    return self.terminal(ResultShape::Failed(self.u8(code)?), edge);
                }
            };
        }
    }
}

fn possible(reason: Reason, limit: u64) -> bool {
    match reason {
        // Fixed nonempty valid path and exact successful 9-byte reserve.
        Reason::PathPushDenied | Reason::InvalidPath => false,
        // A zero-bound main reserve is a no-op, and the main guard is
        // false from the start. Only the distinct probe can observe EOF.
        Reason::MainReserveDenied | Reason::MainEof | Reason::MainError => limit != 0,
        _ => true,
    }
}

/// Audit every structural family and both returned close outcomes if open
/// succeeded. The actual checked graph's sole Data back edge is covered by
/// the previously replayed induction, so the symbolic terminal walks must
/// cover every remaining block. Infeasible syntactic branches are checked
/// for cleanup but are not reported as possible normal host outcomes.
pub(super) fn check_lifecycle(plan: &FilePrefixPlan, rule: &FilePrefixRule) -> Option<Vec<Reason>> {
    if plan.path != rule.path || plan.limit != rule.limit {
        return None;
    }
    let mut possible_reasons = Vec::new();
    let mut covered = BTreeSet::new();
    for reason in REASONS {
        let edge = rule.exits.iter().find(|e| e.reason == reason)?;
        // For each structurally denied path push, audit the exact length
        // before that denial as well as the common cleanup.
        let denied_pushes: Vec<_> = if reason == Reason::PathPushDenied {
            (0..plan.path.len()).map(Some).collect()
        } else {
            vec![None]
        };
        let closes = if edge.file_opened {
            vec![Some(CloseOutcome::Closed), Some(CloseOutcome::Error)]
        } else {
            vec![None]
        };
        for denied_push in denied_pushes {
            for close in &closes {
                Case::new(plan, reason, *close, denied_push).walk(edge, &mut covered)?;
            }
        }
        if possible(reason, plan.limit) {
            possible_reasons.push(reason);
        }
    }
    // Data-edge arithmetic and exact append relation are proved by the
    // bound bulk theorem; its checked actual back-edge block is the sole
    // block elided from the inductive terminal paths.
    let back = plan.cutpoints.acquisition.back_edge;
    if covered.contains(&back)
        || covered.len().checked_add(1)? != plan.blocks.len()
        || (0..plan.blocks.len()).any(|b| b != back && !covered.contains(&b))
    {
        return None;
    }
    Some(possible_reasons)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn actual_terminal_walks_cover_zero_and_nonzero_bound() {
        for limit in [0, 1, 16] {
            let plan = FilePrefixPlan::canonical(limit).unwrap();
            let rule = crate::file_prefix_rule::bounded_file_prefix(limit);
            let possible = check_lifecycle(&plan, &rule).unwrap();
            assert_eq!(possible.len(), if limit == 0 { 6 } else { 9 });
            assert!(possible.contains(&Reason::ProbeEof));
            assert_eq!(possible.contains(&Reason::MainEof), limit != 0);
        }
    }

    #[test]
    fn symbolic_walk_does_not_accept_invented_cleanup_or_copy() {
        let mut plan = FilePrefixPlan::canonical(16).unwrap();
        let rule = crate::file_prefix_rule::bounded_file_prefix(16);
        plan.blocks[24].ops.remove(1);
        assert!(check_lifecycle(&plan, &rule).is_none());
        let mut plan = FilePrefixPlan::canonical(16).unwrap();
        plan.blocks[21].ops.remove(0);
        assert!(check_lifecycle(&plan, &rule).is_none());
        let mut plan = FilePrefixPlan::canonical(16).unwrap();
        plan.blocks[26].exit = E::Ready {
            lo: plan.copy.lo,
            hi: plan.copy.hi,
            used: plan.copy.used,
        };
        assert!(check_lifecycle(&plan, &rule).is_none());
    }
}

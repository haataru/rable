//! Exact source-bound abstract composition of a checked file acquisition and
//! an ordinary pure continuation. No host responses, finite reference runs,
//! machine artifacts, or execution authority enter this proof constructor.
pub use crate::pure_prefix_continuation::PrivatePrefixAbi;
use crate::{
    FilePrefixProofError, VerifiedFilePrefix,
    file_prefix_rule::{self, Acquisition, CloseOutcome, Reason, TransportFailure},
    pure_prefix_continuation::{
        PurePrefixContinuationError, TransportStatus, VerifiedPurePrefixContinuation,
        verify_pure_prefix_continuation,
    },
    verify_file_prefix,
};
use rable_mir::{
    file_prefix_composite::{CheckedFilePrefixComposite, FilePrefixEntryBindings},
    pure_prefix_continuation::MAX_APPLICATION_STATUS,
};
use rable_syntax::{
    BinOp, Diagnostic, Effect, Expr, ExprKind as E, Function, MatchArm, StmtKind as S, Type,
};

#[derive(Debug)]
pub enum FilePrefixCompositeProofError {
    Source(Vec<Diagnostic>),
    Acquisition(FilePrefixProofError),
    Continuation(PurePrefixContinuationError),
    Rule(file_prefix_rule::Failure),
    Entry(&'static str),
    Binding(&'static str),
}

type Error = FilePrefixCompositeProofError;

/// The ordinary return class established for a symbolic terminal family.
/// Application outcomes are not enumerated concretely: the ordinary witness
/// proves the selected helper for all two-word inputs and used <= N.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompositeReturn {
    Application { max_used: u64, max_result: u8 },
    Transport { code: TransportStatus, result: u8 },
}

/// A symbolic acquisition reason and admissible returned-close outcome.
/// These rows summarize proof coverage, not observed host events or inputs
/// that a caller could use to manufacture a successful snapshot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CompositeCase {
    pub reason: Reason,
    pub close: Option<CloseOutcome>,
    pub returned: CompositeReturn,
}

/// A sealed proof of the actual checked standalone main and its two exact
/// source partitions. This is only the abstract, conditional ordinary-return
/// relation. It grants no ordinary compiler, machine, artifact, host or CLI
/// admission, and does not establish wall-clock progress of external I/O.
#[derive(Debug)]
pub struct VerifiedFilePrefixComposite {
    source: CheckedFilePrefixComposite,
    acquisition: VerifiedFilePrefix,
    continuation: VerifiedPurePrefixContinuation,
    cases: Vec<CompositeCase>,
}

impl VerifiedFilePrefixComposite {
    pub fn source(&self) -> &CheckedFilePrefixComposite {
        &self.source
    }
    pub fn acquisition(&self) -> &VerifiedFilePrefix {
        &self.acquisition
    }
    pub fn continuation(&self) -> &VerifiedPurePrefixContinuation {
        &self.continuation
    }
    pub fn cases(&self) -> &[CompositeCase] {
        &self.cases
    }
    /// Borrow exact internal scalar wrapper evidence only. The prospective
    /// emitter still has to bind acquisition and result guards, object and
    /// independent machine evidence; this is not public native admission.
    #[doc(hidden)]
    pub fn private_abi(&self) -> Result<PrivatePrefixAbi<'_>, String> {
        let tag = bind_main(
            self.source.entry(),
            self.source.bindings(),
            self.source.continuation().entry_name(),
        )
        .map_err(|why| format!("private prefix ABI entry binding: {why:?}"))?;
        if tag != 128 {
            return Err("private prefix ABI transport tag differs".into());
        }
        // The acquired domain is the actual proof's symbolic Ready branches,
        // never an arbitrary application byte or a failed/uncleaned snapshot.
        let n = self.acquisition.plan().limit;
        let ready: Vec<_> = self
            .cases
            .iter()
            .filter(|case| matches!(case.returned, CompositeReturn::Application { .. }))
            .collect();
        if ready.len() != if n == 0 { 1 } else { 2 }
            || ready
                .iter()
                .filter(|case| case.reason == Reason::ProbeEof)
                .count()
                != 1
            || ready
                .iter()
                .filter(|case| case.reason == Reason::MainEof)
                .count()
                != usize::from(n != 0)
            || ready.iter().any(|case| {
                case.close != Some(CloseOutcome::Closed)
                    || case.returned
                        != CompositeReturn::Application {
                            max_used: n,
                            max_result: MAX_APPLICATION_STATUS,
                        }
            })
        {
            return Err("private prefix ABI acquisition Ready domain differs".into());
        }
        crate::pure_prefix_continuation::private_abi_for_composite(self)
    }
}

fn assert_entry(ok: bool, message: &'static str) -> Result<(), Error> {
    if ok {
        Ok(())
    } else {
        Err(Error::Entry(message))
    }
}
fn assert_binding(ok: bool, message: &'static str) -> Result<(), Error> {
    if ok {
        Ok(())
    } else {
        Err(Error::Binding(message))
    }
}
fn var(expr: &Expr, name: &str) -> bool {
    matches!(&expr.kind, E::Var(actual) if actual == name)
}
fn returned(arm: &MatchArm) -> Option<&Expr> {
    let [stmt] = arm.body.as_slice() else {
        return None;
    };
    if let S::Return(Some(value)) = &stmt.kind {
        Some(value)
    } else {
        None
    }
}

// Independently bind the actual retained AST, not the matcher metadata alone.
// This small statement grammar has one acquisition followed by a total
// consuming dispatch over its exact Copy Result. No other statement can
// evaluate a helper, replace a payload, open a resource, or alter the result.
fn bind_main(
    main: &Function,
    bindings: &FilePrefixEntryBindings,
    helper_name: &str,
) -> Result<u8, Error> {
    let payload = vec![Type::Named("FilePrefix".into(), vec![]), Type::U8];
    assert_entry(
        main.name == "main"
            && main.params.is_empty()
            && main.ret == Type::U8
            && !main.total
            && main.verified
            && !main.is_generic()
            && main.decreases.is_none()
            && main.effects.len() == 2
            && main.effects.contains(&Effect::Alloc)
            && main.effects.contains(&Effect::Io)
            && main.requires.iter().all(|e| e.kind == E::Bool(true)),
        "composite entry signature/effects/domain differ",
    )?;
    let mut outcome = 0;
    let mut cleanup = 0;
    for clause in &main.ensures {
        match &clause.kind {
            E::Call(name, args)
                if name == "proof_file_composite_outcome"
                    && args.len() == 1
                    && args[0].kind == E::Result =>
            {
                outcome += 1
            }
            E::Call(name, args) if name == "proof_file_all_resources_closed" && args.is_empty() => {
                cleanup += 1
            }
            _ => return Err(Error::Entry("unexpected composite postcondition")),
        }
    }
    assert_entry(
        outcome == 1 && cleanup == 1,
        "missing/duplicate composite clause",
    )?;
    let [decl, dispatch] = main.body.as_slice() else {
        return Err(Error::Entry(
            "composite must acquire once then dispatch once",
        ));
    };
    let S::Let {
        name,
        ty: Some(Type::Named(ty, args)),
        mutable: false,
        value,
    } = &decl.kind
    else {
        return Err(Error::Entry("acquisition is not an immutable typed Result"));
    };
    assert_entry(
        name == bindings.acquired() && ty == "Result" && *args == payload,
        "acquisition local/type differs",
    )?;
    assert_entry(
        matches!(&value.kind, E::Call(callee,args) if callee == "acquire_prefix" && args.is_empty()),
        "entry acquisition is not its exact parameterless source declaration",
    )?;
    let S::Match { scrutinee, arms } = &dispatch.kind else {
        return Err(Error::Entry("missing consuming dispatch"));
    };
    assert_entry(
        var(scrutinee, name) && arms.len() == 2,
        "dispatch differs from acquired Result",
    )?;
    let names = [name.as_str(), bindings.snapshot(), bindings.error()];
    assert_entry(
        names
            .iter()
            .enumerate()
            .all(|(i, n)| !names[..i].contains(n)),
        "payload and acquisition bindings alias",
    )?;
    let mut success = false;
    let mut failure_tag = None;
    for arm in arms {
        assert_entry(
            arm.enum_name == "Result" && arm.type_args == payload && arm.bindings.len() == 1,
            "dispatch arm has a different nominal Result or binder arity",
        )?;
        let value = returned(arm).ok_or(Error::Entry("dispatch must return directly"))?;
        match arm.variant.as_str() {
            "Ok" if !success && arm.bindings[0] == bindings.snapshot() => {
                let E::Call(callee, values) = &value.kind else {
                    return Err(Error::Entry("success does not call exact helper"));
                };
                assert_entry(callee == helper_name && callee == "analyze"
                    && values.len()==3 && values.iter().zip(["lo","hi","used"]).all(|(arg, field)|
                        matches!(&arg.kind, E::Field(base,actual) if actual == field && var(base,bindings.snapshot()))),
                    "success does not pass exact ordered acquired lanes")?;
                success = true;
            }
            "Err" if failure_tag.is_none() && arm.bindings[0] == bindings.error() => {
                let E::Binary(BinOp::Add, left, right) = &value.kind else {
                    return Err(Error::Entry(
                        "failure does not perform checked u8 tag addition",
                    ));
                };
                let E::Int(tag) = left.kind else {
                    return Err(Error::Entry("failure tag is not literal"));
                };
                assert_entry(
                    tag == 128 && var(right, bindings.error()),
                    "failure does not map actual error payload",
                )?;
                failure_tag = Some(u8::try_from(tag).map_err(|_| Error::Entry("tag outside u8"))?);
            }
            _ => return Err(Error::Entry("unexpected or duplicate Result branch")),
        }
    }
    assert_entry(success, "missing successful acquired snapshot branch")?;
    failure_tag.ok_or(Error::Entry("missing transport branch"))
}

// Independent fixed driver-code relation. The complete acquisition proof
// already binds every actual primitive edge, snapshot lane, induction step,
// close and drop. Recheck the terminal families used here rather than
// treating arbitrary local-rule projections as reachable acquisition facts.
fn expected_reason(reason: Reason) -> (Acquisition, bool) {
    use Acquisition::{CompletePrefix, Failed};
    use TransportFailure::{AllocationDenied, InvalidPath, OpenDenied, Oversize, ReadError};
    match reason {
        Reason::PathReserveDenied | Reason::PathPushDenied => (Failed(AllocationDenied), false),
        Reason::InvalidPath => (Failed(InvalidPath), false),
        Reason::OpenDenied => (Failed(OpenDenied), false),
        Reason::MainReserveDenied | Reason::ProbeReserveDenied => (Failed(AllocationDenied), true),
        Reason::MainEof | Reason::ProbeEof => (CompletePrefix, true),
        Reason::MainError | Reason::ProbeError => (Failed(ReadError), true),
        Reason::ProbeData => (Failed(Oversize), true),
    }
}
fn transport(failure: TransportFailure) -> TransportStatus {
    match failure {
        TransportFailure::ReadError => TransportStatus::ReadError,
        TransportFailure::OpenDenied => TransportStatus::OpenDenied,
        TransportFailure::Oversize => TransportStatus::Oversize,
        TransportFailure::AllocationDenied => TransportStatus::AllocationDenied,
        TransportFailure::InvalidPath => TransportStatus::InvalidPath,
    }
}
fn tagged(code: TransportStatus, tag: u8) -> Result<CompositeReturn, Error> {
    // The acquired Err payload is a member of this finite *symbolic* typed
    // discriminant set, never an arbitrary byte. u8 addition is therefore
    // defined and disjoint from the proved application range for all cases.
    let raw = code as u8;
    let result = tag
        .checked_add(raw)
        .ok_or(Error::Binding("transport tag overflows u8"))?;
    assert_binding(
        (2..=7).contains(&raw)
            && (130..=135).contains(&result)
            && result > MAX_APPLICATION_STATUS
            && TransportStatus::from_driver_code(raw) == Some(code)
            && result == code.tagged_code(),
        "transport tag not exact/disjoint",
    )?;
    Ok(CompositeReturn::Transport { code, result })
}
fn bind_cases(proof: &VerifiedFilePrefix, tag: u8) -> Result<Vec<CompositeCase>, Error> {
    let plan = proof.plan();
    let rule = file_prefix_rule::bounded_file_prefix(plan.limit);
    file_prefix_rule::check_rule(&rule).map_err(Error::Rule)?;
    assert_binding(
        rule.path == plan.path
            && rule.limit == plan.limit
            && plan.limit <= 16
            && proof.max_read_requests() == plan.limit + 1,
        "transport rule/path/domain differs from source-bound proof",
    )?;
    let mut reasons = vec![Reason::PathReserveDenied, Reason::OpenDenied];
    if plan.limit != 0 {
        reasons.extend([
            Reason::MainReserveDenied,
            Reason::MainEof,
            Reason::MainError,
        ]);
    }
    reasons.extend([
        Reason::ProbeReserveDenied,
        Reason::ProbeData,
        Reason::ProbeEof,
        Reason::ProbeError,
    ]);
    assert_binding(
        proof.possible_reasons().len() == reasons.len()
            && reasons.iter().all(|reason| {
                proof
                    .possible_reasons()
                    .iter()
                    .filter(|r| *r == reason)
                    .count()
                    == 1
            }),
        "verified transport reachable families differ",
    )?;
    assert_binding(
        rule.close.success_preserves_acquisition
            && rule.close.failure_is_close_error
            && rule.close.consumes_on_success
            && rule.close.consumes_on_error
            && rule.close.blocks_snapshot_on_error,
        "close relation differs",
    )?;
    // Prove the complete declared driver-code image, including a structurally
    // present but unreachable InvalidPath failure for this fixed valid path.
    for raw in 2..=7 {
        let code = TransportStatus::from_driver_code(raw)
            .ok_or(Error::Binding("missing driver discriminant"))?;
        tagged(code, tag)?;
    }
    let mut cases = Vec::new();
    for reason in reasons {
        let (expected, opened) = expected_reason(reason);
        let edge = rule
            .exits
            .iter()
            .find(|e| e.reason == reason)
            .ok_or(Error::Binding("missing symbolic acquisition reason"))?;
        assert_binding(
            edge.acquisition == expected
                && edge.file_opened == opened
                && edge.close_attempts == u8::from(opened)
                && edge.created == edge.dropped,
            "acquisition ordinary terminal relation is not fully consumed",
        )?;
        let closes: &[Option<CloseOutcome>] = if opened {
            &[Some(CloseOutcome::Closed), Some(CloseOutcome::Error)]
        } else {
            &[None]
        };
        for &close in closes {
            let returned = if close == Some(CloseOutcome::Error) {
                tagged(TransportStatus::CloseError, tag)?
            } else if let Acquisition::Failed(why) = expected {
                tagged(transport(why), tag)?
            } else {
                // The independent source-bound acquisition proof proves
                // arbitrary-octet packing and used <= N after the unique
                // initialized prefix snapshot; it also proves both consuming
                // close and all drops before Ready. The pure wrapper's domain
                // intentionally overapproximates every such lane pair.
                assert_binding(
                    opened
                        && close == Some(CloseOutcome::Closed)
                        && edge.copy_prefix_before_drop
                        && matches!(reason, Reason::MainEof | Reason::ProbeEof),
                    "helper branch did not establish completed EOF and cleanup",
                )?;
                CompositeReturn::Application {
                    max_used: plan.limit,
                    max_result: MAX_APPLICATION_STATUS,
                }
            };
            cases.push(CompositeCase {
                reason,
                close,
                returned,
            });
        }
    }
    assert_binding(
        cases.len() == if plan.limit == 0 { 10 } else { 16 },
        "incomplete symbolic close coverage",
    )?;
    Ok(cases)
}

/// Verify the one retained checked standalone source, establishing its
/// exact main dispatch, both source-bound subproofs and the symbolic join.
/// A caller cannot supply preverified unrelated tokens or a finite observed
/// result. Every ordinary returned effect schedule is covered conditionally;
/// incomplete/non-returned host responses are not assumed ordinary returns.
pub fn verify_file_prefix_composite(
    source: &CheckedFilePrefixComposite,
) -> Result<VerifiedFilePrefixComposite, FilePrefixCompositeProofError> {
    source.recheck().map_err(Error::Source)?;
    let tag = bind_main(
        source.entry(),
        source.bindings(),
        source.continuation().entry_name(),
    )?;
    let acquisition = verify_file_prefix(source.acquisition()).map_err(Error::Acquisition)?;
    let continuation =
        verify_pure_prefix_continuation(source.continuation()).map_err(Error::Continuation)?;
    let entries = source
        .continuation()
        .checked_entries()
        .map_err(|_| Error::Binding("ordinary helper identity reconstruction failed"))?;
    assert_binding(
        acquisition.plan() == source.acquisition().plan()
            && continuation.plan() == source.continuation()
            && continuation.plan().limit() == acquisition.plan().limit
            && entries.helper.name == "analyze"
            && entries.helper.name == continuation.plan().entry_name(),
        "exact source partitions, selected helper or symbolic input bound differ",
    )?;
    let cases = bind_cases(&acquisition, tag)?;
    Ok(VerifiedFilePrefixComposite {
        source: source.clone(),
        acquisition,
        continuation,
        cases,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
    const ACQUIRE: &str =
        include_str!("../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");
    const ENTRY: &str =
        include_str!("../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt");

    #[test]
    fn direct_entry_binding_rejects_mutated_actual_ast_without_matcher_recheck() {
        let source = rable_syntax::parse(&format!("{ACQUIRE}\n{ENTRY}")).unwrap();
        let checked = check_file_prefix_composite_source(&source).unwrap();
        let binds = checked.bindings();
        let f = checked.entry();
        assert_eq!(bind_main(f, binds, "analyze").unwrap(), 128);
        assert!(bind_main(f, binds, "other").is_err());

        let mut bad = f.clone();
        bad.body.reverse();
        assert!(bind_main(&bad, binds, "analyze").is_err());
        let mut bad = f.clone();
        let S::Match { arms, .. } = &mut bad.body[1].kind else {
            panic!("entry shape")
        };
        let ok = arms.iter_mut().find(|arm| arm.variant == "Ok").unwrap();
        let S::Return(Some(value)) = &mut ok.body[0].kind else {
            panic!("success return")
        };
        let E::Call(_, args) = &mut value.kind else {
            panic!("helper call")
        };
        args.swap(0, 1);
        assert!(bind_main(&bad, binds, "analyze").is_err());
        let mut bad = f.clone();
        let S::Match { arms, .. } = &mut bad.body[1].kind else {
            panic!("entry shape")
        };
        let err = arms.iter_mut().find(|arm| arm.variant == "Err").unwrap();
        let S::Return(Some(value)) = &mut err.body[0].kind else {
            panic!("failure return")
        };
        let E::Binary(_, tag, _) = &mut value.kind else {
            panic!("failure add")
        };
        tag.kind = E::Int(127);
        assert!(bind_main(&bad, binds, "analyze").is_err());
        let mut bad = f.clone();
        bad.ensures.pop();
        assert!(bind_main(&bad, binds, "analyze").is_err());
    }

    #[test]
    fn private_abi_rejects_a_different_verified_helper_from_another_whole_source() {
        let original = format!("{ACQUIRE}\n{ENTRY}");
        let source = rable_syntax::parse(&original).unwrap();
        let checked = check_file_prefix_composite_source(&source).unwrap();
        let mut proof = verify_file_prefix_composite(&checked).unwrap();
        assert!(proof.private_abi().is_ok());
        let i = proof
            .cases
            .iter()
            .position(|case| matches!(case.returned, CompositeReturn::Application { .. }))
            .unwrap();
        let retained = proof.cases[i];
        proof.cases[i].returned = CompositeReturn::Application {
            max_used: 17,
            max_result: 127,
        };
        assert!(proof.private_abi().is_err());
        proof.cases[i] = retained;
        // Same driver, bound and status domain; different actual helper.
        let altered = original.replace("if lo == hi { return 1; }", "if lo == hi { return 2; }");
        assert_ne!(altered, original);
        let altered =
            check_file_prefix_composite_source(&rable_syntax::parse(&altered).unwrap()).unwrap();
        let other = verify_file_prefix_composite(&altered).unwrap();
        assert_eq!(proof.acquisition.plan(), other.acquisition.plan());
        proof.continuation = other.continuation;
        assert!(proof.private_abi().is_err());
    }
}

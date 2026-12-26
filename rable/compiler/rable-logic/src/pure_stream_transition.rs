//! Full ordinary proof of the exact pure bounded-stream transition plan.
//! A checked initial state and inductive transition do not admit host I/O,
//! a machine loop, or an executable.
use crate::{Finding, Verdict, VerifiedProgram, verify};
use rable_mir::{
    BlockId, CheckId, Program, Statement, Ty,
    pure_stream_transition::{PureStreamTransition, StreamTransitionEntries},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug)]
pub enum StreamTransitionError {
    Shape(String),
    Ordinary(Vec<Finding>),
}

/// Immutable proof of the exact compiler-owned projection. The ordinary
/// token is retained privately to bind its verified graph and is never
/// exposed as a code-generation or I/O admission token.
#[derive(Debug)]
pub struct VerifiedStreamTransition {
    plan: PureStreamTransition,
    ordinary: VerifiedProgram,
    findings: Vec<Finding>,
}

/// Borrowed evidence for an exact, closed pair of pure ordinary entries.
/// The backend may inspect their existing private flattened record ABI, not
/// acquire an ordinary proof token, construct a foreign call, or admit I/O.
#[derive(Debug)]
pub struct PrivateStreamAbi<'a> {
    proof: &'a VerifiedStreamTransition,
    entries: StreamTransitionEntries<'a>,
    init_index: usize,
    step_index: usize,
    reachable: BTreeSet<&'a str>,
    state_fields: &'a [(String, Ty)],
}

impl<'a> PrivateStreamAbi<'a> {
    pub fn program(&self) -> &'a Program {
        self.proof.projection()
    }

    pub fn entries(&self) -> StreamTransitionEntries<'a> {
        self.entries
    }

    pub fn init_index(&self) -> usize {
        self.init_index
    }

    pub fn step_index(&self) -> usize {
        self.step_index
    }

    /// Declaration-order scalar fields, retaining the exact source types.
    /// Signed words use their full sign-extended representation, unsigned
    /// words zero-extension, and booleans exactly zero or one in the existing
    /// backend convention. This descriptor does not expose a memory address.
    pub fn state_fields(&self) -> &'a [(String, Ty)] {
        self.state_fields
    }

    pub fn state_words(&self) -> usize {
        self.state_fields.len()
    }

    /// Existing private aggregate convention: one compiler-owned result slot,
    /// followed by state lanes and the four ordinary input words (lo, hi,
    /// used, kind). The initializer has only the result-slot argument.
    pub fn step_argument_words(&self) -> usize {
        self.state_words() + 5
    }

    /// Exact declaration-order result cells: next state, three report words,
    /// status and stop. No inactive extra cells or public pointer ABI.
    pub fn step_result_words(&self) -> usize {
        self.state_words() + 5
    }

    /// Check evidence is restricted to the exact reachable two-root closure.
    /// Unknown identities and unrelated verified functions confer no evidence.
    pub fn check_proved(&self, function: &str, check: CheckId) -> bool {
        self.reachable.contains(function) && self.proof.ordinary.check_proved(function, check)
    }

    pub fn block_unreachable(&self, function: &str, block: BlockId) -> bool {
        self.reachable.contains(function) && self.proof.ordinary.block_unreachable(function, block)
    }
}
impl VerifiedStreamTransition {
    /// This is ordinary typed MIR, not an ordinary proof token.
    pub fn projection(&self) -> &Program {
        self.plan.projection()
    }

    /// Reconstruct and rebind the pure plan before allowing observation of
    /// its existing ordinary private aggregate ABI. This is not a native
    /// admission decision: the backend must independently validate the
    /// exact compiled graph, object and caller-owned result storage.
    pub fn private_abi(&self) -> Result<PrivateStreamAbi<'_>, String> {
        let entries = self.checked_entries()?;
        let graph = self.projection();
        let Ty::Record {
            fields: state_fields,
            ..
        } = entries.state_ty
        else {
            return Err("stream ABI state must be a nominal record".into());
        };
        let n = state_fields.len();
        if !(1..=8).contains(&n)
            || state_fields
                .iter()
                .any(|(_, ty)| !ty.is_integer() && *ty != Ty::Bool)
        {
            return Err("stream ABI state requires 1..=8 scalar words".into());
        }
        let state_layout = entries
            .state_ty
            .record_layout()
            .ok_or("invalid stream state layout")?;
        let transition_layout = entries
            .transition_ty
            .record_layout()
            .ok_or("invalid stream transition layout")?;
        if state_layout.words != n
            || state_layout.fields.len() != n
            || state_layout
                .fields
                .iter()
                .enumerate()
                .any(|(i, f)| f.offset != i || f.words != 1)
            || transition_layout.words != n + 5
            || transition_layout.fields.len() != 4
            || !transition_layout
                .fields
                .iter()
                .zip([(0, n), (n, 3), (n + 3, 1), (n + 4, 1)])
                .all(|(f, (offset, words))| f.offset == offset && f.words == words)
        {
            return Err("stream ABI does not match exact flattened layout".into());
        }
        // Both immutable entry references already come from the reconstructed
        // MIR plan. Reject ambiguous identities before traversing all calls.
        let names = graph
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), i))
            .collect::<BTreeMap<_, _>>();
        if names.len() != graph.functions.len() {
            return Err("duplicate stream ABI function identity".into());
        }
        let index = |entry: &rable_mir::Function| -> Result<usize, String> {
            let i = *names
                .get(entry.name.as_str())
                .ok_or("missing stream ABI entry")?;
            if graph.functions.get(i) != Some(entry) {
                return Err("stream ABI entry differs from its proved function".into());
            }
            Ok(i)
        };
        let init_index = index(entries.init)?;
        let original_index = index(entries.original_step)?;
        let step_index = index(entries.step)?;
        if init_index == step_index || original_index == init_index || original_index == step_index
        {
            return Err("stream ABI entry identities overlap".into());
        }
        let mut reachable = BTreeSet::new();
        let mut work = vec![init_index, step_index];
        while let Some(i) = work.pop() {
            let f = graph.functions.get(i).ok_or("missing stream ABI callee")?;
            if !reachable.insert(f.name.as_str()) {
                continue;
            }
            if !f.verified || !f.total {
                return Err("stream ABI reaches unverified or non-total function".into());
            }
            for stmt in f.blocks.iter().flat_map(|b| &b.statements) {
                if let Statement::Call { function, .. } = stmt {
                    work.push(
                        *names
                            .get(function.as_str())
                            .ok_or("unknown stream ABI callee")?,
                    );
                }
            }
        }
        if !reachable.contains(entries.original_step.name.as_str()) {
            return Err("stream ABI wrapper does not reach original step".into());
        }
        // Whole-graph verification remains mandatory even if a finding is
        // outside this closure. Nothing narrows the original proof domain.
        if self.findings.iter().any(|f| f.verdict != Verdict::Proved)
            || ![entries.init, entries.original_step, entries.step]
                .iter()
                .all(|entry| self.findings.iter().any(|f| f.function == entry.name))
        {
            return Err("stream ABI requires complete ordinary findings".into());
        }
        Ok(PrivateStreamAbi {
            proof: self,
            entries,
            init_index,
            step_index,
            reachable,
            state_fields,
        })
    }
    pub fn findings(&self) -> &[Finding] {
        &self.findings
    }

    /// The interpreter must use these exact compiler-bound entries. There
    /// is no caller-supplied entry name or replacement graph.
    pub fn checked_entries(&self) -> Result<StreamTransitionEntries<'_>, String> {
        let entries = self.plan.checked_entries()?;
        if self.ordinary.program() != self.plan.projection() {
            return Err("stream transition proof is not bound to exact projected graph".into());
        }
        Ok(entries)
    }
}

/// Check the full strengthened ordinary graph, including its original
/// helpers, initializer closure and the compiler-owned step call domain.
/// Refuted and inconclusive findings never produce this proof.
pub fn verify_pure_stream_transition(
    plan: &PureStreamTransition,
) -> Result<VerifiedStreamTransition, StreamTransitionError> {
    let entries = plan
        .checked_entries()
        .map_err(StreamTransitionError::Shape)?;
    let report = verify(plan.projection());
    if !report
        .findings
        .iter()
        .all(|finding| finding.verdict == Verdict::Proved)
        || ![&entries.init.name, &entries.step.name].iter().all(|name| {
            report
                .findings
                .iter()
                .any(|finding| &finding.function == *name)
        })
    {
        return Err(StreamTransitionError::Ordinary(report.findings));
    }
    let Some(ordinary) = report.verified else {
        return Err(StreamTransitionError::Ordinary(report.findings));
    };
    let proof = VerifiedStreamTransition {
        plan: plan.clone(),
        ordinary,
        findings: report.findings,
    };
    proof
        .checked_entries()
        .map_err(StreamTransitionError::Shape)?;
    Ok(proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;

    const TYPES: &str = r#"
        struct State { count:u8 }
        struct Report { lo:u64, hi:u64, used:u64 }
        struct Step { next:State, report:Report, status:u8, stop:bool }
    "#;
    const GOOD_BODY: &str = r#"
        let mut count:u8=s.count;
        if count<10 {count=count+1;}
        return new Step {next:new State {count},report:new Report {lo,hi,used},status:0,stop:false};
    "#;

    fn plan(
        initializer: &str,
        body: &str,
        extra_requires: &str,
        extra: &str,
    ) -> PureStreamTransition {
        let source = format!(
            r#"
            {TYPES}
            #[verified] #[total]
            fn stream_init()->State ensures{{true}} {{ {initializer} }}
            #[verified] #[total]
            fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step
                requires{{s.count<=10}}
                requires{{used<=16 && kind<=4}}
                {extra_requires}
                ensures{{true}}
            {{ {body} }}
            {extra}
        "#
        );
        rable_mir::pure_stream_transition::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(&source).unwrap(),
        }])
        .unwrap()
    }

    fn good(initial: u8) -> PureStreamTransition {
        plan(
            &format!("return new State {{count:{initial}}};"),
            GOOD_BODY,
            "",
            "",
        )
    }

    fn rejects(plan: &PureStreamTransition) -> Vec<Finding> {
        match verify_pure_stream_transition(plan) {
            Err(StreamTransitionError::Ordinary(findings)) => {
                assert!(
                    findings
                        .iter()
                        .any(|finding| finding.verdict != Verdict::Proved)
                );
                findings
            }
            other => panic!("expected failed ordinary stream proof, got {other:?}"),
        }
    }

    #[test]
    fn exact_initial_and_inductive_step_graph_is_bound() {
        let source = good(0);
        let mut proof = verify_pure_stream_transition(&source).unwrap();
        assert_eq!(proof.projection(), source.projection());
        let entries = proof.checked_entries().unwrap();
        assert_eq!(entries.init.name, "stream_init");
        assert_ne!(entries.step.name, "stream_step");
        assert!(
            proof
                .findings()
                .iter()
                .all(|finding| finding.verdict == Verdict::Proved)
        );

        // Even a separately sound proof for the same nominal state and
        // entry names cannot be substituted for this exact graph.
        let other = verify_pure_stream_transition(&good(1)).unwrap();
        proof.ordinary = other.ordinary;
        assert!(proof.checked_entries().is_err());
    }

    #[test]
    fn private_abi_exact_roots_layout_and_evidence_binding() {
        let unrelated = r#"
            #[verified] #[total] fn unrelated(x:u8)->u8
                requires{x<255} ensures{result==x+1} {return x+1;}
        "#;
        let p = plan("return new State {count:0};", GOOD_BODY, "", unrelated);
        let mut proof = verify_pure_stream_transition(&p).unwrap();
        {
            let abi = proof.private_abi().unwrap();
            assert_eq!(abi.program(), p.projection());
            assert_eq!(
                &abi.program().functions[abi.init_index()],
                abi.entries().init
            );
            assert_eq!(
                &abi.program().functions[abi.step_index()],
                abi.entries().step
            );
            assert_eq!(abi.state_fields(), &[("count".to_owned(), Ty::U8)]);
            assert_eq!(abi.state_words(), 1);
            assert_eq!(abi.step_argument_words(), 6);
            assert_eq!(abi.step_result_words(), 6);
            let unrelated = abi
                .program()
                .functions
                .iter()
                .find(|f| f.name == "unrelated")
                .unwrap();
            let checks: Vec<_> = unrelated
                .blocks
                .iter()
                .flat_map(|b| &b.statements)
                .filter_map(|s| match s {
                    Statement::Check { id, .. }
                        if proof.ordinary.check_proved("unrelated", *id) =>
                    {
                        Some(*id)
                    }
                    _ => None,
                })
                .collect();
            assert!(!checks.is_empty());
            assert!(checks.iter().all(|id| !abi.check_proved("unrelated", *id)));
            assert!(!abi.check_proved("unknown", 0));
            assert!(!abi.block_unreachable("unknown", 0));
            let step = abi.entries().original_step;
            let checks: Vec<_> = step
                .blocks
                .iter()
                .flat_map(|b| &b.statements)
                .filter_map(|s| match s {
                    Statement::Check { id, .. } if proof.ordinary.check_proved(&step.name, *id) => {
                        Some(*id)
                    }
                    _ => None,
                })
                .collect();
            assert!(!checks.is_empty());
            assert!(checks.iter().all(|id| abi.check_proved(&step.name, *id)));
        }
        // Neither another separately verified graph nor an incomplete report
        // can confer a private ABI view for this exact projected plan.
        proof.ordinary = verify_pure_stream_transition(&good(1)).unwrap().ordinary;
        assert!(proof.private_abi().is_err());
        let mut proof = verify_pure_stream_transition(&p).unwrap();
        proof.findings.retain(|f| f.function != "stream_step");
        assert!(proof.private_abi().is_err());
    }

    #[test]
    fn private_abi_maximum_flat_state_keeps_nominal_scalar_order() {
        let source = r#"
            struct State { a:i8,b:i16,c:i32,d:i64,e:u8,f:u16,g:u64,h:bool }
            struct Report { lo:u64,hi:u64,used:u64 }
            struct Step { next:State,report:Report,status:u8,stop:bool }
            #[verified] #[total] fn stream_init()->State ensures{true} {
                return new State {a:-128,b:-32768,c:-2147483648,d:-9223372036854775808,e:255,f:65535,g:18446744073709551615,h:true};
            }
            #[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step
                requires{used<=16 && kind<=4} ensures{true} {
                return new Step {next:s,report:new Report {lo,hi,used},status:255,stop:false};
            }
        "#;
        let plan = rable_mir::pure_stream_transition::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(source).unwrap(),
        }])
        .unwrap();
        let proof = verify_pure_stream_transition(&plan).unwrap();
        let abi = proof.private_abi().unwrap();
        let expected = [
            Ty::I8,
            Ty::I16,
            Ty::I32,
            Ty::I64,
            Ty::U8,
            Ty::U16,
            Ty::U64,
            Ty::Bool,
        ];
        assert_eq!(
            abi.state_fields()
                .iter()
                .map(|(_, t)| t)
                .collect::<Vec<_>>(),
            expected.iter().collect::<Vec<_>>()
        );
        assert_eq!(abi.state_words(), 8);
        assert_eq!(abi.step_argument_words(), 13);
        assert_eq!(abi.step_result_words(), 13);
    }
    #[test]
    fn invalid_initializer_and_next_state_invariant_are_rejected() {
        assert!(
            rejects(&good(11))
                .iter()
                .any(|f| f.verdict == Verdict::Refuted)
        );
        let bad_step = r#"
            let count=s.count+1;
            return new Step {next:new State {count},report:new Report {lo,hi,used},status:0,stop:false};
        "#;
        assert!(
            rejects(&plan("return new State {count:0};", bad_step, "", ""))
                .iter()
                .any(|f| f.verdict == Verdict::Refuted)
        );
    }

    #[test]
    fn mixed_precondition_is_not_assumed_and_extent_is_proved() {
        let restricted = plan(
            "return new State {count:0};",
            GOOD_BODY,
            "requires{kind==0 || s.count==0}",
            "",
        );
        rejects(&restricted);
        let overlong = GOOD_BODY.replace(
            "report:new Report {lo,hi,used}",
            "report:new Report {lo,hi,used:17}",
        );
        assert!(
            rejects(&plan("return new State {count:0};", &overlong, "", ""))
                .iter()
                .any(|f| f.verdict == Verdict::Refuted)
        );
    }

    #[test]
    fn unknown_unrelated_helper_does_not_confer_stream_proof() {
        let extra = r#"
            #[verified] #[total] fn copy(x:u8)->u8 ensures{true}{return x;}
            #[verified] #[total] fn unknown()->u8 ensures{result==0}{return copy(0);}
        "#;
        let f = rejects(&plan("return new State {count:0};", GOOD_BODY, "", extra));
        assert!(f.iter().any(|finding| finding.verdict == Verdict::Unknown));
    }
}

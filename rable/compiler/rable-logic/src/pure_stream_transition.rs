//! Full ordinary proof of the exact pure bounded-stream transition plan.
//! A checked initial state and inductive transition do not admit host I/O,
//! a machine loop, or an executable.
use crate::{Finding, Verdict, VerifiedProgram, verify};
use rable_mir::{
    Program,
    pure_stream_transition::{PureStreamTransition, StreamTransitionEntries},
};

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

impl VerifiedStreamTransition {
    /// This is ordinary typed MIR, not an ordinary proof token.
    pub fn projection(&self) -> &Program {
        self.plan.projection()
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

//! Proof admission boundary. Worker 3 owns this crate.
use rable_mir::{Program, CheckId};
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict { Proved, Refuted, Unknown }
#[derive(Clone, Debug)]
pub struct Finding { pub function: String, pub obligation: String, pub verdict: Verdict, pub counterexample: Vec<(String, String)> }
#[derive(Clone, Debug)]
pub struct VerifiedProgram { program: Program, proved_checks: Vec<(String, CheckId)> }
impl VerifiedProgram {
    pub fn program(&self) -> &Program { &self.program }
    pub fn check_proved(&self, function: &str, check: CheckId) -> bool { self.proved_checks.iter().any(|(f,c)| f==function && *c==check) }
}
#[derive(Clone, Debug)]
pub struct Report { pub verified: Option<VerifiedProgram>, pub findings: Vec<Finding> }
pub fn verify(_program: &Program) -> Report { Report { verified: None, findings: vec![Finding { function:String::new(), obligation:"verifier not implemented".into(), verdict:Verdict::Unknown, counterexample:vec![] }] } }

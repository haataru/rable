//! Reverify the compiler-owned normalized ordinary line ABI graph. This is
//! pure scalar preparation, not admission of native reads or writes.
use crate::{Finding, LineIoProof, Verdict, VerifiedProgram, verify};
use rable_mir::line_abi::{LineAbiPlan, prepare};
use rable_semantics::{Outcome, Value, execute, execute_scalar_entry};

const FUEL: u64 = 100_000;

#[derive(Debug)]
pub enum LineAbiError {
    Transform(String),
    Ordinary(Vec<Finding>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LineAbiObservation {
    InvalidCanonical,
    InvalidDomain,
    Value(u64),
}

/// The original graph, exact deterministic transformation, and newly verified
/// ordinary graph remain immutable and bound together.
#[derive(Debug)]
pub struct LineAbiProof {
    plan: LineAbiPlan,
    ordinary: VerifiedProgram,
}

impl LineAbiProof {
    pub fn plan(&self) -> &LineAbiPlan {
        &self.plan
    }

    /// The compiler-owned pure scalar graph, not an I/O admission token.
    /// Its single fixed entry is checked against the exact transformed graph.
    pub fn checked_ordinary(&self) -> Result<&VerifiedProgram, String> {
        self.plan.checked_entry()?;
        if self.ordinary.program() != self.plan.graph() {
            return Err("line ABI proof is not bound to the exact transformed graph".into());
        }
        Ok(&self.ordinary)
    }

    /// Validate the two-mode scalar protocol independently and compare a
    /// valid full-width result with execution of the original source
    /// continuation, never with a reimplemented parser.
    pub fn evaluate_words(&self, words: [u64; 4]) -> Result<LineAbiObservation, String> {
        let graph = self.ordinary.program();
        let [lo, hi, used, kind] = words;
        let query = execute_scalar_entry(graph, "main", &[lo, hi, used, kind, 1], FUEL)?;
        match (query.status, query.value) {
            (1, 0) => return Ok(LineAbiObservation::InvalidCanonical),
            (0, 0) => return Ok(LineAbiObservation::InvalidDomain),
            (0, 1) => (),
            _ => return Err("invalid line ABI domain-query response".into()),
        }
        let value = execute_scalar_entry(graph, "main", &[lo, hi, used, kind, 0], FUEL)?;
        if value.status != 0 {
            return Err("valid line ABI computation failed canonical transport".into());
        }
        let kind = u8::try_from(kind).map_err(|_| "domain query accepted noncanonical kind")?;
        let original = execute(
            self.plan.source().projection(),
            "main",
            &[
                Value::U64(lo),
                Value::U64(hi),
                Value::U64(used),
                Value::U8(kind),
            ],
            FUEL,
        );
        match original {
            Outcome::Returned(Value::U64(expected)) if expected == value.value => {
                Ok(LineAbiObservation::Value(expected))
            }
            other => Err(format!(
                "line ABI/source reference disagreement: {other:?} versus {value:?}"
            )),
        }
    }
}

pub fn prepare_line_abi(source: &LineIoProof) -> Result<LineAbiProof, LineAbiError> {
    let plan = prepare(source.plan()).map_err(LineAbiError::Transform)?;
    let report = verify(plan.graph());
    if !report.findings.iter().all(|f| f.verdict == Verdict::Proved)
        || !report.findings.iter().any(|f| f.function == "main")
    {
        return Err(LineAbiError::Ordinary(report.findings));
    }
    let ordinary = report
        .verified
        .ok_or(LineAbiError::Ordinary(report.findings))?;
    let proof = LineAbiProof { plan, ordinary };
    proof.checked_ordinary().map_err(LineAbiError::Transform)?;
    Ok(proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;
    use rable_semantics::ScalarObservation;

    #[test]
    fn complete_kind_length_partition_and_full_width_result_are_separate() {
        let source = r#"
            #[verified] fn main()->u64 effects [Io] ensures{true} {
                let mut a:u64=0;
                let mut b:u64=0;
                let mut c:u64=0;
                let k:u8=io_read_line16(&mut a,&mut b,&mut c);
                if k==3 { c=17; }
                if c==17 { return b; }
                return a;
            }
        "#;
        let plan = rable_mir::pure_line_io::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(source).unwrap(),
        }])
        .unwrap();
        let original = crate::verify_pure_line_io(&plan).unwrap();
        let proof = prepare_line_abi(&original).unwrap();
        let graph = proof.checked_ordinary().unwrap().program();
        for kind in 0..=255 {
            for used in 0..=17 {
                let expected = match kind {
                    0 | 4 => used <= 16,
                    1 => (1..=16).contains(&used),
                    2 => used == 0,
                    3 => used == 16,
                    _ => false,
                };
                let expected = if expected {
                    LineAbiObservation::Value(if kind == 3 { 0 } else { u64::MAX })
                } else {
                    LineAbiObservation::InvalidDomain
                };
                assert_eq!(
                    proof.evaluate_words([u64::MAX, 0, used, kind]).unwrap(),
                    expected,
                    "{kind}:{used}"
                );
            }
        }
        assert_eq!(
            proof.evaluate_words([0, 0, 0, 256]).unwrap(),
            LineAbiObservation::InvalidCanonical
        );
        assert_eq!(
            execute_scalar_entry(graph, "main", &[0, 0, 0, 0, 2], FUEL).unwrap(),
            ScalarObservation {
                status: 1,
                value: 0
            }
        );
        // Data zero is a valid result, not a reserved transport error.
        assert_eq!(
            proof.evaluate_words([0, 0, 0, 0]).unwrap(),
            LineAbiObservation::Value(0)
        );
        assert_eq!(
            execute_scalar_entry(graph, "main", &[u64::MAX, 0, 17, 0, 0], FUEL).unwrap(),
            ScalarObservation {
                status: 0,
                value: 0
            }
        );
    }
}

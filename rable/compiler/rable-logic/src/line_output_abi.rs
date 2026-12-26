//! Checked ordinary scalar transport of the exact pure line output fields.
//! This is not a host I/O admission token.
use crate::{
    Finding, LineAbiObservation, LineOutputFieldProof, Verdict, VerifiedProgram,
    pure_line_io::REFERENCE_FUEL, verify,
};
use rable_mir::line_output_abi::{LineOutputAbiPlan, prepare};
use rable_semantics::{Outcome, Value, execute, execute_scalar_entry};

#[derive(Debug)]
pub enum LineOutputAbiError {
    Shape(String),
    Ordinary(Vec<Finding>),
}

#[derive(Debug)]
pub struct LineOutputAbiProof {
    plan: LineOutputAbiPlan,
    ordinary: VerifiedProgram,
}

impl LineOutputAbiProof {
    pub(crate) fn plan(&self) -> &LineOutputAbiPlan {
        &self.plan
    }

    /// This token admits only the bound ordinary pure graph through the
    /// existing scalar-transport gate. It cannot admit an effectful program.
    pub fn checked_ordinary(&self) -> Result<&VerifiedProgram, String> {
        self.plan.checked_entry()?;
        if self.ordinary.program() != self.plan.graph() {
            return Err("line output ABI proof is not bound to the exact transformed graph".into());
        }
        Ok(&self.ordinary)
    }

    /// The caller supplies mathematical transport words, never a result,
    /// alternate graph, object path or entry symbol. Inspection validity is
    /// separate from the value word (valid zero is not an error).
    pub fn evaluate_words(&self, words: [u64; 5]) -> Result<LineAbiObservation, String> {
        let graph = self.ordinary.program();
        let [lo, hi, used, kind, selector] = words;
        let query = execute_scalar_entry(
            graph,
            "main",
            &[lo, hi, used, kind, selector, 1],
            REFERENCE_FUEL,
        )?;
        match (query.status, query.value) {
            (1, 0) => return Ok(LineAbiObservation::InvalidCanonical),
            (0, 0) => return Ok(LineAbiObservation::InvalidDomain),
            (0, 1) => (),
            _ => return Err("invalid line output ABI domain-query response".into()),
        }
        let value = execute_scalar_entry(
            graph,
            "main",
            &[lo, hi, used, kind, selector, 0],
            REFERENCE_FUEL,
        )?;
        if value.status != 0 {
            return Err("valid line output ABI computation failed canonical transport".into());
        }
        let kind = u8::try_from(kind).map_err(|_| "domain query accepted noncanonical kind")?;
        let selector =
            u8::try_from(selector).map_err(|_| "domain query accepted noncanonical selector")?;
        let fields = self.plan.source();
        let entry = fields.checked_entry()?;
        let original = execute(
            fields.graph(),
            &entry.name,
            &[
                Value::U64(lo),
                Value::U64(hi),
                Value::U64(used),
                Value::U8(kind),
                Value::U8(selector),
            ],
            REFERENCE_FUEL,
        );
        match original {
            Outcome::Returned(Value::U64(expected)) if expected == value.value => {
                Ok(LineAbiObservation::Value(expected))
            }
            other => Err(format!(
                "line output ABI/field reference disagreement: {other:?} versus {value:?}"
            )),
        }
    }
}

pub fn prepare_line_output_abi(
    source: &LineOutputFieldProof<'_>,
) -> Result<LineOutputAbiProof, LineOutputAbiError> {
    let plan = prepare(source.fields()).map_err(LineOutputAbiError::Shape)?;
    let report = verify(plan.graph());
    if !report.findings.iter().all(|f| f.verdict == Verdict::Proved)
        || !report.findings.iter().any(|f| f.function == "main")
    {
        return Err(LineOutputAbiError::Ordinary(report.findings));
    }
    let ordinary = report
        .verified
        .ok_or(LineOutputAbiError::Ordinary(report.findings))?;
    let proof = LineOutputAbiProof { plan, ordinary };
    proof
        .checked_ordinary()
        .map_err(LineOutputAbiError::Shape)?;
    Ok(proof)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;
    use rable_semantics::ScalarObservation;

    fn source(value: &str) -> crate::LineOutputProof {
        let text = format!(
            r#"
            struct Output {{lo:u64, hi:u64, used:u64, status:u8}}
            #[verified] fn main()->Output effects[Io] ensures{{true}} {{
                let mut a:u64=0; let mut b:u64=0; let mut c:u64=0;
                let k:u8=io_read_line16(&mut a,&mut b,&mut c);
                return new Output {{lo:{value}, hi:b, used:c, status:k}};
            }}
        "#
        );
        let source = rable_mir::pure_line_output::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(&text).unwrap(),
        }])
        .unwrap();
        crate::verify_pure_line_output(&source).unwrap()
    }

    #[test]
    fn exact_domain_selector_and_full_width_value_are_separate() {
        let source1 = source("a");
        let fields = crate::prove_line_output_fields(&source1).unwrap();
        let mut proof = prepare_line_output_abi(&fields).unwrap();
        let graph = proof.checked_ordinary().unwrap().program();
        for kind in 0..=255 {
            for used in 0..=17 {
                let allowed = match kind {
                    0 | 4 => used <= 16,
                    1 => (1..=16).contains(&used),
                    2 => used == 0,
                    3 => used == 16,
                    _ => false,
                };
                for selector in 0..=4 {
                    let words = [u64::MAX, 0, used, kind, selector];
                    let expect = if allowed && selector < 4 {
                        LineAbiObservation::Value([u64::MAX, 0, used, kind][selector as usize])
                    } else {
                        LineAbiObservation::InvalidDomain
                    };
                    assert_eq!(
                        proof.evaluate_words(words).unwrap(),
                        expect,
                        "{kind}:{used}:{selector}"
                    );
                    if expect == LineAbiObservation::InvalidDomain {
                        assert_eq!(
                            execute_scalar_entry(
                                graph,
                                "main",
                                &[u64::MAX, 0, used, kind, selector, 0],
                                REFERENCE_FUEL
                            )
                            .unwrap(),
                            ScalarObservation {
                                status: 0,
                                value: 0
                            }
                        );
                    }
                }
            }
        }
        for selector in 4..=255 {
            assert_eq!(
                proof.evaluate_words([0, 0, 0, 2, selector]).unwrap(),
                LineAbiObservation::InvalidDomain
            );
        }
        for words in [
            [0, 0, 0, 256, 0, 0],
            [0, 0, 0, 2, 256, 0],
            [0, 0, 0, 2, 0, 2],
        ] {
            assert_eq!(
                execute_scalar_entry(graph, "main", &words, REFERENCE_FUEL).unwrap(),
                ScalarObservation {
                    status: 1,
                    value: 0
                }
            );
        }
        assert_eq!(
            proof.evaluate_words([0, 0, 0, 2, 256]).unwrap(),
            LineAbiObservation::InvalidCanonical
        );
        assert_eq!(
            proof.evaluate_words([0, 0, 0, 256, 0]).unwrap(),
            LineAbiObservation::InvalidCanonical
        );
        assert_eq!(
            proof.evaluate_words([0, 0, 0, 2, 0]).unwrap(),
            LineAbiObservation::Value(0)
        );

        let source2 = source("0");
        let fields2 = crate::prove_line_output_fields(&source2).unwrap();
        proof.ordinary = prepare_line_output_abi(&fields2).unwrap().ordinary;
        assert!(proof.checked_ordinary().is_err());
    }
}

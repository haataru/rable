//! Mathematical scalar projection of the exact checked aggregate continuation.
//! No ordinary/native admission token or host operation is exposed.
use crate::{
    Finding, LineOutputObservation, LineOutputProof, LineOutputReferenceError, Verdict,
    pure_line_io::{REFERENCE_FUEL, checked_arguments},
    verify,
};
use rable_mir::line_output_fields::{LineOutputField, LineOutputFields, prepare};
use rable_semantics::{Outcome, Value, bounded_line_reference::ReadOutcome, execute};

#[derive(Debug)]
pub enum LineOutputFieldError {
    Shape(String),
    Ordinary(Vec<Finding>),
}

#[derive(Debug, PartialEq, Eq)]
pub enum LineOutputFieldReferenceError {
    Aggregate(LineOutputReferenceError),
    Shape(String),
    Trapped(String),
    StepLimit,
    UnexpectedReturn,
    FieldMismatch(LineOutputField),
}

/// This proof borrows the exact immutable aggregate proof. Its new checked
/// graph does not replace that graph or its requirements, and no caller
/// can supply a function identity, result, record or alternate graph.
#[derive(Debug)]
pub struct LineOutputFieldProof<'a> {
    source: &'a LineOutputProof,
    fields: LineOutputFields,
}

impl LineOutputFieldProof<'_> {
    pub(crate) fn fields(&self) -> &LineOutputFields {
        &self.fields
    }

    /// Compare all four scalar evaluations with the original aggregate
    /// result, on the very same independently modeled completed-read tuple.
    /// No partial field or incomplete observation is returned.
    pub fn interpret<'a>(
        &self,
        replies: &'a [ReadOutcome],
    ) -> Result<LineOutputObservation<'a>, LineOutputFieldReferenceError> {
        let observed = self
            .source
            .interpret(replies)
            .map_err(LineOutputFieldReferenceError::Aggregate)?;
        let args = checked_arguments(observed.input()).map_err(|why| {
            LineOutputFieldReferenceError::Aggregate(LineOutputReferenceError::Input(why))
        })?;
        let entry = self
            .fields
            .checked_entry()
            .map_err(LineOutputFieldReferenceError::Shape)?;
        let result = observed.output();
        let original = [
            result.lo(),
            result.hi(),
            u64::from(result.used()),
            u64::from(result.status()),
        ];
        for field in LineOutputField::ALL {
            let arguments = [
                args[0].clone(),
                args[1].clone(),
                args[2].clone(),
                args[3].clone(),
                Value::U8(field.code()),
            ];
            let scalar = match execute(self.fields.graph(), &entry.name, &arguments, REFERENCE_FUEL)
            {
                Outcome::Returned(Value::U64(value)) => value,
                Outcome::Returned(_) => {
                    return Err(LineOutputFieldReferenceError::UnexpectedReturn);
                }
                Outcome::Trapped(reason) => {
                    return Err(LineOutputFieldReferenceError::Trapped(reason));
                }
                Outcome::StepLimit => return Err(LineOutputFieldReferenceError::StepLimit),
            };
            if scalar != original[usize::from(field.code())] {
                return Err(LineOutputFieldReferenceError::FieldMismatch(field));
            }
        }
        Ok(observed)
    }
}

pub fn prove_line_output_fields(
    source: &LineOutputProof,
) -> Result<LineOutputFieldProof<'_>, LineOutputFieldError> {
    let fields = prepare(source.plan()).map_err(LineOutputFieldError::Shape)?;
    let entry = fields
        .checked_entry()
        .map_err(LineOutputFieldError::Shape)?;
    let report = verify(fields.graph());
    if report.verified.is_none()
        || !report.findings.iter().all(|f| f.verdict == Verdict::Proved)
        || !report.findings.iter().any(|f| f.function == entry.name)
    {
        return Err(LineOutputFieldError::Ordinary(report.findings));
    }
    // This token is deliberately discarded. Whole-graph verification plus
    // exact graph construction establishes the selected scalar expression,
    // not a machine ABI or an effectful operation.
    Ok(LineOutputFieldProof { source, fields })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;

    #[test]
    fn exact_domain_and_selector_exclude_invalid_tuples_without_sentinel() {
        let source = rable_mir::pure_line_output::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(
                r#"
                struct Output { lo:u64, hi:u64, used:u64, status:u8 }
                #[verified] fn main()->Output effects [Io] ensures{true} {
                    let mut a:u64=0; let mut b:u64=0; let mut c:u64=0;
                    let k:u8=io_read_line16(&mut a,&mut b,&mut c);
                    return new Output {lo:a, hi:b, used:c, status:k};
                }
            "#,
            )
            .unwrap(),
        }])
        .unwrap();
        let source = crate::verify_pure_line_output(&source).unwrap();
        let proof = prove_line_output_fields(&source).unwrap();
        let entry = proof.fields.checked_entry().unwrap();
        let graph = proof.fields.graph();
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
                    let got = execute(
                        graph,
                        &entry.name,
                        &[
                            Value::U64(u64::MAX),
                            Value::U64(0),
                            Value::U64(used),
                            Value::U8(kind),
                            Value::U8(selector),
                        ],
                        REFERENCE_FUEL,
                    );
                    if !allowed || selector == 4 {
                        assert!(
                            matches!(got, Outcome::Trapped(_)),
                            "{kind}:{used}:{selector}: {got:?}"
                        );
                    } else {
                        let expect = [u64::MAX, 0, used, u64::from(kind)][usize::from(selector)];
                        assert_eq!(got, Outcome::Returned(Value::U64(expect)));
                    }
                }
            }
        }
        for selector in 4..=255 {
            assert!(matches!(
                execute(
                    graph,
                    &entry.name,
                    &[
                        Value::U64(0),
                        Value::U64(0),
                        Value::U64(0),
                        Value::U8(2),
                        Value::U8(selector),
                    ],
                    REFERENCE_FUEL
                ),
                Outcome::Trapped(_)
            ));
        }
        assert!(proof.interpret(&[]).is_err());
        assert_eq!(
            proof
                .interpret(&[ReadOutcome::Eof])
                .unwrap()
                .output()
                .used(),
            0
        );
    }
}

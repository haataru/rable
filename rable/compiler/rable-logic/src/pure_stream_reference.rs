//! Interpret the sealed pure stream-transition proof inside the independent
//! bounded read/write reference. No machine loop, host I/O, or native admission.
use crate::{VerifiedStreamTransition, pure_line_io::REFERENCE_FUEL};
use rable_mir::{Function, Program, Ty, pure_line_io as profile};
use rable_semantics::{
    Outcome, Value,
    bounded_multi_line_reference::{
        LineInput, LineKind, ReadOutcome, StreamObservation, Transition, WriteReply, try_observe,
    },
    execute,
};

/// One mathematical scalar field of the exact source state. The independent
/// reference is generic over Copy values, whereas interpreter records own
/// vectors. Keep typed, bounded scalar lanes rather than passing Rust Vec
/// aliases or exposing an ABI word/pointer transport.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StreamScalar {
    I8(i8),
    I16(i16),
    I32(i32),
    I64(i64),
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    Bool(bool),
}

const MAX_STATE_FIELDS: usize = 8;

/// Only this adapter constructs states, from actual checked interpreter
/// results. The nominal schema is held by the proof, and unused lanes are
/// fixed; callers can inspect fields but cannot supply an initial state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CopyStreamState {
    fields: [StreamScalar; MAX_STATE_FIELDS],
    len: usize,
}

impl CopyStreamState {
    pub fn fields(&self) -> &[StreamScalar] {
        &self.fields[..self.len]
    }
}

#[derive(Debug, PartialEq, Eq)]
pub enum StreamTransitionReferenceError {
    Shape(String),
    Trapped { function: String, reason: String },
    StepLimit { function: String },
    UnexpectedState,
    UnexpectedTransition,
    InputDomainMismatch,
    InvalidExtent { used: u64 },
}

type Error = StreamTransitionReferenceError;

impl StreamScalar {
    fn from_value(value: Value, ty: &Ty) -> Result<Self, Error> {
        Ok(match (value, ty) {
            (Value::I8(v), Ty::I8) => Self::I8(v),
            (Value::I16(v), Ty::I16) => Self::I16(v),
            (Value::I32(v), Ty::I32) => Self::I32(v),
            (Value::I64(v), Ty::I64) => Self::I64(v),
            (Value::U8(v), Ty::U8) => Self::U8(v),
            (Value::U16(v), Ty::U16) => Self::U16(v),
            (Value::U32(v), Ty::U32) => Self::U32(v),
            (Value::U64(v), Ty::U64) => Self::U64(v),
            (Value::Bool(v), Ty::Bool) => Self::Bool(v),
            _ => return Err(Error::UnexpectedState),
        })
    }

    fn to_value(self, ty: &Ty) -> Result<Value, Error> {
        Ok(match (self, ty) {
            (Self::I8(v), Ty::I8) => Value::I8(v),
            (Self::I16(v), Ty::I16) => Value::I16(v),
            (Self::I32(v), Ty::I32) => Value::I32(v),
            (Self::I64(v), Ty::I64) => Value::I64(v),
            (Self::U8(v), Ty::U8) => Value::U8(v),
            (Self::U16(v), Ty::U16) => Value::U16(v),
            (Self::U32(v), Ty::U32) => Value::U32(v),
            (Self::U64(v), Ty::U64) => Value::U64(v),
            (Self::Bool(v), Ty::Bool) => Value::Bool(v),
            _ => return Err(Error::UnexpectedState),
        })
    }
}

fn decode_state(value: Value, schema: &Ty) -> Result<CopyStreamState, Error> {
    let Ty::Record { name, fields } = schema else {
        return Err(Error::UnexpectedState);
    };
    let Value::Record {
        name: actual,
        fields: values,
    } = value
    else {
        return Err(Error::UnexpectedState);
    };
    if &actual != name
        || fields.len() != values.len()
        || fields.is_empty()
        || fields.len() > MAX_STATE_FIELDS
    {
        return Err(Error::UnexpectedState);
    }
    let mut state = CopyStreamState {
        fields: [StreamScalar::U8(0); MAX_STATE_FIELDS],
        len: fields.len(),
    };
    for (i, (value, (_, ty))) in values.into_iter().zip(fields).enumerate() {
        state.fields[i] = StreamScalar::from_value(value, ty)?;
    }
    Ok(state)
}

fn encode_state(state: CopyStreamState, schema: &Ty) -> Result<Value, Error> {
    let Ty::Record { name, fields } = schema else {
        return Err(Error::UnexpectedState);
    };
    if fields.len() != state.len || fields.is_empty() || fields.len() > MAX_STATE_FIELDS {
        return Err(Error::UnexpectedState);
    }
    let values = state
        .fields()
        .iter()
        .zip(fields)
        .map(|(&field, (_, ty))| field.to_value(ty))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Value::Record {
        name: name.clone(),
        fields: values,
    })
}

fn decode_transition(
    value: Value,
    state_ty: &Ty,
    step_ty: &Ty,
) -> Result<Transition<CopyStreamState>, Error> {
    let Ty::Record { name, fields } = step_ty else {
        return Err(Error::UnexpectedTransition);
    };
    let Value::Record {
        name: actual,
        fields: values,
    } = value
    else {
        return Err(Error::UnexpectedTransition);
    };
    let [next_ty, report_ty, status_ty, stop_ty] = fields.as_slice() else {
        return Err(Error::UnexpectedTransition);
    };
    if &actual != name
        || next_ty.0 != "next"
        || &next_ty.1 != state_ty
        || report_ty.0 != "report"
        || status_ty.0 != "status"
        || status_ty.1 != Ty::U8
        || stop_ty.0 != "stop"
        || stop_ty.1 != Ty::Bool
    {
        return Err(Error::UnexpectedTransition);
    }
    let [next, report, Value::U8(status), Value::Bool(stop)]: [Value; 4] =
        values.try_into().map_err(|_| Error::UnexpectedTransition)?
    else {
        return Err(Error::UnexpectedTransition);
    };
    let Ty::Record {
        name: report_name,
        fields: report_fields,
    } = &report_ty.1
    else {
        return Err(Error::UnexpectedTransition);
    };
    let Value::Record {
        name: actual_report,
        fields: report_values,
    } = report
    else {
        return Err(Error::UnexpectedTransition);
    };
    let expect = [("lo", Ty::U64), ("hi", Ty::U64), ("used", Ty::U64)];
    if &actual_report != report_name
        || report_fields.len() != expect.len()
        || !report_fields
            .iter()
            .zip(expect)
            .all(|((name, ty), (n, t))| name == n && *ty == t)
    {
        return Err(Error::UnexpectedTransition);
    }
    let [Value::U64(lo), Value::U64(hi), Value::U64(used)]: [Value; 3] =
        report_values
            .try_into()
            .map_err(|_| Error::UnexpectedTransition)?
    else {
        return Err(Error::UnexpectedTransition);
    };
    if used > 16 {
        return Err(Error::InvalidExtent { used });
    }
    Ok(Transition {
        next: decode_state(next, state_ty)?,
        status,
        stop,
        lo,
        hi,
        used,
    })
}

fn returned(graph: &Program, entry: &Function, args: &[Value]) -> Result<Value, Error> {
    match execute(graph, &entry.name, args, REFERENCE_FUEL) {
        Outcome::Returned(value) => Ok(value),
        Outcome::Trapped(reason) => Err(Error::Trapped {
            function: entry.name.clone(),
            reason,
        }),
        Outcome::StepLimit => Err(Error::StepLimit {
            function: entry.name.clone(),
        }),
    }
}

/// The callback sees only the independent completed-read observation. Check
/// its exact packed prefix and kind/length boundary, never a caller-provided
/// completed tuple or 17-byte stored-length sentinel.
fn check_input(input: LineInput) -> Result<[Value; 4], Error> {
    let used = usize::from(input.used);
    let kind = input.kind.code();
    let mut bytes = [0; 16];
    bytes[..8].copy_from_slice(&input.lo.to_le_bytes());
    bytes[8..].copy_from_slice(&input.hi.to_le_bytes());
    if used > usize::from(profile::CAPACITY)
        || bytes != input.stored
        || !bytes
            .get(used..)
            .is_some_and(|tail| tail.iter().all(|b| *b == 0))
        || match input.kind {
            LineKind::Lf => kind != profile::LF,
            LineKind::PartialEof => kind != profile::PARTIAL_EOF || used == 0,
            LineKind::EmptyEof => true, // independent model never invokes the step for empty EOF
            LineKind::Overflow => {
                kind != profile::OVERLONG || used != usize::from(profile::CAPACITY)
            }
            LineKind::ReadError => kind != profile::READ_ERROR,
        }
    {
        return Err(Error::InputDomainMismatch);
    }
    Ok([
        Value::U64(input.lo),
        Value::U64(input.hi),
        Value::U64(u64::from(input.used)),
        Value::U8(kind),
    ])
}

impl VerifiedStreamTransition {
    /// Interpret supplied abstract replies only. A complete returned pure
    /// proposal becomes visible to the reference, which commits its state
    /// only after complete delivery. Any evaluator/shape/fuel error rejects
    /// without returning a successful partial observation.
    pub fn interpret<'r, 'w>(
        &self,
        reads: &'r [ReadOutcome],
        writes: &'w [WriteReply],
    ) -> Result<StreamObservation<'r, 'w, CopyStreamState>, StreamTransitionReferenceError> {
        let entries = self.checked_entries().map_err(Error::Shape)?;
        let graph = self.projection();
        let initial = decode_state(returned(graph, entries.init, &[])?, entries.state_ty)?;
        try_observe(initial, reads, writes, |state, input| {
            let [lo, hi, used, kind] = check_input(input)?;
            let state = encode_state(state, entries.state_ty)?;
            let proposed = returned(graph, entries.step, &[state, lo, hi, used, kind])?;
            decode_transition(proposed, entries.state_ty, entries.transition_ty)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;
    use rable_semantics::bounded_multi_line_reference::Stop;

    fn proof(body: &str) -> VerifiedStreamTransition {
        let source = format!(
            r#"
            struct State {{count:u8}}
            struct Report {{lo:u64,hi:u64,used:u64}}
            struct Step {{next:State,report:Report,status:u8,stop:bool}}
            #[verified] #[total] fn stream_init()->State ensures{{true}} {{
                return new State {{count:0}};
            }}
            #[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step
                requires{{s.count<=32}}
                requires{{used<=16 && kind<=4}}
                ensures{{true}}
            {{ {body} }}
        "#
        );
        let plan = rable_mir::pure_stream_transition::lower_project(vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(&source).unwrap(),
        }])
        .unwrap();
        crate::verify_pure_stream_transition(&plan).unwrap()
    }

    #[test]
    fn actual_step_state_commits_only_after_complete_delivery() {
        let proof = proof(
            r#"
            let mut count:u8=s.count;
            if count<32 {count=count+1;}
            let out=cast::<u64>(s.count)+65;
            return new Step {next:new State {count},report:new Report {lo:out,hi:0,used:1},status:count,stop:false};
        "#,
        );
        let reads = [
            ReadOutcome::Byte(b'A'),
            ReadOutcome::Byte(b'\n'),
            ReadOutcome::Byte(b'B'),
            ReadOutcome::Byte(b'\n'),
            ReadOutcome::Eof,
        ];
        let failed = proof
            .interpret(&reads, &[WriteReply::Progress(1), WriteReply::Error])
            .unwrap();
        assert_eq!(failed.stop, Stop::WriteError);
        assert_eq!(failed.state.fields(), &[StreamScalar::U8(1)]);
        assert_eq!(failed.delivered, b"A");
        assert_eq!(failed.lines.len(), 2);
        assert!(failed.lines[0].committed && !failed.lines[1].committed);
        assert_eq!(
            failed.lines[1].proposed.unwrap().next.fields(),
            &[StreamScalar::U8(2)]
        );
        assert_eq!(failed.unused_reads, &reads[4..]);
        let complete = proof
            .interpret(&reads, &[WriteReply::Progress(1), WriteReply::Progress(1)])
            .unwrap();
        assert_eq!(complete.stop, Stop::EmptyEof);
        assert_eq!(complete.state.fields(), &[StreamScalar::U8(2)]);
        assert_eq!(complete.delivered, b"AB");
        assert_eq!(complete.lines.len(), 3);
        assert!(complete.lines[2].proposed.is_none());
    }

    #[test]
    fn zero_extent_commits_without_writes_and_32_attempts_leave_suffix() {
        let proof = proof(
            r#"
            let mut count:u8=s.count;
            if count<32 {count=count+1;}
            return new Step {next:new State {count},report:new Report {lo:0xffffffffffffffff,hi:0xffffffffffffffff,used:0},status:255,stop:false};
        "#,
        );
        let reads = [ReadOutcome::Byte(b'\n'); 33];
        let result = proof.interpret(&reads, &[]).unwrap();
        assert_eq!(result.stop, Stop::LineLimit);
        assert_eq!(result.state.fields(), &[StreamScalar::U8(32)]);
        assert_eq!(result.lines.len(), 32);
        assert!(
            result
                .lines
                .iter()
                .all(|line| line.committed && line.proposed.unwrap().status == 255)
        );
        assert!(result.delivered.is_empty());
        assert_eq!(result.write_attempts, 0);
        assert_eq!(result.unused_reads, &reads[32..]);
    }

    #[test]
    fn pure_totality_does_not_override_reference_fuel() {
        let proof = proof(
            r#"
            let mut x:u64=100001;
            while x>0 invariant{x<=100001} decreases{x} {x=x-1;}
            return new Step {next:s,report:new Report {lo:x,hi:0,used:0},status:0,stop:false};
        "#,
        );
        assert!(matches!(
            proof.interpret(&[ReadOutcome::Byte(b'\n')], &[]),
            Err(Error::StepLimit { .. })
        ));
    }

    #[test]
    fn nominal_and_scalar_state_shape_mismatch_rejects() {
        let state = Ty::Record {
            name: "State".into(),
            fields: vec![("count".into(), Ty::U8)],
        };
        assert_eq!(
            decode_state(
                Value::Record {
                    name: "Other".into(),
                    fields: vec![Value::U8(0)]
                },
                &state
            ),
            Err(Error::UnexpectedState)
        );
        assert_eq!(
            decode_state(
                Value::Record {
                    name: "State".into(),
                    fields: vec![Value::U64(0)]
                },
                &state
            ),
            Err(Error::UnexpectedState)
        );
    }
}

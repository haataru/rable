//! Proof admission of the distinct typed pure byte I/O plan. A dedicated
//! native route must independently validate the exact executable.
mod callback_observation;

use crate::{
    Finding, FiniteByteImageError, ProofNormalObservation, ProofReadOutcome, ProofValue,
    ProofWriteObservation, Verdict, VerifiedProgram, check_finite_byte_image, verify,
};
use rable_mir::byte_buffer::{Exit, Operand};
use rable_mir::pure_byte_io::{MAX_PATH_STEPS, Op, PureByteIo};
use rable_semantics::byte_buffer_cfg::{NormalObservation, ReadOutcome, Value};
use rable_semantics::pure_byte_io::{ReferenceError, observe};
use std::collections::BTreeSet;

const NORMAL_OBSERVATIONS: usize = 514;

#[derive(Clone, Debug)]
pub enum PathError {
    InvalidScalar,
    DuplicateRead,
    CallNotOnCurrentInput,
    WriteNotOfCallResult,
    MissingRead,
    MissingOrUnexpectedCall,
    MissingOrUnexpectedWrite,
    WrongReturn { expected: u8, observed: u8 },
    SourceReturnContract { observed: u8 },
    StepLimit,
}

#[derive(Clone, Debug)]
pub enum PureByteIoError {
    Ordinary(Vec<Finding>),
    Image(FiniteByteImageError),
    Path {
        input: ProofReadOutcome,
        write_success: bool,
        error: PathError,
    },
    Reference {
        input: ProofReadOutcome,
        write_success: bool,
        error: ReferenceError,
    },
    ReferenceMismatch {
        expected: ProofNormalObservation,
        actual: NormalObservation,
    },
    IncompleteDomain,
}

/// The exact typed source graph and ordinary proof stay bound in this
/// proof-only token. No public constructor or automatic executable admission exists.
#[derive(Clone, Debug)]
pub struct VerifiedPureByteIo {
    plan: PureByteIo,
    ordinary: VerifiedProgram,
    observations: Vec<ProofNormalObservation>,
}

impl VerifiedPureByteIo {
    pub fn plan(&self) -> &PureByteIo {
        &self.plan
    }
    pub fn helper_name(&self) -> &str {
        &self.ordinary.program().functions[self.plan.helper_index()].name
    }
    /// The exact ordinary proof already bound to this typed call plan.
    /// No new ordinary proof can be supplied by a native caller.
    pub fn ordinary_proof(&self) -> &VerifiedProgram {
        &self.ordinary
    }
    pub fn observations(&self) -> &[ProofNormalObservation] {
        &self.observations
    }
    pub fn normal_paths(&self) -> usize {
        self.observations.len()
    }
}

fn scalar(locals: &[Option<Operand>], operand: Operand) -> Result<Operand, PathError> {
    match operand {
        Operand::Local(id) => locals
            .get(id)
            .copied()
            .flatten()
            .ok_or(PathError::InvalidScalar),
        literal => Ok(literal),
    }
}

fn byte(locals: &[Option<Operand>], id: usize) -> Result<u8, PathError> {
    match scalar(locals, Operand::Local(id))? {
        Operand::U8(n) => Ok(n),
        _ => Err(PathError::InvalidScalar),
    }
}

fn step(fuel: &mut usize) -> Result<(), PathError> {
    *fuel = fuel.checked_sub(1).ok_or(PathError::StepLimit)?;
    Ok(())
}

// The proof-side finite traversal uses only the exact, mathematically
// checked ordinary image; the separate reference executes the pure MIR.
// The call must be reached only after an actual successful read, and the
// input and output are tied to the actual observations along this path.
fn prove_path(
    plan: &PureByteIo,
    image: &[u8; 256],
    input: ProofReadOutcome,
    write_success: bool,
) -> Result<ProofNormalObservation, PathError> {
    let mut locals = vec![None; plan.locals().len()];
    let mut read = None;
    let mut call = None;
    let mut write = None;
    let mut id = plan.entry();
    let mut fuel = MAX_PATH_STEPS;
    loop {
        let block = &plan.blocks()[id];
        for op in &block.ops {
            step(&mut fuel)?;
            match *op {
                Op::Assign { dest, value } => locals[dest] = Some(scalar(&locals, value)?),
                Op::Eq { dest, left, right } => {
                    locals[dest] = Some(Operand::Bool(
                        scalar(&locals, left)? == scalar(&locals, right)?,
                    ));
                }
                Op::Read { byte, status } => {
                    if read.replace(input).is_some() {
                        return Err(PathError::DuplicateRead);
                    }
                    let (n, code) = match input {
                        ProofReadOutcome::Byte(n) => (n, 0),
                        ProofReadOutcome::Eof => (0, 1),
                        ProofReadOutcome::Error => (0, 2),
                    };
                    locals[byte] = Some(Operand::U8(n));
                    locals[status] = Some(Operand::U8(code));
                }
                Op::Call {
                    dest,
                    input,
                    helper,
                } => {
                    let before = byte(&locals, input)?;
                    if read != Some(ProofReadOutcome::Byte(before))
                        || helper != plan.helper_index()
                        || call.is_some()
                        || write.is_some()
                    {
                        return Err(PathError::CallNotOnCurrentInput);
                    }
                    let mapped = image[usize::from(before)];
                    call = Some(mapped);
                    locals[dest] = Some(Operand::U8(mapped));
                }
                Op::Write {
                    byte: local,
                    success,
                } => {
                    let n = byte(&locals, local)?;
                    if call != Some(n) || write.is_some() {
                        return Err(PathError::WriteNotOfCallResult);
                    }
                    write = Some(ProofWriteObservation {
                        byte: n,
                        success: write_success,
                    });
                    locals[success] = Some(Operand::Bool(write_success));
                }
            }
        }
        step(&mut fuel)?;
        id = match block.exit {
            Exit::Goto(next) => next,
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => match scalar(&locals, condition)? {
                Operand::Bool(true) => then_block,
                Operand::Bool(false) => else_block,
                _ => return Err(PathError::InvalidScalar),
            },
            Exit::Return(Some(result)) => {
                if read != Some(input) {
                    return Err(PathError::MissingRead);
                }
                let data = matches!(input, ProofReadOutcome::Byte(_));
                if data != call.is_some() {
                    return Err(PathError::MissingOrUnexpectedCall);
                }
                if data != write.is_some() {
                    return Err(PathError::MissingOrUnexpectedWrite);
                }
                let Operand::U8(observed) = scalar(&locals, result)? else {
                    return Err(PathError::InvalidScalar);
                };
                if !plan
                    .allowed_returns()
                    .contains(&Some(Operand::U8(observed)))
                {
                    return Err(PathError::SourceReturnContract { observed });
                }
                let expected = match input {
                    ProofReadOutcome::Byte(_) if write_success => 0,
                    ProofReadOutcome::Byte(_) => 3,
                    ProofReadOutcome::Eof => 1,
                    ProofReadOutcome::Error => 2,
                };
                if expected != observed {
                    return Err(PathError::WrongReturn { expected, observed });
                }
                return Ok(ProofNormalObservation {
                    read,
                    write,
                    return_value: ProofValue::U8(observed),
                });
            }
            _ => return Err(PathError::InvalidScalar),
        };
    }
}

fn reference_input(input: ProofReadOutcome) -> ReadOutcome {
    match input {
        ProofReadOutcome::Byte(n) => ReadOutcome::Byte(n),
        ProofReadOutcome::Eof => ReadOutcome::Eof,
        ProofReadOutcome::Error => ReadOutcome::Error,
    }
}

fn agrees(proof: ProofNormalObservation, actual: NormalObservation) -> bool {
    let read = proof.read.map(reference_input);
    let write = proof
        .write
        .map(|w| rable_semantics::byte_buffer_cfg::WriteObservation {
            byte: w.byte,
            success: w.success,
        });
    read == actual.read
        && write == actual.write
        && matches!(proof.return_value, ProofValue::U8(n) if actual.return_value == Value::U8(n))
}

/// Prove the whole typed graph, binding the complete verified ordinary graph
/// and its independently proved image to the exact source call. Every data
/// value has two write outcomes; EOF/error are each checked with both
/// hypothetical write statuses too, although neither may attempt a write.
/// The concrete reference dynamically executes the ordinary MIR and must
/// agree with each complete modeled observation, not just result codes.
pub fn verify_pure_byte_io(plan: &PureByteIo) -> Result<VerifiedPureByteIo, PureByteIoError> {
    let report = verify(plan.ordinary());
    if !report.findings.iter().all(|f| f.verdict == Verdict::Proved)
        || !report
            .findings
            .iter()
            .any(|f| f.function == plan.helper_name())
    {
        return Err(PureByteIoError::Ordinary(report.findings));
    }
    let ordinary = report
        .verified
        .ok_or(PureByteIoError::Ordinary(report.findings))?;
    let image =
        check_finite_byte_image(&ordinary, plan.helper_name()).map_err(PureByteIoError::Image)?;
    let inputs = (u8::MIN..=u8::MAX)
        .map(ProofReadOutcome::Byte)
        .chain([ProofReadOutcome::Eof, ProofReadOutcome::Error]);
    let mut observations = BTreeSet::new();
    for input in inputs {
        for write_success in [true, false] {
            let proof = prove_path(plan, &image, input, write_success).map_err(|error| {
                PureByteIoError::Path {
                    input,
                    write_success,
                    error,
                }
            })?;
            let actual = observe(plan, reference_input(input), write_success).map_err(|error| {
                PureByteIoError::Reference {
                    input,
                    write_success,
                    error,
                }
            })?;
            if !agrees(proof, actual) {
                return Err(PureByteIoError::ReferenceMismatch {
                    expected: proof,
                    actual,
                });
            }
            observations.insert(proof);
        }
    }
    if observations.len() != NORMAL_OBSERVATIONS {
        return Err(PureByteIoError::IncompleteDomain);
    }
    Ok(VerifiedPureByteIo {
        plan: plan.clone(),
        ordinary,
        observations: observations.into_iter().collect(),
    })
}

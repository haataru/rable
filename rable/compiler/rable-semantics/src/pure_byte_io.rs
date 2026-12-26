//! Independent concrete semantics for the distinct typed pure-byte I/O plan.
//! Each completed host response is supplied explicitly. No proof image,
//! native artifact, or real I/O is consumed here.
use crate::byte_buffer_cfg::{NormalObservation, ReadOutcome, Value, WriteObservation};
use crate::{Outcome, execute};
use rable_mir::byte_buffer::{Exit, Operand};
use rable_mir::pure_byte_io::{MAX_PATH_STEPS, Op, PureByteIo};

const HELPER_FUEL: u64 = 100_000;

#[derive(Clone, Debug)]
pub enum ReferenceError {
    InvalidState,
    StepLimit,
    Helper { input: u8, outcome: Outcome },
}

fn value(locals: &[Option<Value>], operand: Operand) -> Result<Value, ReferenceError> {
    match operand {
        Operand::Local(id) => locals
            .get(id)
            .copied()
            .flatten()
            .ok_or(ReferenceError::InvalidState),
        Operand::U8(n) => Ok(Value::U8(n)),
        Operand::U64(n) => Ok(Value::U64(n)),
        Operand::Bool(n) => Ok(Value::Bool(n)),
    }
}

fn tick(fuel: &mut usize) -> Result<(), ReferenceError> {
    *fuel = fuel.checked_sub(1).ok_or(ReferenceError::StepLimit)?;
    Ok(())
}

/// Execute the original typed call dynamically in the independent ordinary
/// interpreter. The result is not supplied from the mathematical image.
pub fn observe(
    plan: &PureByteIo,
    input: ReadOutcome,
    write_success: bool,
) -> Result<NormalObservation, ReferenceError> {
    let mut locals = vec![None; plan.locals().len()];
    let mut next = plan.entry();
    let mut read = None;
    let mut write = None;
    let mut fuel = MAX_PATH_STEPS;
    loop {
        let block = plan
            .blocks()
            .get(next)
            .ok_or(ReferenceError::InvalidState)?;
        for op in &block.ops {
            tick(&mut fuel)?;
            match *op {
                Op::Assign {
                    dest,
                    value: operand,
                } => locals[dest] = Some(value(&locals, operand)?),
                Op::Eq { dest, left, right } => {
                    let equal = value(&locals, left)? == value(&locals, right)?;
                    locals[dest] = Some(Value::Bool(equal));
                }
                Op::Read { byte, status } => {
                    if read.replace(input).is_some() {
                        return Err(ReferenceError::InvalidState);
                    }
                    let (data, code) = match input {
                        ReadOutcome::Byte(n) => (n, 0),
                        ReadOutcome::Eof => (0, 1),
                        ReadOutcome::Error => (0, 2),
                    };
                    locals[byte] = Some(Value::U8(data));
                    locals[status] = Some(Value::U8(code));
                }
                Op::Call {
                    dest,
                    input,
                    helper,
                } => {
                    if helper != plan.helper_index() {
                        return Err(ReferenceError::InvalidState);
                    }
                    let Value::U8(n) = value(&locals, Operand::Local(input))? else {
                        return Err(ReferenceError::InvalidState);
                    };
                    let outcome = execute(
                        plan.ordinary(),
                        plan.helper_name(),
                        &[crate::Value::U8(n)],
                        HELPER_FUEL,
                    );
                    let Outcome::Returned(crate::Value::U8(result)) = outcome else {
                        return Err(ReferenceError::Helper { input: n, outcome });
                    };
                    locals[dest] = Some(Value::U8(result));
                }
                Op::Write { byte, success } => {
                    let Value::U8(n) = value(&locals, Operand::Local(byte))? else {
                        return Err(ReferenceError::InvalidState);
                    };
                    if write
                        .replace(WriteObservation {
                            byte: n,
                            success: write_success,
                        })
                        .is_some()
                    {
                        return Err(ReferenceError::InvalidState);
                    }
                    locals[success] = Some(Value::Bool(write_success));
                }
            }
        }
        tick(&mut fuel)?;
        next = match block.exit {
            Exit::Goto(next) => next,
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => match value(&locals, condition)? {
                Value::Bool(true) => then_block,
                Value::Bool(false) => else_block,
                _ => return Err(ReferenceError::InvalidState),
            },
            Exit::Return(Some(result)) => {
                return Ok(NormalObservation {
                    return_value: value(&locals, result)?,
                    read,
                    write,
                });
            }
            _ => return Err(ReferenceError::InvalidState),
        };
    }
}

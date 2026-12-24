//! Compare MIR scalar returns with independent process observations.
use crate::{Outcome, Value};
use rable_x86_model::ElfObservation;

fn expected_abi_bits(outcome: &Outcome) -> Result<u64, String> {
    match outcome {
        Outcome::Returned(Value::I8(x)) => Ok(*x as u64),
        Outcome::Returned(Value::I16(x)) => Ok(*x as u64),
        Outcome::Returned(Value::I32(x)) => Ok(*x as u64),
        Outcome::Returned(Value::U8(x)) => Ok(*x as u64),
        Outcome::Returned(Value::U16(x)) => Ok(*x as u64),
        Outcome::Returned(Value::U32(x)) => Ok(*x as u64),
        Outcome::Returned(Value::I64(x)) => Ok(*x as u64),
        Outcome::Returned(Value::U64(x)) => Ok(*x),
        Outcome::Returned(Value::Bool(b)) => Ok(u64::from(*b)),
        Outcome::Returned(Value::Unit) => Ok(0),
        _ => Err("no comparable scalar MIR return".into()),
    }
}

pub fn expected_linux_exit(outcome: &Outcome) -> Result<u8, String> {
    Ok(expected_abi_bits(outcome)? as u8)
}

/// A stronger differential check than the eight bits exposed by wait(2).
/// The emitted ABI passes the unmodified scalar return in the exit argument.
pub fn compare_model_return(mir: &Outcome, observed: &ElfObservation) -> Result<(), String> {
    let want = expected_abi_bits(mir)?;
    if want == observed.exit_arg {
        Ok(())
    } else {
        Err(format!(
            "MIR result bits {want:#x} differ from modeled exit argument {:#x}",
            observed.exit_arg
        ))
    }
}

pub fn compare_linux_exit(mir: &Outcome, native_status: i32) -> Result<(), String> {
    let want = expected_linux_exit(mir)?;
    if i32::from(want) == native_status {
        Ok(())
    } else {
        Err(format!(
            "MIR exit {want} differs from Linux exit {native_status}"
        ))
    }
}

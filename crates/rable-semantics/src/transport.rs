//! Independent checked scalar-word transport model for the private verified
//! function behind the external freestanding wrapper. No host addresses,
//! object loading, or proof admission occurs here.
use crate::{Outcome, Value, execute};
use rable_mir::{Program, Ty, freestanding_scalar_entry};

/// Exact two-word external scalar observation, not an eight-bit process exit.
/// A successful normal return has status zero and a canonical result word.
/// An invalid input transport has status one and result zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScalarObservation {
    pub status: u64,
    pub value: u64,
}

fn decode_word(ty: &Ty, word: u64) -> Option<Value> {
    // Decode at the declared width. For narrow values, require that the
    // canonical representation round-trips to the *original* full word.
    // In particular a signed negative is sign-extended, never truncated.
    Some(match ty {
        Ty::I8 if word == word as i8 as u64 => Value::I8(word as i8),
        Ty::I16 if word == word as i16 as u64 => Value::I16(word as i16),
        Ty::I32 if word == word as i32 as u64 => Value::I32(word as i32),
        Ty::I64 => Value::I64(word as i64),
        Ty::U8 if word == word as u8 as u64 => Value::U8(word as u8),
        Ty::U16 if word == word as u16 as u64 => Value::U16(word as u16),
        Ty::U32 if word == word as u32 as u64 => Value::U32(word as u32),
        Ty::U64 => Value::U64(word),
        Ty::Bool if word <= 1 => Value::Bool(word == 1),
        _ => return None,
    })
}

fn encode_word(ty: &Ty, value: &Value) -> Result<u64, String> {
    Ok(match (ty, value) {
        (Ty::I8, Value::I8(n)) => *n as u64,
        (Ty::I16, Value::I16(n)) => *n as u64,
        (Ty::I32, Value::I32(n)) => *n as u64,
        (Ty::I64, Value::I64(n)) => *n as u64,
        (Ty::U8, Value::U8(n)) => u64::from(*n),
        (Ty::U16, Value::U16(n)) => u64::from(*n),
        (Ty::U32, Value::U32(n)) => u64::from(*n),
        (Ty::U64, Value::U64(n)) => *n,
        (Ty::Bool, Value::Bool(b)) => u64::from(*b),
        (Ty::Unit, Value::Unit) => 0,
        _ => return Err("scalar entry returned a value of the wrong type".into()),
    })
}

/// Model the checked scalar freestanding boundary and then, only on valid
/// canonical transport, execute the selected function with independent typed
/// reference semantics. The machine ABI has a fixed signature: a mismatch in
/// the number of supplied model words is an error, not a native status value.
/// The caller is responsible for admitting the program before object emission;
/// this reference function checks entry policy, not formal proof admission.
/// A trap or fuel limit is not a successful boundary observation.
pub fn execute_scalar_entry(
    program: &Program,
    entry: &str,
    words: &[u64],
    fuel: u64,
) -> Result<ScalarObservation, String> {
    let selected = freestanding_scalar_entry(program, entry)?;
    if selected.params.len() != words.len() {
        return Err("scalar transport arity mismatch".into());
    }
    let mut args = Vec::with_capacity(words.len());
    for (&id, &word) in selected.params.iter().zip(words) {
        let local = selected
            .locals
            .get(id)
            .ok_or("invalid scalar entry parameter index")?;
        let Some(value) = decode_word(&local.ty, word) else {
            // No interpreter execution, fuel expenditure, callee observation
            // or partial result on an invalid argument, including a late one.
            return Ok(ScalarObservation {
                status: 1,
                value: 0,
            });
        };
        args.push(value);
    }
    match execute(program, entry, &args, fuel) {
        Outcome::Returned(value) => Ok(ScalarObservation {
            status: 0,
            value: encode_word(&selected.ret, &value)?,
        }),
        Outcome::Trapped(reason) => Err(format!("scalar entry trapped: {reason}")),
        Outcome::StepLimit => Err("scalar entry reference step limit exceeded".into()),
    }
}

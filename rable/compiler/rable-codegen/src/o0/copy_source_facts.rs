//! Neutral Copy source-value and frame-word observations. These facts derive
//! from retained nominal source values and the original frame layout, not
//! from any selected callback, runtime wrapper, emitter or machine result.
//! Keep the existing diagnostic prefix stable for the selected consumers.
use super::{asm::StackSlot, copy_call_abi::CopyCallFrame};
use rable_mir::Ty;
use rable_semantics::Value;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private selected Copy callback: {s}")
}
pub(super) fn flat(ty: &Ty, v: &Value) -> R<Vec<u64>> {
    let one = match (ty, v) {
        (Ty::U8, Value::U8(v)) => u64::from(*v),
        (Ty::U16, Value::U16(v)) => u64::from(*v),
        (Ty::U32, Value::U32(v)) => u64::from(*v),
        (Ty::U64, Value::U64(v)) => *v,
        (Ty::I8, Value::I8(v)) => *v as u64,
        (Ty::I16, Value::I16(v)) => *v as u64,
        (Ty::I32, Value::I32(v)) => *v as u64,
        (Ty::I64, Value::I64(v)) => *v as u64,
        (Ty::Bool, Value::Bool(v)) => u64::from(*v),
        (Ty::Array(t, n), Value::Array(vs)) if *n == vs.len() => {
            return vs
                .iter()
                .map(|v| flat(t, v))
                .collect::<R<Vec<_>>>()
                .map(|v| v.concat());
        }
        (
            Ty::Record { name, fields },
            Value::Record {
                name: vn,
                fields: values,
            },
        ) if name == vn && fields.len() == values.len() => {
            return fields
                .iter()
                .zip(values)
                .map(|((_, t), v)| flat(t, v))
                .collect::<R<Vec<_>>>()
                .map(|v| v.concat());
        }
        _ => return Err(err("source value not exact nominal Copy type")),
    };
    Ok(vec![one])
}
pub(super) fn words(t: &Ty) -> R<usize> {
    let n = match t {
        Ty::Record { fields, .. } => fields.iter().try_fold(0usize, |n, (_, t)| {
            n.checked_add(words(t)?)
                .ok_or_else(|| err("source record extent"))
        })?,
        Ty::Array(t, n) => words(t)?
            .checked_mul(*n)
            .ok_or_else(|| err("source array extent"))?,
        _ if t.is_integer() || *t == Ty::Bool => 1,
        _ => return Err(err("source non-Copy shape")),
    };
    if n > 32 {
        return Err(err("source shape width"));
    }
    Ok(n)
}
pub(super) fn snapshot(frame: &CopyCallFrame<'_>, values: &[Option<Value>]) -> R<Vec<(i32, u64)>> {
    if values.len() != frame.source().locals.len() {
        return Err(err("source snapshot extent"));
    }
    let mut result = vec![];
    let mut first = 0;
    for (i, (l, v)) in frame.source().locals.iter().zip(values).enumerate() {
        let n = words(&l.ty)?;
        let bank = frame.local_bank(i)?;
        if bank.first() != first || bank.count() != n {
            return Err(err("source local nominal geometry"));
        }
        if let Some(v) = v {
            let bits = flat(&l.ty, v)?;
            if bits.len() != n {
                return Err(err("source snapshot width"));
            }
            for (j, w) in bits.into_iter().enumerate() {
                let slot = frame.local_word(i, j)?;
                if i64::from(slot.displacement()) != -8 * (first + j + 1) as i64 {
                    return Err(err("source local physical word"));
                }
                result.push((slot.displacement(), w));
            }
        }
        first += n;
    }
    Ok(result)
}
pub(super) fn slots(slots: &[StackSlot], bits: &[u64]) -> R<Vec<(i32, u64)>> {
    if slots.len() != bits.len() {
        return Err(err("actual stage/source word count"));
    }
    Ok(slots
        .iter()
        .zip(bits)
        .map(|(s, &v)| (s.displacement(), v))
        .collect())
}

//! Exact admitted closed type and literal shapes. Capacity bounds count
//! elements; leaf/cell accounting is mathematical, never a storage layout.
use super::*;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ElementShape {
    pub leaves: usize,
    pub cost: usize,
    pub cap: u64,
}

type R<T> = Result<T, Issue>;
pub(super) fn charge(work: &mut usize, n: usize) -> R<()> {
    *work = work.checked_sub(n).ok_or(Issue::Limit)?;
    Ok(())
}
fn scalar(ty: &Ty) -> bool {
    ty.is_integer() || *ty == Ty::Bool
}

/// Use the ordinary pure value shape gate before recursively inspecting
/// fields. The bounded nominal layout helpers validate all children even
/// for a zero-length array. Do not equate equal leaf counts with a type.
pub fn shape(ty: &Ty) -> R<ElementShape> {
    let leaves = match ty {
        t if scalar(t) => 1,
        Ty::Record { .. } => ty.record_layout().ok_or(Issue::InvalidShape)?.words,
        Ty::Array(elem, n) if scalar(elem) && *n <= MAX_LEAVES => *n,
        Ty::Array(..) => {
            ty.owned_record_array_layout()
                .ok_or(Issue::InvalidShape)?
                .words
        }
        _ => return Err(Issue::InvalidShape),
    };
    if leaves > MAX_LEAVES {
        return Err(Issue::InvalidShape);
    }
    let mut metadata = MAX_WORK;
    inspect_type(ty, &mut BTreeMap::new(), &mut metadata)?;
    // Bound fully expanded value trees separately from type metadata;
    // a leaf count alone does not count array/record nodes.
    value_nodes(ty)?;
    let cost = leaves.max(1);
    let cap = MAX_CAPACITY / (cost as u64);
    Ok(ElementShape { leaves, cost, cap })
}

/// Collect exact nominal identities from already shape-validated trees.
/// The caller uses a single map across the whole shape table.
pub(super) fn inspect_type<'a>(
    ty: &'a Ty,
    nominals: &mut BTreeMap<&'a str, &'a Ty>,
    work: &mut usize,
) -> R<()> {
    charge(work, 1)?;
    match ty {
        Ty::Record { name, fields } => {
            if name.len() > MAX_NAME_BYTES {
                return Err(Issue::Limit);
            }
            charge(work, name.len())?;
            if let Some(old) = nominals.insert(name, ty)
                && old != ty
            {
                return Err(Issue::NominalMismatch);
            }
            for (field, child) in fields {
                if field.len() > MAX_NAME_BYTES {
                    return Err(Issue::Limit);
                }
                charge(work, field.len())?;
                inspect_type(child, nominals, work)?;
            }
        }
        Ty::Array(elem, _) => inspect_type(elem, nominals, work)?,
        t if scalar(t) => (),
        _ => return Err(Issue::InvalidShape),
    }
    Ok(())
}
fn value_nodes(ty: &Ty) -> R<usize> {
    let children = match ty {
        Ty::Record { fields, .. } => fields.iter().try_fold(0usize, |sum, (_, ty)| {
            sum.checked_add(value_nodes(ty)?).ok_or(Issue::Limit)
        })?,
        Ty::Array(elem, n) => value_nodes(elem)?.checked_mul(*n).ok_or(Issue::Limit)?,
        t if scalar(t) => 0,
        _ => return Err(Issue::InvalidShape),
    };
    let nodes = children.checked_add(1).ok_or(Issue::Limit)?;
    if nodes > MAX_VALUE_NODES {
        return Err(Issue::Limit);
    }
    Ok(nodes)
}

/// Validate a complete logical copy value of the exact admitted T.
/// Numeric variant width, nominal name, array extent and all ordered
/// fields must match. No value can contain a reference or owner.
pub fn validate_value(ty: &Ty, value: &Value) -> R<()> {
    shape(ty)?;
    let mut work = MAX_VALUE_NODES;
    validate_checked_value(ty, value, &mut work)
}

pub(super) fn validate_checked_value(ty: &Ty, value: &Value, work: &mut usize) -> R<()> {
    charge(work, 1)?;
    match (ty, value) {
        (Ty::I8, Value::I8(_))
        | (Ty::I16, Value::I16(_))
        | (Ty::I32, Value::I32(_))
        | (Ty::I64, Value::I64(_))
        | (Ty::U8, Value::U8(_))
        | (Ty::U16, Value::U16(_))
        | (Ty::U32, Value::U32(_))
        | (Ty::U64, Value::U64(_))
        | (Ty::Bool, Value::Bool(_)) => Ok(()),
        (
            Ty::Record { name, fields },
            Value::Record {
                name: actual,
                fields: values,
            },
        ) if name == actual && fields.len() == values.len() => {
            for ((_, field), item) in fields.iter().zip(values) {
                validate_checked_value(field, item, work)?;
            }
            Ok(())
        }
        (Ty::Array(elem, n), Value::Array(items)) if *n == items.len() => {
            for item in items {
                validate_checked_value(elem, item, work)?;
            }
            Ok(())
        }
        _ => Err(Issue::InvalidValue),
    }
}

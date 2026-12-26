//! SAT does not by itself establish the existence of an executable witness.
//! Decode every typed parameter and replay it through the independent MIR model.
use rable_mir::{Function, MAX_SHARED_SLICE_LEN, Program, Ty};
use rable_semantics::{Outcome, Value, execute};
use std::collections::BTreeMap;

/// Replay admits only complete typed canonical inactive payloads. Deep arrays
/// and records are checked recursively; no hidden scalar slot or padding is
/// used as the value of an inactive field.
fn is_zero(ty: &Ty, value: &Value) -> bool {
    match (ty, value) {
        (Ty::I8, Value::I8(0))
        | (Ty::I16, Value::I16(0))
        | (Ty::I32, Value::I32(0))
        | (Ty::I64, Value::I64(0))
        | (Ty::U8, Value::U8(0))
        | (Ty::U16, Value::U16(0))
        | (Ty::U32, Value::U32(0))
        | (Ty::U64, Value::U64(0))
        | (Ty::Bool, Value::Bool(false)) => true,
        (Ty::Array(elem, n), Value::Array(values)) => {
            crate::calls::record_field_array(ty)
                && values.len() == *n
                && values.iter().all(|v| is_zero(elem, v))
        }
        (
            Ty::Record { name, .. },
            Value::Record {
                name: actual,
                fields: values,
            },
        ) => {
            name == actual
                && crate::calls::record_fields(ty).is_some_and(|fields| {
                    fields.len() == values.len()
                        && fields.iter().zip(values).all(|((_, t), v)| is_zero(t, v))
                })
        }
        (
            Ty::Sum { name, .. },
            Value::Sum {
                name: actual,
                variant,
                fields: values,
            },
        ) => {
            // decode has already checked every *inactive* field of this
            // inner sum. Its semantic value retains only the selected
            // fields. The all-zero representation must select tag zero, and
            // those selected fields must themselves be exact typed zeros.
            name == actual
                && crate::calls::sum_variants(ty)
                    .and_then(|v| v.first())
                    .is_some_and(|(first, fields)| {
                        variant == first
                            && fields.len() == values.len()
                            && fields.iter().zip(values).all(|(t, v)| is_zero(t, v))
                    })
        }
        _ => false,
    }
}
fn decode(ty: &Ty, name: &str, values: &BTreeMap<String, String>) -> Option<Value> {
    Some(match ty {
        Ty::Slice(_) => return None,
        Ty::I8 => Value::I8(values.get(name)?.parse().ok()?),
        Ty::I16 => Value::I16(values.get(name)?.parse().ok()?),
        Ty::I32 => Value::I32(values.get(name)?.parse().ok()?),
        Ty::I64 => Value::I64(values.get(name)?.parse().ok()?),
        Ty::U8 => Value::U8(values.get(name)?.parse().ok()?),
        Ty::U16 => Value::U16(values.get(name)?.parse().ok()?),
        Ty::U32 => Value::U32(values.get(name)?.parse().ok()?),
        Ty::U64 => Value::U64(values.get(name)?.parse().ok()?),
        Ty::Bool => Value::Bool(values.get(name)?.parse().ok()?),
        Ty::Unit => Value::Unit,
        Ty::Enum {
            name: nominal,
            variants,
        } => Value::Enum {
            name: nominal.clone(),
            variant: variants
                .get(values.get(name)?.parse::<usize>().ok()?)?
                .clone(),
        },
        Ty::Sum { name: nominal, .. } => {
            let variants = crate::calls::sum_variants(ty)?;
            let tag = values.get(name)?.parse::<usize>().ok()?;
            let (variant, _) = variants.get(tag)?;
            let mut active = vec![];
            for (index, (v, fields)) in variants.iter().enumerate() {
                for (field, t) in fields.iter().enumerate() {
                    let label = format!("{name}.{v}.{field}");
                    let value = decode(t, &label, values)?;
                    if index == tag {
                        active.push(value);
                    } else if !is_zero(t, &value) {
                        return None; // a noncanonical model is not a replay candidate
                    }
                }
            }
            Value::Sum {
                name: nominal.clone(),
                variant: variant.clone(),
                fields: active,
            }
        }
        Ty::Record {
            name: nominal,
            fields,
        } => {
            ty.record_layout()?;
            Value::Record {
                name: nominal.clone(),
                fields: fields
                    .iter()
                    .map(|(field, t)| decode(t, &format!("{name}.{field}"), values))
                    .collect::<Option<_>>()?,
            }
        }
        Ty::Ref { .. } if ty.borrowed_slice().is_some() => {
            let (elem, exclusive) = ty.borrowed_slice()?;
            let n = values.get(&format!("{name}.len"))?.parse::<usize>().ok()?;
            if n > MAX_SHARED_SLICE_LEN {
                return None;
            }
            let cells = (0..n)
                .map(|i| decode(elem, &format!("{name}[{i}]"), values))
                .collect::<Option<_>>()?;
            if exclusive {
                Value::ExclusiveSlice(cells)
            } else {
                Value::SharedSlice(cells)
            }
        }
        Ty::Ref { .. } => {
            let (elem, n, exclusive) = ty.borrowed_array()?;
            let cells = (0..n)
                .map(|i| decode(elem, &format!("{name}[{i}]"), values))
                .collect::<Option<_>>()?;
            if exclusive {
                Value::ExclusiveArray(cells)
            } else {
                Value::SharedArray(cells)
            }
        }
        Ty::Array(t, n) => Value::Array(
            (0..*n)
                .map(|j| decode(t, &format!("{name}[{j}]"), values))
                .collect::<Option<_>>()?,
        ),
    })
}

/// Render only source-observable inputs, after successful concrete replay.
/// Unused inactive slots are intentionally omitted from the diagnostic.
pub(super) fn display(f: &Function, model: &[(String, String)]) -> Option<Vec<(String, String)>> {
    fn show(
        ty: &Ty,
        name: &str,
        values: &BTreeMap<&str, &str>,
        out: &mut Vec<(String, String)>,
    ) -> Option<()> {
        match ty {
            Ty::Enum { variants, .. } => {
                let tag = values.get(name)?.parse::<usize>().ok()?;
                out.push((name.to_owned(), variants.get(tag)?.clone()));
            }
            Ty::Sum { variants, .. } => {
                let tag = values.get(name)?.parse::<usize>().ok()?;
                let (variant, fields) = variants.get(tag)?;
                out.push((name.to_owned(), variant.clone()));
                for (i, t) in fields.iter().enumerate() {
                    show(t, &format!("{name}.{variant}.{i}"), values, out)?;
                }
            }
            Ty::Record { fields, .. } => {
                ty.record_layout()?;
                for (field, t) in fields {
                    show(t, &format!("{name}.{field}"), values, out)?;
                }
            }
            Ty::Ref { .. } if ty.borrowed_slice().is_some() => {
                let (elem, _) = ty.borrowed_slice()?;
                let label = format!("{name}.len");
                let n = values.get(label.as_str())?.parse::<usize>().ok()?;
                if n > MAX_SHARED_SLICE_LEN {
                    return None;
                }
                out.push((label, n.to_string()));
                for i in 0..n {
                    show(elem, &format!("{name}[{i}]"), values, out)?;
                }
            }
            Ty::Ref { .. } => {
                let (elem, n, _) = ty.borrowed_array()?;
                for i in 0..n {
                    show(elem, &format!("{name}[{i}]"), values, out)?;
                }
            }
            Ty::Array(t, n) => {
                for i in 0..*n {
                    show(t, &format!("{name}[{i}]"), values, out)?;
                }
            }
            Ty::Unit => {}
            _ => out.push((name.to_owned(), values.get(name)?.to_string())),
        }
        Some(())
    }
    let values: BTreeMap<_, _> = model
        .iter()
        .map(|(n, v)| (n.as_str(), v.as_str()))
        .collect();
    if values.len() != model.len() {
        return None;
    }
    let mut out = vec![];
    for p in &f.params {
        let l = f.locals.get(*p)?;
        show(&l.ty, &l.name, &values, &mut out)?;
    }
    Some(out)
}

// Direct callee precondition failures include both caller statement location
// and callee name. Do not confuse an inner call's trap with a direct failure.
fn call_precondition_label(why: &str) -> Option<String> {
    let (site, rest) = why.split_once(" call ")?;
    let (callee, clause) = rest.split_once(" requires[")?;
    clause.strip_suffix(']')?.parse::<usize>().ok()?;
    let (bb, stmt) = site.strip_prefix("bb")?.split_once(':')?;
    let block = bb.parse::<usize>().ok()?;
    let stmt = stmt.parse::<usize>().ok()?;
    Some(format!(
        "call {callee} at block {block} statement {stmt}: precondition false"
    ))
}

/// For inductive countermodels the model may follow a different real path.
pub(super) fn unique_site(f: &Function, why: &str) -> bool {
    if call_precondition_label(why).is_some() {
        return true;
    }
    if !why.ends_with("definedness") && why.contains(" check #") {
        return true; // validate_cfg rejects duplicate IDs
    }
    why.starts_with("ensures[")
        && !why.ends_with("definedness")
        && f.ensures.len() == 1
        && f.blocks
            .iter()
            .filter(|b| matches!(b.terminator, rable_mir::Terminator::Return(_)))
            .count()
            == 1
}

pub(super) fn confirms(p: &Program, f: &Function, model: &[(String, String)], why: &str) -> bool {
    let values: BTreeMap<_, _> = model.iter().cloned().collect();
    if values.len() != model.len() {
        return false;
    }
    let Some(args) = f
        .params
        .iter()
        .map(|p| {
            let l = f.locals.get(*p)?;
            decode(&l.ty, &l.name, &values)
        })
        .collect::<Option<Vec<_>>>()
    else {
        return false;
    };
    let Outcome::Trapped(reason) = execute(p, &f.name, &args, 200_000) else {
        return false;
    };
    if let Some(label) = call_precondition_label(why) {
        return reason == label;
    }
    if why.ends_with("expression definedness") {
        return matches!(
            reason.as_str(),
            "index out of range"
                | "index out of bounds"
                | "division by zero"
                | "signed division overflow"
                | "cast target out of range"
                | "sum payload variant mismatch"
                | "slice index out of bounds"
                | "shared slice index out of bounds"
                | "shared slice borrow extent out of bounds"
                | "shared slice length exceeds cap"
                | "shared subslice extent out of bounds"
                | "shared subslice length exceeds cap"
                | "exclusive slice index out of bounds"
                | "exclusive slice borrow extent out of bounds"
                | "exclusive slice length exceeds cap"
                | "bitwise operand out of range"
                | "shift count out of range"
                | "expression type mismatch or machine integer overflow"
        );
    }
    if why.contains(" check #") {
        // IDs are unique in the function; both kind and ID must agree.
        return why
            .split_once(' ')
            .is_some_and(|(_, ch)| format!("{} false", ch.to_lowercase()) == reason);
    }
    if why.starts_with("ensures[") {
        return reason == "postcondition false";
    }
    if why.ends_with(" initialization") || why.ends_with(" preservation") {
        return reason == "loop invariant false";
    }
    if why.ends_with(" claimed unreachable") {
        return reason == "unreachable executed";
    }
    if why.ends_with(" store bounds") {
        return reason == "index out of bounds"
            || reason == "index out of range"
            || reason == "exclusive slice index out of bounds"
            || reason == "record array field index out of bounds";
    }
    false
}

#[cfg(test)]
mod nested_sum_witness_tests {
    use super::*;

    fn inner() -> Ty {
        Ty::Sum {
            name: "Inner".into(),
            variants: vec![
                ("Zero".into(), vec![Ty::U16]),
                ("Data".into(), vec![Ty::I8, Ty::Bool]),
            ],
        }
    }

    fn outer() -> Ty {
        Ty::Sum {
            name: "Outer".into(),
            variants: vec![("Ok".into(), vec![inner()]), ("Err".into(), vec![Ty::U8])],
        }
    }

    fn model(outer_tag: &str, inner_tag: &str) -> BTreeMap<String, String> {
        [
            ("r", outer_tag),
            ("r.Ok.0", inner_tag),
            ("r.Ok.0.Zero.0", "0"),
            ("r.Ok.0.Data.0", "0"),
            ("r.Ok.0.Data.1", "false"),
            ("r.Err.0", "0"),
        ]
        .into_iter()
        .map(|(k, v)| (k.into(), v.into()))
        .collect()
    }

    #[test]
    fn inactive_nested_sum_requires_zero_tag_and_every_typed_word() {
        let ty = outer();
        let zero = model("1", "0");
        assert_eq!(
            decode(&ty, "r", &zero),
            Some(Value::Sum {
                name: "Outer".into(),
                variant: "Err".into(),
                fields: vec![Value::U8(0)],
            })
        );
        // A valid but nonzero inner tag is not a zeroed inactive field.
        // The first variant has a real active field, so it too must be zero.
        for (field, wrong) in [
            ("r.Ok.0", "1"),
            ("r.Ok.0", "2"),
            ("r.Ok.0", "-1"),
            ("r.Ok.0.Zero.0", "1"),
            ("r.Ok.0.Data.0", "-1"),
            ("r.Ok.0.Data.1", "true"),
        ] {
            let mut bad = zero.clone();
            bad.insert(field.into(), wrong.into());
            assert!(decode(&ty, "r", &bad).is_none(), "{field}={wrong}");
        }
        let mut missing = zero;
        missing.remove("r.Ok.0.Data.1");
        assert!(decode(&ty, "r", &missing).is_none());
    }

    #[test]
    fn active_nested_sum_checks_exact_payload_and_inner_inactive_fields() {
        let ty = outer();
        let mut good = model("0", "1");
        good.insert("r.Ok.0.Data.0".into(), "-3".into());
        good.insert("r.Ok.0.Data.1".into(), "true".into());
        assert_eq!(
            decode(&ty, "r", &good),
            Some(Value::Sum {
                name: "Outer".into(),
                variant: "Ok".into(),
                fields: vec![Value::Sum {
                    name: "Inner".into(),
                    variant: "Data".into(),
                    fields: vec![Value::I8(-3), Value::Bool(true)],
                }],
            })
        );
        for (field, wrong) in [
            ("r.Ok.0", "9"),
            ("r.Ok.0.Zero.0", "1"),
            ("r.Ok.0.Data.0", "128"),
            ("r.Ok.0.Data.1", "2"),
            ("r.Err.0", "1"),
        ] {
            let mut bad = good.clone();
            bad.insert(field.into(), wrong.into());
            assert!(decode(&ty, "r", &bad).is_none(), "{field}={wrong}");
        }
    }

    #[test]
    fn typed_zero_rejects_wrong_nominal_type_and_first_variant_shape() {
        let ty = inner();
        let zero = Value::Sum {
            name: "Inner".into(),
            variant: "Zero".into(),
            fields: vec![Value::U16(0)],
        };
        assert!(is_zero(&ty, &zero));
        for other in [
            Value::Sum {
                name: "Alien".into(),
                variant: "Zero".into(),
                fields: vec![Value::U16(0)],
            },
            Value::Sum {
                name: "Inner".into(),
                variant: "Zero".into(),
                fields: vec![],
            },
            Value::Sum {
                name: "Inner".into(),
                variant: "Zero".into(),
                fields: vec![Value::I16(0)],
            },
            Value::Sum {
                name: "Inner".into(),
                variant: "Data".into(),
                fields: vec![Value::I8(0), Value::Bool(false)],
            },
        ] {
            assert!(!is_zero(&ty, &other));
        }
    }
}

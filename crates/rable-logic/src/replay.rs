//! SAT does not by itself establish the existence of an executable witness.
//! Decode every typed parameter and replay it through the independent MIR model.
use rable_mir::{Function, Program, Ty};
use rable_semantics::{Outcome, Value, execute};
use std::collections::BTreeMap;

fn decode(ty: &Ty, name: &str, values: &BTreeMap<String, String>) -> Option<Value> {
    Some(match ty {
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
        Ty::Record {
            name: nominal,
            fields,
        } => Value::Record {
            name: nominal.clone(),
            fields: fields
                .iter()
                .map(|(field, t)| decode(t, &format!("{name}.{field}"), values))
                .collect::<Option<_>>()?,
        },
        Ty::Array(t, n) => Value::Array(
            (0..*n)
                .map(|j| decode(t, &format!("{name}[{j}]"), values))
                .collect::<Option<_>>()?,
        ),
        _ => return None,
    })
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
        return reason == "index out of bounds" || reason == "index out of range";
    }
    false
}

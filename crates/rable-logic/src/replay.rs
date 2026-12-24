//! SAT does not by itself establish the existence of an executable witness.
//! Decode every typed parameter and replay it through the independent MIR model.
use rable_mir::{Function, Program, Ty};
use rable_semantics::{Outcome, Value, execute};
use std::collections::BTreeMap;

fn decode(ty: &Ty, name: &str, values: &BTreeMap<String, String>) -> Option<Value> {
    Some(match ty {
        Ty::I64 => Value::I64(values.get(name)?.parse().ok()?),
        Ty::U64 => Value::U64(values.get(name)?.parse().ok()?),
        Ty::Bool => Value::Bool(values.get(name)?.parse().ok()?),
        Ty::Unit => Value::Unit,
        Ty::Array(t, n) => Value::Array(
            (0..*n)
                .map(|j| decode(t, &format!("{name}[{j}]"), values))
                .collect::<Option<_>>()?,
        ),
        _ => return None,
    })
}

/// For inductive countermodels the model may follow a different real path.
pub(super) fn unique_site(f: &Function, why: &str) -> bool {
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

pub(super) fn confirms(f: &Function, model: &[(String, String)], why: &str) -> bool {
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
    let p = Program {
        functions: vec![f.clone()],
    };
    let Outcome::Trapped(reason) = execute(&p, &f.name, &args, 200_000) else {
        return false;
    };
    if why.ends_with("expression definedness") {
        return matches!(
            reason.as_str(),
            "index out of range"
                | "index out of bounds"
                | "division by zero"
                | "signed division overflow"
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

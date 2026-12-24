//! Entry-point policy for freestanding objects.
use crate::{ExprKind, Function, Program, Ty};

/// Select the closed, explicitly verified total freestanding entry.
///
/// This checks the external ABI boundary, not the proof obligations of the
/// function. Object emission must independently require an admitted
/// `VerifiedProgram` and preserve its proof gates.
pub fn freestanding_entry<'a>(program: &'a Program, name: &str) -> Result<&'a Function, String> {
    let mut chars = name.bytes();
    if !chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        || !chars.all(|c| c.is_ascii_alphanumeric() || c == b'_')
        || rable_syntax::parse(&format!("fn {name}() {{}}")).is_err()
    {
        return Err("freestanding entry name must be a valid source identifier".into());
    }
    // The ASCII check precludes syntax injection. Reuse the syntax parser
    // for keyword and reserved-prefix policy so this boundary cannot drift.
    let mut candidates = program.functions.iter().filter(|f| f.name == name);
    let entry = candidates
        .next()
        .ok_or("missing freestanding entry function")?;
    if candidates.next().is_some() {
        return Err("freestanding entry function must be unique".into());
    }
    if !entry.total || !entry.verified {
        return Err("freestanding entry requires explicit #[total] and #[verified]".into());
    }
    if !entry.params.is_empty() {
        return Err("freestanding entry must be parameterless".into());
    }
    if !(entry.ret.is_integer() || matches!(entry.ret, Ty::Bool | Ty::Unit)) {
        return Err(
            "unsupported freestanding entry result type; expected scalar integer, bool or unit"
                .into(),
        );
    }
    if !entry
        .requires
        .iter()
        .all(|p| p.ty == Ty::Bool && p.kind == ExprKind::Bool(true))
    {
        // Unlike a helper invocation, external callers have no Rable
        // contract-discharge machinery. Even a seemingly harmless nonliteral
        // precondition is outside this deliberately closed boundary.
        return Err("freestanding entry requires empty or literal-true preconditions".into());
    }
    if entry.entry >= entry.blocks.len() {
        return Err("freestanding entry has an invalid initial block".into());
    }
    Ok(entry)
}

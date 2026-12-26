//! Named proof modules elaborate into the explicit dependent kernel.
//! All definitions are checked before being made available to subsequent declarations.
mod elaborate;
mod module;
mod parse;

pub use module::{CheckedDeclaration, CheckedModule, check_module, check_module_with_libraries};
pub(crate) use module::{MAX_LIBRARIES, MAX_SOURCE_BYTES};
pub(crate) use parse::{Node, NodeKind, parse_module_tree};

use crate::kernel::Term;
use std::collections::BTreeMap;

pub(crate) type Globals = BTreeMap<String, Term>;

pub(crate) fn valid_name(name: &str) -> bool {
    let mut chars = name.bytes();
    name.len() <= 128
        && chars
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'-')
        && !matches!(
            name,
            "var"
                | "module"
                | "def"
                | "theorem"
                | "nat"
                | "Nat"
                | "zero"
                | "bool"
                | "Bool"
                | "false"
                | "true"
                | "unit"
                | "Unit"
                | "star"
                | "empty"
                | "Empty"
                | "bool-elim"
                | "unit-elim"
                | "empty-elim"
                | "sort"
                | "pi"
                | "lam"
                | "app"
                | "sigma"
                | "pair"
                | "fst"
                | "snd"
                | "succ"
                | "nat-elim"
                | "eq"
                | "refl"
                | "transport"
        )
}

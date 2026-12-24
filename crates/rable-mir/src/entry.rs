//! Entry-point policy for freestanding objects.
use crate::{Function, Program};

/// Select a closed, explicitly verified total freestanding entry.
pub fn freestanding_entry<'a>(_program: &'a Program, _name: &str) -> Result<&'a Function, String> {
    Err("freestanding entry selection not implemented".into())
}

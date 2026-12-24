//! Native Cranelift backend. Worker 4 owns this crate.
use std::path::Path;
pub fn emit_elf(_program: &rable_logic::VerifiedProgram, _output: &Path) -> Result<(), String> {
    Err("native code generation not implemented".into())
}

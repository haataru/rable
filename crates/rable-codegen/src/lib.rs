//! Native emitter for verified, closed Rable programs.
//!
//! The only process entry is a parameterless `main`; no MIR functions are
//! callable from outside the image. See the crate README for the observable ABI.
mod lower;

use cranelift_codegen::{ir, isa, settings};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use rable_logic::VerifiedProgram;
use rable_mir::{ExprKind, Function, Program, Ty};
use std::fs;
use std::path::Path;
use std::process::Command;

const START: &str = r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    call rable_main
    mov %rax,%rdi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#;

/// Lower admitted MIR, assemble the fixed Linux entry stub and atomically
/// install a static x86-64 ELF at `output`. Failure leaves the previous file
/// untouched. No source text is interpolated into commands or assembler.
pub fn emit_elf(program: &VerifiedProgram, output: &Path) -> Result<(), String> {
    let main = entry(program.program())?;
    let object = object(main, |id| program.check_proved(&main.name, id))?;
    link(&object, output)
}

fn entry(program: &Program) -> Result<&Function, String> {
    let mut mains = program.functions.iter().filter(|f| f.name == "main");
    let main = mains.next().ok_or("missing main function")?;
    if mains.next().is_some() || !main.params.is_empty() {
        return Err("native entry requires exactly one parameterless main".into());
    }
    if !matches!(main.ret, Ty::Unit | Ty::Bool | Ty::I64 | Ty::U64) {
        return Err("unsupported native entry result type".into());
    }
    // A verified body is conditional on its contract. There is no caller to
    // discharge entry preconditions in a standalone image.
    if !main
        .requires
        .iter()
        .all(|p| p.ty == Ty::Bool && p.kind == ExprKind::Bool(true))
    {
        return Err("native main requires an empty or literal-true precondition".into());
    }
    Ok(main)
}

fn object(f: &Function, proved: impl Fn(u32) -> bool) -> Result<Vec<u8>, String> {
    let flags = settings::Flags::new(settings::builder());
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(flags)
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable", default_libcall_names()).map_err(|e| e.to_string())?,
    );
    let mut sig = module.make_signature();
    sig.returns.push(ir::AbiParam::new(ir::types::I64));
    let id = module
        .declare_function("rable_main", Linkage::Export, &sig)
        .map_err(|e| e.to_string())?;
    let mut context = module.make_context();
    context.func = ir::Function::with_name_signature(ir::UserFuncName::user(0, id.as_u32()), sig);
    let mut fctx = FunctionBuilderContext::new();
    lower::function(
        FunctionBuilder::new(&mut context.func, &mut fctx),
        f,
        proved,
    )?;
    context
        .verify(module.isa())
        .map_err(|e| format!("invalid Cranelift IR: {e}"))?;
    module
        .define_function(id, &mut context)
        .map_err(|e| format!("compiling main: {e}"))?;
    module
        .finish()
        .emit()
        .map_err(|e| format!("writing object: {e}"))
}

fn run(cmd: &mut Command) -> Result<(), String> {
    let child = cmd
        .output()
        .map_err(|e| format!("starting {:?}: {e}", cmd.get_program()))?;
    if !child.status.success() {
        return Err(format!(
            "{:?}: {}: {}",
            cmd.get_program(),
            child.status,
            String::from_utf8_lossy(&child.stderr)
        ));
    }
    Ok(())
}

fn link(object: &[u8], output: &Path) -> Result<(), String> {
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let tmp = tempfile::Builder::new()
        .prefix(".rable-")
        .tempdir_in(parent)
        .map_err(|e| format!("creating temporary directory: {e}"))?;
    fs::write(tmp.path().join("start.s"), START).map_err(|e| e.to_string())?;
    fs::write(tmp.path().join("main.o"), object).map_err(|e| e.to_string())?;
    run(Command::new("as")
        .current_dir(tmp.path())
        .args(["--64", "-o", "start.o", "start.s"]))?;
    run(Command::new("ld").current_dir(tmp.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "--build-id=none",
        "-e",
        "_start",
        "-o",
        "out",
        "start.o",
        "main.o",
    ]))?;
    fs::rename(tmp.path().join("out"), output)
        .map_err(|e| format!("installing {}: {e}", output.display()))
}

#[cfg(test)]
mod tests;

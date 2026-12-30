//! Backend-neutral fixed startup object and static external linker integration.
//! The caller is responsible for admitting the exact proof-bound objects and
//! controlling the destination; this module does not select a backend, launch
//! the generated ELF, or grant additional publication or proof authority.
use std::{fs, path::Path, process::Command};

pub(super) const START: &str = r#"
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

pub(super) fn run(cmd: &mut Command) -> Result<(), String> {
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

#[cfg(any(test, feature = "legacy-cranelift"))]
pub(super) fn link(object: &[u8], output: &Path) -> Result<(), String> {
    link_parts(object, None, None, output)
}

#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-stream-report-model",
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-typed-vector-model",
    feature = "own-o0-legacy-map-model",
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-typed-heap-set-model"
))]
pub(super) fn link_parts(
    object: &[u8],
    runtime: Option<&[u8]>,
    io_runtime: Option<&[u8]>,
    output: &Path,
) -> Result<(), String> {
    link_parts_with_helper(object, runtime, io_runtime, None, output)
}

#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-line-model",
    feature = "own-o0-scalar-stream-model",
    feature = "own-o0-stream-report-model",
    feature = "own-o0-file-buffer-model",
    feature = "own-o0-typed-vector-model",
    feature = "own-o0-legacy-map-model",
    feature = "own-o0-typed-heap-map-model",
    feature = "own-o0-typed-heap-set-model"
))]
pub(super) fn link_parts_with_helper(
    object: &[u8],
    runtime: Option<&[u8]>,
    io_runtime: Option<&[u8]>,
    pure_byte_helper: Option<&[u8]>,
    output: &Path,
) -> Result<(), String> {
    if pure_byte_helper.is_some() && (runtime.is_some() || io_runtime.is_none()) {
        return Err("pure byte helper linkage requires only the fixed stdio runtime".into());
    }
    link_parts_inner(object, runtime, io_runtime, pure_byte_helper, output)
}

// Separate private checked composite linkage. Its caller and pure scalar
// companion are independently bound to one exact composed proof, and its
// runtime is the existing fixed read-only file/buffer object. Do not relax
// the stdio helper guard or expose a general mixed-runtime entry point.
#[cfg(all(
    any(test, feature = "legacy-cranelift", feature = "own-o0-prefix-model"),
    target_os = "linux",
    target_arch = "x86_64"
))]
pub(super) fn link_file_prefix_parts(
    object: &[u8],
    file_runtime: &[u8],
    prefix_helper: &[u8],
    output: &Path,
) -> Result<(), String> {
    link_parts_inner(
        object,
        Some(file_runtime),
        None,
        Some(prefix_helper),
        output,
    )
}

pub(super) fn link_parts_inner(
    object: &[u8],
    runtime: Option<&[u8]>,
    io_runtime: Option<&[u8]>,
    pure_byte_helper: Option<&[u8]>,
    output: &Path,
) -> Result<(), String> {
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
    let mut linker = Command::new("ld");
    linker.current_dir(tmp.path()).args([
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
    ]);
    if let Some(runtime) = runtime {
        fs::write(tmp.path().join("runtime.o"), runtime).map_err(|e| e.to_string())?;
        linker.arg("runtime.o");
    }
    if let Some(io_runtime) = io_runtime {
        fs::write(tmp.path().join("io.o"), io_runtime).map_err(|e| e.to_string())?;
        linker.arg("io.o");
    }
    if let Some(helper) = pure_byte_helper {
        fs::write(tmp.path().join("pure-byte-helper.o"), helper).map_err(|e| e.to_string())?;
        linker.arg("pure-byte-helper.o");
    }
    run(&mut linker)?;
    fs::rename(tmp.path().join("out"), output)
        .map_err(|e| format!("installing {}: {e}", output.display()))
}

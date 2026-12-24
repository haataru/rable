//! Trusted local fixtures for the opt-in byte-buffer machine profile.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_x86_model::{model_linux_byte_buffer_elf, model_linux_elf};
use std::path::{Path, PathBuf};
use std::process::Command;

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!("rable-x86-fixture-{}", std::process::id()));
        std::fs::create_dir(&path).unwrap();
        Self(path)
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn command(program: &str, args: &[&str], cwd: &Path) {
    let output = Command::new(program)
        .args(args)
        .current_dir(cwd)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{program} {args:?}: {}\n{}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
#[ignore = "trusted native fixture requires Rust, C compiler and binutils"]
fn actual_byte_buffer_runtime() {
    let native =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../rable/compiler/rable-runtime/native");
    let tmp = Scratch::new();
    let dir = &tmp.0;
    command(
        "rustc",
        &[
            "--edition",
            "2024",
            "--crate-type",
            "lib",
            "--emit=obj",
            "-C",
            "opt-level=2",
            "-C",
            "panic=abort",
            "-C",
            "relocation-model=static",
            "-D",
            "warnings",
            native.join("linux-buffer.rs").to_str().unwrap(),
            "-o",
            "runtime.o",
        ],
        dir,
    );
    command(
        "as",
        &[
            "--64",
            "-o",
            "start.o",
            native.join("linux-buffer-test-start.S").to_str().unwrap(),
        ],
        dir,
    );
    for (mode, allow) in [("regular", 1024 * 1024), ("denied", 1)] {
        let mut flags = vec![
            "-std=c11",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-ffreestanding",
            "-fno-builtin",
            "-fno-stack-protector",
            "-fno-pie",
            "-I",
            native.to_str().unwrap(),
        ];
        if mode == "denied" {
            flags.push("-DTEST_ALLOCATION_DENIAL");
        }
        let source = native.join("linux-buffer-test.c");
        flags.extend(["-c", source.to_str().unwrap(), "-o", "test.o"]);
        command("cc", &flags, dir);
        command(
            "ld",
            &["-static", "-o", mode, "start.o", "test.o", "runtime.o"],
            dir,
        );
        let elf = std::fs::read(dir.join(mode)).unwrap();
        assert!(model_linux_elf(&elf, 100_000).is_err());
        let observation = model_linux_byte_buffer_elf(&elf, 100_000, allow).unwrap();
        assert_eq!(observation.exit_arg, 0, "{mode}");
        println!("{mode}: {observation:?}");
        // Run only the locally compiled trusted runtime fixtures above.
        if mode == "regular" {
            command("./regular", &[], dir);
        } else {
            command("bash", &["-c", "ulimit -v 512; exec ./denied"], dir);
        }
    }
}

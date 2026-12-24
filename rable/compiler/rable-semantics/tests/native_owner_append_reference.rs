//! Direct trusted bulk-runtime comparison; separate from source admission.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_semantics::byte_vec::{ByteFrame, ReserveOutcome, Value, VecOp};
use rable_semantics::memory_model::{Cell, Place};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        let path =
            std::env::temp_dir().join(format!("rable-append-reference-{}", std::process::id()));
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
#[ignore = "trusted local native fixture requires Rust, C compiler and binutils"]
fn native_owner_append_matches_reference() {
    let mut cases = Vec::new();
    for dcap in 0..=4u64 {
        for dlen in 0..=dcap {
            for scap in 0..=4u64 {
                for slen in 0..=scap {
                    let a = Place(0);
                    let b = Place(1);
                    let mut frame = ByteFrame::new(&[a, b]).unwrap();
                    for (p, cap, len, base) in [(a, dcap, dlen, 10), (b, scap, slen, 200)] {
                        frame.step(VecOp::Empty(p)).unwrap();
                        frame
                            .step(VecOp::ReserveTo(p, cap, ReserveOutcome::Available))
                            .unwrap();
                        for i in 0..len {
                            frame.step(VecOp::Push(p, base + i as u8)).unwrap();
                        }
                    }
                    assert_eq!(
                        frame.step(VecOp::AppendOwner(a, b, ReserveOutcome::Available)),
                        Ok(Value::Bool(true))
                    );
                    let observed = frame.observe(a).unwrap();
                    let mut bytes = [0u8; 8];
                    for (i, c) in observed.initialized.iter().enumerate() {
                        let Cell::Byte(byte) = c else { unreachable!() };
                        bytes[i] = *byte;
                    }
                    let mut line = String::new();
                    write!(
                        line,
                        "{{{dcap},{dlen},{scap},{slen},{},{},{{",
                        observed.capacity,
                        observed.initialized.len()
                    )
                    .unwrap();
                    for byte in bytes {
                        write!(line, "{byte},").unwrap();
                    }
                    line.push_str("}},\n");
                    cases.push(line);
                }
            }
        }
    }
    let dir = Scratch::new();
    let native = Path::new(env!("CARGO_MANIFEST_DIR")).join("../rable-runtime/native");
    std::fs::write(dir.0.join("driver.c"),r#"
#include "linux-buffer.h"
long rable_buffer_append_from(unsigned long,unsigned long,unsigned long,unsigned long);
struct sample { unsigned long dcap,dlen,scap,slen,cap,len; unsigned char bytes[8]; };
static const struct sample cases[]={
#include "cases.inc"
};
int test_buffer(void) {
    for(unsigned long j=0;j<sizeof cases/sizeof *cases;++j) {
        const struct sample *c=&cases[j];
        long a=rable_buffer_new(c->dcap), b=rable_buffer_new(c->scap);
        if(a<=0||b<=0||a==b) return 1;
        for(unsigned long i=0;i<c->dlen;++i)
            if(rable_buffer_push((unsigned long)a,10+i)!=0) return 2;
        for(unsigned long i=0;i<c->slen;++i)
            if(rable_buffer_push((unsigned long)b,200+i)!=0) return 3;
        if(rable_buffer_append_from((unsigned long)a,(unsigned long)b,0,c->slen)!=0) return 4;
        if(rable_buffer_len((unsigned long)a)!=(long)c->len||rable_buffer_cap((unsigned long)a)!=(long)c->cap) return 5;
        if(rable_buffer_len((unsigned long)b)!=(long)c->slen||rable_buffer_cap((unsigned long)b)!=(long)c->scap) return 6;
        for(unsigned long i=0;i<c->len;++i)
            if(rable_buffer_read((unsigned long)a,i)!=c->bytes[i]) return 7;
        for(unsigned long i=0;i<c->slen;++i)
            if(rable_buffer_read((unsigned long)b,i)!=(long)(200+i)) return 8;
        if(rable_buffer_read((unsigned long)a,c->len)!=RB_UNINITIALIZED||rable_buffer_read((unsigned long)b,c->slen)!=RB_UNINITIALIZED) return 9;
        if(rable_buffer_release((unsigned long)a)!=0||rable_buffer_release((unsigned long)b)!=0) return 10;
    }
    return 0;
}
"#).unwrap();
    command(
        "rustc",
        &[
            "--edition",
            "2024",
            "--target",
            "x86_64-unknown-linux-gnu",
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
            "--cfg",
            "rable_buffer_bulk",
            native.join("linux-buffer.rs").to_str().unwrap(),
            "-o",
            "runtime.o",
        ],
        &dir.0,
    );
    command(
        "as",
        &[
            "--64",
            "-o",
            "start.o",
            native.join("linux-buffer-test-start.S").to_str().unwrap(),
        ],
        &dir.0,
    );
    // Each case uses at most three mappings; a shard stays under the model's
    // fixed 512-attempt budget. No model budget or native limit is changed.
    for shard in cases.chunks(64) {
        std::fs::write(dir.0.join("cases.inc"), shard.concat()).unwrap();
        command(
            "cc",
            &[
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
                "-c",
                "driver.c",
                "-o",
                "driver.o",
            ],
            &dir.0,
        );
        command(
            "ld",
            &[
                "-static",
                "-o",
                "append_native",
                "start.o",
                "driver.o",
                "runtime.o",
            ],
            &dir.0,
        );
        command("./append_native", &[], &dir.0);
        let elf = std::fs::read(dir.0.join("append_native")).unwrap();
        let observed =
            rable_x86_model::model_linux_byte_buffer_elf(&elf, 5_000_000, 1024 * 1024).unwrap();
        assert_eq!(observed.exit_arg, 0);
        println!(
            "{} cases decoded in {} instructions",
            shard.len(),
            observed.instructions
        );
    }
    println!(
        "{} whole-prefix native and decoded append cases matched",
        cases.len()
    );
}

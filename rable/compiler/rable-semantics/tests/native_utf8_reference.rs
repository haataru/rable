//! Explicit trusted native UTF-8 comparison; no source admission claim.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_semantics::byte_vec::{ByteVec, ReserveOutcome, Value, VecOp};
use rable_semantics::memory_model::Place;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        let path =
            std::env::temp_dir().join(format!("rable-utf8-reference-{}", std::process::id()));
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
fn expected(bytes: &[u8]) -> bool {
    let p = Place(0);
    let mut v = ByteVec::new(p);
    v.step(VecOp::Empty(p)).unwrap();
    v.step(VecOp::ReserveTo(
        p,
        bytes.len() as u64 + 17,
        ReserveOutcome::Available,
    ))
    .unwrap();
    for &byte in bytes {
        v.step(VecOp::Push(p, byte)).unwrap();
    }
    let Value::Bool(valid) = v.step(VecOp::Utf8Valid(p)).unwrap() else {
        panic!("expected Bool")
    };
    valid
}

#[test]
#[ignore = "trusted local native fixture requires Rust, C compiler and binutils"]
fn native_utf8_basic_boundaries_against_reference() {
    // The test corpus is assembled by the independently validated reference,
    // including the boundary neighborhood of every multibyte lead/range.
    let mut cases: Vec<Vec<u8>> = vec![vec![]];
    let edges = [
        0, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc1, 0xc2, 0xdf, 0xe0, 0xed, 0xee,
        0xef, 0xf0, 0xf4, 0xf5, 0xff,
    ];
    for lead in [0xc0, 0xc2, 0xdf, 0xe0, 0xed, 0xee, 0xf0, 0xf4, 0xf5] {
        for second in edges {
            cases.push(vec![lead, second]);
            cases.push(vec![lead, second, 0x80]);
            cases.push(vec![lead, second, 0x80, 0xbf]);
        }
    }
    for byte in 0..=u8::MAX {
        cases.push(vec![byte]);
    }
    // Mapping model caps attempts at 512, so partition a smaller decoded
    // case set separately. The actual native harness covers every case.
    let dir = Scratch::new();
    let native = Path::new(env!("CARGO_MANIFEST_DIR")).join("../rable-runtime/native");
    fn table(cases: &[Vec<u8>]) -> String {
        let mut table = String::new();
        for bytes in cases {
            let mut data = [0u8; 4];
            data[..bytes.len()].copy_from_slice(bytes);
            writeln!(
                table,
                "{{ {}, {}, {{ {},{},{},{} }} }},",
                bytes.len(),
                u8::from(expected(bytes)),
                data[0],
                data[1],
                data[2],
                data[3]
            )
            .unwrap();
        }
        table
    }
    std::fs::write(
        dir.0.join("driver.c"),
        r#"
#include "linux-buffer.h"
long rable_buffer_utf8_valid(unsigned long);
struct sample { unsigned long len; long valid; unsigned char data[4]; };
static const struct sample cases[]={
#include "cases.inc"
};
int test_buffer(void) {
    for (unsigned long j=0;j<sizeof cases/sizeof *cases;++j) {
        const struct sample *c=&cases[j];
        long id=rable_buffer_new(c->len+17);
        if(id<=0) return 1;
        for(unsigned long i=0;i<c->len;++i)
            if(rable_buffer_push((unsigned long)id,c->data[i])!=0) return 2;
        if(rable_buffer_utf8_valid((unsigned long)id)!=c->valid) return 3;
        if(rable_buffer_len((unsigned long)id)!=(long)c->len) return 4;
        if(rable_buffer_cap((unsigned long)id)!=(long)c->len+17) return 5;
        for(unsigned long i=0;i<c->len;++i)
            if(rable_buffer_read((unsigned long)id,i)!=c->data[i]) return 6;
        if(rable_buffer_read((unsigned long)id,c->len)!=RB_UNINITIALIZED) return 7;
        if(rable_buffer_release((unsigned long)id)!=0) return 8;
    }
    return 0;
}
"#,
    )
    .unwrap();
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
            "rable_buffer_utf8",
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
    for shard in cases.chunks(400) {
        std::fs::write(dir.0.join("cases.inc"), table(shard)).unwrap();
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
                "utf8_native",
                "start.o",
                "driver.o",
                "runtime.o",
            ],
            &dir.0,
        );
        command("./utf8_native", &[], &dir.0);
        let elf = std::fs::read(dir.0.join("utf8_native")).unwrap();
        let decoded =
            rable_x86_model::model_linux_byte_buffer_elf(&elf, 5_000_000, 1024 * 1024).unwrap();
        assert_eq!(decoded.exit_arg, 0);
        println!(
            "{} decoded native UTF-8 cases; {} instructions",
            shard.len(),
            decoded.instructions
        );
    }
    println!(
        "{} native UTF-8 boundary cases matched the reference",
        cases.len()
    );
}

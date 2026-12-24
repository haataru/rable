#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_codegen::{build_scalar_object, emit_freestanding_object};
use rable_mir::Program;
use std::{fs, path::Path, process::Command};

fn parsed(source: &str) -> Program {
    rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap()
}
fn run(cmd: &mut Command) -> String {
    let output = cmd.output().unwrap();
    assert!(
        output.status.success(),
        "{cmd:?} returned {:?}: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}
fn emit(p: &Program, dir: &Path) {
    let report = rable_logic::verify(p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    build_scalar_object(&sealed, "selected", &dir.join("entry.o")).unwrap();
    let exports =
        run(Command::new("nm")
            .current_dir(dir)
            .args(["-g", "--defined-only", "entry.o"]));
    assert_eq!(exports.lines().count(), 1, "{exports}");
    assert!(exports.ends_with(" T rable_entry_scalar\n"));
    assert!(run(Command::new("nm").current_dir(dir).args(["-u", "entry.o"])).is_empty());
    let header = run(Command::new("readelf")
        .current_dir(dir)
        .args(["-W", "-h", "entry.o"]));
    assert!(header.contains("ELF64") && header.contains("REL (Relocatable file)"));
}

fn c_host(p: &Program, dir: &Path, arity: usize, cases: &[(Vec<u64>, u64, u64)]) {
    let args = if arity == 0 {
        "void".to_string()
    } else {
        vec!["uint64_t"; arity].join(",")
    };
    let mut source = format!(
        r#"
#include <stdint.h>
typedef struct {{uint64_t status;uint64_t value;}} Result;
_Static_assert(sizeof(Result)==16,"unexpected Result size");
extern Result rable_entry_scalar({args});
int main(void) {{
"#
    );
    for (index, (words, status, value)) in cases.iter().enumerate() {
        let model = rable_semantics::execute_scalar_entry(p, "selected", words, 100000).unwrap();
        assert_eq!(
            (model.status, model.value),
            (*status, *value),
            "model disagreed for words {words:?}"
        );

        let words = words
            .iter()
            .map(|w| format!("UINT64_C({w})"))
            .collect::<Vec<_>>()
            .join(",");
        source.push_str(&format!("  {{ Result r=rable_entry_scalar({words}); if(r.status!=UINT64_C({status}) || r.value!=UINT64_C({value})) return {}; }}\n",index+1));
    }
    source.push_str("  return 0;\n}\n");
    fs::write(dir.join("host.c"), source).unwrap();
    run(Command::new("cc").current_dir(dir).args([
        "-std=c11",
        "-O2",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wl,-z,noexecstack",
        "host.c",
        "entry.o",
        "-o",
        "host-c",
    ]));
    run(&mut Command::new(dir.join("host-c")));
}

fn canonical(word: u64, bits: u32, signed: bool) -> bool {
    if bits == 64 {
        return true;
    }
    let high = word >> bits;
    if signed && (word >> (bits - 1)) & 1 == 1 {
        high == u64::MAX >> bits
    } else {
        high == 0
    }
}
fn candidate_words(bits: u32) -> Vec<u64> {
    let mut words = vec![
        0,
        1,
        2,
        u64::MAX,
        0x8000000000000000,
        0x7fffffffffffffff,
        0x123456789abcdef0,
    ];
    if bits < 64 {
        let sign = 1u64 << (bits - 1);
        let mask = (1u64 << bits) - 1;
        let negative_min = sign | !mask;
        words.extend([
            sign - 1,
            sign,
            sign + 1,
            mask - 1,
            mask,
            mask + 1,
            negative_min - 1,
            negative_min,
            negative_min.wrapping_add(1),
            !mask,
        ]);
    }
    words.sort_unstable();
    words.dedup();
    words
}

#[test]
fn actual_verified_scalar_object_checks_each_full_width_transport_type() {
    for (ty, bits, signed) in [
        ("bool", 1, false),
        ("i8", 8, true),
        ("i16", 16, true),
        ("i32", 32, true),
        ("i64", 64, true),
        ("u8", 8, false),
        ("u16", 16, false),
        ("u32", 32, false),
        ("u64", 64, false),
    ] {
        let p = parsed(&format!(
            "#[verified] #[total] fn selected(x:{ty})->{ty} ensures{{result==x}} {{return x;}}"
        ));
        let dir = tempfile::tempdir().unwrap();
        emit(&p, dir.path());
        let cases = candidate_words(bits)
            .into_iter()
            .map(|word| {
                if canonical(word, bits, signed) {
                    (vec![word], 0, word)
                } else {
                    (vec![word], 1, 0)
                }
            })
            .collect::<Vec<_>>();
        c_host(&p, dir.path(), 1, &cases);
    }
    let p = parsed("#[verified] #[total] fn selected() {}");
    let dir = tempfile::tempdir().unwrap();
    emit(&p, dir.path());
    c_host(&p, dir.path(), 0, &[(vec![], 0, 0)]);
    let p = parsed("#[verified] #[total] fn selected(x:u8) {}");
    let dir = tempfile::tempdir().unwrap();
    emit(&p, dir.path());
    c_host(&p, dir.path(), 1, &[(vec![255], 0, 0), (vec![256], 1, 0)]);
}

#[test]
fn actual_verified_eight_word_scalar_entry_uses_two_register_return_and_private_helpers() {
    let p = parsed(
        "
      #[total] fn choose(a:bool,b:i8,c:u8,d:i16,e:u16,f:i32,g:u32,h:u64)->u64
        ensures{result==h} {return h;}
      #[verified] #[total] fn selected(a:bool,b:i8,c:u8,d:i16,e:u16,f:i32,g:u32,h:u64)->u64
        ensures{result==h} {return choose(a,b,c,d,e,f,g,h);}
      #[total] fn ordinary()->u64 ensures{result==42} {return selected(true,-128,255,-32768,65535,-2147483648,4294967295,42);}
    ",
    );
    let dir = tempfile::tempdir().unwrap();
    emit(&p, dir.path());
    let valid = vec![
        1,
        (-128i64) as u64,
        255,
        (-32768i64) as u64,
        65535,
        (-2147483648i64) as u64,
        4294967295,
        u64::MAX,
    ];
    let mut cases = vec![(valid.clone(), 0, u64::MAX)];
    for (i, (bits, signed)) in [
        (1, false),
        (8, true),
        (8, false),
        (16, true),
        (16, false),
        (32, true),
        (32, false),
        (64, false),
    ]
    .into_iter()
    .enumerate()
    {
        for word in candidate_words(bits) {
            let mut args = valid.clone();
            args[i] = word;
            let (status, result) = if canonical(word, bits, signed) {
                (0, args[7])
            } else {
                (1, 0)
            };
            cases.push((args, status, result));
        }
    }
    c_host(&p, dir.path(), 8, &cases);

    // Independent assembly caller checks exact RAX/RDX, alignment,
    // preserved stack/return path and all nonvolatile GPRs after each call.
    const HOST: &str = r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
.macro CHECK_PRESERVED
    cmp 24(%rsp),%rsp
    jne .Lbad
    cmpq $0x12345678,16(%rsp)
    jne .Lbad
    movabs $0x1111222233334444,%r10
    cmp %r10,%rbx
    jne .Lbad
    movabs $0x2222333344445555,%r10
    cmp %r10,%rbp
    jne .Lbad
    movabs $0x3333444455556666,%r10
    cmp %r10,%r12
    jne .Lbad
    movabs $0x4444555566667777,%r10
    cmp %r10,%r13
    jne .Lbad
    movabs $0x5555666677778888,%r10
    cmp %r10,%r14
    jne .Lbad
    movabs $0x6666777788889999,%r10
    cmp %r10,%r15
    jne .Lbad
.endm
_start:
    and $-16,%rsp
    sub $48,%rsp
    mov %rsp,24(%rsp)
    movq $0x12345678,16(%rsp)
    movq $3,32(%rsp)
    movabs $0x1111222233334444,%rbx
    movabs $0x2222333344445555,%rbp
    movabs $0x3333444455556666,%r12
    movabs $0x4444555566667777,%r13
    movabs $0x5555666677778888,%r14
    movabs $0x6666777788889999,%r15
.Lagain:
    test $15,%rsp
    jne .Lbad
    mov $1,%edi
    mov $-128,%rsi
    mov $255,%edx
    mov $-32768,%rcx
    mov $65535,%r8d
    mov $-2147483648,%r9
    mov $4294967295,%eax
    mov %rax,0(%rsp)
    movq $-1,8(%rsp)
    call rable_entry_scalar
    test %rax,%rax
    jne .Lbad
    cmp $-1,%rdx
    jne .Lbad
    CHECK_PRESERVED
    mov $1,%edi
    mov $-128,%rsi
    mov $255,%edx
    mov $-32768,%rcx
    mov $65535,%r8d
    mov $-2147483648,%r9
    movabs $4294967296,%rax
    mov %rax,0(%rsp)
    movq $-1,8(%rsp)
    call rable_entry_scalar
    cmp $1,%rax
    jne .Lbad
    test %rdx,%rdx
    jne .Lbad
    CHECK_PRESERVED
    decq 32(%rsp)
    jne .Lagain
    xor %edi,%edi
    jmp .Lexit
.Lbad:
    mov $1,%edi
.Lexit:
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#;
    fs::write(dir.path().join("host.s"), HOST).unwrap();
    run(Command::new("as")
        .current_dir(dir.path())
        .args(["--64", "-o", "host.o", "host.s"]));
    run(Command::new("ld").current_dir(dir.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "-e",
        "_start",
        "-o",
        "host-asm",
        "host.o",
        "entry.o",
    ]));
    run(&mut Command::new(dir.path().join("host-asm")));
}

#[test]
fn scalar_object_rejects_denied_entries_and_preserves_old_closed_abi_and_output() {
    let sources = [
        ("#[total] fn selected(x:i64)->i64 {return x;}", "explicit"),
        (
            "#[verified] fn selected(x:i64)->i64 {return x;}",
            "explicit",
        ),
        (
            "#[total] #[verified] fn selected(x:i64)->i64 requires{x>=0} {return x;}",
            "precondition",
        ),
        (
            "#[total] #[verified] fn selected(x:[i64;2])->i64 {return x[0];}",
            "scalar",
        ),
        (
            "#[total] #[verified] fn selected(x:&[i64;2])->i64 {return (*x)[0];}",
            "scalar",
        ),
        (
            "#[total] #[verified] fn selected(a:i64,b:i64,c:i64,d:i64,e:i64,f:i64,g:i64,h:i64,i:i64)->i64 {return a;}",
            "8",
        ),
        (
            "#[total] #[verified] fn selected(x:i64)->[i64;1] {return [x];}",
            "result",
        ),
    ];
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("entry.o");
    for (source, want) in sources {
        let p = parsed(source);
        let report = rable_logic::verify(&p);
        let admitted = report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings));
        let err = build_scalar_object(&admitted, "selected", &out).unwrap_err();
        assert!(err.contains(want), "{source}: {err}");
        assert!(!out.exists());
    }
    let source = "#[verified] #[total] fn selected()->i64 ensures{result==-301} {return -301;}";
    let p = parsed(source);
    let report = rable_logic::verify(&p);
    let admitted = report.verified.unwrap();
    assert!(build_scalar_object(&admitted, "missing", &out).is_err());
    let original = dir.path().join("closed.o");
    emit_freestanding_object(&admitted, "selected", &original).unwrap();
    let syms = run(Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&original));
    assert!(syms.ends_with(" T rable_entry\n"));
    build_scalar_object(&admitted, "selected", &out).unwrap();
    let bytes = fs::read(&out).unwrap();
    let other = dir.path().join("same.o");
    build_scalar_object(&admitted, "selected", &other).unwrap();
    assert_eq!(fs::read(other).unwrap(), bytes);
    assert!(build_scalar_object(&admitted, "selected", &out).is_err());
    assert_eq!(fs::read(&out).unwrap(), bytes);
}

#[test]
fn actual_checked_external_scalar_signed_and_unsigned_shifts() {
    // The checked wrapper validates the full transport representation,
    // while the admitted body establishes a valid finite shift count by
    // branching. A full-width u64 count may be large but never reaches the
    // shift in the zero-result alternative.
    let signed = parsed(
        "
      #[verified] #[total] fn selected(value:i16,count:u64)->i16 {
        if count<16 {return value >> count;} return 0;
      }
    ",
    );
    let dir = tempfile::tempdir().unwrap();
    emit(&signed, dir.path());
    c_host(
        &signed,
        dir.path(),
        2,
        &[
            (vec![(-32768i64) as u64, 15], 0, u64::MAX),
            (vec![(-1i64) as u64, 0], 0, u64::MAX),
            (vec![32767, 15], 0, 0),
            (vec![(-32768i64) as u64, 16], 0, 0),
            (vec![(-32768i64) as u64, u64::MAX], 0, 0),
            (vec![32768, 1], 1, 0),
        ],
    );
    let unsigned = parsed(
        "
      #[verified] #[total] fn selected(value:u16,count:u64)->u16 {
        if count<16 {return value << count;} return 0;
      }
    ",
    );
    let dir = tempfile::tempdir().unwrap();
    emit(&unsigned, dir.path());
    c_host(
        &unsigned,
        dir.path(),
        2,
        &[
            (vec![32769, 1], 0, 2),
            (vec![65535, 15], 0, 32768),
            (vec![65535, 0], 0, 65535),
            (vec![1, 16], 0, 0),
            (vec![1, u64::MAX], 0, 0),
            (vec![65536, 1], 1, 0),
        ],
    );
}

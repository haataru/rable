//! Fixed compile-only test fixture for private Linux startup capture.
//! No production link/admission or host execution.
use super::*;

const CAPTURE: &str = r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    mov %rsp,%r12
    sub $80,%rsp
    xor %eax,%eax
    mov %rax,0(%rsp)
    mov %rax,8(%rsp)
    mov %rax,16(%rsp)
    mov %rax,24(%rsp)
    mov %rax,32(%rsp)
    mov %rax,40(%rsp)
    mov %rax,48(%rsp)
    mov %rax,56(%rsp)
    mov %rax,64(%rsp)
    mov %rax,72(%rsp)
    mov $141,%esi
    cmpq $3,0(%r12)
    jne .Lhandoff
    cmpq $0,32(%r12)
    jne .Lhandoff
    mov 16(%r12),%rsi
    lea 0(%rsp),%rdx
    call rable_path_pair_scan
    mov %rax,64(%rsp)
    mov 24(%r12),%rsi
    lea 32(%rsp),%rdx
    call rable_path_pair_scan
    mov %rax,72(%rsp)
    xor %esi,%esi
.Lhandoff:
    mov %rsp,%rdi
    call rable_path_pair_handoff
    ud2
.size _start,.-_start

.type rable_path_pair_scan,@function
rable_path_pair_scan:
    xor %eax,%eax
.Lscan:
    movzbl (%rsi,%rax),%ecx
    test %ecx,%ecx
    je .Ldone
    cmp $32,%rax
    je .Llong
    mov %cl,(%rdx,%rax)
    add $1,%rax
    jmp .Lscan
.Llong:
    add $1,%rax
.Ldone:
    ret
.size rable_path_pair_scan,.-rable_path_pair_scan

.globl rable_path_pair_handoff
.type rable_path_pair_handoff,@function
rable_path_pair_handoff:
    ud2
.size rable_path_pair_handoff,.-rable_path_pair_handoff
.section .note.GNU-stack,"",@progbits
"#;

fn link_capture(source: &str) -> Vec<u8> {
    let work = tempfile::tempdir().unwrap();
    fs::write(work.path().join("start.s"), source).unwrap();
    run(Command::new("as")
        .current_dir(work.path())
        .args(["--64", "-o", "start.o", "start.s"]))
    .unwrap();
    run(Command::new("ld").current_dir(work.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "--build-id=none",
        "-e",
        "_start",
        "-o",
        "capture",
        "start.o",
    ]))
    .unwrap();
    fs::read(work.path().join("capture")).unwrap()
}

#[test]
fn private_path_pair_start_captures_kernel_argv_in_machine_model_only() {
    use rable_semantics::{PathPairClassification as C, model_closed_path_pair_start};
    let object = link_capture(CAPTURE);
    let exact = [b'x'; 32];
    let long = [b'x'; 33];
    for (argc, a, b, expected) in [
        (3, &b"src.rb"[..], &b"out.bin"[..], C::Distinct),
        (3, &exact[..], &b"x"[..], C::Distinct),
        (3, &long[..], &b"x"[..], C::InvalidInput),
        (3, &b"x"[..], &long[..], C::InvalidOutput),
        (3, &b""[..], &b""[..], C::InvalidInput),
        (3, &b"x"[..], &b""[..], C::InvalidOutput),
        (3, &b"\xff"[..], &b"x"[..], C::InvalidInput),
        (3, &b"x"[..], &b"\xed\xa0\x80"[..], C::InvalidOutput),
        (
            3,
            &b"\xd1\x82\xd0\xb5\xd1\x81\xd1\x82.rb"[..],
            &b"\xd1\x80\xd0\xb5\xd0\xb7\xd1\x83\xd0\xbb\xd1\x8c\xd1\x82\xd0\xb0\xd1\x82"[..],
            C::Distinct,
        ),
        (3, &b"same"[..], &b"same"[..], C::SamePath),
        (0, &b"x"[..], &b"y"[..], C::WrongArity),
        (2, &b"x"[..], &b"y"[..], C::WrongArity),
        (4, &b"x"[..], &b"y"[..], C::WrongArity),
    ] {
        let r = model_closed_path_pair_start(&object, 4096, argc, a, b).unwrap();
        assert_eq!(r.reference_classification, expected);
        assert_eq!(r.argc_ok, argc == 3);
        if argc == 3 {
            assert_eq!(r.input_len, a.len().min(33) as u64);
            assert_eq!(r.output_len, b.len().min(33) as u64);
            assert_eq!(r.input_examined, (a.len() + 1).min(33));
            assert_eq!(r.output_examined, (b.len() + 1).min(33));
        } else {
            assert_eq!(r.input_len, 0);
            assert_eq!(r.output_len, 0);
        }
    }
    assert!(model_closed_path_pair_start(&object, 4096, 3, b"x\0y", b"out").is_err());
    assert!(model_closed_path_pair_start(&object, 1, 3, b"x", b"out").is_err());
    // Existing ordinary model receives no synthetic argv memory.
    assert!(rable_semantics::model_linux_elf(&object, 4096).is_err());
}
#[test]
fn private_path_pair_start_rejects_bad_pointer_and_skipped_snapshot() {
    use rable_semantics::model_closed_path_pair_start;
    for change in [
        CAPTURE.replace("mov 16(%r12),%rsi", "mov 24(%r12),%rsi"),
        CAPTURE.replace("mov %cl,(%rdx,%rax)", "nop"),
        CAPTURE.replace("lea 32(%rsp),%rdx", "lea 0(%rsp),%rdx"),
        CAPTURE.replace("mov %rsp,%rdi", "lea 8(%rsp),%rdi"),
        CAPTURE.replace("mov %rax,72(%rsp)", "mov %rax,64(%rsp)"),
    ] {
        let object = link_capture(&change);
        assert!(model_closed_path_pair_start(&object, 4096, 3, b"src", b"output").is_err());
    }
}

#[test]
fn private_path_image_start_preserves_tested_capture_prefix_and_scan() {
    let start = include_str!("../../rable-runtime/native/linux-path-image-start.S");
    let expected=CAPTURE
        .replace("    call rable_path_pair_handoff\n    ud2",
                 "    call rable_path_pair_handoff\n    mov %rax,%rdi\n    mov $60,%eax\n    syscall\n    ud2")
        .replace(".globl rable_path_pair_handoff\n.type rable_path_pair_handoff,@function\nrable_path_pair_handoff:\n    ud2\n.size rable_path_pair_handoff,.-rable_path_pair_handoff\n","");
    assert_eq!(start, expected);
}

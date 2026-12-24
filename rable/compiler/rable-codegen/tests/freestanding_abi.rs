#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{fs, path::Path, process::Command};

fn output(command: &mut Command) -> String {
    let result = command.output().unwrap();
    assert!(
        result.status.success(),
        "{command:?}: {}",
        String::from_utf8_lossy(&result.stderr)
    );
    String::from_utf8(result.stdout).unwrap()
}

// A benign hosted harness. This is a Linux process calling a relocatable
// computation object, not kernel boot or interrupt-context execution.
fn host_source(expected: u64) -> String {
    format!(
        r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    # System V requires 16-byte alignment immediately prior to each CALL.
    and $-16,%rsp
    sub $32,%rsp
    mov %rsp,8(%rsp)
    movq $0x12345678,0(%rsp)
    movq $0x76543210,16(%rsp)
    movq $3,24(%rsp)
    movabs $0x1111222233334444,%rbx
    movabs $0x2222333344445555,%rbp
    movabs $0x3333444455556666,%r12
    movabs $0x4444555566667777,%r13
    movabs $0x5555666677778888,%r14
    movabs $0x6666777788889999,%r15
.Lagain:
    test $15,%rsp
    jne .Lbad
    call rable_entry
    movabs ${expected},%r10
    cmp %r10,%rax
    jne .Lbad
    cmp 8(%rsp),%rsp
    jne .Lbad
    cmpq $0x12345678,0(%rsp)
    jne .Lbad
    cmpq $0x76543210,16(%rsp)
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
    decq 24(%rsp)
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
"#
    )
}

fn compile_case(ty: &str, value: &str, expected: u64, directory: &Path) {
    // Eight internal words exercise register plus stack arguments. The
    // helper uses a fixed local frame; relay has live values across the call.
    let source = format!(
        "
      #[total] fn pick(a:{ty},b:{ty},c:{ty},d:{ty},e:{ty},f:{ty},g:{ty},h:{ty})->{ty}
        ensures{{result==h}}
      {{let values:[{ty};8]=[a,b,c,d,e,f,g,h];return values[7];}}
      #[total] fn relay(a:{ty},b:{ty},c:{ty},d:{ty},e:{ty},f:{ty},g:{ty},h:{ty})->{ty}
        requires{{a==1 && b==2 && c==3 && d==4 && e==5 && f==6 && g==7}}
        ensures{{result==h}}
      {{let x:{ty}=pick(a,b,c,d,e,f,g,h);
        if a==1 && b==2 && c==3 && d==4 && e==5 && f==6 && g==7 {{return x;}}
        return h;
      }}
      #[verified] #[total] fn selected()->{ty} ensures{{result=={value}}}
      {{return relay(1,2,3,4,5,6,7,{value});}}
    "
    );
    let p = rable_mir::lower(&rable_syntax::parse(&source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let entry = directory.join("entry.o");
    rable_codegen::emit_freestanding_object(&sealed, "selected", &entry).unwrap();

    let header = output(Command::new("readelf").args(["-W", "-h"]).arg(&entry));
    assert!(
        header.contains("ELF64") && header.contains("REL (Relocatable file)"),
        "{header}"
    );
    let sections = output(Command::new("readelf").args(["-W", "-S"]).arg(&entry));
    for name in [".interp", ".dynamic", ".dynsym", ".dynstr"] {
        assert!(!sections.contains(name), "{sections}");
    }
    let syms = output(
        Command::new("nm")
            .args(["-g", "--defined-only"])
            .arg(&entry),
    );
    assert_eq!(syms.lines().count(), 1, "{syms}");
    assert!(syms.ends_with(" T rable_entry\n"), "{syms}");
    let imports = output(Command::new("nm").arg("-u").arg(&entry));
    assert!(imports.is_empty(), "{imports}");

    let disassembly = output(Command::new("objdump").args(["-dr"]).arg(&entry));
    assert!(
        disassembly.contains("call") && disassembly.contains("ret"),
        "{disassembly}"
    );
    // Disassembly is evidence about this sample, not a universal proof
    // over all future compiler versions or instruction selections.
    eprintln!("observed {ty} object:\n{disassembly}");
    fs::write(directory.join("host.s"), host_source(expected)).unwrap();
    output(
        Command::new("as")
            .current_dir(directory)
            .args(["--64", "-o", "host.o", "host.s"]),
    );
    output(Command::new("ld").current_dir(directory).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "-e",
        "_start",
        "-o",
        "host",
        "host.o",
        "entry.o",
    ]));
    let status = Command::new(directory.join("host")).status().unwrap();
    assert_eq!(
        status.code(),
        Some(0),
        "native harness observed wrong full-word result, stack change, canary or callee-saved register"
    );
}

#[test]
fn hosted_freestanding_sysv_preserves_stack_and_nonvolatile_gprs_across_wide_calls() {
    for (ty, value, expected) in [
        (
            "i64",
            "-9223372036854775807",
            (-9223372036854775807i64) as u64,
        ),
        ("u64", "18446744073709551615", u64::MAX),
    ] {
        let temp = tempfile::tempdir().unwrap();
        compile_case(ty, value, expected, temp.path());
    }
}

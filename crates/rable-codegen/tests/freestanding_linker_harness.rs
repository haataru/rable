#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{fs, process::Command};

fn run(cmd: &mut Command) -> String {
    let output = cmd.output().unwrap();
    assert!(
        output.status.success(),
        "{cmd:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn independently_linked_fixed_address_no_libc_scalar_object_observes_full_abi() {
    // Pure owned computation. SysV has six register arguments and two stack
    // words here. A fixed linker explicitly selects the executable address;
    // the compiler-produced ET_REL does not supply an entry or boot shim.
    let source = "
      #[verified] #[total] fn selected(a:i8,b:u64,c:u64,d:u64,e:u64,f:u64,g:u16,h:u64)->u64 {
        if a==1 && b==2 && c==3 && d==4 && e==5 && f==6 {return h;}
        return cast::<u64>(g);
      }
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let admitted = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let dir = tempfile::tempdir().unwrap();
    let object = dir.path().join("selected.o");
    rable_codegen::build_scalar_object(&admitted, "selected", &object).unwrap();
    assert!(run(Command::new("nm").arg("-u").arg(&object)).is_empty());
    let exports = run(Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&object));
    assert_eq!(exports.lines().count(), 1);
    assert!(exports.ends_with(" T rable_entry_scalar\n"));
    let elf = fs::read(&object).unwrap();
    assert_eq!(&elf[..7], b"\x7fELF\x02\x01\x01");
    assert_eq!(u16::from_le_bytes(elf[16..18].try_into().unwrap()), 1); // ET_REL
    assert_eq!(u16::from_le_bytes(elf[18..20].try_into().unwrap()), 62); // x86-64
    assert_eq!(u64::from_le_bytes(elf[24..32].try_into().unwrap()), 0); // no entry
    let cases = [
        ([1, 2, 3, 4, 5, 6, 65535, u64::MAX], 0, u64::MAX),
        ([(-1i64) as u64, 2, 3, 4, 5, 6, 65535, 10], 0, 65535),
        ([128, 2, 3, 4, 5, 6, 4, 0], 1, 0),
        ([1, 2, 3, 4, 5, 6, 65536, u64::MAX], 1, 0),
    ];
    let mut shim = String::from(
        ".section .text.start,\"ax\",@progbits\n.globl _start\n.type _start,@function\n_start:\n  and $-16,%rsp\n",
    );
    // These are fixed benign ABI observations, not inputs into mmap, a
    // device, a bootloader or any external target. The handwritten Linux
    // process shim is explicitly outside Rable verification.
    for (i, (words, status, value)) in cases.into_iter().enumerate() {
        let observed =
            rable_semantics::execute_scalar_entry(&p, "selected", &words, 100000).unwrap();
        assert_eq!((observed.status, observed.value), (status, value));
        shim.push_str("  sub $16,%rsp\n");
        for (reg, word) in ["rdi", "rsi", "rdx", "rcx", "r8", "r9"]
            .into_iter()
            .zip(words)
        {
            shim.push_str(&format!("  movabs ${word},%{reg}\n"));
        }
        shim.push_str(&format!("  movabs ${},%r10\n  mov %r10,0(%rsp)\n  movabs ${},%r10\n  mov %r10,8(%rsp)\n  call rable_entry_scalar\n  add $16,%rsp\n  cmp ${status},%rax\n  jne .Lbad{i}\n  movabs ${value},%r10\n  cmp %r10,%rdx\n  jne .Lbad{i}\n",words[6],words[7]));
    }
    shim.push_str("  xor %edi,%edi\n  jmp .Lexit\n");
    for i in 0..cases.len() {
        shim.push_str(&format!(".Lbad{i}:\n  mov ${},%edi\n  jmp .Lexit\n", i + 1));
    }
    shim.push_str(".Lexit:\n  mov $60,%eax\n  syscall\n  ud2\n.size _start,.-_start\n.section .note.GNU-stack,\"\",@progbits\n");
    fs::write(dir.path().join("entry.s"), shim).unwrap();
    // A minimal fixed-address Linux userspace link, not a bare-metal image.
    // Only the code PT_LOAD and nonexecutable stack are admitted here.
    fs::write(
        dir.path().join("layout.ld"),
        r#"
      OUTPUT_FORMAT(elf64-x86-64)
      ENTRY(_start)
      PHDRS { code PT_LOAD FLAGS(5); stack PT_GNU_STACK FLAGS(6); }
      SECTIONS {
        . = 0x401000;
        .text : { KEEP(*(.text.start)) *(.text .text.*) *(.rodata .rodata.*) } :code
        /DISCARD/ : { *(.note.GNU-stack) *(.comment) }
        ASSERT(_start == 0x401000, "entry is not at fixed harness address")
      }
    "#,
    )
    .unwrap();
    run(Command::new("as")
        .current_dir(dir.path())
        .args(["--64", "-o", "entry.o", "entry.s"]));
    run(Command::new("ld").current_dir(dir.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "--fatal-warnings",
        "-T",
        "layout.ld",
        "-o",
        "image",
        "entry.o",
        "selected.o",
    ]));
    let image = dir.path().join("image");
    let bytes = fs::read(&image).unwrap();
    assert_eq!(&bytes[..7], b"\x7fELF\x02\x01\x01");
    assert_eq!(u16::from_le_bytes(bytes[16..18].try_into().unwrap()), 2); // ET_EXEC
    assert_eq!(
        u64::from_le_bytes(bytes[24..32].try_into().unwrap()),
        0x401000
    );
    let phoff = u64::from_le_bytes(bytes[32..40].try_into().unwrap()) as usize;
    let phentsize = u16::from_le_bytes(bytes[54..56].try_into().unwrap()) as usize;
    let phnum = u16::from_le_bytes(bytes[56..58].try_into().unwrap()) as usize;
    assert_eq!((phentsize, phnum), (56, 2));
    let mut headers = Vec::new();
    for ph in bytes[phoff..phoff + phentsize * phnum].chunks_exact(phentsize) {
        headers.push((
            u32::from_le_bytes(ph[..4].try_into().unwrap()),
            u32::from_le_bytes(ph[4..8].try_into().unwrap()),
        ));
    }
    assert_eq!(headers, vec![(1, 5), (0x6474e551, 6)]); // RX load and RW GNU_STACK
    assert!(run(Command::new("nm").arg("-u").arg(&image)).is_empty());
    let sections = run(Command::new("readelf").args(["-W", "-S"]).arg(&image));
    assert!(sections.contains(".text"));
    for section in [".interp", ".dynamic", ".dynsym", ".dynstr", ".got", ".plt"] {
        assert!(
            !sections.contains(section),
            "unexpected {section}: {sections}"
        );
    }
    run(&mut Command::new(image));
}

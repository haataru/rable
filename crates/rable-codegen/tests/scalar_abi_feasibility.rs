//! Independent Cranelift ABI experiment, NOT a production Rable entry API.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use cranelift_codegen::{
    ir::{self, InstBuilder, condcodes::IntCC, types::I64},
    isa, settings,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::{fs, path::Path, process::Command};

#[derive(Clone, Copy, Debug)]
enum Scalar {
    Bool,
    Signed(u32),
    Unsigned(u32),
}

fn signature(args: usize, returns: usize) -> ir::Signature {
    let mut sig = ir::Signature::new(isa::CallConv::SystemV);
    sig.params.extend((0..args).map(|_| ir::AbiParam::new(I64)));
    sig.returns
        .extend((0..returns).map(|_| ir::AbiParam::new(I64)));
    sig
}

fn build(types: &[Scalar]) -> Vec<u8> {
    assert!(types.len() <= 8);
    let flags = settings::Flags::new(settings::builder());
    assert!(!flags.enable_multi_ret_implicit_sret());
    assert!(!flags.enable_llvm_abi_extensions());
    let isa = isa::lookup_by_name("x86_64-unknown-none-elf")
        .unwrap()
        .finish(flags)
        .unwrap();
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "scalar_abi_probe", default_libcall_names()).unwrap(),
    );
    // Plain normal I64 parameters, no StructReturn or pointer ABI argument.
    let helper_sig = signature(types.len(), 1);
    let entry_sig = signature(types.len(), 2);
    let helper = module
        .declare_function("scalar_probe_identity", Linkage::Local, &helper_sig)
        .unwrap();
    let entry = module
        .declare_function("rable_entry_scalar", Linkage::Export, &entry_sig)
        .unwrap();
    let mut helper_ctx = module.make_context();
    helper_ctx.func =
        ir::Function::with_name_signature(ir::UserFuncName::user(0, helper.as_u32()), helper_sig);
    let mut fctx = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut helper_ctx.func, &mut fctx);
        let start = b.create_block();
        b.append_block_params_for_function_params(start);
        b.switch_to_block(start);
        let args = b.block_params(start).to_vec();
        let value = args
            .last()
            .copied()
            .unwrap_or_else(|| b.ins().iconst(I64, 0));
        b.ins().return_(&[value]);
        b.seal_all_blocks();
        b.finalize();
    }
    helper_ctx.verify(module.isa()).unwrap();
    module.define_function(helper, &mut helper_ctx).unwrap();
    let mut ctx = module.make_context();
    ctx.func =
        ir::Function::with_name_signature(ir::UserFuncName::user(0, entry.as_u32()), entry_sig);
    let callee = module.declare_func_in_func(helper, &mut ctx.func);
    let mut fctx = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
        let start = b.create_block();
        let invalid = b.create_block();
        b.append_block_params_for_function_params(start);
        b.switch_to_block(start);
        let args = b.block_params(start).to_vec();
        for (ty, word) in types.iter().zip(&args) {
            let ok = match *ty {
                Scalar::Signed(64) | Scalar::Unsigned(64) => continue,
                Scalar::Bool => b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, *word, 1),
                Scalar::Unsigned(width) => {
                    let max = ((1u64 << width) - 1) as i64;
                    b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, *word, max)
                }
                Scalar::Signed(width) => {
                    let hi = (1i64 << (width - 1)) - 1;
                    let lo = -(1i64 << (width - 1));
                    let lower = b.ins().icmp_imm(IntCC::SignedGreaterThanOrEqual, *word, lo);
                    let upper = b.ins().icmp_imm(IntCC::SignedLessThanOrEqual, *word, hi);
                    b.ins().band(lower, upper)
                }
            };
            let next = b.create_block();
            b.ins().brif(ok, next, &[], invalid, &[]);
            b.switch_to_block(next);
        }
        let call = b.ins().call(callee, &args);
        let value = b.inst_results(call)[0];
        let success = b.ins().iconst(I64, 0);
        b.ins().return_(&[success, value]);
        b.switch_to_block(invalid);
        let error = b.ins().iconst(I64, 1);
        let zero = b.ins().iconst(I64, 0);
        b.ins().return_(&[error, zero]);
        b.seal_all_blocks();
        b.finalize();
    }
    ctx.verify(module.isa()).unwrap();
    module.define_function(entry, &mut ctx).unwrap();
    module.finish().emit().unwrap()
}

fn run(cmd: &mut Command) -> String {
    let result = cmd.output().unwrap();
    assert!(
        result.status.success(),
        "{cmd:?} returned {:?}: {}",
        result.status.code(),
        String::from_utf8_lossy(&result.stderr)
    );
    String::from_utf8(result.stdout).unwrap()
}

fn write_object(dir: &Path, types: &[Scalar]) {
    let bytes = build(types);
    fs::write(dir.join("probe.o"), bytes).unwrap();
    let global = run(Command::new("nm")
        .current_dir(dir)
        .args(["-g", "--defined-only", "probe.o"]));
    assert_eq!(global.lines().count(), 1, "{global}");
    assert!(global.ends_with(" T rable_entry_scalar\n"), "{global}");
    let imports = run(Command::new("nm").current_dir(dir).args(["-u", "probe.o"]));
    assert!(imports.is_empty(), "{imports}");
    let header = run(Command::new("readelf")
        .current_dir(dir)
        .args(["-W", "-h", "probe.o"]));
    assert!(
        header.contains("ELF64") && header.contains("REL (Relocatable file)"),
        "{header}"
    );
}

// Independent bit-representation criterion, rather than the signed range
// comparisons used by the experimental wrapper.
fn canonical(ty: Scalar, word: u64) -> bool {
    match ty {
        Scalar::Bool => word == 0 || word == 1,
        Scalar::Signed(64) | Scalar::Unsigned(64) => true,
        Scalar::Unsigned(width) => word >> width == 0,
        Scalar::Signed(width) => {
            let high = word >> width;
            let sign = (word >> (width - 1)) & 1;
            high == if sign == 0 { 0 } else { u64::MAX >> width }
        }
    }
}

fn candidates(ty: Scalar) -> Vec<u64> {
    let mut words = vec![
        0,
        1,
        2,
        u64::MAX,
        0x8000000000000000,
        0x7fffffffffffffff,
        0x123456789abcdef0,
    ];
    match ty {
        Scalar::Signed(width) | Scalar::Unsigned(width) if width < 64 => {
            let sign = 1u64 << (width - 1);
            let mask = (1u64 << width) - 1;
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
                negative_min + 1,
                !mask,
            ]);
        }
        _ => {}
    }
    words.sort_unstable();
    words.dedup();
    words
}

fn c_host(dir: &Path, arity: usize, cases: &[(Vec<u64>, u64, u64)]) {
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
        "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "host.c", "probe.o", "-o", "host-c",
    ]));
    run(&mut Command::new(dir.join("host-c")));
}

#[test]
fn actual_c_sysv_two_word_return_matches_canonical_scalar_transport() {
    for ty in [
        Scalar::Bool,
        Scalar::Signed(8),
        Scalar::Signed(16),
        Scalar::Signed(32),
        Scalar::Signed(64),
        Scalar::Unsigned(8),
        Scalar::Unsigned(16),
        Scalar::Unsigned(32),
        Scalar::Unsigned(64),
    ] {
        let dir = tempfile::tempdir().unwrap();
        write_object(dir.path(), &[ty]);
        let cases = candidates(ty)
            .into_iter()
            .map(|word| {
                if canonical(ty, word) {
                    (vec![word], 0, word)
                } else {
                    (vec![word], 1, 0)
                }
            })
            .collect::<Vec<_>>();
        c_host(dir.path(), 1, &cases);
    }
    let dir = tempfile::tempdir().unwrap();
    write_object(dir.path(), &[]);
    c_host(dir.path(), 0, &[(vec![], 0, 0)]);
}

#[test]
fn actual_c_and_assembly_sysv_eight_words_preserve_status_value_stack_and_gprs() {
    let types = [
        Scalar::Bool,
        Scalar::Signed(8),
        Scalar::Unsigned(8),
        Scalar::Signed(16),
        Scalar::Unsigned(16),
        Scalar::Signed(32),
        Scalar::Unsigned(32),
        Scalar::Unsigned(64),
    ];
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
    let dir = tempfile::tempdir().unwrap();
    write_object(dir.path(), &types);
    let mut cases = vec![(valid.clone(), 0, u64::MAX)];
    for (i, ty) in types.iter().enumerate() {
        for word in candidates(*ty) {
            let mut args = valid.clone();
            args[i] = word;
            let (status, result) = if canonical(*ty, word) {
                (0, args[7])
            } else {
                (1, 0)
            };
            cases.push((args, status, result));
        }
    }
    c_host(dir.path(), 8, &cases);
    // Independently inspect that the actual two-result ABI matches direct
    // assembly calls. Both argument words beyond the first six really pass
    // through the stack, with the seventh validated before private call.
    let disassembly = run(Command::new("objdump")
        .current_dir(dir.path())
        .args(["-dr", "probe.o"]));
    eprintln!("observed 8-word wrapper:\n{disassembly}");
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
    # Change only the 7th argument to a noncanonical u32 word.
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
        "probe.o",
    ]));
    run(&mut Command::new(dir.path().join("host-asm")));
}

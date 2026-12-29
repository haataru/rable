//! Private execution of the fixed Linux byte-I/O ABI, independent of source.
#[cfg(test)]
use super::*;
use crate::buffer_link;
#[cfg(test)]
use cranelift_codegen::ir::{InstBuilder, condcodes::IntCC, types::I64};

const IO_SOURCE: &str = include_str!("../../rable-runtime/native/linux-byte-io.rs");
pub(super) const IO_FUNCTIONS: [(&str, usize); 2] =
    [("rable_io_read_byte", 0), ("rable_io_write_byte", 1)];

pub(super) fn compile_runtime() -> Result<Vec<u8>, String> {
    buffer_link::compile_support_object(IO_SOURCE, &IO_FUNCTIONS.map(|(name, _)| name).into())
}

#[cfg(test)]
pub(super) fn fixture() -> Result<Vec<u8>, String> {
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-byte-io-fixture", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let mut funcs = Vec::new();
    for (name, nargs) in IO_FUNCTIONS {
        let mut signature = ir::Signature::new(isa::CallConv::SystemV);
        signature.params = vec![ir::AbiParam::new(I64); nargs];
        signature.returns.push(ir::AbiParam::new(I64));
        funcs.push(
            module
                .declare_function(name, Linkage::Import, &signature)
                .map_err(|e| e.to_string())?,
        );
    }
    let mut context = module.make_context();
    context.func.signature = ir::Signature::new(isa::CallConv::SystemV);
    context.func.signature.returns.push(ir::AbiParam::new(I64));
    let entry = module
        .declare_function("rable_main", Linkage::Export, &context.func.signature)
        .map_err(|e| e.to_string())?;
    let mut bctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut context.func, &mut bctx);
    let initial = b.create_block();
    let data = b.create_block();
    let no_data = b.create_block();
    b.switch_to_block(initial);
    let read = module.declare_func_in_func(funcs[0], b.func);
    let call = b.ins().call(read, &[]);
    let value = b.inst_results(call)[0];
    let byte = b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, value, 255);
    b.ins().brif(byte, data, &[], no_data, &[]);

    b.switch_to_block(data);
    let write = module.declare_func_in_func(funcs[1], b.func);
    let call = b.ins().call(write, &[value]);
    let status = b.inst_results(call)[0];
    let ok = b.ins().icmp_imm(IntCC::Equal, status, 0);
    let zero = b.ins().iconst(I64, 0);
    let failure = b.ins().iconst(I64, 23);
    let code = b.ins().select(ok, zero, failure);
    b.ins().return_(&[code]);

    b.switch_to_block(no_data);
    let eof = b.ins().icmp_imm(IntCC::Equal, value, 256);
    let eof_code = b.ins().iconst(I64, 21);
    let failed = b.ins().iconst(I64, 22);
    let code = b.ins().select(eof, eof_code, failed);
    b.ins().return_(&[code]);

    b.seal_all_blocks();
    b.finalize();
    module
        .define_function(entry, &mut context)
        .map_err(|e| e.to_string())?;
    let object = module.finish().emit().map_err(|e| e.to_string())?;
    buffer_link::validate_object(
        &object,
        &IO_FUNCTIONS.map(|(name, _)| name).into(),
        &["rable_main"].into(),
    )?;
    Ok(object)
}

#[test]
fn private_byte_io_link_uses_real_input_output_and_failure_statuses() {
    use object_reader::{Object, ObjectSymbol, read::elf::ElfFile64};
    use std::{io::Write, process::Stdio};

    let temporary = tempfile::tempdir().unwrap();
    let output = temporary.path().join("byte-io");
    let caller = fixture().unwrap();
    let runtime = compile_runtime().unwrap();
    link_parts(&caller, None, Some(&runtime), &output).unwrap();
    let bytes = fs::read(&output).unwrap();
    let elf = ElfFile64::<object_reader::Endianness>::parse(&*bytes).unwrap();
    assert!(elf.section_by_name(".interp").is_none());
    assert!(!elf.symbols().any(|sym| {
        sym.name()
            .is_ok_and(|name| name.starts_with("rable_buffer_"))
    }));

    for value in [0u8, 42, 255] {
        let mut process = Command::new(&output)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        process
            .stdin
            .take()
            .unwrap()
            .write_all(&[value, 127])
            .unwrap();
        let result = process.wait_with_output().unwrap();
        assert_eq!(result.status.code(), Some(0));
        assert_eq!(result.stdout, [value]);
    }
    let eof = Command::new(&output).stdin(Stdio::null()).output().unwrap();
    assert_eq!(eof.status.code(), Some(21));
    assert!(eof.stdout.is_empty());

    let closed = Command::new("bash")
        .args(["-c", "exec \"$1\" 0<&-", "rable-io"])
        .arg(&output)
        .output()
        .unwrap();
    assert_eq!(closed.status.code(), Some(22));
    assert!(closed.stdout.is_empty());

    let cannot_write = Command::new("bash")
        .args(["-c", "printf X | \"$1\" 1>&-", "rable-io"])
        .arg(&output)
        .output()
        .unwrap();
    assert_eq!(cannot_write.status.code(), Some(23));
    assert!(cannot_write.stdout.is_empty());
}

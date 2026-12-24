//! Fixed, test-only file ABI probes. No source or arbitrary CFG admission.
use super::*;

const FILE_FUNCTIONS: [(&str, usize); 3] = [
    ("rable_file_open_readonly", 1),
    ("rable_file_read_into", 3),
    ("rable_file_close", 1),
];

fn file_runtime(utf8: bool, bulk: bool) -> Result<Vec<u8>, String> {
    let mut exports: BTreeSet<_> = FUNCTIONS.map(|(name, _)| name).into();
    exports.extend(FILE_FUNCTIONS.map(|(name, _)| name));
    if utf8 {
        exports.insert(UTF8_FUNCTION.0);
    }
    if bulk {
        exports.insert("rable_buffer_reserve_additional");
        exports.insert(APPEND_FUNCTION.0);
    }
    compile_support_object_configured(RUNTIME_SOURCE, &exports, utf8, bulk, false, true)
}

const NEW: usize = 0;
const PUSH: usize = 1;
const READ: usize = 2;
const LEN: usize = 3;
const CAP: usize = 4;
const RELEASE: usize = 5;
const OPEN: usize = 6;
const FILE_READ: usize = 7;
const CLOSE: usize = 8;
const IMPORTS: [(&str, usize); 9] = [
    FUNCTIONS[0],
    FUNCTIONS[2],
    FUNCTIONS[3],
    FUNCTIONS[5],
    FUNCTIONS[6],
    FUNCTIONS[7],
    FILE_FUNCTIONS[0],
    FILE_FUNCTIONS[1],
    FILE_FUNCTIONS[2],
];

const PATH: &[u8] = b"input.bin";
const CONTENT: [u8; 3] = [0, 0xff, 42];

fn fixture(expect_open_error: bool) -> Result<Vec<u8>, String> {
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "rable-file-abi-probe", default_libcall_names())
            .map_err(|e| e.to_string())?,
    );
    let mut funcs = Vec::new();
    for (name, nargs) in IMPORTS.into_iter().take(if expect_open_error {
        OPEN + 1
    } else {
        IMPORTS.len()
    }) {
        let mut signature = ir::Signature::new(isa::CallConv::SystemV);
        signature.params = vec![ir::AbiParam::new(ir::types::I64); nargs];
        signature.returns.push(ir::AbiParam::new(ir::types::I64));
        funcs.push(
            module
                .declare_function(name, Linkage::Import, &signature)
                .map_err(|e| e.to_string())?,
        );
    }
    let mut context = module.make_context();
    context.func.signature = ir::Signature::new(isa::CallConv::SystemV);
    context
        .func
        .signature
        .returns
        .push(ir::AbiParam::new(ir::types::I64));
    let entry = module
        .declare_function("rable_main", Linkage::Export, &context.func.signature)
        .map_err(|e| e.to_string())?;

    let mut fb_context = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut context.func, &mut fb_context);
    let block = b.create_block();
    b.switch_to_block(block);
    let zero = b.ins().iconst(ir::types::I64, 0);
    let one = b.ins().iconst(ir::types::I64, 1);
    let two = b.ins().iconst(ir::types::I64, 2);
    let eight = b.ins().iconst(ir::types::I64, 8);
    let path_len = b.ins().iconst(ir::types::I64, PATH.len() as i64);
    let path_cap = b.ins().iconst(ir::types::I64, PATH.len() as i64 + 4);
    let path = call(&mut module, &mut b, &funcs, NEW, &[path_cap]);
    check(&mut b, path, IntCC::SignedGreaterThan, 0, 1);
    macro_rules! expect {
        ($index:expr, [$($arg:expr),*], $value:expr, $error:expr) => {{
            let actual = call(&mut module, &mut b, &funcs, $index, &[$($arg),*]);
            check(&mut b, actual, IntCC::Equal, $value, $error);
        }};
    }
    for &byte in PATH {
        let value = b.ins().iconst(ir::types::I64, i64::from(byte));
        expect!(PUSH, [path, value], 0, 2);
    }
    let file = call(&mut module, &mut b, &funcs, OPEN, &[path]);
    if expect_open_error {
        check(&mut b, file, IntCC::Equal, 1, 3);
    } else {
        // The signed result is negative exactly when the high-bit file
        // domain is selected. Never interpret arbitrary negative statuses
        // from the buffer ABI as file identity.
        check(&mut b, file, IntCC::SignedLessThan, 0, 4);
        let target = call(&mut module, &mut b, &funcs, NEW, &[eight]);
        check(&mut b, target, IntCC::SignedGreaterThan, 0, 5);
        let prefix = b.ins().iconst(ir::types::I64, 91);
        expect!(PUSH, [target, prefix], 0, 6);
        expect!(FILE_READ, [file, target, eight], -4, 7);
        expect!(FILE_READ, [file, target, zero], 0, 8);
        expect!(FILE_READ, [file, target, two], 2, 9);
        // Five requested, only one remaining: partial data, then EOF.
        let five = b.ins().iconst(ir::types::I64, 5);
        expect!(FILE_READ, [file, target, five], 1, 10);
        expect!(FILE_READ, [file, target, one], 0, 11);
        expect!(LEN, [target], 4, 12);
        expect!(CAP, [target], 8, 13);
        expect!(READ, [target, zero], 91, 14);
        for (i, &byte) in CONTENT.iter().enumerate() {
            let at = b.ins().iconst(ir::types::I64, i as i64 + 1);
            expect!(READ, [target, at], i64::from(byte), 15);
        }
        let four = b.ins().iconst(ir::types::I64, 4);
        expect!(READ, [target, four], -5, 16);
        expect!(CLOSE, [file], 0, 17);
        expect!(CLOSE, [file], -2, 18);
        expect!(FILE_READ, [file, target, zero], -2, 19);
        expect!(RELEASE, [target], 0, 20);
    }
    // Both open success and failure preserve the initialized path, including
    // uninitialized reserved slack. Dropping the path is independent of
    // retirement of the file capability.
    expect!(LEN, [path], PATH.len() as i64, 21);
    expect!(CAP, [path], PATH.len() as i64 + 4, 22);
    for (i, &byte) in PATH.iter().enumerate() {
        let at = b.ins().iconst(ir::types::I64, i as i64);
        expect!(READ, [path, at], i64::from(byte), 23);
    }
    expect!(READ, [path, path_len], -5, 24);
    expect!(RELEASE, [path], 0, 25);
    b.ins().return_(&[zero]);
    b.seal_all_blocks();
    b.finalize();
    module
        .define_function(entry, &mut context)
        .map_err(|e| e.to_string())?;
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    let imports = if expect_open_error {
        [NEW, PUSH, READ, LEN, CAP, RELEASE, OPEN]
            .map(|index| IMPORTS[index].0)
            .into()
    } else {
        IMPORTS.map(|(name, _)| name).into()
    };
    validate_object(&bytes, &imports, &["rable_main"].into())?;
    Ok(bytes)
}

#[test]
fn file_runtime_has_exact_optional_exports_in_all_combinations() {
    // All four configurations are intentionally compiler-owned and are
    // unavailable to source until the typed file verifier authorizes them.
    for utf8 in [false, true] {
        for bulk in [false, true] {
            file_runtime(utf8, bulk).unwrap();
        }
    }
    // The existing ordinary export allowlist still rejects a file-enabled
    // object; accidentally enabling the file ABI cannot go unnoticed.
    let bytes = file_runtime(false, false).unwrap();
    let base = FUNCTIONS.map(|(name, _)| name).into();
    assert!(validate_object(&bytes, &BTreeSet::new(), &base).is_err());
    compile_runtime().unwrap();
}

#[test]
fn fixed_cranelift_file_probe_observes_native_data_and_open_failure() {
    let work = tempfile::tempdir().unwrap();
    let normal = work.path().join("normal");
    let denied = work.path().join("denied");
    let path = work.path().join("input.bin");
    fs::write(&path, CONTENT).unwrap();
    let runtime = file_runtime(false, false).unwrap();
    link_parts(&fixture(false).unwrap(), Some(&runtime), None, &normal).unwrap();
    link_parts(&fixture(true).unwrap(), Some(&runtime), None, &denied).unwrap();
    let status = Command::new(&normal)
        .current_dir(work.path())
        .status()
        .unwrap();
    assert!(status.success(), "native file check failed: {status}");
    assert_eq!(fs::read(&path).unwrap(), CONTENT);

    // Probe and proc directory can fit, but the reopened fd cannot. The
    // executable must receive an ordinary open error and release the path.
    let status = Command::new("prlimit")
        .args(["--nofile=5:5", "--"])
        .arg(&denied)
        .current_dir(work.path())
        .status()
        .unwrap();
    assert!(
        status.success(),
        "native descriptor denial failed: {status}"
    );

    fs::remove_file(&path).unwrap();
    let status = Command::new(&denied)
        .current_dir(work.path())
        .status()
        .unwrap();
    assert!(status.success(), "native missing file failed: {status}");
    assert!(!path.exists());
}

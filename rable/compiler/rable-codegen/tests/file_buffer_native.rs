#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use cranelift_object::object::{Object, ObjectSymbol, read::elf::ElfFile64};
use std::{
    ffi::{OsStr, c_int, c_long, c_ulong},
    fs, io,
    os::unix::{ffi::OsStrExt, process::CommandExt},
    path::Path,
    process::Command,
};

const SOURCE: &str = include_str!("../../rable-mir/tests/fixtures/byte-buffer/file-read.rb");

fn prepare(source: &str) -> Result<rable_logic::VerifiedFileBuffer, String> {
    let program = rable_syntax::parse(source).map_err(|e| format!("{e:?}"))?;
    let (function, allowed) =
        rable_mir::byte_buffer::lower_source_file(&program).map_err(|e| format!("{e:?}"))?;
    assert!(rable_logic::verify_byte_buffer_multi(&function, &allowed).is_err());
    rable_logic::verify_byte_buffer_file(&function, &allowed).map_err(|e| format!("{e:?}"))
}

fn build(source: &str, output: &Path) -> Result<(), String> {
    let verified = prepare(source)?;
    rable_codegen::emit_file_buffer_elf(&verified, output)
}

fn file_exports(path: &Path) -> Vec<String> {
    let bytes = fs::read(path).unwrap();
    let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes).unwrap();
    let mut names: Vec<_> = elf
        .symbols()
        .filter_map(|s| s.name().ok())
        .filter(|name| name.starts_with("rable_file_"))
        .map(str::to_owned)
        .collect();
    names.sort();
    names
}

fn run(program: &Path, work: &Path) -> Option<i32> {
    Command::new(program)
        .current_dir(work)
        .status()
        .unwrap()
        .code()
}

// Test-only fault injection in the child before a static ELF exec. This
// simulates Linux read(2) returning EIO; all other operations remain
// unaffected. No file outside the temporary fixture is read.
#[repr(C)]
struct Filter {
    code: u16,
    jt: u8,
    jf: u8,
    k: u32,
}
#[repr(C)]
struct FilterProgram {
    len: u16,
    filter: *const Filter,
}
unsafe extern "C" {
    fn prctl(option: c_int, arg2: c_ulong, arg3: c_ulong, arg4: c_ulong, arg5: c_ulong) -> c_int;
    fn syscall(number: c_long, ...) -> c_long;
}

fn with_read_error(program: &Path, work: &Path) -> Option<i32> {
    let mut command = Command::new(program);
    command.current_dir(work);
    // SAFETY: pre_exec only performs async-signal-safe fixed syscalls
    // using stack storage. No heap, callbacks or shared mutable state.
    unsafe {
        command.pre_exec(|| {
            const PR_SET_NO_NEW_PRIVS: c_int = 38;
            const SYS_SECCOMP: c_long = 317;
            const SECCOMP_SET_MODE_FILTER: c_ulong = 1;
            const BPF_LD_W_ABS: u16 = 0x20;
            const BPF_JMP_JEQ_K: u16 = 0x15;
            const BPF_RET_K: u16 = 0x06;
            let filter = [
                Filter {
                    code: BPF_LD_W_ABS,
                    jt: 0,
                    jf: 0,
                    k: 0,
                },
                Filter {
                    code: BPF_JMP_JEQ_K,
                    jt: 0,
                    jf: 1,
                    k: 0,
                },
                Filter {
                    code: BPF_RET_K,
                    jt: 0,
                    jf: 0,
                    k: 0x0005_0005,
                }, // EIO
                Filter {
                    code: BPF_RET_K,
                    jt: 0,
                    jf: 0,
                    k: 0x7fff_0000,
                }, // allow
            ];
            let program = FilterProgram {
                len: filter.len() as u16,
                filter: filter.as_ptr(),
            };
            if prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0
                || syscall(
                    SYS_SECCOMP,
                    SECCOMP_SET_MODE_FILTER,
                    0 as c_ulong,
                    &program as *const FilterProgram,
                ) != 0
            {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    command.status().unwrap().code()
}

fn payload_source() -> String {
    // All ordinary data values are possible in the host model, but every
    // normal return must preserve the exact initialized count and payload.
    SOURCE
        .replace("result == 7 }", "result == 7 || result == 8 }")
        .replace(
            "let closed: bool = file_close(reader);\n            vec_drop(bytes);\n            if closed { return status; } else { return 7; }",
            r#"let closed: bool = file_close(reader);
            if closed {
                let length: u64 = vec_len(&bytes);
                let data: bool = status == 0;
                if data {
                    let one_actual: bool = actual == 1;
                    let one_length: bool = length == 1;
                    if one_actual {
                        if one_length {
                            let contents: u8 = vec_at(&bytes, 0);
                            let expected: bool = contents == 42;
                            vec_drop(bytes);
                            if expected { return 0; }
                            return 8;
                        }
                    }
                    vec_drop(bytes);
                    return 99;
                }
                let zero_actual: bool = actual == 0;
                let zero_length: bool = length == 0;
                vec_drop(bytes);
                if zero_actual {
                    if zero_length { return status; }
                }
                return 99;
            }
            vec_drop(bytes);
            return 7;"#,
        )
}

#[test]
fn native_file_source_checks_exact_data_eof_error_and_open_failure() {
    let work = tempfile::tempdir().unwrap();
    let output = work.path().join("file-read");
    build(&payload_source(), &output).unwrap();
    assert_eq!(
        file_exports(&output),
        [
            "rable_file_close",
            "rable_file_open_readonly",
            "rable_file_path_valid",
            "rable_file_read_into"
        ],
    );
    let path = work.path().join("a");
    assert_eq!(run(&output, work.path()), Some(3));
    fs::create_dir(&path).unwrap();
    assert_eq!(run(&output, work.path()), Some(3));
    fs::remove_dir(&path).unwrap();
    for (bytes, expected) in [(vec![42, 17], 0), (vec![255], 8), (vec![], 1)] {
        fs::write(&path, &bytes).unwrap();
        assert_eq!(run(&output, work.path()), Some(expected));
        assert_eq!(fs::read(&path).unwrap(), bytes);
    }
    fs::write(&path, [42]).unwrap();
    assert_eq!(with_read_error(&output, work.path()), Some(2));
    assert_eq!(fs::read(&path).unwrap(), [42]);
    let denied = Command::new("prlimit")
        .args(["--nofile=5:5", "--"])
        .arg(&output)
        .current_dir(work.path())
        .status()
        .unwrap();
    assert_eq!(denied.code(), Some(3));
}

#[test]
fn explicit_path_predicate_does_not_change_raw_file_open() {
    let work = tempfile::tempdir().unwrap();
    let strict = work.path().join("strict");
    let raw = work.path().join("raw");
    let source = SOURCE.replace("97", "255");
    build(&source, &strict).unwrap();
    let raw_source = source.replace(
        "let valid: bool = file_path_valid(&path);\n    let invalid: bool = valid == false;\n    if invalid { vec_drop(path); return 6; }",
        "",
    );
    build(&raw_source, &raw).unwrap();
    assert_eq!(
        file_exports(&raw),
        [
            "rable_file_close",
            "rable_file_open_readonly",
            "rable_file_read_into"
        ],
    );
    let filename = work.path().join(OsStr::from_bytes(&[255]));
    fs::write(&filename, [42]).unwrap();
    assert_eq!(run(&strict, work.path()), Some(6));
    assert_eq!(run(&raw, work.path()), Some(0));
    assert_eq!(fs::read(filename).unwrap(), [42]);
}

const EMPTY: &str = r#"
#[verified]
fn main() -> u8 effects [Alloc, Io]
ensures { result == 3 }
{
    let mut path: Vec<u8> = vec_empty::<u8>();
    let opened:Result<File,u8>=file_open_readonly(&path);
    match opened {
        Result::<File,u8>::Ok(f) => {
            let closed: bool = file_close(f);
            vec_drop(path);
            return 99;
        },
        Result::<File,u8>::Err(code) => {
            vec_drop(path);
            return code;
        }
    }
}
"#;

#[test]
fn empty_source_sentinel_is_bad_path_not_invalid_native_buffer() {
    let work = tempfile::tempdir().unwrap();
    let output = work.path().join("empty");
    build(EMPTY, &output).unwrap();
    assert_eq!(run(&output, work.path()), Some(3));
}

#[test]
fn file_proof_failures_leave_no_artifact() {
    let work = tempfile::tempdir().unwrap();
    let output = work.path().join("reject");
    let bad_request = SOURCE.replace("&mut bytes, 1, &mut actual", "&mut bytes, 2, &mut actual");
    assert!(build(&bad_request, &output).is_err());
    assert!(!output.exists());
    let wrong = SOURCE.replace(" || result == 1", "");
    assert!(build(&wrong, &output).is_err());
    assert!(!output.exists());
}

#[test]
fn file_source_releases_capability_on_real_destination_reservation_denial() {
    let work = tempfile::tempdir().unwrap();
    let output = work.path().join("allocation-denied");
    let source = SOURCE.replace(
        "vec_try_reserve(&mut bytes, 1)",
        "vec_try_reserve(&mut bytes, 1048576)",
    );
    build(&source, &output).unwrap();
    let path = work.path().join("a");
    fs::write(&path, [42]).unwrap();
    assert_eq!(run(&output, work.path()), Some(0));
    let denied = Command::new("prlimit")
        .args(["--as=524288:524288", "--"])
        .arg(&output)
        .current_dir(work.path())
        .status()
        .unwrap();
    assert_eq!(denied.code(), Some(5));
    assert_eq!(fs::read(path).unwrap(), [42]);
}

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use cranelift_object::object::{Object, ObjectSymbol, read::elf::ElfFile64};
use rable_mir::stream_loop::{self, StreamLoopPlan};
use std::{
    fs,
    io::{Seek, SeekFrom, Write},
    path::Path,
    process::{Command, Stdio},
};

fn build(plan: &StreamLoopPlan, path: &Path) {
    let verified = rable_logic::verify_bounded_stream(plan).unwrap();
    rable_codegen::emit_stream_loop_elf(&verified, path).unwrap();
}

fn file_run(image: &Path, data: &[u8]) -> (i32, u64) {
    let mut input = tempfile::tempfile().unwrap();
    input.write_all(data).unwrap();
    input.seek(SeekFrom::Start(0)).unwrap();
    let result = Command::new(image)
        .stdin(Stdio::from(input.try_clone().unwrap()))
        .stdout(Stdio::piped())
        .output()
        .unwrap();
    assert!(result.stdout.is_empty());
    let consumed = input.stream_position().unwrap();
    (result.status.code().unwrap(), consumed)
}

#[test]
fn actual_source_loop_reads_only_bound_and_stops_at_eof_or_error() {
    let source = include_str!("../../rable-mir/tests/fixtures/byte-buffer/bounded-stream-loop.rb");
    let ast = rable_syntax::parse(source).unwrap();
    let plan = stream_loop::lower_source(&ast).unwrap();
    assert_eq!(plan.limit, 64);
    let work = tempfile::tempdir().unwrap();
    let image = work.path().join("stream");
    build(&plan, &image);

    // Check the emitted process has the ordinary byte-buffer and scalar
    // I/O objects, but none of the experimental bulk stream/UTF8 helpers.
    let bytes = fs::read(&image).unwrap();
    let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes).unwrap();
    let globals: Vec<_> = elf.symbols().filter_map(|s| s.name().ok()).collect();
    for required in [
        "rable_buffer_push",
        "rable_buffer_release",
        "rable_io_read_byte",
    ] {
        assert!(globals.contains(&required));
    }
    for absent in [
        "rable_buffer_read_stdin",
        "rable_buffer_write_stdout",
        "rable_buffer_append_from",
        "rable_buffer_utf8_valid",
    ] {
        assert!(!globals.contains(&absent));
    }
    assert!(elf.section_by_name(".interp").is_none());

    for size in [0, 1, 7, 63, 64, 65, 257] {
        let data: Vec<u8> = (0..size).map(|i| (i * 197 + 255) as u8).collect();
        let wanted = size.min(64);
        assert_eq!(
            file_run(&image, &data),
            (wanted, wanted as u64),
            "size={size}"
        );
    }

    // Reading from a closed descriptor is an error, not data. No byte
    // is appended, so the exact normal result remains zero.
    let failed = Command::new("bash")
        .args(["-c", "exec \"$1\" 0<&-", "rable-stream-test"])
        .arg(&image)
        .output()
        .unwrap();
    assert_eq!(failed.status.code(), Some(0));
    assert!(failed.stdout.is_empty());

    // Nonblocking input with the writer still open: after two data
    // responses the third syscall returns EAGAIN. Distinguish that
    // error from EOF and ensure prior initialized length survives.
    let script = r#"
import os, subprocess, sys
read, write = os.pipe()
try:
    os.set_blocking(read, False)
    assert os.write(write, b'\x00\xff') == 2
    run = subprocess.run([sys.argv[1]], stdin=read, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, timeout=5, check=False)
    assert (run.returncode, run.stdout) == (2, b''), (run.returncode, run.stderr)
    try:
        extra = os.read(read, 1)
    except BlockingIOError:
        pass
    else:
        raise AssertionError(extra)
finally:
    os.close(read)
    os.close(write)
"#;
    assert!(
        Command::new("python3")
            .args(["-c", script])
            .arg(&image)
            .status()
            .unwrap()
            .success()
    );
}

#[test]
fn zero_bound_never_consumes_input_and_one_bound_consumes_exactly_one() {
    let work = tempfile::tempdir().unwrap();
    for limit in [0, 1] {
        let image = work.path().join(format!("bound-{limit}"));
        let plan = StreamLoopPlan::canonical(limit).unwrap();
        build(&plan, &image);
        assert_eq!(file_run(&image, &[255, 0, 128]), (limit as i32, limit));
    }
}

#[test]
fn actual_initial_reservation_denial_consumes_no_bytes() {
    let work = tempfile::tempdir().unwrap();
    let image = work.path().join("denied");
    build(&StreamLoopPlan::canonical(64).unwrap(), &image);

    let data = [42; 80];
    assert_eq!(file_run(&image, &data), (64, 64));
    let mut input = tempfile::tempfile().unwrap();
    input.write_all(&data).unwrap();
    let mut denied = false;
    // The closed pilot reserves at most 64 bytes (= one native page).
    // Calibrate an actual address-space limit where the static executable
    // still starts but that mapping is denied. Do not treat loader failure
    // or a signal as an ordinary zero result.
    for limit in (128 * 1024..=512 * 1024).rev().step_by(4096) {
        input.seek(SeekFrom::Start(0)).unwrap();
        let observed = Command::new("prlimit")
            .arg(format!("--as={limit}:{limit}"))
            .args(["--core=0:0", "--"])
            .arg(&image)
            .stdin(Stdio::from(input.try_clone().unwrap()))
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .output()
            .unwrap();
        let consumed = input.stream_position().unwrap();
        match observed.status.code() {
            Some(64) => assert_eq!(consumed, 64),
            Some(0) => {
                assert_eq!(consumed, 0);
                assert!(observed.stdout.is_empty());
                denied = true;
                println!("actual initial reserve denial at RLIMIT_AS={limit}");
                break;
            }
            // Lower limits can prevent image startup. Do not accept those
            // as successful contract observations.
            None | Some(126 | 127) => (),
            unexpected => panic!("unexpected status {unexpected:?} at {limit}"),
        }
    }
    assert!(
        denied,
        "no ordinary native reservation-denial exit observed"
    );
}

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use cranelift_object::object::{Object, ObjectSymbol, read::elf::ElfFile64};
use rable_mir::bulk_stream_loop::{self, BulkStreamPlan, MAX_BULK_BYTES};
use std::{
    fs,
    io::{Seek, SeekFrom, Write},
    path::Path,
    process::{Command, Stdio},
};

fn build(plan: &BulkStreamPlan, output: &Path) {
    let verified = rable_logic::verify_bounded_bulk_stream(plan).unwrap();
    rable_codegen::emit_bulk_stream_loop_elf(&verified, output).unwrap();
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
    (
        result.status.code().unwrap(),
        input.stream_position().unwrap(),
    )
}

#[test]
fn actual_bulk_source_consumes_exactly_the_bound_and_stops_at_eof() {
    let source = include_str!("../../rable-mir/tests/fixtures/byte-buffer/bulk-stream-loop.rb");
    let ast = rable_syntax::parse(source).unwrap();
    let plan = bulk_stream_loop::lower_source(&ast).unwrap();
    assert_eq!(plan.limit, MAX_BULK_BYTES);

    let work = tempfile::tempdir().unwrap();
    let image = work.path().join("bulk");
    build(&plan, &image);

    let bytes = fs::read(&image).unwrap();
    let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes).unwrap();
    let globals: Vec<_> = elf.symbols().filter_map(|s| s.name().ok()).collect();
    for required in [
        "rable_buffer_read_stdin",
        "rable_buffer_write_stdout",
        "rable_buffer_release",
    ] {
        assert!(globals.contains(&required));
    }
    for absent in [
        "rable_io_read_byte",
        "rable_io_write_byte",
        "rable_buffer_utf8_valid",
        "rable_buffer_append_from",
    ] {
        assert!(!globals.contains(&absent));
    }
    assert!(elf.section_by_name(".interp").is_none());

    // Observe both actual process exit and the shared regular-file offset.
    // The full result exceeds Linux's exit-byte width, so only its low
    // byte is compared here. The private codegen test and independent
    // machine model observe the full returned word separately.
    for size in [0, 1, 7, 255, 256, 1023, 4095, 4096, 4097, 5000] {
        let data: Vec<u8> = (0..size).map(|i| (i * 197 + 255) as u8).collect();
        let wanted = size.min(MAX_BULK_BYTES as usize);
        assert_eq!(
            file_run(&image, &data),
            ((wanted & 255) as i32, wanted as u64),
            "size={size}"
        );
    }

    // Closed descriptor: no ordinary data, result 0.
    let failed = Command::new("bash")
        .args(["-c", "exec \"$1\" 0<&-", "rable-bulk-test"])
        .arg(&image)
        .output()
        .unwrap();
    assert_eq!(failed.status.code(), Some(0));
    assert!(failed.stdout.is_empty());
}

#[test]
fn zero_and_one_bound_consume_only_the_requested_extent() {
    let work = tempfile::tempdir().unwrap();
    for limit in [0, 1] {
        let image = work.path().join(format!("bound-{limit}"));
        build(&BulkStreamPlan::canonical(limit).unwrap(), &image);
        assert_eq!(file_run(&image, &[255, 0, 128]), (limit as i32, limit));
    }
}

#[test]
fn repeated_short_reads_and_error_after_prefix_use_actual_not_requested_count() {
    let work = tempfile::tempdir().unwrap();
    let image = work.path().join("short");
    build(&BulkStreamPlan::canonical(MAX_BULK_BYTES).unwrap(), &image);

    // Linux packet-mode pipe preserves the small packet boundaries; every
    // packet is less than the remaining request, so no packet tail is lost.
    // A nonblocking writer with select timeout avoids waiting indefinitely
    // if a regressed executable stops after its first short read.
    let script = r#"
import os, select, subprocess, sys
r,w = os.pipe2(os.O_DIRECT)
process = None
try:
    process = subprocess.Popen([sys.argv[1]], stdin=r, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE)
    os.set_blocking(w, False)
    packets = [bytes([0,255,1]), bytes([194]), bytes([162,240,159,146,169,128,255]), bytes([4,0]), bytes([1,2,3,4])]
    for packet in packets:
        _, ready, _ = select.select([], [w], [], 5)
        assert ready
        assert os.write(w, packet) == len(packet)
    os.close(w)
    w = None
    stdout, stderr = process.communicate(timeout=5)
    assert (process.returncode, stdout) == (sum(map(len,packets)), b''), (process.returncode, stderr)
    assert os.read(r, 1) == b''
finally:
    if w is not None:
        os.close(w)
    os.close(r)
    if process is not None and process.poll() is None:
        process.kill()
        process.wait(timeout=5)

# A distinct ordinary nonblocking pipe supplies five bytes but has an
# open writer, so the second request returns EAGAIN rather than EOF.
r,w = os.pipe()
try:
    os.set_blocking(r, False)
    assert os.write(w, b'\x00\xff\x80\x01\x7f') == 5
    completed = subprocess.run([sys.argv[1]], stdin=r, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, timeout=5, check=False)
    assert (completed.returncode, completed.stdout) == (5,b''), (completed.returncode, completed.stderr)
    try:
        extra = os.read(r, 1)
    except BlockingIOError:
        pass
    else:
        raise AssertionError(extra)
finally:
    os.close(r)
    os.close(w)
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
fn actual_bulk_reservation_failure_returns_before_input() {
    let work = tempfile::tempdir().unwrap();
    let image = work.path().join("denied");
    build(&BulkStreamPlan::canonical(MAX_BULK_BYTES).unwrap(), &image);
    let mut input = tempfile::tempfile().unwrap();
    input
        .write_all(&vec![42; MAX_BULK_BYTES as usize + 64])
        .unwrap();
    let mut denied = false;
    for limit in (128 * 1024..=512 * 1024).rev().step_by(4096) {
        input.seek(SeekFrom::Start(0)).unwrap();
        let status = Command::new("prlimit")
            .arg(format!("--as={limit}:{limit}"))
            .args(["--core=0:0", "--"])
            .arg(&image)
            .stdin(Stdio::from(input.try_clone().unwrap()))
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .unwrap();
        let consumed = input.stream_position().unwrap();
        match status.code() {
            Some(0) if consumed == MAX_BULK_BYTES => (),
            Some(0) if consumed == 0 => {
                denied = true;
                println!("actual bulk reserve denial at RLIMIT_AS={limit}");
                break;
            }
            // Abnormal startup failures are never treated as proof-admitted
            // denial; continue looking for a normal zero-result image.
            None | Some(126 | 127) => (),
            unexpected => {
                panic!("unexpected status {unexpected:?}, consumed={consumed}, limit={limit}")
            }
        }
    }
    assert!(
        denied,
        "no ordinary native bulk reservation denial observed"
    );
}

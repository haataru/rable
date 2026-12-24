//! Handwritten local decoder fixtures. Never execute these on the host.
use rable_x86_model::{
    FileClosePolicy, FileOpenOutcome, FileOpenPolicy, FilePolicy, OpenFailure, model_linux_elf,
    model_linux_file_elf,
};

const BASE: u64 = 0x40_0000;
fn put(b: &mut [u8], i: usize, n: usize, v: u64) {
    b[i..i + n].copy_from_slice(&v.to_le_bytes()[..n]);
}
fn elf(text: &[u8]) -> Vec<u8> {
    let mut b = vec![0; 128];
    b.extend_from_slice(text);
    let end = b.len() as u64;
    b[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    for (i, n, v) in [
        (16, 2, 2),
        (18, 2, 62),
        (20, 4, 1),
        (24, 8, BASE + 128),
        (32, 8, 64),
        (52, 2, 64),
        (54, 2, 56),
        (56, 2, 1),
        (64, 4, 1),
        (68, 4, 5),
        (80, 8, BASE),
        (88, 8, BASE),
        (96, 8, end),
        (104, 8, end),
        (112, 8, 4096),
    ] {
        put(&mut b, i, n, v);
    }
    b
}
fn exit_rax(code: &mut Vec<u8>) {
    code.extend([0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]);
}
fn probe(terminated: bool, flags: u32) -> Vec<u8> {
    let mut b = vec![0xc6, 0x44, 0x24, 0xf8, b'a']; // [rsp-8]='a'
    if terminated {
        b.extend([0xc6, 0x44, 0x24, 0xf9, 0]);
    }
    b.extend([
        0x48, 0x8d, 0x74, 0x24, 0xf8, // lea rsi,[rsp-8]
        0x48, 0xc7, 0xc7, 0x9c, 0xff, 0xff, 0xff, // rdi = -100
        0xba, // mov edx,flags
    ]);
    b.extend(flags.to_le_bytes());
    b.extend([0x41, 0xba, 0, 0, 0, 0, 0xb8, 1, 1, 0, 0, 0x0f, 0x05]); // r10d=0, eax=openat, syscall
    b
}
fn policy(open: FileOpenPolicy) -> FilePolicy<'static> {
    FilePolicy {
        path: b"a",
        open,
        read: None,
        close: FileClosePolicy::Closed,
        allow_mmap_at_most: 0,
    }
}

#[test]
fn decoded_probe_reads_only_modeled_initialized_path_and_rejects_leaks() {
    let mut b = probe(true, 0x2a0000);
    exit_rax(&mut b);
    let image = elf(&b);
    assert!(model_linux_elf(&image, 64).is_err());
    let obs = model_linux_file_elf(
        &image,
        64,
        policy(FileOpenPolicy::Deny(OpenFailure::ProbeOpen)),
    )
    .unwrap();
    assert_eq!(
        obs.open.unwrap().outcome,
        FileOpenOutcome::Denied(OpenFailure::ProbeOpen)
    );
    assert!(obs.descriptors.is_empty());
    assert_eq!(obs.elf.exit_arg, (-2i64) as u64);
    assert!(
        model_linux_file_elf(&image, 64, policy(FileOpenPolicy::Opened))
            .unwrap_err()
            .contains("live or incomplete")
    );
    let mut wrong = policy(FileOpenPolicy::Deny(OpenFailure::ProbeOpen));
    wrong.path = b"b";
    assert!(
        model_linux_file_elf(&image, 64, wrong)
            .unwrap_err()
            .contains("unsupported open path")
    );
    let mut b = probe(false, 0x2a0000);
    exit_rax(&mut b);
    assert!(
        model_linux_file_elf(&elf(&b), 64, policy(FileOpenPolicy::Opened))
            .unwrap_err()
            .contains("unspecified file pathname byte")
    );
    let mut b = probe(true, 0x280000);
    exit_rax(&mut b);
    assert!(
        model_linux_file_elf(&elf(&b), 64, policy(FileOpenPolicy::Opened))
            .unwrap_err()
            .contains("unsupported open path")
    );
}

fn statx_fixture(known: bool) -> Vec<u8> {
    let mut b = probe(true, 0x2a0000);
    b.extend([
        0x48, 0x89, 0xc7, // rdi=probe descriptor
        0x48, 0x81, 0xec, 0, 2, 0, 0, // sub rsp,512
        0x48, 0xc7, 0x44, 0x24, 8, 0x5a, 0, 0, 0, // preexisting bytes overwritten/forgotten
        0x48, 0xbe, // mov rsi,readonly empty string
    ]);
    let patch = b.len();
    b.extend([0; 8]);
    b.extend([
        0xba, 0, 0x11, 0, 0, // flags=0x1100
        0x41, 0xba, 1, 1, 0, 0, // mask=0x101
        0x49, 0x89, 0xe0, // r8=rsp
        0xb8, 0x4c, 1, 0, 0, 0x0f, 0x05, // statx
    ]);
    if known {
        b.extend([0x8b, 0x1c, 0x24]);
    }
    // ebx=[rsp], known mask
    else {
        b.extend([0x8b, 0x5c, 0x24, 8]);
    } // unspecified other field
    b.extend([
        0xbf, 17, 0, 0, 0, 0xb8, 3, 0, 0, 0, 0x0f,
        0x05, // close probe after modeled missing mask
        0x48, 0x89, 0xdf, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, // exit(ebx)
    ]);
    let empty = BASE + 128 + b.len() as u64;
    b[patch..patch + 8].copy_from_slice(&empty.to_le_bytes());
    b.push(0);
    elf(&b)
}

#[test]
fn metadata_initializes_only_known_fields_and_never_uses_old_scratch_bytes() {
    let policy = policy(FileOpenPolicy::Deny(OpenFailure::ProbeMissingMask));
    let obs = model_linux_file_elf(&statx_fixture(true), 128, policy).unwrap();
    assert_eq!(obs.elf.exit_arg, 0);
    assert_eq!(
        obs.open.unwrap().outcome,
        FileOpenOutcome::Denied(OpenFailure::ProbeMissingMask)
    );
    assert_eq!(obs.descriptors.len(), 2);
    assert!(
        model_linux_file_elf(&statx_fixture(false), 128, policy)
            .unwrap_err()
            .contains("uninitialized stack read")
    );
}

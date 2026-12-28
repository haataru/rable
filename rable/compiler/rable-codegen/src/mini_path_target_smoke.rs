//! Separate fixed output smoke, reachable only after the actual six-case
//! compiler acceptance. Normal tests construct no executable and spawn no
//! generated image. No public admission or externally supplied paths.
use super::*;
use std::io::Read;
use std::os::fd::AsRawFd;
use std::os::unix::process::CommandExt;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const SUCCESSES: [FixedPathCase; 4] = [
    FixedPathCase::Literal,
    FixedPathCase::Product,
    FixedPathCase::Binding,
    FixedPathCase::Wrap,
];

fn expected_status(case: FixedPathCase, observation: &ElfObservation) -> Result<u8, String> {
    if !SUCCESSES.contains(&case) || case.spec().compiler_exit != 0 {
        return Err("only exact successful output cases admitted to smoke".into());
    }
    let full = case
        .spec()
        .full_target_exit
        .ok_or("fixed target full result missing")?;
    if observation.exit_arg != full || observation.exit != full as u8 {
        return Err("fixed target model status differs".into());
    }
    Ok(full as u8)
}

/// Still data only: check each observed output against the exact compiler's
/// retained model evidence and the independent source-specific target oracle.
fn check_evidence(target: &FixedTarget<'_>, evidence: &FixedCaseEvidence) -> Result<u8, String> {
    if target.case != evidence.case
        || target.bytes != evidence.delivered
        || target.bytes != evidence.proposed
        || evidence.target.as_ref() != Some(&target.observation)
        || compare_target(target.case, &target.bytes, &evidence.delivered)? != target.observation
    {
        return Err("fixed physical output/model evidence mismatch".into());
    }
    expected_status(target.case, &target.observation)
}

fn check_mode(target: &FixedTarget<'_>, mode: u32) -> Result<(), String> {
    let mut expected = target.held.identity;
    if expected.mode & 0o7777 != 0o400 || !matches!(mode, 0o400 | 0o500) {
        return Err("fixed target unexpected permission transition".into());
    }
    expected.mode = (expected.mode & !0o7777) | mode;
    let path = target.batch.dir.path().join(target.case.spec().output);
    let check = || -> Result<(), String> {
        target.batch.check_directory()?;
        let named = fs::symlink_metadata(&path).map_err(|why| why.to_string())?;
        if !named.is_file()
            || Identity::from(&named) != expected
            || Identity::from(&target.held.file.metadata().map_err(|why| why.to_string())?)
                != expected
        {
            return Err("fixed target name/held inode identity differs".into());
        }
        Ok(())
    };
    check()?;
    let named = OpenOptions::new()
        .read(true)
        .custom_flags(O_NOFOLLOW)
        .open(&path)
        .map_err(|why| why.to_string())?;
    for file in [&target.held.file, &named] {
        if Identity::from(&file.metadata().map_err(|why| why.to_string())?) != expected {
            return Err("fixed target opened inode identity differs".into());
        }
        let mut read = vec![0; target.bytes.len()];
        file.read_exact_at(&mut read, 0)
            .map_err(|why| why.to_string())?;
        if read != target.bytes
            || Identity::from(&file.metadata().map_err(|why| why.to_string())?) != expected
        {
            return Err("fixed target inode bytes changed".into());
        }
    }
    check()
}

// Linux x86-64, private fixed original output fd only. No shell, external
// command, user argv, or output pathname can select an executable. The child
// can have no output file growth; unexpected stdout/stderr fails the smoke.
fn run_retained_output(target: &FixedTarget<'_>) -> Result<u8, String> {
    check_mode(target, 0o500)?;
    let fd = target.held.file.as_raw_fd();
    let cwd_fd = target.batch.dir_handle.as_raw_fd();
    if fd < 3 || cwd_fd < 3 || fd == cwd_fd {
        return Err("fixed target/directory fd not distinct from standard IO".into());
    }
    #[repr(C)]
    struct Limit {
        current: u64,
        maximum: u64,
    }
    unsafe extern "C" {
        fn setrlimit(resource: i32, limits: *const Limit) -> i32;
        fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        fn fchdir(fd: i32) -> i32;
        fn umask(mask: u32) -> u32;
    }
    let mut process = Command::new(format!("/proc/self/fd/{fd}"));
    process
        .env_clear()
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    // SAFETY: Linux x86-64 constants and ABI; child-only async-signal-safe
    // calls. Only the exact retained read-only target descriptor survives.
    unsafe {
        process.pre_exec(move || {
            for (resource, bound) in [
                (0, 1),                // CPU time in seconds
                (1, 0),                // file size
                (4, 0),                // core size
                (9, 64 * 1024 * 1024), // address space
            ] {
                let limit = Limit {
                    current: bound,
                    maximum: bound,
                };
                if setrlimit(resource, &limit) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
            }
            umask(0o077);
            if fchdir(cwd_fd) != 0 || fcntl(fd, 2, 0i32) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let mut child = process.spawn().map_err(|why| why.to_string())?;
    let deadline = Instant::now() + Duration::from_secs(5);
    let exit = loop {
        if Instant::now() >= deadline {
            let _ = child.kill();
            child.wait().map_err(|why| why.to_string())?;
            return Err("fixed target child deadline exceeded".into());
        }
        match child.try_wait() {
            Ok(Some(status)) => {
                break status
                    .code()
                    .and_then(|code| u8::try_from(code).ok())
                    .ok_or("fixed target child did not exit normally")?;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(why) => {
                let _ = child.kill();
                child.wait().map_err(|e| e.to_string())?;
                return Err(why.to_string());
            }
        }
    };
    // The exact decoded target cannot spawn descendants; after the sole
    // process is reaped, a one-byte read suffices to reject any output.
    let mut byte = [0u8; 1];
    if child
        .stdout
        .take()
        .ok_or("fixed target stdout absent")?
        .read(&mut byte)
        .map_err(|why| why.to_string())?
        != 0
        || child
            .stderr
            .take()
            .ok_or("fixed target stderr absent")?
            .read(&mut byte)
            .map_err(|why| why.to_string())?
            != 0
    {
        return Err("fixed target unexpectedly wrote stdout or stderr".into());
    }
    Ok(exit)
}

fn run_target_once(target: &FixedTarget<'_>, evidence: &FixedCaseEvidence) -> Result<u8, String> {
    let expected = check_evidence(target, evidence)?;
    target.check_retained()?;
    struct Refreeze<'a>(&'a File);
    impl Drop for Refreeze<'_> {
        fn drop(&mut self) {
            let _ = self.0.set_permissions(fs::Permissions::from_mode(0o400));
        }
    }
    let guard = Refreeze(&target.held.file);
    target
        .held
        .file
        .set_permissions(fs::Permissions::from_mode(0o500))
        .map_err(|why| why.to_string())?;
    let result = run_retained_output(target).and_then(|status| {
        check_mode(target, 0o500)?;
        if status != expected {
            return Err("fixed target physical low-byte status differs".into());
        }
        Ok(status)
    });
    target
        .held
        .file
        .set_permissions(fs::Permissions::from_mode(0o400))
        .map_err(|why| why.to_string())?;
    drop(guard);
    target.check_retained()?;
    result
}

#[test]
fn exact_target_smoke_catalog_status_checks_without_launch() {
    for (case, expected) in SUCCESSES.into_iter().zip([42, 42, 42, 255]) {
        let bytes = expected_target(case).unwrap();
        let mut observation = compare_target(case, &bytes, &bytes).unwrap();
        assert_eq!(expected_status(case, &observation).unwrap(), expected);
        // Same observable low byte is not evidence for the full modeled word.
        observation.exit_arg ^= 256;
        assert!(expected_status(case, &observation).is_err());
    }
    let bytes = expected_target(FixedPathCase::Existing).unwrap();
    let observation = compare_target(FixedPathCase::Existing, &bytes, &bytes).unwrap();
    assert!(expected_status(FixedPathCase::Existing, &observation).is_err());
    assert!(expected_status(FixedPathCase::Malformed, &observation).is_err());
}

#[test]
fn exact_retained_target_mode_and_inode_checks_without_launch() {
    // Synthetic oracle data exercises only the no-launch checks, not the
    // private compiler-completion gate or any permission to execute it.
    let batch = FixedBatch::stage().unwrap();
    let case = FixedPathCase::Literal;
    let spec = case.spec();
    let path = batch.dir.path().join(spec.output);
    let bytes = expected_target(case).unwrap();
    let original = create(&path, &bytes, 0o600, batch.uid).unwrap();
    let target = batch.check_after_case(case, 0, &bytes).unwrap().unwrap();
    assert_eq!(target.held.identity.ino, original.identity.ino);
    check_mode(&target, 0o400).unwrap();
    assert!(check_mode(&target, 0o500).is_err());
    fs::set_permissions(&path, fs::Permissions::from_mode(0o600)).unwrap();
    assert!(check_mode(&target, 0o400).is_err());
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).unwrap();
    check_mode(&target, 0o400).unwrap();
    let alias = batch.dir.path().join("duplicate");
    fs::hard_link(&path, alias).unwrap();
    assert!(check_mode(&target, 0o400).is_err());
}

#[test]
#[ignore = "requires separate explicit approval for all six compiler and four fixed target processes"]
fn private_fixed_mini_generated_target_process_four_cases_only() {
    assert_eq!(
        std::env::var("RABLE_FIXED_MINI_COMPILER_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-six-cases"),
        "same-batch compiler prerequisite requires explicit opt-in"
    );
    assert_eq!(
        std::env::var("RABLE_FIXED_MINI_TARGET_ACCEPTANCE").as_deref(),
        Ok("approved-fixed-four-targets"),
        "output smoke requires a separate explicit opt-in"
    );
    let preflight = FixedModelPreflight::prepare().expect("exact six-case compiler model");
    let batch = FixedBatch::stage().expect("fixed private directory");
    let targets = preflight
        .run_fixed_physical_in(&batch)
        .expect("all six actual compiler cases must pass before any target launch");
    assert_eq!(targets.len(), SUCCESSES.len());
    assert!(targets.iter().map(|t| t.case).eq(SUCCESSES));
    let verify_batch = || {
        preflight.check_retained().unwrap();
        batch.check_inventory(&FixedPathCase::ALL).unwrap();
        for target in &targets {
            target.check_retained().unwrap();
            let evidence = preflight
                .cases
                .iter()
                .find(|e| e.case == target.case)
                .unwrap();
            check_evidence(target, evidence).unwrap();
        }
    };
    let mut statuses = Vec::new();
    for target in &targets {
        verify_batch();
        let evidence = preflight
            .cases
            .iter()
            .find(|e| e.case == target.case)
            .unwrap();
        statuses.push(run_target_once(target, evidence).expect("fixed original target smoke"));
        verify_batch();
    }
    assert_eq!(statuses, [42, 42, 42, 255]);
    eprintln!("fixed original target Linux exit bytes: {statuses:?}");
}

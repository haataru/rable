//! Ignored controlled Linux acceptance of only the exact retained compiler
//! fixture. The ordinary suite performs the identity/model-only tests.
use super::*;
use std::io::{Read, Seek, Write};
use std::os::unix::fs::MetadataExt;
use std::time::{Duration, Instant};
const N: usize = 4096;
const SENTINEL: &[u8] = b"checked fold does not consume stdin";
const TOTAL: Duration = Duration::from_secs(30);
const ONE: Duration = Duration::from_secs(5);

struct Case {
    input: Option<Vec<u8>>,
    expected: u8,
}
fn cases() -> [Case; 6] {
    let data = (0..N)
        .map(|i| (i.wrapping_mul(173).wrapping_add(255)) as u8)
        .collect::<Vec<_>>();
    let mut full = data;
    full[N - 1] = 13;
    let checksum = |b: &[u8]| (b.iter().map(|&v| u64::from(v)).sum::<u64>() % 128) as u8;
    let make = |n: usize| Case {
        input: Some(full[..n].to_vec()),
        expected: checksum(&full[..n]),
    };
    let mut oversize = full.clone();
    oversize.push(91);
    [
        Case {
            input: None,
            expected: 131,
        },
        make(0),
        make(17),
        make(257),
        make(N),
        Case {
            input: Some(oversize),
            expected: 132,
        },
    ]
}
struct Ready<'a, 'p> {
    original: &'a object::Original<'p>,
    cases: [Case; 6],
}
impl<'a, 'p> Ready<'a, 'p> {
    fn new(original: &'a object::Original<'p>) -> Result<Self, String> {
        original.check()?;
        let proof = original.proof();
        let pure = lower_standalone(
            &rable_syntax::parse(SOURCE).map_err(|e| format!("fixed fold fixture parse: {e:?}"))?,
        )
        .map_err(|e| format!("fixed fold fixture projection: {e:?}"))?;
        let plan = FileValidatorPlan::canonical(file_acquisition_lower::PATH, N as u64)
            .map_err(|e| format!("fixed fold fixture plan: {e:?}"))?;
        if proof.acquisition().plan() != &plan || proof.projection() != pure.projection() {
            return Err("physical fold requires exact fixed fixture source and acquisition".into());
        }
        let frame = original.descriptor();
        let image = original.bytes();
        let fixtures = cases();
        // Both whole-read and deliberately fragmented schedules must
        // independently match the source, transport reference, literal
        // transitions and decoded instructions of this very original.
        for c in &fixtures {
            original.check()?;
            if let Some(content) = &c.input {
                for part in [N, 7] {
                    let n = content.len().min(N);
                    let mut reads = content[..n]
                        .chunks(part)
                        .map(FileValidatorRead::Data)
                        .collect::<Vec<_>>();
                    let expected = if content.len() > N {
                        reads.push(FileValidatorRead::Data(&content[N..]));
                        Err(Transport::TooLong)
                    } else {
                        reads.push(FileValidatorRead::Eof);
                        Ok(content.as_slice())
                    };
                    let code = expected
                        .map(|b| (b.iter().map(|&v| u64::from(v)).sum::<u64>() % 128) as u8)
                        .unwrap_or_else(Transport::code);
                    if code != c.expected {
                        return Err("physical fold literal mismatch".into());
                    }
                    compare(proof, image, &frame, policy(N as u64, &reads), expected);
                    let mut close = policy(N as u64, &reads);
                    close.close = FileClosePolicy::Error;
                    compare(proof, image, &frame, close, Err(Transport::CloseError));
                }
            } else {
                let mut missing = policy(N as u64, &[]);
                missing.open = FileOpenPolicy::Deny(OpenFailure::ProbeOpen);
                compare(proof, image, &frame, missing, Err(Transport::OpenDenied));
            }
            original.check()?;
        }
        for limit in [0, 9] {
            let mut denied = policy(N as u64, &[]);
            denied.allow_mmap_at_most = limit;
            compare(
                proof,
                image,
                &frame,
                denied,
                Err(Transport::AllocationDenied),
            );
        }
        for stage in OpenFailure::ALL {
            let mut denied = policy(N as u64, &[]);
            denied.open = FileOpenPolicy::Deny(stage);
            compare(proof, image, &frame, denied, Err(Transport::OpenDenied));
        }
        let full = fixtures[4].input.as_ref().ok_or("missing full scratch")?;
        let probe = [FileValidatorRead::Data(full), FileValidatorRead::Error];
        for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
            let mut error = policy(N as u64, &probe);
            error.close = close;
            compare(
                proof,
                image,
                &frame,
                error,
                Err(if close == FileClosePolicy::Closed {
                    Transport::ReadError
                } else {
                    Transport::CloseError
                }),
            );
        }
        for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
            let reads = [FileValidatorRead::Data(&[255]), FileValidatorRead::Error];
            let mut error = policy(N as u64, &reads);
            error.close = close;
            compare(
                proof,
                image,
                &frame,
                error,
                Err(if close == FileClosePolicy::Closed {
                    Transport::ReadError
                } else {
                    Transport::CloseError
                }),
            );
        }
        if model_closed_file_fold_elf(image, 5_000_000, policy(N as u64, &[]), &frame).is_ok()
            || model_closed_file_fold_elf(
                image,
                5_000_000,
                policy(N as u64, &[FileValidatorRead::Data(&[])]),
                &frame,
            )
            .is_ok()
        {
            return Err("physical fold incomplete/malformed model accepted".into());
        }
        original.check()?;
        Ok(Self {
            original,
            cases: fixtures,
        })
    }
    fn run(self) -> Result<(), String> {
        let deadline = Instant::now() + TOTAL;
        for c in &self.cases {
            self.original.check()?;
            let actual = run_original(&self, c, deadline);
            self.original.check()?;
            if actual? != c.expected {
                return Err(format!(
                    "physical fold return differs from independent literal {}",
                    c.expected
                ));
            }
        }
        Ok(())
    }
}
type Identity = (u64, u64, u64);
fn identity(path: &Path) -> Option<Identity> {
    let m = fs::symlink_metadata(path).ok()?;
    (m.is_file() && m.nlink() == 1).then_some((m.dev(), m.ino(), m.len()))
}
fn absent(path: &Path) -> bool {
    fs::symlink_metadata(path).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
}
fn same(path: &Path, bytes: &[u8], id: Identity) -> Result<bool, String> {
    if identity(path) != Some(id) || id.2 != bytes.len() as u64 {
        return Ok(false);
    }
    let mut contents = vec![];
    fs::File::open(path)
        .map_err(|e| e.to_string())?
        .take(id.2 + 1)
        .read_to_end(&mut contents)
        .map_err(|e| e.to_string())?;
    Ok(contents == bytes && identity(path) == Some(id))
}
fn create(path: &Path, bytes: &[u8]) -> Result<Identity, String> {
    let mut f = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .map_err(|e| e.to_string())?;
    f.write_all(bytes).map_err(|e| e.to_string())?;
    let m = f.metadata().map_err(|e| e.to_string())?;
    let id = (m.dev(), m.ino(), m.len());
    if !same(path, bytes, id)? {
        return Err("created scratch fixture differs".into());
    }
    Ok(id)
}
fn run_original(gate: &Ready<'_, '_>, c: &Case, total: Instant) -> Result<u8, String> {
    let dir = tempfile::tempdir_in(gate.original.directory()).map_err(|e| e.to_string())?;
    let file = dir.path().join("input.txt");
    let stdin_path = dir.path().join("stdin");
    let stdout_path = dir.path().join("stdout");
    let stderr_path = dir.path().join("stderr");
    let file_id = c.input.as_ref().map(|b| create(&file, b)).transpose()?;
    if file_id.is_none() && !absent(&file) {
        return Err("intentional missing scratch input exists".into());
    }
    let input_id = create(&stdin_path, SENTINEL)?;
    let out_id = create(&stdout_path, &[])?;
    let err_id = create(&stderr_path, &[])?;
    let mut stdin = fs::File::open(&stdin_path).map_err(|e| e.to_string())?;
    let stdout = fs::OpenOptions::new()
        .write(true)
        .open(&stdout_path)
        .map_err(|e| e.to_string())?;
    let stderr = fs::OpenOptions::new()
        .write(true)
        .open(&stderr_path)
        .map_err(|e| e.to_string())?;
    let deadline = (Instant::now() + ONE).min(total);
    if Instant::now() >= deadline {
        return Err("physical fold timeout before child".into());
    }
    gate.original.check()?;
    let mut child = Command::new("/usr/bin/prlimit")
        .args([
            "--core=0:0",
            "--fsize=4096:4096",
            "--cpu=2:2",
            "--nofile=64:64",
            "--",
        ])
        .arg(gate.original.path())
        .env_clear()
        .current_dir(dir.path())
        .stdin(stdin.try_clone().map_err(|e| e.to_string())?)
        .stdout(stdout)
        .stderr(stderr)
        .spawn()
        .map_err(|e| e.to_string())?;
    let bounded = || {
        fs::read_dir(dir.path())
            .ok()
            .and_then(|entries| entries.collect::<Result<Vec<_>, _>>().ok())
            .is_some_and(|entries| entries.len() == if c.input.is_some() { 4 } else { 3 })
            && identity(&stdin_path) == Some(input_id)
            && identity(&stdout_path) == Some(out_id)
            && identity(&stderr_path) == Some(err_id)
            && file_id.map_or_else(|| absent(&file), |id| identity(&file) == Some(id))
    };
    let code = loop {
        match child.try_wait() {
            Ok(Some(s)) if bounded() && Instant::now() < deadline => break s,
            Ok(None) if bounded() && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("physical fold exceeded scratch or time limits".into());
            }
        }
    };
    let unchanged = match (&c.input, file_id) {
        (Some(b), Some(id)) => same(&file, b, id)?,
        (None, None) => absent(&file),
        _ => false,
    };
    if !unchanged
        || !same(&stdin_path, SENTINEL, input_id)?
        || stdin.stream_position().map_err(|e| e.to_string())? != 0
        || !bounded()
        || Instant::now() >= deadline
    {
        return Err("physical fold scratch contents/descriptor changed".into());
    }
    code.code()
        .and_then(|v| u8::try_from(v).ok())
        .ok_or_else(|| format!("physical fold child did not exit normally: {code:?}"))
}
fn proof() -> VerifiedFileFold {
    let pure = lower_standalone(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let plan = FileValidatorPlan::canonical(file_acquisition_lower::PATH, N as u64).unwrap();
    verify_file_fold(&pure, &plan).unwrap()
}

#[test]
fn bounded_file_fold_retained_physical_marker_without_launch() {
    let proof = proof();
    let original = object::Original::new(&proof).unwrap();
    let ready = Ready::new(&original).unwrap();
    assert_eq!(ready.cases.len(), 6);
    assert_eq!(
        ready.cases.iter().map(|c| c.expected).collect::<Vec<_>>(),
        [131, 0, 87, 127, 59, 132]
    );
}
#[test]
fn bounded_file_fold_changed_original_refused_before_launch() {
    let proof = proof();
    let original = object::Original::new(&proof).unwrap();
    fs::set_permissions(original.path(), fs::Permissions::from_mode(0o400)).unwrap();
    assert!(Ready::new(&original).is_err());
    fs::set_permissions(original.path(), fs::Permissions::from_mode(0o600)).unwrap();
    let mut file = fs::OpenOptions::new()
        .append(true)
        .open(original.path())
        .unwrap();
    file.write_all(&[0]).unwrap();
    drop(file);
    fs::set_permissions(original.path(), fs::Permissions::from_mode(0o500)).unwrap();
    assert!(Ready::new(&original).is_err());
    let original = object::Original::new(&proof).unwrap();
    fs::rename(
        original.path(),
        original.directory().join("retired-original"),
    )
    .unwrap();
    create(original.path(), original.bytes()).unwrap();
    fs::set_permissions(original.path(), fs::Permissions::from_mode(0o500)).unwrap();
    assert!(Ready::new(&original).is_err());
    let altered = SOURCE.replace("flag:!s.flag", "flag:s.flag");
    assert_ne!(altered, SOURCE);
    let pure = lower_standalone(&rable_syntax::parse(&altered).unwrap()).unwrap();
    let altered = verify_file_fold(&pure, proof.acquisition().plan()).unwrap();
    let original = object::Original::new(&altered).unwrap();
    assert!(Ready::new(&original).is_err());
}
#[test]
#[ignore = "controlled Linux child: explicitly run only after private same-image model gate review"]
fn bounded_file_fold_controlled_linux_after_exact_same_image_model() {
    let proof = proof();
    let original = object::Original::new(&proof).unwrap();
    Ready::new(&original).unwrap().run().unwrap();
}

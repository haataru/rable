//! Controlled private Linux acceptance. The normal tests stop at the model
//! gate. The one ignored physical case requires separate explicit clearance.
use super::*;
use rable_semantics::bounded_file_fold_reference::Transport;
use std::io::{Read, Seek, Write};
use std::os::unix::fs::MetadataExt;
use std::time::{Duration, Instant};

const N: usize = 4096;
const SENTINEL: &[u8] = b"checked report does not consume stdin";
const TOTAL: Duration = Duration::from_secs(30);
const ONE: Duration = Duration::from_secs(5);

struct Case {
    input: Option<Vec<u8>>,
    readonly_output: bool,
    stdout: Vec<u8>,
    code: u8,
}
fn cases() -> [Case; 7] {
    let full = (0..N)
        .map(|i| (i.wrapping_mul(31).wrapping_add(127) % 256) as u8)
        .collect::<Vec<_>>();
    let make = |n| {
        let b = full[..n].to_vec();
        let (_, stdout, code) = expected(&b);
        Case {
            input: Some(b),
            readonly_output: false,
            stdout,
            code,
        }
    };
    let mut oversize = full.clone();
    oversize.push(77);
    [
        Case {
            input: None,
            readonly_output: false,
            stdout: vec![],
            code: 131,
        },
        make(0),
        make(17),
        make(257),
        make(N),
        Case {
            input: Some(oversize),
            readonly_output: false,
            stdout: vec![],
            code: 132,
        },
        Case {
            input: Some(full[..17].to_vec()),
            readonly_output: true,
            stdout: vec![],
            code: 136,
        },
    ]
}
fn policy<'a>(reads: &'a [FileValidatorRead<'a>]) -> FileValidatorPolicy<'a> {
    FileValidatorPolicy {
        max_bytes: N as u64,
        open: FileOpenPolicy::Opened,
        reads,
        close: FileClosePolicy::Closed,
        allow_mmap_at_most: N as u64,
    }
}
fn observe(
    original: &object::ReportOriginal<'_>,
    p: FileValidatorPolicy<'_>,
    writes: &[ReportWriteReply],
    data: Option<&[u8]>,
) -> Result<u8, String> {
    original.check()?;
    let code = check(
        original.proof,
        &original.image,
        &original.frame,
        p,
        writes,
        data,
    );
    original.check()?;
    Ok(code)
}
fn should_reject(
    img: &[u8],
    p: FileValidatorPolicy<'_>,
    f: &FileFoldReportFrame,
    writes: &[ReportWriteReply],
) -> bool {
    model_closed_file_fold_report_elf(img, 5_000_000, p, f, writes).is_err()
}
fn exact_reason(
    image: &[u8],
    p: FileValidatorPolicy<'_>,
    frame: &FileFoldReportFrame,
    writes: &[ReportWriteReply],
    expected: &str,
) -> Result<(), String> {
    let error = model_closed_file_fold_report_elf(image, 5_000_000, p, frame, writes)
        .err()
        .ok_or("physical report model accepted incomplete/malformed schedule")?;
    let suffix = error
        .strip_prefix(expected)
        .and_then(|s| s.strip_prefix(" at 0x"))
        .and_then(|s| s.strip_suffix(" (Syscall)"));
    if error == expected
        || suffix.is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
    {
        Ok(())
    } else {
        Err(format!(
            "physical report expected negative {expected}, got {error}"
        ))
    }
}
struct Ready<'a, 'p> {
    original: &'a object::ReportOriginal<'p>,
    cases: [Case; 7],
}
impl<'a, 'p> Ready<'a, 'p> {
    fn new(original: &'a object::ReportOriginal<'p>) -> Result<Self, String> {
        original.check()?;
        let source = format!("{}\n{FORMATTER}", model_cases::SOURCE);
        let pure = lower_report_standalone(
            &rable_syntax::parse(&source).map_err(|e| format!("fixture parse: {e:?}"))?,
        )
        .map_err(|e| format!("fixture projection: {e:?}"))?;
        let abi = original.proof.private_abi()?;
        let plan = FileValidatorPlan::canonical(file_acquisition_lower::PATH, N as u64)
            .map_err(|e| format!("fixture plan: {e:?}"))?;
        if abi.fold().acquisition() != &plan
            || abi.fold().program() != pure.fold().projection()
            || abi.formatter_program() != pure.projection()
        {
            return Err("physical FileFold report exact source or acquisition differs".into());
        }

        let fixtures = cases();
        let sample = fixtures[2]
            .input
            .as_deref()
            .ok_or("missing small fixture")?;
        let full = fixtures[4].input.as_deref().ok_or("missing full fixture")?;
        let small = [FileValidatorRead::Data(sample), FileValidatorRead::Eof];
        let success = [ReportWriteReply::Success; 16];
        // Same immutable 4096-capacity image checks every actual physical
        // input under both whole and fragmented acquisitions; independent
        // report words, exact byte history, partial prefixes, and exit.
        for c in &fixtures {
            if let Some(content) = &c.input {
                for part in [N, 7] {
                    let n = content.len().min(N);
                    let mut reads = content[..n]
                        .chunks(part)
                        .map(FileValidatorRead::Data)
                        .collect::<Vec<_>>();
                    let data = if content.len() > N {
                        reads.push(FileValidatorRead::Data(&content[N..]));
                        None
                    } else {
                        reads.push(FileValidatorRead::Eof);
                        Some(content.as_slice())
                    };
                    let writing = if c.readonly_output {
                        &[ReportWriteReply::Error][..]
                    } else {
                        &success[..]
                    };
                    if observe(original, policy(&reads), writing, data)? != c.code {
                        return Err("literal physical case status differs from model".into());
                    }
                    if observe(
                        original,
                        FileValidatorPolicy {
                            close: FileClosePolicy::Error,
                            ..policy(&reads)
                        },
                        &success,
                        None,
                    )? != Transport::CloseError.code()
                    {
                        return Err("physical model close precedence differs".into());
                    }
                }
            } else if observe(
                original,
                FileValidatorPolicy {
                    open: FileOpenPolicy::Deny(OpenFailure::ProbeOpen),
                    ..policy(&[])
                },
                &success,
                None,
            )? != c.code
            {
                return Err("physical model missing-file mismatch".into());
            }
        }
        // Every possible first failed output byte on this exact held image.
        for n in 0..16 {
            for terminal in [ReportWriteReply::ZeroProgress, ReportWriteReply::Error] {
                let mut writes = vec![ReportWriteReply::Success; n];
                writes.extend([terminal, ReportWriteReply::Success]);
                if observe(original, policy(&small), &writes, Some(sample))? != 136 {
                    return Err("physical model partial write status differs".into());
                }
            }
        }
        for why in OpenFailure::ALL {
            if observe(
                original,
                FileValidatorPolicy {
                    open: FileOpenPolicy::Deny(why),
                    ..policy(&[])
                },
                &success,
                None,
            )? != Transport::OpenDenied.code()
            {
                return Err("physical model open-denial differs".into());
            }
        }
        for cap in [0, 9] {
            if observe(
                original,
                FileValidatorPolicy {
                    allow_mmap_at_most: cap,
                    ..policy(&[])
                },
                &success,
                None,
            )? != Transport::AllocationDenied.code()
            {
                return Err("physical model allocation-denial differs".into());
            }
        }
        let direct = [FileValidatorRead::Error];
        let late = [FileValidatorRead::Data(sample), FileValidatorRead::Error];
        let probe = [FileValidatorRead::Data(full), FileValidatorRead::Error];
        for reads in [&direct[..], &late[..], &probe[..]] {
            for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
                let code = if close == FileClosePolicy::Closed {
                    Transport::ReadError.code()
                } else {
                    Transport::CloseError.code()
                };
                if observe(
                    original,
                    FileValidatorPolicy {
                        close,
                        ..policy(reads)
                    },
                    &success,
                    None,
                )? != code
                {
                    return Err("physical model read error or close precedence differs".into());
                }
            }
        }
        let image = &original.image;
        let frame = &original.frame;
        use rable_semantics::{
            bounded_file_fold_reference::Completion as FoldCompletion,
            bounded_file_report_reference::{Completion as ReportCompletion, WriteCompletion},
            file_validator_reference::{Fault, Incomplete},
        };
        let schedule = |reads| Schedule {
            path_reserve: ReserveOutcome::Available,
            main_reserve: ReserveOutcome::Available,
            probe_reserve: ReserveOutcome::Available,
            open: OpenResponse::Opened,
            reads,
            close: CloseResponse::Closed,
            release: ReleaseOutcome::Released,
        };
        let small_ref = [ReadResponse::Data(sample), ReadResponse::Eof];
        let reference = original
            .proof
            .interpret(schedule(&small_ref), &[])
            .map_err(|e| format!("missing write reference: {e:?}"))?;
        if reference.completion != ReportCompletion::Write(WriteCompletion::Incomplete)
            || !reference.formatter_attempted
            || !reference.events.is_empty()
            || !reference.delivered.is_empty()
        {
            return Err("physical missing write reference completion differs".into());
        }
        let missing = original
            .proof
            .interpret(schedule(&[]), &[WriteReply::Progress(1)])
            .map_err(|e| format!("missing read reference: {e:?}"))?;
        let malformed = original
            .proof
            .interpret(
                schedule(&[ReadResponse::Data(&[])]),
                &[WriteReply::Progress(1)],
            )
            .map_err(|e| format!("malformed read reference: {e:?}"))?;
        if missing.fold.completion
            != FoldCompletion::AcquisitionIncomplete(Incomplete::MissingReadResponse)
            || malformed.fold.completion
                != FoldCompletion::AcquisitionFault(Fault::MalformedData {
                    requested: N as u64,
                    actual: 0,
                })
            || [&missing, &malformed].iter().any(|r| {
                r.formatter_attempted || !r.events.is_empty() || !r.fold.attempted.is_empty()
            })
        {
            return Err("physical missing or malformed read reference completion differs".into());
        }
        exact_reason(
            image,
            policy(&small),
            frame,
            &[],
            "report write schedule exhausted (inconclusive)",
        )?;
        exact_reason(
            image,
            policy(&[]),
            frame,
            &success,
            "file validator read schedule exhausted (inconclusive)",
        )?;
        exact_reason(
            image,
            policy(&[FileValidatorRead::Data(&[])]),
            frame,
            &success,
            "file validator supplied data outside bounds (inconclusive)",
        )?;
        let mut changed = frame.clone();
        changed.formatter_site = frame.write_site;
        if !should_reject(image, policy(&small), &changed, &success) {
            return Err("physical model accepted changed descriptor".into());
        }
        for site in [frame.formatter_site, frame.write_site] {
            if !should_reject(&without_call(image, site), policy(&small), frame, &success) {
                return Err("physical model accepted skipped report role".into());
            }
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
            let result = run_original(&self, c, deadline);
            self.original.check()?;
            result?;
        }
        Ok(())
    }
}

type Id = (u64, u64);
fn metadata(path: &Path) -> Option<(Id, u64)> {
    let m = fs::symlink_metadata(path).ok()?;
    (m.is_file() && m.nlink() == 1).then_some(((m.dev(), m.ino()), m.len()))
}
fn absent(path: &Path) -> bool {
    fs::symlink_metadata(path).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
}
fn same(path: &Path, bytes: &[u8], id: Id) -> Result<bool, String> {
    if metadata(path) != Some((id, bytes.len() as u64)) {
        return Ok(false);
    }
    let mut actual = vec![];
    fs::File::open(path)
        .map_err(|e| e.to_string())?
        .take(bytes.len() as u64 + 1)
        .read_to_end(&mut actual)
        .map_err(|e| e.to_string())?;
    Ok(actual == bytes && metadata(path) == Some((id, bytes.len() as u64)))
}
fn create(path: &Path, bytes: &[u8]) -> Result<Id, String> {
    let mut file = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .map_err(|e| e.to_string())?;
    file.write_all(bytes).map_err(|e| e.to_string())?;
    let m = file.metadata().map_err(|e| e.to_string())?;
    let id = (m.dev(), m.ino());
    if !same(path, bytes, id)? {
        return Err("created scratch fixture differs".into());
    }
    Ok(id)
}
fn run_original(gate: &Ready<'_, '_>, c: &Case, total: Instant) -> Result<(), String> {
    let dir = tempfile::tempdir_in(gate.original.directory.path()).map_err(|e| e.to_string())?;
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())?;
    let input = dir.path().join("input.txt");
    let stdin_path = dir.path().join("stdin");
    let stdout_path = dir.path().join("stdout");
    let stderr_path = dir.path().join("stderr");
    let input_id = c.input.as_ref().map(|b| create(&input, b)).transpose()?;
    if input_id.is_none() && !absent(&input) {
        return Err("missing scratch unexpectedly exists".into());
    }
    let stdin_id = create(&stdin_path, SENTINEL)?;
    let stdout_id = create(&stdout_path, &[])?;
    let stderr_id = create(&stderr_path, &[])?;
    let mut stdin = fs::File::open(&stdin_path).map_err(|e| e.to_string())?;
    // A read-only scratch FILE descriptor is the only physical denied
    // stdout case. No device, pipe races, or forced partial writes.
    let stdout = if c.readonly_output {
        fs::File::open(&stdout_path)
    } else {
        fs::OpenOptions::new().write(true).open(&stdout_path)
    }
    .map_err(|e| e.to_string())?;
    let stderr = fs::OpenOptions::new()
        .write(true)
        .open(&stderr_path)
        .map_err(|e| e.to_string())?;
    let deadline = (Instant::now() + ONE).min(total);
    if Instant::now() >= deadline {
        return Err("physical report timeout before child".into());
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
        .arg(&gate.original.path)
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
            .and_then(|e| e.collect::<Result<Vec<_>, _>>().ok())
            .is_some_and(|e| e.len() == if c.input.is_some() { 4 } else { 3 })
            && metadata(&stdin_path) == Some((stdin_id, SENTINEL.len() as u64))
            && metadata(&stdout_path).is_some_and(|(id, len)| id == stdout_id && len <= 16)
            && metadata(&stderr_path) == Some((stderr_id, 0))
            && input_id.map_or_else(
                || absent(&input),
                |id| metadata(&input) == Some((id, c.input.as_ref().unwrap().len() as u64)),
            )
    };
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) if bounded() && Instant::now() < deadline => break s,
            Ok(None) if bounded() && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("physical report exceeded scratch/output/time limits".into());
            }
        }
    };
    let unchanged = match (&c.input, input_id) {
        (Some(b), Some(id)) => same(&input, b, id)?,
        (None, None) => absent(&input),
        _ => false,
    };
    if !unchanged
        || !same(&stdin_path, SENTINEL, stdin_id)?
        || stdin.stream_position().map_err(|e| e.to_string())? != 0
        || !same(&stdout_path, &c.stdout, stdout_id)?
        || !same(&stderr_path, &[], stderr_id)?
        || !bounded()
        || Instant::now() >= deadline
        || status.code() != Some(i32::from(c.code))
    {
        return Err(format!(
            "physical report exact status/content mismatch, expected {}",
            c.code
        ));
    }
    Ok(())
}

fn proof_for(source: &str) -> VerifiedFileFoldReport {
    let pure = lower_report_standalone(&rable_syntax::parse(source).unwrap()).unwrap();
    verify_fixed_file_fold_report(&pure, N as u64).unwrap()
}
fn proof() -> VerifiedFileFoldReport {
    proof_for(&format!("{}\n{FORMATTER}", model_cases::SOURCE))
}

#[test]
fn report_retained_physical_marker_without_launch() {
    let proof = proof();
    let original = object::ReportOriginal::new(&proof).unwrap();
    let gate = Ready::new(&original).unwrap();
    assert_eq!(gate.cases.len(), 7);
    assert_eq!(
        gate.cases.iter().map(|c| c.code).collect::<Vec<_>>(),
        [131, 0, 103, 127, 0, 132, 136]
    );
    assert_eq!(&gate.cases[2].stdout, b"sum%10: 3 (ok) \n");
    assert_eq!(&gate.cases[3].stdout, b"sum%10: 7");
    assert_eq!(&gate.cases[4].stdout, b"sum%10: 0");
    assert_eq!(
        gate.cases
            .iter()
            .map(|c| c.stdout.len())
            .collect::<Vec<_>>(),
        [0, 0, 16, 9, 9, 0, 0]
    );
}
#[test]
fn report_changed_original_refused_before_launch() {
    let proof = proof();
    let original = object::ReportOriginal::new(&proof).unwrap();
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o400)).unwrap();
    assert!(Ready::new(&original).is_err());
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o600)).unwrap();
    let mut f = fs::OpenOptions::new()
        .append(true)
        .open(&original.path)
        .unwrap();
    f.write_all(&[0]).unwrap();
    drop(f);
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o500)).unwrap();
    assert!(Ready::new(&original).is_err());
    let original = object::ReportOriginal::new(&proof).unwrap();
    fs::rename(
        &original.path,
        original.directory.path().join("retired-original"),
    )
    .unwrap();
    create(&original.path, &original.image).unwrap();
    fs::set_permissions(&original.path, fs::Permissions::from_mode(0o500)).unwrap();
    assert!(Ready::new(&original).is_err());
    let altered = proof_for(&format!(
        "{}\n{}",
        model_cases::SOURCE,
        FORMATTER.replace("2322221545502373235", "2322221545502373236")
    ));
    let original = object::ReportOriginal::new(&altered).unwrap();
    assert!(Ready::new(&original).is_err());
}

#[test]
#[ignore = "controlled Linux child: explicitly run only after private same-image model gate review"]
fn bounded_file_fold_report_controlled_linux_after_exact_same_image_model() {
    let proof = proof();
    let original = object::ReportOriginal::new(&proof).unwrap();
    Ready::new(&original).unwrap().run().unwrap();
}

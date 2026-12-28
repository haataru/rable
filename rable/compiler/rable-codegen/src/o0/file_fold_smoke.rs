//! Fixed private own register Fold/Report Linux comparison. Only these ten
//! original normal regular-file/overflow runs, after full retained model
//! gates; no arbitrary path, input or argument, no external process access.
use super::{
    Candidate, FUEL, R, Source, err,
    tests::{FOLD, FORMATTER, corpus, policy},
};
use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
use rable_mir::pure_file_fold::{lower_report_standalone, lower_standalone};
use rable_semantics::{FileValidatorRead, ReportWriteReply};
use std::{
    fs::{self, File, OpenOptions},
    io::{Seek, Write},
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
    path::Path,
    process::Command,
    time::{Duration, Instant},
};
const N: u64 = 4096;
const LENGTHS: [usize; 5] = [0, 17, 257, 4096, 4097];
const SENTINEL: &[u8] = b"unused fixed stdin";
const O_NOFOLLOW: i32 = 0o400000;
fn io(e: std::io::Error) -> String {
    e.to_string()
}
#[derive(Debug)]
struct Case {
    data: Vec<u8>,
    status: u8,
    stdout: Vec<u8>,
}
fn expected(c: &Candidate<'_>, report: bool) -> R<Vec<Case>> {
    c.check()?;
    let full = [ReportWriteReply::Success; 16];
    let writes = if report { &full[..] } else { &[] };
    let mut cases = vec![];
    for len in LENGTHS {
        let data = (0..len as u64)
            .map(|i| (i.wrapping_mul(173).wrapping_add(255)) as u8)
            .collect::<Vec<_>>();
        let reads = if len > N as usize {
            vec![
                FileValidatorRead::Data(&data[..N as usize]),
                FileValidatorRead::Data(&data[N as usize..]),
            ]
        } else if len == 0 {
            vec![FileValidatorRead::Eof]
        } else {
            vec![FileValidatorRead::Data(&data), FileValidatorRead::Eof]
        };
        let observed = c.run(policy(N, &reads), writes, FUEL)?;
        let want = if len > N as usize {
            132
        } else {
            (data.iter().map(|&b| u64::from(b)).sum::<u64>() % 128) as u8
        };
        if observed.exit != want
            || observed.closure.backedges != if len > N as usize { 0 } else { len }
            || (!report && !observed.stdout.is_empty())
            || observed.stdout.len() > 16
        {
            return Err(err("fixed original source/actual preflight differs"));
        }
        cases.push(Case {
            data,
            status: observed.exit,
            stdout: observed.stdout,
        });
    }
    c.check()?;
    Ok(cases)
}
struct Ready<'p> {
    candidate: Candidate<'p>,
    cases: Vec<Case>,
}
impl<'p> Ready<'p> {
    fn new(source: Source<'p>) -> R<Self> {
        let report = matches!(source, Source::Report(_));
        let candidate = Candidate::new(source)?;
        let counts = corpus(&candidate, N, report)?;
        if counts
            != if report {
                (80, 3, 25218)
            } else {
                (48, 2, 25186)
            }
        {
            return Err(err("exact original 4096 preflight corpus differs"));
        }
        let cases = expected(&candidate, report)?;
        Ok(Self { candidate, cases })
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Id {
    dev: u64,
    ino: u64,
    mode: u32,
    uid: u32,
    links: u64,
}
impl Id {
    fn of(m: &fs::Metadata) -> Self {
        Self {
            dev: m.dev(),
            ino: m.ino(),
            mode: m.mode(),
            uid: m.uid(),
            links: m.nlink(),
        }
    }
}
struct Held {
    path: std::path::PathBuf,
    file: File,
    id: Id,
}
impl Held {
    fn create(dir: &Path, name: &str, bytes: &[u8]) -> R<Self> {
        let path = dir.join(name);
        let mut writer = OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .custom_flags(O_NOFOLLOW)
            .open(&path)
            .map_err(io)?;
        writer.write_all(bytes).map_err(io)?;
        let id = Id::of(&writer.metadata().map_err(io)?);
        drop(writer);
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(O_NOFOLLOW)
            .open(&path)
            .map_err(io)?;
        let result = Self { path, file, id };
        result.exact(bytes)?;
        Ok(result)
    }
    fn bounded(&self, max: usize) -> bool {
        let same = |m: fs::Metadata| {
            m.is_file() && Id::of(&m) == self.id && self.id.links == 1 && m.len() <= max as u64
        };
        self.file.metadata().ok().is_some_and(same)
            && fs::symlink_metadata(&self.path).ok().is_some_and(same)
    }
    fn exact(&self, want: &[u8]) -> R<()> {
        if !self.bounded(want.len()) || self.file.metadata().map_err(io)?.len() != want.len() as u64
        {
            return Err(err("fixed scratch inode/len differs"));
        }
        let mut got = vec![0; want.len()];
        self.file.read_exact_at(&mut got, 0).map_err(io)?;
        if got != want || !self.bounded(want.len()) {
            return Err(err("fixed scratch bytes differ"));
        }
        Ok(())
    }
    fn writer(&self) -> R<File> {
        let f = OpenOptions::new()
            .write(true)
            .custom_flags(O_NOFOLLOW)
            .open(&self.path)
            .map_err(io)?;
        if Id::of(&f.metadata().map_err(io)?) != self.id {
            return Err(err("fixed output writer differs"));
        }
        Ok(f)
    }
}
struct Refreeze<'a>(&'a File);
impl Drop for Refreeze<'_> {
    fn drop(&mut self) {
        let _ = self.0.set_permissions(fs::Permissions::from_mode(0o400));
    }
}
fn one(c: &Candidate<'_>, case: &Case, total: Instant) -> R<()> {
    c.check()?;
    let dir = tempfile::tempdir_in(c.dir.path()).map_err(io)?;
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).map_err(io)?;
    let source = Held::create(dir.path(), "input.txt", &case.data)?;
    let mut stdin = Held::create(dir.path(), "stdin", SENTINEL)?;
    let stdout = Held::create(dir.path(), "stdout", &[])?;
    let stderr = Held::create(dir.path(), "stderr", &[])?;
    let deadline = (Instant::now() + Duration::from_secs(3)).min(total);
    if deadline <= Instant::now() {
        return Err(err("fixed physical deadline"));
    }
    let bounded = || {
        source.bounded(case.data.len())
            && stdout.bounded(16)
            && stderr.bounded(0)
            && fs::read_dir(dir.path())
                .ok()
                .and_then(|it| it.collect::<Result<Vec<_>, _>>().ok())
                .is_some_and(|v| v.len() == 4)
    };
    if !bounded() {
        return Err(err("fixed scratch changed before launch"));
    }
    c.held
        .set_permissions(fs::Permissions::from_mode(0o500))
        .map_err(io)?;
    let freeze = Refreeze(&c.held);
    c.check_mode(0o500)?;
    let mut child = Command::new("/usr/bin/prlimit")
        .args([
            "--core=0:0",
            "--fsize=4096:4096",
            "--cpu=2:2",
            "--nofile=64:64",
            "--",
        ])
        .arg(&c.path)
        .env_clear()
        .current_dir(dir.path())
        .stdin(stdin.file.try_clone().map_err(io)?)
        .stdout(stdout.writer()?)
        .stderr(stderr.writer()?)
        .spawn()
        .map_err(io)?;
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) if bounded() && Instant::now() < deadline => break s,
            Ok(None) if bounded() && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(err("fixed file smoke deadline or scratch extent"));
            }
        }
    };
    c.check_mode(0o500)?;
    drop(freeze);
    c.check()?;
    source.exact(&case.data)?;
    stdin.exact(SENTINEL)?;
    stdout.exact(&case.stdout)?;
    stderr.exact(&[])?;
    if stdin.file.stream_position().map_err(io)? != 0
        || status.code() != Some(i32::from(case.status))
    {
        return Err(err("fixed physical status or unused stdin differs"));
    }
    println!(
        "own fixed regular file length={} status={} stdout={:?}",
        case.data.len(),
        case.status,
        case.stdout
    );
    Ok(())
}
fn preflight() -> R<(usize, usize)> {
    let pure = lower_standalone(&rable_syntax::parse(FOLD).map_err(|why| format!("{why:?}"))?)
        .map_err(|why| format!("{why:?}"))?;
    let p = verify_fixed_file_fold(&pure, N).map_err(|why| format!("{why:?}"))?;
    let prepared = Ready::new(Source::Fold(&p))?;
    let src = format!("{FOLD}\n{FORMATTER}");
    let pure =
        lower_report_standalone(&rable_syntax::parse(&src).map_err(|why| format!("{why:?}"))?)
            .map_err(|why| format!("{why:?}"))?;
    let p = verify_fixed_file_fold_report(&pure, N).map_err(|why| format!("{why:?}"))?;
    let prepared_report = Ready::new(Source::Report(&p))?;
    prepared.candidate.check()?;
    prepared_report.candidate.check()?;
    Ok((prepared.cases.len(), prepared_report.cases.len()))
}
#[test]
fn fixed_own_fold_report_model_preflight_only() {
    assert_eq!(preflight().unwrap(), (5, 5));
}
#[test]
#[ignore = "explicit fixed own Fold/Report Linux comparison after exact model preflight"]
fn fixed_own_fold_report_register_linux_after_model() {
    let pure = lower_standalone(&rable_syntax::parse(FOLD).unwrap()).unwrap();
    let proof = verify_fixed_file_fold(&pure, N).unwrap();
    let fold = Ready::new(Source::Fold(&proof)).unwrap();
    let src = format!("{FOLD}\n{FORMATTER}");
    let pure = lower_report_standalone(&rable_syntax::parse(&src).unwrap()).unwrap();
    let proof = verify_fixed_file_fold_report(&pure, N).unwrap();
    let report = Ready::new(Source::Report(&proof)).unwrap();
    // Both retained exact images finish all model preflight before either is
    // allowed to transition to executable mode. No retry on failure.
    let total = Instant::now() + Duration::from_secs(20);
    for ready in [&fold, &report] {
        for case in &ready.cases {
            one(&ready.candidate, case, total).unwrap();
        }
    }
}

//! One explicitly ignored fixed ordinary Linux smoke, on the same retained
//! own-O0 image after its complete original model/corpus preflight. No
//! caller-provided paths, launch parameters or publication capability.
use super::{Candidate, Preflight, R, Scratch, err, preflight};
use std::{
    fs,
    io::{Read, Seek, Write},
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::Path,
    process::Command,
    time::{Duration, Instant},
};
const PER_CHILD: Duration = Duration::from_secs(5);
const TOTAL_CHILD: Duration = Duration::from_secs(20);
const INPUT_SENTINEL: &[u8] = b"unused checked file prefix build stdin";

struct NativeReady<'a, 'p> {
    candidate: &'a Candidate<'p>,
    preflight: Preflight,
}
impl<'a, 'p> NativeReady<'a, 'p> {
    fn new(candidate: &'a Candidate<'p>) -> R<Self> {
        let preflight = preflight(candidate)?;
        candidate.check_bytes()?;
        Ok(Self {
            candidate,
            preflight,
        })
    }
    fn complete(self) -> R<Vec<u8>> {
        self.candidate.check_bytes()?;
        // Use the actually held inode, not a copied image or a new build.
        // Transition mode only after full preflight. Always restore 0400.
        let file = fs::File::open(&self.candidate.path).map_err(|why| why.to_string())?;
        let meta = file.metadata().map_err(|why| why.to_string())?;
        if meta.dev() != self.candidate.device || meta.ino() != self.candidate.inode {
            return Err(err("open retained inode changed"));
        }
        file.set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|why| why.to_string())?;
        let result = (|| {
            self.candidate.check_mode(0o500)?;
            let deadline = Instant::now() + TOTAL_CHILD;
            let mut actuals = Vec::new();
            for c in &self.preflight.cases {
                self.candidate.check_mode(0o500)?;
                let status = run_original(&self, c, deadline);
                self.candidate.check_mode(0o500)?;
                let status = status?;
                if status != c.expected {
                    return Err(format!(
                        "own prefix fixed process exit {status}, expected {}",
                        c.expected
                    ));
                }
                actuals.push(status);
            }
            Ok(actuals)
        })();
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|why| why.to_string())?;
        self.candidate.check_bytes()?;
        result
    }
}
fn fingerprint(path: &Path) -> Option<(u64, u64, u64)> {
    let m = fs::symlink_metadata(path).ok()?;
    m.is_file().then_some((m.dev(), m.ino(), m.len()))
}
fn absent(path: &Path) -> bool {
    fs::symlink_metadata(path).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
}
fn content_matches(path: &Path, content: &[u8], id: (u64, u64, u64)) -> Result<bool, String> {
    if fingerprint(path) != Some(id) || id.2 != content.len() as u64 {
        return Ok(false);
    }
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    let mut bytes = Vec::new();
    file.take(content.len() as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    Ok(bytes == content && fingerprint(path) == Some(id))
}
fn create_new(path: &Path, content: &[u8]) -> Result<(u64, u64, u64), String> {
    let mut f = fs::OpenOptions::new()
        .create_new(true)
        .write(true)
        .open(path)
        .map_err(|e| e.to_string())?;
    f.write_all(content).map_err(|e| e.to_string())?;
    let m = f.metadata().map_err(|e| e.to_string())?;
    let id = (m.dev(), m.ino(), m.len());
    if !m.is_file() || !content_matches(path, content, id)? {
        return Err("file prefix scratch fixture creation differed".into());
    }
    Ok(id)
}
// Direct child only on this private checked original, with test-owned
// scratch input.txt and empty environment. Ordinary exit/content observation
// is not a physical read partition, resource trace or hostile-code sandbox.
fn run_original(
    gate: &NativeReady<'_, '_>,
    case: &Scratch,
    total_deadline: Instant,
) -> Result<u8, String> {
    let directory =
        tempfile::tempdir_in(gate.candidate.directory.path()).map_err(|e| e.to_string())?;
    let file = directory.path().join("input.txt");
    let stdin_path = directory.path().join("stdin");
    let stdout_path = directory.path().join("stdout");
    let stderr_path = directory.path().join("stderr");
    let file_id = case
        .content
        .as_ref()
        .map(|bytes| create_new(&file, bytes))
        .transpose()?;
    if file_id.is_none() && !absent(&file) {
        return Err("file prefix missing scratch file unexpectedly exists".into());
    }
    let stdin_id = create_new(&stdin_path, INPUT_SENTINEL)?;
    let stdout_id = create_new(&stdout_path, &[])?;
    let stderr_id = create_new(&stderr_path, &[])?;
    let mut stdin = fs::File::open(&stdin_path).map_err(|e| e.to_string())?;
    let stdout = fs::OpenOptions::new()
        .write(true)
        .open(&stdout_path)
        .map_err(|e| e.to_string())?;
    let stderr = fs::OpenOptions::new()
        .write(true)
        .open(&stderr_path)
        .map_err(|e| e.to_string())?;
    let mut cmd = Command::new("/usr/bin/prlimit");
    cmd.args(["--core=0:0", "--"])
        .arg(&gate.candidate.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(directory.path())
        .stdin(stdin.try_clone().map_err(|e| e.to_string())?)
        .stdout(stdout)
        .stderr(stderr);
    let deadline = (Instant::now() + PER_CHILD).min(total_deadline);
    if Instant::now() >= deadline {
        return Err("file prefix controlled child deadline before launch".into());
    }
    let mut child = cmd.spawn().map_err(|e| e.to_string())?;
    let status = loop {
        let bounded = fingerprint(&stdout_path) == Some(stdout_id)
            && fingerprint(&stderr_path) == Some(stderr_id)
            && fingerprint(&stdin_path) == Some(stdin_id)
            && match file_id {
                Some(id) => fingerprint(&file) == Some(id),
                None => absent(&file),
            };
        match child.try_wait() {
            Ok(Some(status)) if bounded && Instant::now() < deadline => break status,
            Ok(None) if bounded && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("file prefix controlled child exceeded content or time bounds".into());
            }
        }
    };
    let stable = match (&case.content, file_id) {
        (Some(bytes), Some(id)) => content_matches(&file, bytes, id)?,
        (None, None) => absent(&file),
        _ => false,
    };
    if !stable
        || !content_matches(&stdin_path, INPUT_SENTINEL, stdin_id)?
        || stdin.stream_position().map_err(|e| e.to_string())? != 0
        || fingerprint(&stdout_path) != Some(stdout_id)
        || fingerprint(&stderr_path) != Some(stderr_id)
        || Instant::now() >= deadline
    {
        return Err("file prefix controlled child changed scratch contents/descriptors or exceeded deadline".into());
    }
    status
        .code()
        .and_then(|c| u8::try_from(c).ok())
        .ok_or_else(|| format!("file prefix controlled child did not exit normally: {status:?}"))
}

#[test]
#[ignore = "explicit fixed ordinary Linux smoke only after exact retained preflight"]
fn fixed_own_file_prefix_linux_normal_smoke() {
    use rable_logic::file_prefix_composite::verify_file_prefix_composite;
    use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
    let a =
        include_str!("../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");
    let b =
        include_str!("../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt");
    let proofs = [0, 1, 16]
        .into_iter()
        .map(|n| {
            let source = format!("{a}\n{b}")
                .replace("\r\n", "\n")
                .replace(
                    "vec_try_reserve(&mut main_bytes, 16)",
                    &format!("vec_try_reserve(&mut main_bytes, {n})"),
                )
                .replace("total < 16", &format!("total < {n}"))
                .replace("total <= 16", &format!("total <= {n}"))
                .replace(
                    "proof_cap(&main_bytes) == 16",
                    &format!("proof_cap(&main_bytes) == {n}"),
                )
                .replace("16 - total", &format!("{n} - total"))
                .replace("total == 16", &format!("total == {n}"));
            let original =
                check_file_prefix_composite_source(&rable_syntax::parse(&source).unwrap()).unwrap();
            verify_file_prefix_composite(&original).unwrap()
        })
        .collect::<Vec<_>>();
    let candidates = proofs
        .iter()
        .map(|p| Candidate::new(p).unwrap())
        .collect::<Vec<_>>();
    // All three original complete+negative/scratch model gates must be
    // green before any of the fixed process images receive permission.
    let ready = candidates
        .iter()
        .map(|c| NativeReady::new(c).unwrap())
        .collect::<Vec<_>>();
    for (n, r) in [0, 1, 16].into_iter().zip(&ready) {
        assert_eq!(r.preflight.accounting.negative, 7);
        assert_eq!(
            r.preflight.accounting.covered.len(),
            if n == 0 { 10 } else { 16 }
        );
        assert!(r.preflight.accounting.complete > 0);
        let expected = match n {
            0 => 3,
            1 => 5,
            16 => 6,
            _ => unreachable!(),
        };
        assert_eq!(r.preflight.cases.len(), expected);
    }
    let mut total = 0usize;
    for r in ready {
        let statuses = r.complete().unwrap();
        assert_eq!(statuses.first(), Some(&131)); // absent input.txt
        assert_eq!(statuses.last(), Some(&132)); // exact bound+1
        assert!(statuses[1..statuses.len() - 1].iter().all(|n| *n <= 127));
        total += statuses.len();
    }
    assert_eq!(total, 14);
}

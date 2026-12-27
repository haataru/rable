//! Explicit private physical regressions of three exact benign String append
//! sources. Every full/short history must match the independently decoded
//! original 0500 image. No arbitrary source, output path, 0400 promotion,
//! publication or native heap-trace claim.
use super::*;
use rable_logic::{
    prepare_composed_text_append_layout, prepare_composed_text_graph, verify_sequence_module,
};
use rable_semantics::{ResourceFixtureAllocation as A, model_closed_text_append_elf};
use std::{
    io::Seek,
    os::unix::fs::PermissionsExt,
    process::Command,
    time::{Duration, Instant},
};
type Result<T> = std::result::Result<T, String>;
const INPUT: &[u8] = b"unused private String append fixture input";
const LIMIT: Duration = Duration::from_secs(5);

struct Ready<'a, 'p, 'g> {
    f: &'a AppendImage<'p, 'g>,
}
impl<'a, 'p, 'g> Ready<'a, 'p, 'g> {
    fn new(f: &'a AppendImage<'p, 'g>) -> Result<Self> {
        if f.mode != AppendImageMode::Physical {
            return Err("no promotion of model-only append image".into());
        }
        f.check()?;
        // This is the same exact proof/reference/byte/decoder and literal gate
        // used by all three model-only tests. A mismatch fails before authority.
        compare_append_evidence(f);
        negative_gate(f)?;
        f.check()?;
        Ok(Self { f })
    }
    fn run(self) -> Result<u8> {
        self.f.check()?;
        let result = run_original(&self);
        self.f.check()?;
        let actual = result?;
        if actual != self.f.kind.normal() {
            return Err(format!("append physical normal exit differs: {actual}"));
        }
        Ok(actual)
    }
}

fn negative_gate(f: &AppendImage<'_, '_>) -> Result<()> {
    let schedule = [A::Available; 3];
    for wrong_role in [false, true] {
        let mut changed = f.desc.clone();
        let [site] = changed.append_sites.as_mut_slice() else {
            return Err("append exact call absent".into());
        };
        if wrong_role {
            site.role.src_local = site.role.dst_local;
        } else {
            site.offset = site.offset.checked_add(1).ok_or("append offset overflow")?;
        }
        f.check()?;
        // Independent decoded image must reject an exact actual-site/role
        // substitution, not merely a caller-side descriptor equality check.
        let result = model_closed_text_append_elf(&f.bytes, FUEL, &changed, &schedule);
        f.check()?;
        if result.is_ok() {
            return Err("wrong append capture accepted by decoder".into());
        }
    }
    if f.observe(&[A::Available; 4]).is_ok() {
        return Err("excess append history accepted".into());
    }
    Ok(())
}

fn file_length(path: &Path) -> Option<u64> {
    let meta = fs::symlink_metadata(path).ok()?;
    meta.is_file().then_some(meta.len())
}
// Sole Linux process path. The exact fixed normal input does not require
// stdout/stdin. Its exit is evidence of this concrete host execution only.
fn run_original(gate: &Ready<'_, '_, '_>) -> Result<u8> {
    let f = gate.f;
    let dir = tempfile::tempdir_in(f.directory.path()).map_err(|e| e.to_string())?;
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700))
        .map_err(|e| e.to_string())?;
    let stdin = dir.path().join("stdin");
    let stdout = dir.path().join("stdout");
    let stderr = dir.path().join("stderr");
    use std::io::Write;
    fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&stdin)
        .map_err(|e| e.to_string())?
        .write_all(INPUT)
        .map_err(|e| e.to_string())?;
    let mut input = fs::File::open(&stdin).map_err(|e| e.to_string())?;
    let output = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&stdout)
        .map_err(|e| e.to_string())?;
    let err = fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&stderr)
        .map_err(|e| e.to_string())?;
    let deadline = Instant::now() + LIMIT;
    let mut command = Command::new("/usr/bin/prlimit");
    command
        .args(["--core=0:0", "--fsize=4096:4096", "--"])
        .arg(&f.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(dir.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(output)
        .stderr(err);
    f.check()?;
    let mut child = command.spawn().map_err(|e| e.to_string())?;
    let status = loop {
        let intact = file_length(&stdin) == Some(INPUT.len() as u64)
            && file_length(&stdout) == Some(0)
            && file_length(&stderr) == Some(0);
        match child.try_wait() {
            Ok(Some(s)) if intact && Instant::now() < deadline => break s,
            Ok(None) if intact && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("append physical child failed or exceeded time/stdio bounds".into());
            }
        }
    };
    if file_length(&stdin) != Some(INPUT.len() as u64)
        || file_length(&stdout) != Some(0)
        || file_length(&stderr) != Some(0)
        || input.stream_position().map_err(|e| e.to_string())? != 0
        || fs::read(&stdin).map_err(|e| e.to_string())? != INPUT
        || Instant::now() >= deadline
    {
        return Err("append physical stdio/deadline differs".into());
    }
    status
        .code()
        .and_then(|n| u8::try_from(n).ok())
        .ok_or_else(|| format!("append physical abnormal exit: {status:?}"))
}
fn with_image(
    kind: ExpectedPrivateAppend,
    mode: AppendImageMode,
    callback: impl FnOnce(AppendImage<'_, '_>),
) {
    let module = differential::lower(kind.source());
    let proof = verify_sequence_module(&module).unwrap();
    let graph = prepare_composed_text_graph(&proof).unwrap();
    let plan = prepare_composed_text_append_layout(&graph).unwrap();
    let f = AppendImage::new(kind, &plan, mode).unwrap();
    callback(f);
}
fn with_ready(kind: ExpectedPrivateAppend, callback: impl FnOnce(Ready<'_, '_, '_>)) {
    with_image(kind, AppendImageMode::Physical, |f| {
        callback(Ready::new(&f).unwrap())
    });
}
#[test]
fn private_append_all_exact_originals_pass_full_preflight_without_launch() {
    for kind in [
        ExpectedPrivateAppend::Growth,
        ExpectedPrivateAppend::NoGrowth,
        ExpectedPrivateAppend::Refusal,
    ] {
        with_ready(kind, |ready| ready.f.check().unwrap());
    }
}
#[test]
fn private_append_physical_rejects_replaced_changed_wrong_capture_and_mode_without_launch() {
    use std::io::Write;
    with_image(
        ExpectedPrivateAppend::Growth,
        AppendImageMode::ModelOnly,
        |f| {
            assert!(Ready::new(&f).is_err());
        },
    );
    with_image(
        ExpectedPrivateAppend::Growth,
        AppendImageMode::Physical,
        |mut f| {
            f.desc.append_sites[0].role.src_local = f.desc.append_sites[0].role.dst_local;
            assert!(Ready::new(&f).is_err());
        },
    );
    with_image(
        ExpectedPrivateAppend::NoGrowth,
        AppendImageMode::Physical,
        |f| {
            let old = f.directory.path().join("retained-original");
            fs::rename(&f.path, &old).unwrap();
            fs::copy(&old, &f.path).unwrap();
            assert_eq!(fs::read(&f.path).unwrap(), f.bytes);
            assert!(Ready::new(&f).is_err());
        },
    );
    with_image(
        ExpectedPrivateAppend::Refusal,
        AppendImageMode::Physical,
        |f| {
            fs::set_permissions(&f.path, fs::Permissions::from_mode(0o600)).unwrap();
            fs::OpenOptions::new()
                .append(true)
                .open(&f.path)
                .unwrap()
                .write_all(&[0])
                .unwrap();
            fs::set_permissions(&f.path, fs::Permissions::from_mode(0o500)).unwrap();
            assert!(Ready::new(&f).is_err());
        },
    );
}

#[test]
#[ignore = "explicit controlled Linux physical append fixture; no default launch"]
fn private_append_multibyte_native_after_exact_model_gate() {
    with_ready(ExpectedPrivateAppend::Growth, |ready| {
        assert_eq!(ready.run().unwrap(), 42)
    });
}
#[test]
#[ignore = "explicit controlled Linux physical append fixture; no default launch"]
fn private_append_no_growth_native_after_exact_model_gate() {
    with_ready(ExpectedPrivateAppend::NoGrowth, |ready| {
        assert_eq!(ready.run().unwrap(), 42)
    });
}
#[test]
#[ignore = "explicit controlled Linux physical append fixture; no default launch"]
fn private_append_bound_refusal_native_after_exact_model_gate() {
    with_ready(ExpectedPrivateAppend::Refusal, |ready| {
        assert_eq!(ready.run().unwrap(), 44)
    });
}

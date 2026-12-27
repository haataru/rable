//! Explicit bounded typed-sequence build gate. This is not the ordinary
//! byte-vector or effectful compiler admission route. The source witness,
//! private image, complete independent observations and controlled normal
//! process must agree before the sole atomic publication step.
use super::typed_graph_compare::compare_all;
use super::typed_sequence_kernel::{
    CAP, LinkedImage, check_image, graph_frame, link_image_in, object_model, required_primitives,
};
use rable_logic::{
    PreparedTypedMachineLayout, VerifiedSequenceModule, lower_byte_sequence_graph,
    prepare_native_sequence_layout, prepare_typed_machine_layout,
};
use rable_semantics::{
    ResourceFixtureAllocation as A, TypedGraphFixtureFrame, TypedGraphFixtureObservation,
    model_closed_typed_graph_elf,
};
use std::{
    fs,
    io::Seek,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

const FUEL: u64 = 5_000_000;
const CHILD_LIMIT: Duration = Duration::from_secs(5);

/// Finite exact model histories and one controlled normal process outcome.
/// Neither a claim of arbitrary heap-machine equivalence nor of physical
/// execution of each allocation-denial history.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedSequenceArtifactReport {
    /// Number of complete finite response vectors (2^K, K is the sealed
    /// maximal positive growth count), not physical allocator trajectories.
    pub modeled_histories: usize,
    pub max_growth_responses: usize,
    pub native_status: u8,
}

// A fresh compiler-owned image, not a conversion from the model-only 0400
// test fixture. It has no execution or publication method of its own.
struct Candidate<'p, 'g> {
    plan: &'p PreparedTypedMachineLayout<'g>,
    frame: TypedGraphFixtureFrame,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: PathBuf,
}
impl<'p, 'g> Candidate<'p, 'g> {
    fn new(
        plan: &'p PreparedTypedMachineLayout<'g>,
        directory: tempfile::TempDir,
    ) -> Result<Self, String> {
        if plan.capacity_limit() != CAP || plan.max_growth_responses() > 3 {
            return Err("typed-sequence machine plan outside supported bounds".into());
        }
        let required = required_primitives(plan)?;
        let (object, captured) = object_model(plan, "rable-typed-sequence", &required)?;
        let LinkedImage {
            bytes,
            frame,
            directory,
            path,
        } = link_image_in(&object, captured, "program", directory)?;
        let frame = graph_frame(plan, frame)?;
        // A compiler-generated private image with owner read/execute only.
        // This is not yet a validated native artifact or a published file.
        fs::set_permissions(&path, fs::Permissions::from_mode(0o500)).map_err(|e| e.to_string())?;
        let candidate = Self {
            plan,
            frame,
            bytes,
            directory,
            path,
        };
        candidate.check_bytes()?;
        Ok(candidate)
    }
    fn check_bytes(&self) -> Result<(), String> {
        check_image(&self.path, &self.directory, &self.bytes)?;
        let mode = fs::symlink_metadata(&self.path)
            .map_err(|e| e.to_string())?
            .permissions()
            .mode();
        if mode & 0o7777 != 0o500 {
            return Err("private typed-sequence image permission changed".into());
        }
        Ok(())
    }
    fn observe(&self, schedule: &[A]) -> Result<TypedGraphFixtureObservation, String> {
        self.check_bytes()?;
        if schedule.len() > self.plan.max_growth_responses() {
            return Err("typed-sequence observation outside sealed bound".into());
        }
        let observed = model_closed_typed_graph_elf(&self.bytes, FUEL, &self.frame, schedule);
        self.check_bytes()?;
        observed
    }
}

// A marker for the exact retained image only, after every complete history
// agrees across the immutable source proof, independent reference, byte
// graph and decoder. Any nonordinary/rejected/incomplete outcome is an
// error, never a successful allocation denial observation.
struct ModelMatched<'a, 'p, 'g> {
    candidate: &'a Candidate<'p, 'g>,
    modeled_histories: usize,
    expected_normal: u8,
}
impl<'a, 'p, 'g> ModelMatched<'a, 'p, 'g> {
    fn check(candidate: &'a Candidate<'p, 'g>) -> Result<Self, String> {
        candidate.check_bytes()?;
        let facts = compare_all(candidate.plan, &candidate.frame, |s| candidate.observe(s))?;
        let k = candidate.plan.max_growth_responses();
        if facts.len() != (1usize << k) {
            return Err("typed-sequence model history coverage differs".into());
        }
        let mut masks = std::collections::BTreeSet::new();
        let mut expected_normal = None;
        for fact in &facts {
            if fact.schedule.len() != k || fact.consumed > k {
                return Err("typed-sequence model history extent differs".into());
            }
            let mask = fact
                .schedule
                .iter()
                .fold(0usize, |mask, &a| mask * 2 + usize::from(a == A::Available));
            if !masks.insert(mask) {
                return Err("typed-sequence duplicate complete history".into());
            }
            if fact.schedule.iter().all(|&a| a == A::Available)
                && expected_normal.replace(fact.status).is_some()
            {
                return Err("typed-sequence ambiguous normal status".into());
            }
        }
        let expected_normal =
            expected_normal.ok_or("typed-sequence complete all-available history missing")?;
        candidate.check_bytes()?;
        Ok(Self {
            candidate,
            modeled_histories: facts.len(),
            expected_normal,
        })
    }
    fn controlled(self) -> Result<Validated<'a, 'p, 'g>, String> {
        self.candidate.check_bytes()?;
        let actual = run_normal(&self);
        self.candidate.check_bytes()?;
        let actual = actual?;
        if actual != self.expected_normal {
            return Err(format!(
                "typed-sequence controlled native result {actual}, expected {}",
                self.expected_normal
            ));
        }
        Ok(Validated {
            candidate: self.candidate,
            report: TypedSequenceArtifactReport {
                modeled_histories: self.modeled_histories,
                max_growth_responses: self.candidate.plan.max_growth_responses(),
                native_status: actual,
            },
        })
    }
}

fn file_length(path: &Path) -> Option<u64> {
    let meta = fs::symlink_metadata(path).ok()?;
    meta.is_file().then_some(meta.len())
}
// Controlled normal execution of this compiler-owned bounded image ONLY.
// A real allocator may deny a request: then this observation fails closed
// unless its process status agrees with the all-available source status.
// This compares process observations, not the physical allocator schedule.
fn run_normal(matched: &ModelMatched<'_, '_, '_>) -> Result<u8, String> {
    let candidate = matched.candidate;
    let directory = tempfile::tempdir_in(candidate.directory.path()).map_err(|e| e.to_string())?;
    let input_path = directory.path().join("stdin");
    let stdout_path = directory.path().join("stdout");
    let stderr_path = directory.path().join("stderr");
    fs::write(&input_path, []).map_err(|e| e.to_string())?;
    fs::write(&stdout_path, []).map_err(|e| e.to_string())?;
    fs::write(&stderr_path, []).map_err(|e| e.to_string())?;
    let mut input = fs::File::open(&input_path).map_err(|e| e.to_string())?;
    let stdout = fs::OpenOptions::new()
        .write(true)
        .open(&stdout_path)
        .map_err(|e| e.to_string())?;
    let stderr = fs::OpenOptions::new()
        .write(true)
        .open(&stderr_path)
        .map_err(|e| e.to_string())?;
    let deadline = Instant::now() + CHILD_LIMIT;
    let mut child = Command::new("/usr/bin/prlimit")
        .args(["--core=0:0", "--"])
        .arg(&candidate.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(directory.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(stdout)
        .stderr(stderr)
        .spawn()
        .map_err(|e| format!("controlled typed-sequence child: {e}"))?;
    let bounded = || {
        file_length(&input_path) == Some(0)
            && file_length(&stdout_path) == Some(0)
            && file_length(&stderr_path) == Some(0)
    };
    let status = loop {
        let inside = bounded();
        match child.try_wait() {
            Ok(Some(status)) if inside && Instant::now() < deadline => break status,
            Ok(None) if inside && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(
                    "controlled typed-sequence process failed or exceeded time/output bound".into(),
                );
            }
        }
    };
    if !bounded()
        || input.stream_position().map_err(|e| e.to_string())? != 0
        || !fs::read(&input_path).map_err(|e| e.to_string())?.is_empty()
        || Instant::now() >= deadline
    {
        return Err("controlled typed-sequence file observation or deadline differs".into());
    }
    status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .ok_or_else(|| format!("controlled typed-sequence process returned abnormally: {status:?}"))
}

// Only the fully model-matched and controlled-normal image can be published.
struct Validated<'a, 'p, 'g> {
    candidate: &'a Candidate<'p, 'g>,
    report: TypedSequenceArtifactReport,
}
impl Validated<'_, '_, '_> {
    fn publish(self, output: &Path) -> Result<TypedSequenceArtifactReport, String> {
        self.candidate.check_bytes()?;
        // Same filesystem, atomic no-clobber publication including symlinks.
        fs::hard_link(&self.candidate.path, output)
            .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
        Ok(self.report)
    }
}

pub(super) fn destination(output: &Path) -> Result<PathBuf, String> {
    let name = output
        .file_name()
        .ok_or("typed-sequence output requires a file name")?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = fs::canonicalize(parent).map_err(|e| format!("output directory: {e}"))?;
    let output = parent.join(name);
    match fs::symlink_metadata(&output) {
        Ok(_) => Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(output),
        Err(e) => Err(format!("cannot check output {}: {e}", output.display())),
    }
}

/// Explicit narrow Linux x86-64 typed-sequence profile. The entire sealed
/// module has one closed acyclic u8 main, with the existing packed scalar/flat
/// record layout and bounded allocation histories. Multiple functions select
/// the separately sealed acyclic composed owner-only profile (fresh factory
/// or same-origin Take/return), never a fallback for failed single-frame
/// preparation. No loans or new effects are admitted by that profile. No ordinary command is
/// routed here implicitly, and no new host capability is admitted. Finite
/// complete model correspondence and one controlled normal observation on
/// the same private image precede no-clobber publication. No claim follows
/// about physical memory traces or arbitrary native programs. The output
/// directory and pinned compiler/runtime tools are trusted local inputs;
/// this is not a sandbox for concurrent hostile directory edits.
pub fn build_typed_sequence_elf(
    verified: &VerifiedSequenceModule,
    output: &Path,
) -> Result<TypedSequenceArtifactReport, String> {
    let output = destination(output)?;
    // Select a single profile from the authenticated module structure.
    // Failure in either preparation never retries with the other profile.
    if verified.module().functions.len() > 1 {
        return super::typed_sequence_kernel::build_composed_typed_sequence_elf(verified, &output);
    }
    let layout = prepare_native_sequence_layout(verified)
        .map_err(|e| format!("typed-sequence layout preparation: {e:?}"))?;
    let graph = lower_byte_sequence_graph(&layout)
        .map_err(|e| format!("typed-sequence byte graph: {e:?}"))?;
    let plan = prepare_typed_machine_layout(&graph)
        .map_err(|e| format!("typed-sequence machine preparation: {e:?}"))?;
    let parent = output
        .parent()
        .ok_or("typed-sequence output lacks parent")?;
    let directory = tempfile::tempdir_in(parent)
        .map_err(|e| format!("private typed-sequence directory: {e}"))?;
    let candidate = Candidate::new(&plan, directory)?;
    ModelMatched::check(&candidate)?
        .controlled()?
        .publish(&output)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn typed_destination_rejects_existing_file_and_dangling_symlink() {
        let directory = tempfile::tempdir().unwrap();
        let existing = directory.path().join("existing");
        fs::write(&existing, b"unchanged").unwrap();
        assert!(destination(&existing).is_err());
        assert_eq!(fs::read(&existing).unwrap(), b"unchanged");
        let dangling = directory.path().join("dangling");
        std::os::unix::fs::symlink("absent", &dangling).unwrap();
        assert!(destination(&dangling).is_err());
        assert!(fs::symlink_metadata(&dangling).unwrap().is_symlink());
        assert!(destination(&directory.path().join("new")).is_ok());
    }

    fn proof(source: &str) -> VerifiedSequenceModule {
        let ast = rable_syntax::parse(source).unwrap();
        let module = rable_mir::owned_sequence::lower_module(&ast).unwrap();
        rable_logic::verify_sequence_module(&module).unwrap()
    }

    #[test]
    fn typed_build_rejects_proved_but_outside_machine_bound_without_artifact() {
        let checked = proof(
            r#"#[verified] fn main()->u8 effects [Alloc] ensures{result==42}
        {let mut v:Vec<u64>=vec_empty::<u64>();let ok:bool=vec_try_reserve(&mut v,9);vec_drop(v);return 42;}"#,
        );
        let directory = tempfile::tempdir().unwrap();
        let output = directory.path().join("output");
        let error = build_typed_sequence_elf(&checked, &output).unwrap_err();
        assert!(error.contains("OutsideByteProfile"), "{error}");
        assert!(!output.exists());
        assert_eq!(fs::read_dir(directory.path()).unwrap().count(), 0);
    }

    #[test]
    fn production_model_gate_binds_exact_private_image_without_publication() {
        let checked = proof(
            r#"#[verified] fn main()->u8 effects [Alloc] ensures{result==12||result==91}
        {let mut v:Vec<i16>=vec_empty::<i16>();let ok:bool=vec_try_reserve(&mut v,1);if ok {let added:bool=vec_try_push(&mut v,-32768);if added {} else {vec_drop(v);return 12;} let item:i16=vec_at(&v,0);vec_drop(v);return 91;}else{vec_drop(v);return 12;}}"#,
        );
        let layout = prepare_native_sequence_layout(&checked).unwrap();
        let graph = lower_byte_sequence_graph(&layout).unwrap();
        let plan = prepare_typed_machine_layout(&graph).unwrap();
        let directory = tempfile::tempdir().unwrap();
        let private = tempfile::tempdir_in(directory.path()).unwrap();
        let candidate = Candidate::new(&plan, private).unwrap();
        let matched = ModelMatched::check(&candidate).unwrap();
        assert_eq!(matched.modeled_histories, 2);
        assert_eq!(matched.expected_normal, 91);
        // An altered image cannot acquire the model-matched marker. Never
        // execute either image and never invoke the publication method.
        fs::set_permissions(&candidate.path, fs::Permissions::from_mode(0o600)).unwrap();
        use std::io::Write;
        fs::OpenOptions::new()
            .append(true)
            .open(&candidate.path)
            .unwrap()
            .write_all(&[0])
            .unwrap();
        fs::set_permissions(&candidate.path, fs::Permissions::from_mode(0o500)).unwrap();
        assert!(ModelMatched::check(&candidate).is_err());
    }
}

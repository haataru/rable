//! Separate production gate for the explicit bounded multi-frame typed profile.
//! No conversion from any test fixture or model-only image; only the held,
//! compiler-created, fully matched original reaches controlled observation.
use super::*;
use crate::TypedSequenceArtifactReport;
use crate::composed_typed_compare::{check_descriptor, compare_all};
use rable_logic::{
    VerifiedSequenceModule, prepare_composed_byte_graph, prepare_composed_typed_machine_layout,
};
use rable_semantics::ResourceFixtureAllocation as A;
use std::{
    io::Seek,
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::PathBuf,
    process::Command,
    time::{Duration, Instant},
};

const CHILD_LIMIT: Duration = Duration::from_secs(5);

// Fresh compiler-produced image on the destination filesystem. No public
// path or native process method belongs to the candidate itself.
struct Candidate<'p, 'g> {
    plan: &'p PreparedComposedTypedMachineLayout<'g>,
    frame: ComposedTypedFixturePlan,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: PathBuf,
    device: u64,
    inode: u64,
}
impl<'p, 'g> Candidate<'p, 'g> {
    fn new(
        plan: &'p PreparedComposedTypedMachineLayout<'g>,
        directory: tempfile::TempDir,
    ) -> Result<Self, String> {
        if plan.capacity_limit() != CAP
            || plan.max_growth_responses() > 3
            || plan.event_bound() > MAX_EVENTS
        {
            return Err("composed typed build outside sealed machine bounds".into());
        }
        let (object, captured) = object(plan)?;
        let path = directory.path().join("program");
        let runtime = buffer_link::compile_buffer_runtime(false, false)?;
        link_parts(&object, Some(&runtime), None, &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o500)).map_err(|e| e.to_string())?;
        let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let bytes = read_image(&path)?;
        for c in &captured {
            c.bind(&bytes, plan.entry(), true)?;
        }
        let frame = descriptor_from_capture(plan, captured)?;
        check_descriptor(plan, &frame)
            .map_err(|e| format!("composed typed descriptor gate: {e}"))?;
        let meta = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        let candidate = Self {
            plan,
            frame,
            bytes,
            directory,
            path,
            device: meta.dev(),
            inode: meta.ino(),
        };
        candidate.check_bytes()?;
        Ok(candidate)
    }
    fn check_bytes(&self) -> Result<(), String> {
        let meta = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        if !meta.is_file()
            || meta.dev() != self.device
            || meta.ino() != self.inode
            || meta.nlink() != 1
            || meta.permissions().mode() & 0o7777 != 0o500
        {
            return Err("composed typed build original identity or mode changed".into());
        }
        check_image(&self.path, &self.directory, &self.bytes)
    }
    fn observe(&self, schedule: &[A]) -> Result<ComposedTypedObservation, String> {
        if schedule.len() > self.plan.max_growth_responses() {
            return Err("composed typed build schedule outside sealed bound".into());
        }
        self.check_bytes()?;
        let observed = model_closed_composed_typed_elf(&self.bytes, FUEL, &self.frame, schedule);
        self.check_bytes()?;
        observed
    }
}

// The independently checked comparator must match every finite complete
// response vector, all shorter completed histories, and exact partial
// exhaustion rejections. An unknown/failed/incomplete ordinary result
// cannot stand in for any modeled complete history or ordinary exit.
struct ModelMatched<'a, 'p, 'g> {
    candidate: &'a Candidate<'p, 'g>,
    histories: usize,
    expected_normal: u8,
}
impl<'a, 'p, 'g> ModelMatched<'a, 'p, 'g> {
    fn check(candidate: &'a Candidate<'p, 'g>) -> Result<Self, String> {
        candidate.check_bytes()?;
        check_descriptor(candidate.plan, &candidate.frame)
            .map_err(|e| format!("composed typed descriptor gate: {e}"))?;
        let all = compare_all(candidate.plan, &candidate.frame, |s| candidate.observe(s))
            .map_err(|e| format!("composed typed model gate: {e}"))?;
        let k = candidate.plan.max_growth_responses();
        if k > 3 || all.len() != 1usize << k {
            return Err("composed typed complete response coverage differs".into());
        }
        let mut masks = BTreeSet::new();
        let mut expected_normal = None;
        let mut covered = Vec::new();
        for fact in &all {
            if fact.schedule.len() != k || fact.consumed > k {
                return Err("composed typed complete history extent differs".into());
            }
            let mask = fact
                .schedule
                .iter()
                .fold(0usize, |mask, &a| mask * 2 + usize::from(a == A::Available));
            if !masks.insert(mask) {
                return Err("duplicate composed typed complete response vector".into());
            }
            if fact.schedule.iter().all(|a| *a == A::Available)
                && expected_normal.replace(fact.status).is_some()
            {
                return Err("ambiguous composed typed normal result".into());
            }
            if !covered.contains(&fact.proof) {
                covered.push(fact.proof.clone());
            }
        }
        if !candidate
            .plan
            .graph()
            .verified_module()
            .observations()
            .iter()
            .all(|p| covered.contains(p))
        {
            return Err("composed typed source proof history coverage differs".into());
        }
        let expected_normal =
            expected_normal.ok_or("missing composed typed all-available result")?;
        candidate.check_bytes()?;
        Ok(Self {
            candidate,
            histories: all.len(),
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
                "composed typed controlled normal result {actual}, expected {}",
                self.expected_normal
            ));
        }
        Ok(Validated {
            candidate: self.candidate,
            report: TypedSequenceArtifactReport {
                modeled_histories: self.histories,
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
// Same closed local storage-only host observation as the existing typed
// profile. A normal process exit is not evidence that the actual allocator
// took the all-available schedule or that a physical heap trace matched.
fn run_normal(matched: &ModelMatched<'_, '_, '_>) -> Result<u8, String> {
    let candidate = matched.candidate;
    let directory = tempfile::tempdir_in(candidate.directory.path()).map_err(|e| e.to_string())?;
    let stdin = directory.path().join("stdin");
    let stdout = directory.path().join("stdout");
    let stderr = directory.path().join("stderr");
    fs::write(&stdin, []).map_err(|e| e.to_string())?;
    fs::write(&stdout, []).map_err(|e| e.to_string())?;
    fs::write(&stderr, []).map_err(|e| e.to_string())?;
    let mut input = fs::File::open(&stdin).map_err(|e| e.to_string())?;
    let out = fs::OpenOptions::new()
        .write(true)
        .open(&stdout)
        .map_err(|e| e.to_string())?;
    let err = fs::OpenOptions::new()
        .write(true)
        .open(&stderr)
        .map_err(|e| e.to_string())?;
    let intact = || {
        file_length(&stdin) == Some(0)
            && file_length(&stdout) == Some(0)
            && file_length(&stderr) == Some(0)
    };
    let deadline = Instant::now() + CHILD_LIMIT;
    let mut child = Command::new("/usr/bin/prlimit")
        .args(["--core=0:0", "--fsize=4096:4096", "--"])
        .arg(&candidate.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(directory.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(out)
        .stderr(err)
        .spawn()
        .map_err(|e| format!("controlled composed typed child: {e}"))?;
    let status = loop {
        let bounded = intact();
        match child.try_wait() {
            Ok(Some(s)) if bounded && Instant::now() < deadline => break s,
            Ok(None) if bounded && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(
                    "controlled composed typed child failed or exceeded time/stdio bounds".into(),
                );
            }
        }
    };
    if !intact()
        || input.stream_position().map_err(|e| e.to_string())? != 0
        || !fs::read(&stdin).map_err(|e| e.to_string())?.is_empty()
        || Instant::now() >= deadline
    {
        return Err("controlled composed typed descriptor observation or deadline differs".into());
    }
    status
        .code()
        .and_then(|n| u8::try_from(n).ok())
        .ok_or_else(|| format!("controlled composed typed child returned abnormally: {status:?}"))
}
struct Validated<'a, 'p, 'g> {
    candidate: &'a Candidate<'p, 'g>,
    report: TypedSequenceArtifactReport,
}
impl Validated<'_, '_, '_> {
    fn publish(self, output: &Path) -> Result<TypedSequenceArtifactReport, String> {
        self.candidate.check_bytes()?;
        // Destination preflight is shared with the one-frame typed profile;
        // final hard link on the same filesystem never replaces a file or
        // symlink, including one created by the owner after preflight.
        fs::hard_link(&self.candidate.path, output)
            .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
        Ok(self.report)
    }
}

// Call only after main dispatch selects authenticated multi-function graph
// structure and the shared output preflight. There is no alternate route
// after rejection at any proof, graph, frame, observation or publish step.
pub(in crate::typed_sequence_kernel) fn build_composed(
    verified: &VerifiedSequenceModule,
    output: &Path,
) -> Result<TypedSequenceArtifactReport, String> {
    if verified.module().functions.len() < 2 {
        return Err("composed typed profile requires multiple functions".into());
    }
    let graph = prepare_composed_byte_graph(verified)
        .map_err(|e| format!("composed typed byte graph: {e:?}"))?;
    let plan = prepare_composed_typed_machine_layout(&graph)
        .map_err(|e| format!("composed typed machine preparation: {e:?}"))?;
    let parent = output
        .parent()
        .ok_or("composed typed destination lacks parent")?;
    let directory = tempfile::tempdir_in(parent)
        .map_err(|e| format!("private composed typed directory: {e}"))?;
    let candidate = Candidate::new(&plan, directory)?;
    ModelMatched::check(&candidate)?
        .controlled()?
        .publish(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    const TAKE: &str = include_str!("../../rable-logic/tests/fixtures/typed_sample_take_return.rb");
    const FRESH: &str =
        include_str!("../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
    fn proof(source: &str) -> VerifiedSequenceModule {
        let ast = rable_syntax::parse(source).unwrap();
        let program = rable_mir::owned_sequence::lower_module(&ast).unwrap();
        rable_logic::verify_sequence_module(&program).unwrap()
    }
    #[test]
    fn composed_build_model_gate_only_and_original_tamper_no_launch() {
        let proof = proof(TAKE);
        let graph = prepare_composed_byte_graph(&proof).unwrap();
        let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
        let out = tempfile::tempdir().unwrap();
        let private = tempfile::tempdir_in(out.path()).unwrap();
        let candidate = Candidate::new(&plan, private).unwrap();
        let matched = ModelMatched::check(&candidate).unwrap();
        assert_eq!((matched.histories, matched.expected_normal), (4, 173));
        // Only a test-owned changed original: no child and no publication.
        use std::io::Write;
        fs::set_permissions(&candidate.path, fs::Permissions::from_mode(0o600)).unwrap();
        fs::OpenOptions::new()
            .append(true)
            .open(&candidate.path)
            .unwrap()
            .write_all(&[0])
            .unwrap();
        fs::set_permissions(&candidate.path, fs::Permissions::from_mode(0o500)).unwrap();
        assert!(ModelMatched::check(&candidate).is_err());
        assert_eq!(fs::read_dir(out.path()).unwrap().count(), 1);
    }
    #[test]
    fn composed_build_rejects_proved_but_outside_bound_without_fallback() {
        // A 17-element reserve has a 68-byte physical target. The source
        // proof is valid, but the explicit machine bound remains 64 bytes.
        let text = TAKE
            .replace("proof_cap(result)==2", "proof_cap(result)==17")
            .replace(
                "vec_try_reserve(&mut buffer,2)",
                "vec_try_reserve(&mut buffer,17)",
            );
        let proof = proof(&text);
        assert!(prepare_composed_byte_graph(&proof).is_err());
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("output");
        let error = crate::build_typed_sequence_elf(&proof, &output).unwrap_err();
        assert!(error.contains("composed typed byte graph"), "{error}");
        assert!(!output.exists());
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    }
    #[test]
    fn composed_build_rejects_existing_file_and_dangling_before_linking() {
        let proof = proof(FRESH);
        let dir = tempfile::tempdir().unwrap();
        let existing = dir.path().join("existing");
        fs::write(&existing, b"unchanged").unwrap();
        assert!(crate::build_typed_sequence_elf(&proof, &existing).is_err());
        assert_eq!(fs::read(&existing).unwrap(), b"unchanged");
        let dangling = dir.path().join("dangling");
        std::os::unix::fs::symlink("absent", &dangling).unwrap();
        assert!(crate::build_typed_sequence_elf(&proof, &dangling).is_err());
        assert!(fs::symlink_metadata(&dangling).unwrap().is_symlink());
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
    }
    fn published(source: &str, normal: u8) {
        let proof = proof(source);
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("output");
        let report = crate::build_typed_sequence_elf(&proof, &output).unwrap();
        assert_eq!(
            report,
            TypedSequenceArtifactReport {
                modeled_histories: 4,
                max_growth_responses: 2,
                native_status: normal
            }
        );
        let meta = fs::symlink_metadata(&output).unwrap();
        assert!(meta.is_file());
        assert_eq!(meta.permissions().mode() & 0o7777, 0o500);
        assert_eq!(&fs::read(&output).unwrap()[..4], b"\x7fELF");
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
    }
    #[test]
    fn composed_public_take_build_after_same_image_model_and_normal_gate() {
        published(TAKE, 173);
    }
    #[test]
    fn composed_public_fresh_build_uses_new_source_not_fixed_fixture() {
        published(&FRESH.replace("173", "181"), 181);
    }
}

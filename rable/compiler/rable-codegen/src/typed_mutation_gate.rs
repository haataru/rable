//! Explicit one-frame typed mutation codegen gate. No ordinary build dispatch
//! is changed here. A fresh private original, every finite full/short history,
//! and explicit authority (legacy normal observation or mixed model-only publication) precede atomic publication.
use super::compare::{CompareFailure, check_descriptor, compare_all, compare_case};
use super::{CAP, MAX_EVENTS, P, Profile, compile_mutation_runtime, object_model, read_image};
use crate::{link_parts, typed_sequence::destination, typed_sequence_kernel::check_image};
use rable_logic::{
    PreparedTypedMutationMachineLayout, VerifiedSequenceModule, prepare_byte_mixed_graph,
    prepare_byte_pop_graph, prepare_byte_replace_graph, prepare_typed_mixed_machine_layout,
    prepare_typed_pop_machine_layout, prepare_typed_replace_machine_layout,
};
use rable_mir::owned_sequence::Exit;
use rable_semantics::{
    ResourceFixtureAllocation as A, TypedMutationFixtureFrame, TypedMutationObservation,
    model_closed_typed_mutation_elf,
};
use std::{
    fs,
    io::Seek,
    os::unix::fs::{FileExt, MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

const FUEL: u64 = 5_000_000;
const CHILD_LIMIT: Duration = Duration::from_secs(5);
const INPUT: &[u8] = b"unused typed mutation input";

type R<T> = Result<T, String>;

/// The exact closed mutation profile and finite modeled histories. Short
/// incomplete histories are explicitly not ordinary executions. The native
/// status is one controlled process observation, not a physical heap trace.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TypedMutationArtifactReport {
    pub profile: Profile,
    pub modeled_full_histories: usize,
    pub modeled_short_complete: usize,
    pub modeled_short_incomplete: usize,
    pub max_growth_responses: usize,
    pub native_status: u8,
}

/// Combined mutation report. The normal exit is from the exact complete
/// all-available model history, not an actual host process.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MixedMutationArtifactReport {
    pub modeled_full_histories: usize,
    pub modeled_short_complete: usize,
    pub modeled_short_incomplete: usize,
    pub max_growth_responses: usize,
    pub modeled_normal_status: u8,
}

/// All stored blocks participate, including dormant sites. Never select by
/// proof result, try one graph after another, or fall back to another profile.
pub fn typed_mutation_profile(verified: &VerifiedSequenceModule) -> R<Option<Profile>> {
    if verified.module().functions.len() != 1 {
        return Err("typed mutation classification requires exactly one stored function".into());
    }
    let mut pop = false;
    let mut replace = false;
    for function in &verified.module().functions {
        for block in &function.blocks {
            match &block.exit {
                Exit::TryPop { .. } => pop = true,
                Exit::TryReplace { .. } => replace = true,
                _ => (),
            }
        }
    }
    match (pop, replace) {
        (true, false) => Ok(Some(Profile::Pop)),
        (false, true) => Ok(Some(Profile::Replace)),
        (true, true) => Ok(Some(Profile::Mixed)),
        (false, false) => Ok(None),
    }
}

fn with_plan<T>(
    verified: &VerifiedSequenceModule,
    f: impl FnOnce(&PreparedTypedMutationMachineLayout<'_>) -> R<T>,
) -> R<T> {
    match typed_mutation_profile(verified)?
        .ok_or("typed mutation graph has neither Pop nor Replace")?
    {
        Profile::Pop => {
            let graph = prepare_byte_pop_graph(verified)
                .map_err(|e| format!("typed Pop byte graph: {e:?}"))?;
            let plan = prepare_typed_pop_machine_layout(&graph)
                .map_err(|e| format!("typed Pop machine preparation: {e:?}"))?;
            f(&plan)
        }
        Profile::Mixed => Err("mixed typed mutation requires model-only build admission".into()),
        Profile::Replace => {
            let graph = prepare_byte_replace_graph(verified)
                .map_err(|e| format!("typed Replace byte graph: {e:?}"))?;
            let plan = prepare_typed_replace_machine_layout(&graph)
                .map_err(|e| format!("typed Replace machine preparation: {e:?}"))?;
            f(&plan)
        }
    }
}

// Fresh same-filesystem original. One-kind paths use their existing 0500
// original; mixed uses 0400 throughout modeling, with no build-time run authority.
struct Candidate<'p, 'g> {
    plan: &'p PreparedTypedMutationMachineLayout<'g>,
    frame: TypedMutationFixtureFrame,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: PathBuf,
    device: u64,
    inode: u64,
    held: fs::File,
    mode: u32,
}
impl<'p, 'g> Candidate<'p, 'g> {
    fn new(plan: &'p PreparedTypedMutationMachineLayout<'g>, parent: &Path) -> R<Self> {
        let required = plan.required_primitives();
        if plan.capacity_limit() != CAP
            || plan.max_growth_responses() > 3
            || plan.tag_bound() > MAX_EVENTS - 2
            || (plan.profile() == Profile::Replace && required.contains(&P::TruncateTail))
            || (plan.profile() == Profile::Pop && required.contains(&P::Write))
        {
            return Err("typed mutation plan outside exact supported profile".into());
        }
        let (object, captured) = object_model(plan, "rable-typed-mutation", required)?;
        let runtime = compile_mutation_runtime(plan.profile())?;
        let directory = tempfile::tempdir_in(parent).map_err(|e| e.to_string())?;
        let path = directory.path().join("program");
        link_parts(&object, Some(&runtime), None, &path)?;
        let mode = if plan.profile() == Profile::Mixed {
            0o400
        } else {
            0o500
        };
        fs::set_permissions(&path, fs::Permissions::from_mode(mode)).map_err(|e| e.to_string())?;
        let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let bytes = read_image(&path)?;
        captured.bind(&bytes, true)?;
        check_descriptor(plan, &captured.frame)?;
        let meta = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        let held = fs::File::open(&path).map_err(|e| e.to_string())?;
        let candidate = Self {
            plan,
            frame: captured.frame,
            bytes,
            directory,
            path,
            device: meta.dev(),
            inode: meta.ino(),
            held,
            mode,
        };
        candidate.check()?;
        Ok(candidate)
    }
    fn check(&self) -> R<()> {
        self.check_mode(self.mode)
    }
    fn check_mode(&self, mode: u32) -> R<()> {
        let meta = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        let exact_meta = |m: &fs::Metadata| {
            m.is_file()
                && m.dev() == self.device
                && m.ino() == self.inode
                && m.nlink() == 1
                && m.len() == self.bytes.len() as u64
                && m.permissions().mode() & 0o7777 == mode
        };
        if !exact_meta(&meta) || !exact_meta(&self.held.metadata().map_err(|e| e.to_string())?) {
            return Err("typed mutation original identity or mode changed".into());
        }
        let mut bytes = vec![0u8; self.bytes.len()];
        self.held
            .read_exact_at(&mut bytes, 0)
            .map_err(|e| e.to_string())?;
        if bytes != self.bytes || !exact_meta(&self.held.metadata().map_err(|e| e.to_string())?) {
            return Err("held typed mutation original bytes or mode changed".into());
        }
        check_image(&self.path, &self.directory, &self.bytes)
    }
    fn observe(&self, schedule: &[A]) -> R<TypedMutationObservation> {
        self.check()?;
        if schedule.len() > self.plan.max_growth_responses() {
            return Err("typed mutation history outside sealed bound".into());
        }
        let value = model_closed_typed_mutation_elf(&self.bytes, FUEL, &self.frame, schedule);
        self.check()?;
        value
    }
    fn negative_controls(&self, normal: &[A]) -> R<()> {
        // Generic controls; do not assume there is a reachable Some, a second
        // owner, or a particular literal result in the user's closed graph.
        let mut called = false;
        let excessive = vec![A::Available; self.plan.max_growth_responses() + 1];
        let outcome = compare_case(self.plan, &self.frame, &excessive, |_| {
            called = true;
            Err("unexpected excessive callback".into())
        });
        if !matches!(outcome, Err(CompareFailure::OutsideSchedule)) || called {
            return Err("typed mutation excessive history was not rejected before decoding".into());
        }
        if self.observe(&excessive).err().as_deref()
            != Some("typed mutation history outside sealed bound")
        {
            return Err("typed mutation decoder boundary failed".into());
        }
        let mut changed = self.frame.clone();
        changed.tag_bound ^= 1;
        let outcome = compare_case(self.plan, &changed, normal, |_| {
            called = true;
            Err("unexpected changed descriptor callback".into())
        });
        if !matches!(outcome, Err(CompareFailure::Descriptor(_))) || called {
            return Err(
                "typed mutation changed descriptor was not rejected before decoding".into(),
            );
        }
        let mut forged = self.observe(normal)?;
        forged.elf.exit_arg ^= 1;
        if !matches!(
            compare_case(self.plan, &self.frame, normal, |_| Ok(forged.clone())),
            Err(CompareFailure::Mismatch(_))
        ) {
            return Err("typed mutation fabricated exit observation was not rejected".into());
        }
        let mut forged = self.observe(normal)?;
        let event = forged
            .events
            .first_mut()
            .ok_or("typed mutation has no actual primitive observation")?;
        event.site.ordinal ^= 1;
        if !matches!(
            compare_case(self.plan, &self.frame, normal, |_| Ok(forged.clone())),
            Err(CompareFailure::Mismatch(_))
        ) {
            return Err("typed mutation fabricated primitive role was not rejected".into());
        }
        self.check()
    }
}

// Typestate: only this constructor can authorize the controlled normal run.
struct ModelMatched<'a, 'p, 'g> {
    candidate: &'a Candidate<'p, 'g>,
    full: usize,
    shorter_complete: usize,
    shorter_incomplete: usize,
    expected: u8,
}
impl<'a, 'p, 'g> ModelMatched<'a, 'p, 'g> {
    fn check(candidate: &'a Candidate<'p, 'g>) -> R<Self> {
        candidate.check()?;
        let coverage = compare_all(candidate.plan, &candidate.frame, |s| candidate.observe(s))
            .map_err(|why| why.to_string())?;
        let k = candidate.plan.max_growth_responses();
        let normal = vec![A::Available; k];
        if coverage.full.len() != 1usize << k
            || coverage.shorter_complete + coverage.shorter_incomplete != (1usize << k) - 1
        {
            return Err("typed mutation model coverage differs".into());
        }
        let mut matching = coverage.full.iter().filter(|h| h.schedule == normal);
        let expected = matching
            .next()
            .ok_or("typed mutation all-available history missing")?
            .status;
        if matching.next().is_some() {
            return Err("typed mutation all-available history not unique".into());
        }
        candidate.negative_controls(&normal)?;
        candidate.check()?;
        Ok(Self {
            candidate,
            full: coverage.full.len(),
            shorter_complete: coverage.shorter_complete,
            shorter_incomplete: coverage.shorter_incomplete,
            expected,
        })
    }
    fn publish_mixed(self, output: &Path) -> R<MixedMutationArtifactReport> {
        let candidate = self.candidate;
        if candidate.mode != 0o400 || candidate.plan.profile() != Profile::Mixed {
            return Err("mixed mutation model-only authority differs".into());
        }
        candidate.check()?;
        // Only the exact checked original is made executable on publication.
        fs::set_permissions(&candidate.path, fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        candidate.check_mode(0o500)?;
        fs::hard_link(&candidate.path, output)
            .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
        Ok(MixedMutationArtifactReport {
            modeled_full_histories: self.full,
            modeled_short_complete: self.shorter_complete,
            modeled_short_incomplete: self.shorter_incomplete,
            max_growth_responses: candidate.plan.max_growth_responses(),
            modeled_normal_status: self.expected,
        })
    }
    fn controlled(self) -> R<Validated<'a, 'p, 'g>> {
        if self.candidate.plan.profile() == Profile::Mixed || self.candidate.mode != 0o500 {
            return Err("mixed mutation has no build-time host execution authority".into());
        }
        self.candidate.check()?;
        let observed = run_normal(&self);
        self.candidate.check()?;
        let observed = observed?;
        if observed != self.expected {
            return Err(format!(
                "typed mutation controlled result {observed}, expected {}",
                self.expected
            ));
        }
        Ok(Validated {
            candidate: self.candidate,
            report: TypedMutationArtifactReport {
                profile: self.candidate.plan.profile(),
                modeled_full_histories: self.full,
                modeled_short_complete: self.shorter_complete,
                modeled_short_incomplete: self.shorter_incomplete,
                max_growth_responses: self.candidate.plan.max_growth_responses(),
                native_status: observed,
            },
        })
    }
}

fn file_length(path: &Path) -> Option<u64> {
    let meta = fs::symlink_metadata(path).ok()?;
    meta.is_file().then_some(meta.len())
}

// Only the already-matched original, with no external input or environment.
// This compares normal process exit and untouched stdio, not real allocator
// denial schedules, heap traces, or confinement against a hostile host.
fn run_normal(matched: &ModelMatched<'_, '_, '_>) -> R<u8> {
    let candidate = matched.candidate;
    let dir = tempfile::tempdir_in(candidate.directory.path()).map_err(|e| e.to_string())?;
    let stdin = dir.path().join("stdin");
    let stdout = dir.path().join("stdout");
    let stderr = dir.path().join("stderr");
    fs::write(&stdin, INPUT).map_err(|e| e.to_string())?;
    fs::write(&stdout, []).map_err(|e| e.to_string())?;
    fs::write(&stderr, []).map_err(|e| e.to_string())?;
    let mut input = fs::File::open(&stdin).map_err(|e| e.to_string())?;
    let output = fs::OpenOptions::new()
        .write(true)
        .open(&stdout)
        .map_err(|e| e.to_string())?;
    let err = fs::OpenOptions::new()
        .write(true)
        .open(&stderr)
        .map_err(|e| e.to_string())?;
    candidate.check()?;
    let deadline = Instant::now() + CHILD_LIMIT;
    let mut child = Command::new("/usr/bin/prlimit")
        .args(["--core=0:0", "--fsize=4096:4096", "--"])
        .arg(&candidate.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(dir.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(output)
        .stderr(err)
        .spawn()
        .map_err(|e| format!("controlled typed mutation child: {e}"))?;
    let intact = || {
        file_length(&stdin) == Some(INPUT.len() as u64)
            && file_length(&stdout) == Some(0)
            && file_length(&stderr) == Some(0)
    };
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) if intact() && Instant::now() < deadline => break s,
            Ok(None) if intact() && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(
                    "controlled typed mutation child failed or exceeded time/stdio bounds".into(),
                );
            }
        }
    };
    if !intact()
        || input.stream_position().map_err(|e| e.to_string())? != 0
        || fs::read(&stdin).map_err(|e| e.to_string())? != INPUT
        || Instant::now() >= deadline
    {
        return Err("controlled typed mutation stdio/deadline differs".into());
    }
    status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .ok_or_else(|| format!("controlled typed mutation abnormal exit: {status:?}"))
}

struct Validated<'a, 'p, 'g> {
    candidate: &'a Candidate<'p, 'g>,
    report: TypedMutationArtifactReport,
}
impl Validated<'_, '_, '_> {
    fn publish(self, output: &Path) -> R<TypedMutationArtifactReport> {
        self.candidate.check()?;
        // The private original is already on the destination filesystem. No
        // overwrite, including existing symlink and concurrently created file.
        fs::hard_link(&self.candidate.path, output)
            .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
        Ok(self.report)
    }
}

/// Compile one exact verified closed mutation module (Pop-only or Replace-only).
/// Graph/layout/machine preparation is independent and rejects unsupported
/// features, even dormant sites. All finite modeled histories and a controlled
/// normal status on the unchanged private original must match before atomic
/// no-clobber publication. No arbitrary filesystem input or physical heap
/// equivalence claim is implied. Local
/// destination directory and pinned compiler/runtime tools are trusted.
pub fn build_typed_mutation_elf(
    verified: &VerifiedSequenceModule,
    output: &Path,
) -> R<TypedMutationArtifactReport> {
    let output = destination(output)?;
    let parent = output
        .parent()
        .ok_or("typed mutation output requires parent")?;
    with_plan(verified, |plan| {
        let candidate = Candidate::new(plan, parent)?;
        ModelMatched::check(&candidate)?
            .controlled()?
            .publish(&output)
    })
}

/// Combined Pop+Replace native artifact: no application child at build time.
/// Only checked one-frame Vector plans with all full/short finite histories
/// matching proof, independent source, byte evaluator and decoded image are
/// published. Legacy one-kind native admission remains unchanged.
pub fn build_mixed_mutation_elf(
    verified: &VerifiedSequenceModule,
    output: &Path,
) -> R<MixedMutationArtifactReport> {
    let output = destination(output)?;
    let parent = output
        .parent()
        .ok_or("mixed mutation output requires parent")?;
    if typed_mutation_profile(verified)? != Some(Profile::Mixed) {
        return Err("mixed mutation build requires both stored operations".into());
    }
    let graph =
        prepare_byte_mixed_graph(verified).map_err(|e| format!("typed Mixed byte graph: {e:?}"))?;
    let plan = prepare_typed_mixed_machine_layout(&graph)
        .map_err(|e| format!("typed Mixed machine preparation: {e:?}"))?;
    let candidate = Candidate::new(&plan, parent)?;
    let matched = ModelMatched::check(&candidate)?;
    matched.publish_mixed(&output)
}

#[cfg(test)]
mod tests {
    use super::super::cases::{POP, REPLACE, proof};
    use super::*;

    #[test]
    fn public_mixed_mutation_has_model_only_authority_and_no_clobber() {
        let checked = proof(super::super::cases::MIXED);
        let dir = tempfile::tempdir().unwrap();
        let graph = prepare_byte_mixed_graph(&checked).unwrap();
        let plan = prepare_typed_mixed_machine_layout(&graph).unwrap();
        let candidate = Candidate::new(&plan, dir.path()).unwrap();
        let matched = ModelMatched::check(&candidate).unwrap();
        assert_eq!(candidate.mode, 0o400);
        assert!(matched.controlled().is_err());
        let target = dir.path().join("published");
        let report = build_mixed_mutation_elf(&checked, &target).unwrap();
        assert_eq!(
            report,
            MixedMutationArtifactReport {
                modeled_full_histories: 2,
                modeled_short_complete: 0,
                modeled_short_incomplete: 1,
                max_growth_responses: 1,
                modeled_normal_status: 41,
            }
        );
        let bytes = read_image(&target).unwrap();
        assert_eq!(
            fs::symlink_metadata(&target).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        assert!(
            build_mixed_mutation_elf(&checked, &target)
                .unwrap_err()
                .contains("already exists")
        );
        assert_eq!(read_image(&target).unwrap(), bytes);
        let dangling = dir.path().join("dangling");
        std::os::unix::fs::symlink("missing", &dangling).unwrap();
        assert!(
            build_mixed_mutation_elf(&checked, &dangling)
                .unwrap_err()
                .contains("already exists")
        );
        assert!(fs::symlink_metadata(&dangling).unwrap().is_symlink());
        assert!(!dir.path().join("missing").exists());
        // A collision created after the model match is still preserved.
        let candidate = Candidate::new(&plan, dir.path()).unwrap();
        let checked = ModelMatched::check(&candidate).unwrap();
        let late = dir.path().join("late-output");
        fs::write(&late, b"sentinel late collision").unwrap();
        assert!(checked.publish_mixed(&late).is_err());
        assert_eq!(fs::read(&late).unwrap(), b"sentinel late collision");

        // A different inode with byte-identical contents cannot reuse
        // earlier authorization of the held original.
        let candidate = Candidate::new(&plan, dir.path()).unwrap();
        let checked = ModelMatched::check(&candidate).unwrap();
        let substitute = candidate.directory.path().join("substitute");
        fs::write(&substitute, &candidate.bytes).unwrap();
        fs::set_permissions(&substitute, fs::Permissions::from_mode(0o400)).unwrap();
        fs::rename(&substitute, &candidate.path).unwrap();
        let output = dir.path().join("must-not-exist");
        assert!(checked.publish_mixed(&output).is_err());
        assert!(!output.exists());
    }

    #[test]
    fn public_example_model_preflight_checks_full_and_short_schedules_without_launch() {
        let cases = [
            (
                include_str!("../../../examples/closed-typed-sequence/pop-status.rb"),
                Profile::Pop,
                93,
            ),
            (
                include_str!("../../../examples/closed-typed-sequence/replace-sample.rb"),
                Profile::Replace,
                137,
            ),
        ];
        for (src, profile, expected) in cases {
            let checked = proof(src);
            let dir = tempfile::tempdir().unwrap();
            assert_eq!(typed_mutation_profile(&checked).unwrap(), Some(profile));
            with_plan(&checked, |plan| {
                let candidate = Candidate::new(plan, dir.path())?;
                let matched = ModelMatched::check(&candidate)?;
                assert_eq!(
                    (
                        matched.full,
                        matched.shorter_complete,
                        matched.shorter_incomplete,
                        matched.expected
                    ),
                    (2, 0, 1, expected)
                );
                let denied = compare_case(plan, &candidate.frame, &[A::Denied], |schedule| {
                    candidate.observe(schedule)
                })
                .map_err(|why| why.to_string())?;
                assert_eq!((denied.status, denied.consumed), (17, 1));
                Ok(())
            })
            .unwrap();
            assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
        }
    }

    #[test]
    fn production_mutation_model_gate_matches_both_profiles_without_launch() {
        for (src, profile, expected) in [(POP, Profile::Pop, 73), (REPLACE, Profile::Replace, 42)] {
            let checked = proof(src);
            let parent = tempfile::tempdir().unwrap();
            assert_eq!(typed_mutation_profile(&checked).unwrap(), Some(profile));
            with_plan(&checked, |plan| {
                let candidate = Candidate::new(plan, parent.path())?;
                let matched = ModelMatched::check(&candidate)?;
                assert_eq!(
                    (
                        matched.full,
                        matched.shorter_complete,
                        matched.shorter_incomplete,
                        matched.expected
                    ),
                    (8, 3, 4, expected)
                );
                // No controlled process or publication in this test.
                let replacement = candidate.directory.path().join("replacement");
                fs::write(&replacement, &candidate.bytes).unwrap();
                fs::set_permissions(&replacement, fs::Permissions::from_mode(0o500)).unwrap();
                fs::rename(replacement, &candidate.path).unwrap();
                assert!(ModelMatched::check(&candidate).is_err());
                let candidate = Candidate::new(plan, parent.path())?;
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
                Ok(())
            })
            .unwrap();
            assert_eq!(fs::read_dir(parent.path()).unwrap().count(), 0);
        }
    }

    #[test]
    fn production_mutation_publishes_both_fixed_profiles_after_same_image_gate() {
        let parent = tempfile::tempdir().unwrap();
        for (src, profile, expected, name) in [
            (POP, Profile::Pop, 73, "pop"),
            (REPLACE, Profile::Replace, 42, "replace"),
        ] {
            let checked = proof(src);
            let output = parent.path().join(name);
            let report = build_typed_mutation_elf(&checked, &output).unwrap();
            assert_eq!(
                report,
                TypedMutationArtifactReport {
                    profile,
                    modeled_full_histories: 8,
                    modeled_short_complete: 3,
                    modeled_short_incomplete: 4,
                    max_growth_responses: 3,
                    native_status: expected,
                }
            );
            let bytes = read_image(&output).unwrap();
            assert!(!bytes.is_empty());
            assert_eq!(
                fs::symlink_metadata(&output).unwrap().permissions().mode() & 0o7777,
                0o500
            );
            assert!(
                build_typed_mutation_elf(&checked, &output)
                    .unwrap_err()
                    .contains("output already exists")
            );
            assert_eq!(read_image(&output).unwrap(), bytes);
        }
        assert_eq!(fs::read_dir(parent.path()).unwrap().count(), 2);
    }

    #[test]
    fn production_mutation_rejects_nonmutation_mixed_and_existing_destination() {
        let plain = proof(
            "#[verified] fn main()->u8 effects [Alloc] ensures{result==42}{let v:Vec<u8>=vec_empty::<u8>();vec_drop(v);return 42;}",
        );
        let mixed = proof(
            r#"#[verified] fn main()->u8 effects [Alloc] ensures{result==42}
        {let mut v:Vec<u8>=vec_empty::<u8>();match vec_try_pop(&mut v){Option::<u8>::Some(a)=>{},Option::<u8>::None=>{},}
         match vec_try_replace(&mut v,0,9){Option::<u8>::Some(b)=>{},Option::<u8>::None=>{},}vec_drop(v);return 42;}"#,
        );
        let parent = tempfile::tempdir().unwrap();
        let output = parent.path().join("program");
        assert_eq!(
            build_typed_mutation_elf(&plain, &output).unwrap_err(),
            "typed mutation graph has neither Pop nor Replace"
        );
        assert_eq!(
            build_typed_mutation_elf(&mixed, &output).unwrap_err(),
            "mixed typed mutation requires model-only build admission"
        );
        assert_eq!(fs::read_dir(parent.path()).unwrap().count(), 0);
        let checked = proof(POP);
        fs::write(&output, b"untouched").unwrap();
        assert!(
            build_typed_mutation_elf(&checked, &output)
                .unwrap_err()
                .contains("output already exists")
        );
        assert_eq!(fs::read(&output).unwrap(), b"untouched");
        let dangling = parent.path().join("dangling");
        std::os::unix::fs::symlink("absent", &dangling).unwrap();
        assert!(
            build_typed_mutation_elf(&checked, &dangling)
                .unwrap_err()
                .contains("output already exists")
        );
        assert!(fs::symlink_metadata(&dangling).unwrap().is_symlink());
        assert_eq!(fs::read_dir(parent.path()).unwrap().count(), 2);
    }
}

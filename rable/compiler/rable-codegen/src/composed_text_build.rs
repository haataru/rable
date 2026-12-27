//! Public bounded closed Text profile. No host child is run during compilation.
//! Complete finite source, proof, byte and decoded-machine correspondence is
//! required for the exact compiler-created original before no-clobber publication.
use super::compare::{MatchedHistories, check_scope, compare_all};
use super::differential::check_descriptor;
use super::{
    CAP, FUEL, PreparedComposedTextMachineLayout, TextTypedFixturePlan, check_image,
    descriptor_from_capture, object, read_image,
};
use crate::{buffer_link, link_parts};
use rable_logic::{
    VerifiedSequenceModule, prepare_composed_byte_graph, prepare_composed_text_graph,
    prepare_composed_text_machine_layout, prepare_native_sequence_layout,
};
use rable_semantics::{
    ResourceFixtureAllocation as A, TextTypedObservation, model_closed_text_typed_elf,
};
use std::{
    fs,
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, String>;

/// Exact bounded finite model coverage, not a physical process or heap trace.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextArtifactReport {
    pub modeled_histories: usize,
    pub max_growth_responses: usize,
    pub short_complete: usize,
    pub short_exhausted: usize,
    pub modeled_normal_status: u8,
}

struct Candidate<'p, 'g> {
    plan: &'p PreparedComposedTextMachineLayout<'g>,
    descriptor: TextTypedFixturePlan,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: PathBuf,
    original: fs::File,
}
impl<'p, 'g> Candidate<'p, 'g> {
    fn new(
        plan: &'p PreparedComposedTextMachineLayout<'g>,
        directory: tempfile::TempDir,
    ) -> Result<Self> {
        check_scope(plan.graph().verified_module().module())?;
        if plan.capacity_limit() != CAP || plan.max_growth_responses() > 3 {
            return Err("text build outside sealed machine bounds".into());
        }
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
        let path = directory.path().join("program");
        let (object, captured) = object(plan)?;
        let runtime = buffer_link::compile_buffer_runtime(true, false)?;
        link_parts(&object, Some(&runtime), None, &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o500)).map_err(|e| e.to_string())?;
        let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let original = fs::File::open(&path).map_err(|e| e.to_string())?;
        let bytes = read_image(&path)?;
        for c in &captured {
            c.bind(&bytes, plan.entry(), true)?;
        }
        let descriptor = descriptor_from_capture(plan, captured)?;
        check_descriptor(plan, &descriptor)?;
        let candidate = Self {
            plan,
            descriptor,
            bytes,
            directory,
            path,
            original,
        };
        candidate.check()?;
        Ok(candidate)
    }
    fn check(&self) -> Result<()> {
        let current = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        let retained = self.original.metadata().map_err(|e| e.to_string())?;
        if !current.is_file()
            || (current.dev(), current.ino()) != (retained.dev(), retained.ino())
            || current.nlink() != 1
            || current.permissions().mode() & 0o7777 != 0o500
        {
            return Err("retained text image identity or mode changed".into());
        }
        check_image(&self.path, &self.directory, &self.bytes)
    }
    fn observe(&self, schedule: &[A]) -> Result<TextTypedObservation> {
        if schedule.len() > self.plan.max_growth_responses() {
            return Err("text observation schedule exceeds bound".into());
        }
        self.check()?;
        let result = model_closed_text_typed_elf(&self.bytes, FUEL, &self.descriptor, schedule);
        self.check()?;
        result
    }
}

struct Validated<'a, 'p, 'g> {
    candidate: &'a Candidate<'p, 'g>,
    facts: MatchedHistories,
}
impl<'a, 'p, 'g> Validated<'a, 'p, 'g> {
    fn check(candidate: &'a Candidate<'p, 'g>) -> Result<Self> {
        candidate.check()?;
        let facts = compare_all(candidate.plan, &candidate.descriptor, |s| {
            candidate.observe(s)
        })?;
        candidate.check()?;
        Ok(Self { candidate, facts })
    }
    fn publish(self, output: &Path) -> Result<TextArtifactReport> {
        self.candidate.check()?;
        // Same filesystem, atomic no-clobber link. Any file/symlink appearing
        // at the destination after preflight is rejected, never replaced.
        fs::hard_link(&self.candidate.path, output)
            .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
        Ok(TextArtifactReport {
            modeled_histories: self.facts.count,
            max_growth_responses: self.facts.growth,
            short_complete: self.facts.short_complete,
            short_exhausted: self.facts.short_exhausted,
            modeled_normal_status: self.facts.normal,
        })
    }
}

/// Verified, closed Text source only. No fallback and no artifact execution;
/// the independent decoded model validates all finite allocation histories.
pub fn build_text_elf(
    verified: &VerifiedSequenceModule,
    output: &Path,
) -> Result<TextArtifactReport> {
    match fs::symlink_metadata(output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    check_scope(verified.module())?;
    if prepare_composed_byte_graph(verified).is_ok()
        || prepare_native_sequence_layout(verified).is_ok()
    {
        return Err("text profile requires a distinct checked text graph".into());
    }
    let graph = prepare_composed_text_graph(verified).map_err(|e| format!("text graph: {e:?}"))?;
    // Classify every stored operation, even dormant blocks/functions. Once
    // an append is present, only its separate gate may admit the graph;
    // a failed append proof/capture/model never falls back to ordinary Text.
    if verified
        .module()
        .functions
        .iter()
        .flat_map(|f| &f.blocks)
        .flat_map(|b| &b.ops)
        .any(|op| matches!(op, rable_mir::owned_sequence::Op::TextAppend { .. }))
    {
        return super::append_build::build_append(&graph, output);
    }
    let plan = prepare_composed_text_machine_layout(&graph)
        .map_err(|e| format!("text machine layout: {e:?}"))?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let directory =
        tempfile::tempdir_in(parent).map_err(|e| format!("private text directory: {e}"))?;
    let candidate = Candidate::new(&plan, directory)?;
    Validated::check(&candidate)?.publish(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    const SOURCE: &str = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42 || result==43} {
 let mut v:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut v,3);if ready{}else{vec_drop(v);return 20;}
 let p0:bool=vec_try_push(&mut v,226);
 let p1:bool=vec_try_push(&mut v,130);
 let p2:bool=vec_try_push(&mut v,172);
 match string_try_from_utf8(v) {
 Result::<String,Vec<u8>>::Ok(t)=>{let n:u64=string_byte_len(&t);string_drop(t);return 42;},
 Result::<String,Vec<u8>>::Err(raw)=>{vec_drop(raw);return 43;},
 }
}
"#;
    fn module(source: &str) -> rable_mir::owned_sequence::SequenceModule {
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
    }
    #[test]
    fn public_text_build_validates_and_publishes_without_execution() {
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("program");
        let module = module(SOURCE);
        let proof = rable_logic::verify_sequence_module(&module).unwrap();
        let report = build_text_elf(&proof, &output).unwrap();
        assert_eq!(
            report,
            TextArtifactReport {
                modeled_histories: 2,
                max_growth_responses: 1,
                short_complete: 0,
                short_exhausted: 1,
                modeled_normal_status: 42
            }
        );
        assert_eq!(&fs::read(&output).unwrap()[..4], b"\x7fELF");
        assert_eq!(
            fs::metadata(&output).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        let original = fs::read(&output).unwrap();
        assert!(build_text_elf(&proof, &output).is_err());
        assert_eq!(fs::read(&output).unwrap(), original);
        let dangling = dir.path().join("dangling");
        std::os::unix::fs::symlink("missing", &dangling).unwrap();
        assert!(build_text_elf(&proof, &dangling).is_err());
        assert!(fs::symlink_metadata(&dangling).unwrap().is_symlink());
    }
    #[test]
    fn public_text_gate_rejects_replaced_original_and_late_destination() {
        let module = module(SOURCE);
        let proof = rable_logic::verify_sequence_module(&module).unwrap();
        let graph = prepare_composed_text_graph(&proof).unwrap();
        let plan = prepare_composed_text_machine_layout(&graph).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let candidate = Candidate::new(&plan, tempfile::tempdir_in(dir.path()).unwrap()).unwrap();
        let validated = Validated::check(&candidate).unwrap();
        let output = dir.path().join("out");
        fs::write(&output, b"late file").unwrap();
        assert!(validated.publish(&output).is_err());
        assert_eq!(fs::read(&output).unwrap(), b"late file");
        let validated = Validated::check(&candidate).unwrap();
        let replaced = candidate.directory.path().join("held");
        fs::rename(&candidate.path, &replaced).unwrap();
        fs::copy(&replaced, &candidate.path).unwrap();
        assert_eq!(fs::read(&candidate.path).unwrap(), candidate.bytes);
        let new_output = dir.path().join("new");
        assert!(validated.publish(&new_output).is_err());
        assert!(!new_output.exists());
    }
}

//! Separate bounded TextAppend gate behind the ordinary public text profile.
//! Never launch the generated artifact. Compare every full/short history
//! using the exact retained 0400 original; grant executable mode only after
//! validation and publish the same file via atomic no-clobber hard link.
use super::{
    CAP, FUEL, TextAppendLinkedSite,
    build::TextArtifactReport,
    check_image,
    compare::{MatchedHistories, check_append_descriptor, check_scope, compare_all_append},
    descriptor_from_capture, object_with_layout, read_image,
};
use crate::{buffer_link, link_parts};
use rable_logic::{
    PreparedComposedTextAppendLayout, PreparedComposedTextGraph,
    prepare_composed_text_append_layout, prepare_composed_text_machine_layout,
};
use rable_semantics::{
    ResourceFixtureAllocation as A, TextTypedAppendDecodedObservation, TextTypedAppendFixturePlan,
    model_closed_text_append_elf,
};
use std::{
    fs,
    os::unix::fs::{FileExt, MetadataExt, PermissionsExt},
    path::{Path, PathBuf},
};
type Result<T> = std::result::Result<T, String>;

struct Candidate<'p, 'g> {
    plan: &'p PreparedComposedTextAppendLayout<'g>,
    desc: TextTypedAppendFixturePlan,
    sealed_desc: TextTypedAppendFixturePlan,
    original: fs::File,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: PathBuf,
}
impl<'p, 'g> Candidate<'p, 'g> {
    fn new(
        plan: &'p PreparedComposedTextAppendLayout<'g>,
        directory: tempfile::TempDir,
    ) -> Result<Self> {
        check_scope(plan.graph().verified_module().module())?;
        if plan.capacity_limit() != CAP
            || plan.max_growth_responses() > 3
            || prepare_composed_text_machine_layout(plan.graph()).is_ok()
        {
            return Err("append build outside the distinct sealed TextAppend bounds".into());
        }
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
        let path = directory.path().join("append-validated");
        if !matches!(fs::symlink_metadata(&path),Err(e) if e.kind()==std::io::ErrorKind::NotFound) {
            return Err("append private destination unexpectedly exists".into());
        }
        let (obj, captured) = object_with_layout(plan)?;
        let runtime = buffer_link::compile_buffer_runtime(true, true)?;
        link_parts(&obj, Some(&runtime), None, &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
        let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let original = fs::File::open(&path).map_err(|e| e.to_string())?;
        let bytes = read_image(&path)?;
        for c in &captured {
            c.bind(&bytes, plan.entry(), true)?;
        }
        let append_sites = captured
            .iter()
            .flat_map(|f| f.append_calls.iter().copied())
            .collect::<Vec<TextAppendLinkedSite>>();
        let desc = TextTypedAppendFixturePlan {
            text: descriptor_from_capture(plan, captured)?,
            append_sites,
        };
        check_append_descriptor(plan, &desc)?;
        let result = Self {
            plan,
            sealed_desc: desc.clone(),
            desc,
            original,
            bytes,
            directory,
            path,
        };
        result.check(0o400)?;
        Ok(result)
    }
    fn check(&self, mode: u32) -> Result<()> {
        let dir = fs::symlink_metadata(self.directory.path()).map_err(|e| e.to_string())?;
        let current = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        let held = self.original.metadata().map_err(|e| e.to_string())?;
        if !dir.is_dir()
            || dir.permissions().mode() & 0o7777 != 0o700
            || !current.is_file()
            || !held.is_file()
            || (current.dev(), current.ino()) != (held.dev(), held.ino())
            || current.nlink() != 1
            || held.nlink() != 1
            || current.len() != held.len()
            || held.len() != self.bytes.len() as u64
            || current.permissions().mode() & 0o7777 != mode
            || held.permissions().mode() & 0o7777 != mode
        {
            return Err("retained append original identity/mode differs".into());
        }
        let mut bytes = vec![0; self.bytes.len()];
        self.original
            .read_exact_at(&mut bytes, 0)
            .map_err(|e| e.to_string())?;
        let after = self.original.metadata().map_err(|e| e.to_string())?;
        if bytes != self.bytes
            || (
                after.dev(),
                after.ino(),
                after.nlink(),
                after.len(),
                after.permissions().mode(),
                after.ctime(),
                after.ctime_nsec(),
                after.mtime(),
                after.mtime_nsec(),
            ) != (
                held.dev(),
                held.ino(),
                held.nlink(),
                held.len(),
                held.permissions().mode(),
                held.ctime(),
                held.ctime_nsec(),
                held.mtime(),
                held.mtime_nsec(),
            )
        {
            return Err("retained append descriptor content/metadata differs".into());
        }
        if self.desc != self.sealed_desc {
            return Err("retained append descriptor differs".into());
        }
        check_append_descriptor(self.plan, &self.desc)?;
        check_image(&self.path, &self.directory, &self.bytes)
    }
    fn observe(&self, s: &[A]) -> Result<TextTypedAppendDecodedObservation> {
        if s.len() > self.plan.max_growth_responses() {
            return Err("append schedule exceeds sealed bound".into());
        }
        self.check(0o400)?;
        let actual = model_closed_text_append_elf(&self.bytes, FUEL, &self.desc, s);
        self.check(0o400)?;
        actual
    }
}
struct Validated<'a, 'p, 'g> {
    c: &'a Candidate<'p, 'g>,
    facts: MatchedHistories,
}
impl<'a, 'p, 'g> Validated<'a, 'p, 'g> {
    fn check(c: &'a Candidate<'p, 'g>) -> Result<Self> {
        c.check(0o400)?;
        let facts = compare_all_append(c.plan, &c.desc, |s| c.observe(s))?;
        c.check(0o400)?;
        Ok(Self { c, facts })
    }
    fn publish(self, output: &Path) -> Result<TextArtifactReport> {
        self.c.check(0o400)?;
        // Change only the held original's mode after proof/model checks. Do
        // not create or substitute a new file, and never execute either mode.
        self.c
            .original
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        self.c.check(0o500)?;
        fs::hard_link(&self.c.path, output)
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
pub(super) fn build_append(
    graph: &PreparedComposedTextGraph<'_>,
    output: &Path,
) -> Result<TextArtifactReport> {
    let plan = prepare_composed_text_append_layout(graph)
        .map_err(|e| format!("text append machine layout: {e:?}"))?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let directory =
        tempfile::tempdir_in(parent).map_err(|e| format!("private append directory: {e}"))?;
    let candidate = Candidate::new(&plan, directory)?;
    Validated::check(&candidate)?.publish(output)
}
#[cfg(test)]
mod tests {
    use super::super::{APPEND_GROWTH_SOURCE, build_text_elf, differential::lower};
    use super::*;
    use rable_logic::{prepare_composed_text_graph, verify_sequence_module};
    const NO_GROWTH: &str = include_str!("../tests/fixtures/private_text_append_no_growth.rb");
    const REFUSAL: &str = include_str!("../tests/fixtures/private_text_append_cap_refusal.rb");
    #[test]
    fn public_append_build_all_three_model_only_artifacts() {
        for (source, status) in [(APPEND_GROWTH_SOURCE, 42), (NO_GROWTH, 42), (REFUSAL, 44)] {
            let module = lower(source);
            let proof = verify_sequence_module(&module).unwrap();
            let dir = tempfile::tempdir().unwrap();
            let out = dir.path().join("out");
            let report = build_text_elf(&proof, &out).unwrap();
            assert_eq!(
                report,
                TextArtifactReport {
                    modeled_histories: 8,
                    max_growth_responses: 3,
                    short_complete: 4,
                    short_exhausted: 3,
                    modeled_normal_status: status
                }
            );
            let bytes = fs::read(&out).unwrap();
            assert_eq!(&bytes[..4], b"\x7fELF");
            assert_eq!(
                fs::metadata(&out).unwrap().permissions().mode() & 0o7777,
                0o500
            );
            assert!(build_text_elf(&proof, &out).is_err());
            assert_eq!(fs::read(&out).unwrap(), bytes);
        }
    }
    #[test]
    fn public_append_rejects_wrong_descriptor_replacement_late_output_without_launch() {
        let module = lower(APPEND_GROWTH_SOURCE);
        let proof = verify_sequence_module(&module).unwrap();
        let graph = prepare_composed_text_graph(&proof).unwrap();
        let plan = prepare_composed_text_append_layout(&graph).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("out");
        // Wrong descriptor never reaches a complete publication gate.
        let mut c = Candidate::new(&plan, tempfile::tempdir_in(dir.path()).unwrap()).unwrap();
        c.desc.append_sites[0].role.src_local = c.desc.append_sites[0].role.dst_local;
        assert!(Validated::check(&c).is_err());
        assert!(!out.exists());
        let c = Candidate::new(&plan, tempfile::tempdir_in(dir.path()).unwrap()).unwrap();
        let ready = Validated::check(&c).unwrap();
        assert_eq!(
            fs::metadata(&c.path).unwrap().permissions().mode() & 0o7777,
            0o400
        );
        let moved = c.directory.path().join("old");
        fs::rename(&c.path, &moved).unwrap();
        fs::copy(&moved, &c.path).unwrap();
        assert_eq!(fs::read(&c.path).unwrap(), c.bytes);
        assert!(ready.publish(&out).is_err());
        assert!(!out.exists());
        let c = Candidate::new(&plan, tempfile::tempdir_in(dir.path()).unwrap()).unwrap();
        let ready = Validated::check(&c).unwrap();
        fs::write(&out, b"late").unwrap();
        assert!(ready.publish(&out).is_err());
        assert_eq!(fs::read(&out).unwrap(), b"late");
    }
    #[test]
    fn public_append_scope_rejects_unsupported_owner_and_false_contract() {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("out");
        let wide = NO_GROWTH
            .replace("Vec<u16>", "Vec<u32>")
            .replace("vec_empty::<u16>", "vec_empty::<u32>")
            .replace("preserved:u16", "preserved:u32");
        let module = lower(&wide);
        let proof = verify_sequence_module(&module).unwrap();
        assert!(build_text_elf(&proof, &out).is_err());
        assert!(!out.exists());
        let false_contract = APPEND_GROWTH_SOURCE.replace(
            "result==20 || result==21 || result==22 || result==42",
            "result==42",
        );
        assert!(verify_sequence_module(&lower(&false_contract)).is_err());
        assert!(!out.exists());
    }
}

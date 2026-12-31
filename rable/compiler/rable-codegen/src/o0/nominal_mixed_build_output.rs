// Separate restricted library Build authority. Reuse the exact existing
// FD-anchored private directory, source proof seal and no-clobber stage
// policy; no CLI/default/native dispatch, raw image getter or conversion.
use super::*;
use crate::o0::{
    OwnO0MixedBuildAdmissionModel, OwnO0MixedBuildAdmissionReport,
    model_experimental_own_o0_mixed_build_admission,
};

/// Explicit restricted ordinary mixed nominal/Copy by-value Build output
/// for the current admitted 3--32 ABI-word source graphs only. Created from
/// the actual single source leaf, fresh original proof-bound admission and
/// independently matched held image. Installs only a new owner-executable
/// 0500 file in the existing held private directory. No Run/Validate,
/// general Build parity, CLI selection, source project resolution, native
/// launch, raw bytes or conversion from a model summary.
///
/// ```compile_fail
/// use rable_codegen::{OwnO0MixedBuildArtifact, OwnO0Route, publish_experimental_own_o0};
/// fn cannot_publish(model: &OwnO0MixedBuildArtifact<'_, '_>, proof: &rable_logic::VerifiedProgram) {
///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
/// }
/// ```
pub struct OwnO0MixedBuildArtifact<'p, 'd> {
    pub(super) root: &'d OwnO0NominalOutputDirectory,
    source: SourceSeal,
    pub(super) certificate: OwnO0MixedBuildAdmissionModel<'p>,
}
impl std::fmt::Debug for OwnO0MixedBuildArtifact<'_, '_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0MixedBuildArtifact")
            .field("report", self.report())
            .finish_non_exhaustive()
    }
}
pub fn prepare_experimental_own_o0_mixed_build<'p, 'd>(
    proof: &'p VerifiedProgram,
    root: &'d OwnO0NominalOutputDirectory,
    source_leaf: &str,
) -> PublicationResult<OwnO0MixedBuildArtifact<'p, 'd>> {
    original_entry(proof)?;
    let source = SourceSeal::capture(root, source_leaf, proof)?;
    // Fresh original restricted data admission and one held candidate, not
    // use of an externally supplied certificate/model.
    let certificate =
        model_experimental_own_o0_mixed_build_admission(proof).map_err(|e| e.to_string())?;
    source.check(root, proof)?;
    Ok(OwnO0MixedBuildArtifact {
        root,
        source,
        certificate,
    })
}
impl OwnO0MixedBuildArtifact<'_, '_> {
    pub fn report(&self) -> &OwnO0MixedBuildAdmissionReport {
        self.certificate.report()
    }
    pub fn check_binding(&self, proof: &VerifiedProgram) -> PublicationResult<()> {
        self.certificate
            .check_binding(proof)
            .map_err(|e| e.to_string())?;
        self.source.check(self.root, proof)
    }
    /// Installs the same retained independently checked image. The fixed
    /// execute mode is restricted to this fresh Build authority and never
    /// selected by the source or a caller-provided mode. No program launch.
    pub fn publish_build(
        &self,
        proof: &VerifiedProgram,
        destination_leaf: &str,
    ) -> PublicationResult<()> {
        Staged::prepare_bound(StageAuthority::Mixed(self), proof, destination_leaf)?
            .install_mixed_build(self, proof)
    }
}
impl Staged<'_, '_, '_> {
    fn install_mixed_build(
        mut self,
        a: &OwnO0MixedBuildArtifact<'_, '_>,
        proof: &VerifiedProgram,
    ) -> PublicationResult<()> {
        if !self.artifact.matches_mixed(a) || !a.certificate.same_original_proof(proof) {
            return Err("mixed Build detached staged artifact/proof".into());
        }
        self.check()?;
        a.check_binding(proof)?;
        self.check()?;
        // Same fixed original restricted Build policy, only after full
        // source/proof/CPU replay and held/named inode/readback recheck.
        self.file
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(io)?;
        self.image_id.mode = (self.image_id.mode & !0o7777) | 0o500;
        self.check_mode(0o500)?;
        fs::hard_link(self.path(), &self.destination)
            .map_err(|e| format!("mixed Build cannot publish: {e}"))?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn source(width: usize, array: bool, bool_entry: bool) -> String {
        let formals = (0..width - 6)
            .map(|i| format!(",w{i}:u64"))
            .collect::<String>();
        let args = (0..width - 6)
            .map(|i| format!(",{}", 22 + i))
            .collect::<String>();
        let (decl, ty, val, contract, project) = if array {
            (
                "",
                "[i16;2]",
                "[-1234,57]",
                "result[0]==old(p)[0] && result[1]==old(p)[1]",
                "q[0]",
            )
        } else {
            (
                "struct BuildPair{a:i16,b:i16}",
                "BuildPair",
                "new BuildPair{a:-1234,b:57}",
                "result.a==old(p).a && result.b==old(p).b",
                "q.a",
            )
        };
        let (ret, ensure, value) = if bool_entry {
            ("bool", "result==true", format!("{project} == -1234"))
        } else {
            ("i16", "result==-1234", project.to_owned())
        };
        format!(
            r#"
enum Choice {{Missing,Value(i16),Present(bool)}}
{decl}
#[verified] #[total] fn transport(v:Choice{formals},p:{ty})->{ty} ensures{{{contract}}}{{return p;}}
#[verified] #[total] fn main()->{ret} requires{{true}} ensures{{{ensure}}}{{
 let v:Choice=Choice::Present(true);let p:{ty}={val};let q:{ty}=transport(v{args},p);return {value};
}}
"#
        )
    }
    fn private_dir() -> tempfile::TempDir {
        let dir = tempfile::tempdir().unwrap();
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
        dir
    }
    #[test]
    fn exact_mixed_build_output_same_held_inode_and_fixed_mode_all_tiers() {
        for width in [6usize, 13, 32] {
            for array in [false, true] {
                for bool_entry in [false, true] {
                    let src = source(width, array, bool_entry);
                    let p = proof(&src);
                    let dir = private_dir();
                    let leaf = dir.path().join("source.rb");
                    fs::write(&leaf, &src).unwrap();
                    let root = OwnO0NominalOutputDirectory::open_private(dir.path()).unwrap();
                    let model =
                        prepare_experimental_own_o0_mixed_build(&p, &root, "source.rb").unwrap();
                    let expected = if bool_entry { 1 } else { (-1234i64) as u64 };
                    assert_eq!(model.report().matched.matched.result.words, [expected]);
                    assert_eq!(
                        model.report().matched.matched.calls[0].result.words,
                        [(-1234i64) as u64, 57]
                    );
                    assert_eq!(
                        model.report().matched.largest_live_mixed_packet_words,
                        width
                    );
                    let stage =
                        Staged::prepare_bound(StageAuthority::Mixed(&model), &p, "out").unwrap();
                    let mut expected_id = stage.image_id;
                    assert_eq!(expected_id.mode & 0o7777, 0o600);
                    assert!(
                        model
                            .certificate
                            .matches_sealed_stage_image(&fs::read(stage.path()).unwrap())
                    );
                    stage.install_mixed_build(&model, &p).unwrap();
                    let out = dir.path().join("out");
                    expected_id.mode = (expected_id.mode & !0o7777) | 0o500;
                    assert!(Identity::of(&fs::symlink_metadata(&out).unwrap()) == expected_id);
                    let bytes = fs::read(&out).unwrap();
                    assert!(model.certificate.matches_sealed_stage_image(&bytes));
                    assert_eq!(&bytes[..4], b"\x7fELF");
                    model.publish_build(&p, "other").unwrap();
                    assert_eq!(fs::read(dir.path().join("other")).unwrap(), bytes);
                    assert_eq!(
                        fs::metadata(dir.path().join("other")).unwrap().mode() & 0o7777,
                        0o500
                    );
                    assert_eq!(fs::read_to_string(&leaf).unwrap(), src);
                    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 3);
                }
            }
        }
    }

    #[test]
    fn exact_mixed_build_output_typed_stage_detachment_peer_and_graph_mutation() {
        let src = source(14, true, false);
        let p = proof(&src);
        let same_text_proof = proof(&src);
        let dir = private_dir();
        fs::write(dir.path().join("source.rb"), &src).unwrap();
        let root = OwnO0NominalOutputDirectory::open_private(dir.path()).unwrap();
        let mut a = prepare_experimental_own_o0_mixed_build(&p, &root, "source.rb").unwrap();
        let b = prepare_experimental_own_o0_mixed_build(&p, &root, "source.rb").unwrap();
        let stage = Staged::prepare_bound(StageAuthority::Mixed(&a), &p, "out").unwrap();
        assert!(
            stage
                .install_mixed_build(&b, &p)
                .unwrap_err()
                .contains("detached")
        );
        assert!(a.publish_build(&same_text_proof, "out").is_err());
        let oldp = proof(register_tests::NOMINAL);
        fs::write(dir.path().join("old.rb"), register_tests::NOMINAL).unwrap();
        let old = prepare_experimental_own_o0_nominal_nonexecuting(&oldp, &root, "old.rb").unwrap();
        let stage = Staged::prepare_bound(StageAuthority::Mixed(&a), &p, "out").unwrap();
        assert!(stage.install(&old, &oldp).unwrap_err().contains("detached"));
        let stage = Staged::prepare(&old, &oldp, "out").unwrap();
        assert!(
            stage
                .install_mixed_build(&a, &p)
                .unwrap_err()
                .contains("detached")
        );
        a.certificate.test_detach_graph();
        assert!(a.publish_build(&p, "out").is_err());
        let mut a = prepare_experimental_own_o0_mixed_build(&p, &root, "source.rb").unwrap();
        a.certificate.test_same_result_peer_substitution();
        assert!(a.publish_build(&p, "out").is_err());
        assert!(!dir.path().join("out").exists());
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
    }

    #[test]
    fn exact_mixed_build_output_stage_readback_inode_mode_source_and_no_clobber() {
        let src = source(13, false, false);
        let p = proof(&src);
        let dir = private_dir();
        let leaf = dir.path().join("source.rb");
        fs::write(&leaf, &src).unwrap();
        let root = OwnO0NominalOutputDirectory::open_private(dir.path()).unwrap();
        let model = prepare_experimental_own_o0_mixed_build(&p, &root, "source.rb").unwrap();
        for case in 0..6 {
            let s = Staged::prepare_bound(StageAuthority::Mixed(&model), &p, "out").unwrap();
            match case {
                0 => {
                    s.file.write_at(&[0], 0).unwrap();
                }
                1 => {
                    s.file
                        .set_permissions(fs::Permissions::from_mode(0o400))
                        .unwrap();
                }
                2 => {
                    fs::hard_link(s.path(), fd_path(&s.directory).join("alias")).unwrap();
                }
                3 => {
                    let bytes = fs::read(s.path()).unwrap();
                    fs::rename(s.path(), fd_path(&s.directory).join("old")).unwrap();
                    fs::write(s.path(), &bytes).unwrap();
                    fs::set_permissions(s.path(), fs::Permissions::from_mode(0o600)).unwrap();
                    assert!(
                        model
                            .certificate
                            .matches_sealed_stage_image(&fs::read(s.path()).unwrap())
                    );
                }
                4 => {
                    fs::remove_file(s.path()).unwrap();
                    std::os::unix::fs::symlink(&leaf, s.path()).unwrap();
                }
                5 => {
                    s.directory
                        .set_permissions(fs::Permissions::from_mode(0o750))
                        .unwrap();
                }
                _ => unreachable!(),
            }
            let e = s.install_mixed_build(&model, &p).unwrap_err();
            assert!(
                e.contains(match case {
                    0 => "readback differs",
                    5 => "stage directory identity",
                    _ => "file identity/extent/mode differs",
                }),
                "{case}: {e}"
            );
            assert!(!dir.path().join("out").exists());
            assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
        }
        let s = Staged::prepare_bound(StageAuthority::Mixed(&model), &p, "late").unwrap();
        fs::write(dir.path().join("late"), b"occupant").unwrap();
        assert!(
            s.install_mixed_build(&model, &p)
                .unwrap_err()
                .contains("cannot publish")
        );
        assert_eq!(fs::read(dir.path().join("late")).unwrap(), b"occupant");
        for bad in ["source.rb", "late", "../x", "", "/tmp/x"] {
            assert!(model.publish_build(&p, bad).is_err());
        }
        std::os::unix::fs::symlink(&leaf, dir.path().join("symlink")).unwrap();
        assert!(model.publish_build(&p, "symlink").is_err());
        fs::create_dir(dir.path().join("directory")).unwrap();
        assert!(model.publish_build(&p, "directory").is_err());
        let s = Staged::prepare_bound(StageAuthority::Mixed(&model), &p, "changed").unwrap();
        fs::write(&leaf, src.replace("b:57", "b:58")).unwrap();
        assert!(
            s.install_mixed_build(&model, &p)
                .unwrap_err()
                .contains("source bytes differ")
        );
        assert!(!dir.path().join("changed").exists());
        fs::write(&leaf, &src).unwrap();
        let s = Staged::prepare_bound(StageAuthority::Mixed(&model), &p, "replaced").unwrap();
        let old = dir.path().join("old-source");
        fs::rename(&leaf, &old).unwrap();
        fs::write(&leaf, &src).unwrap();
        assert_eq!(fs::read_to_string(&leaf).unwrap(), src);
        assert!(
            s.install_mixed_build(&model, &p)
                .unwrap_err()
                .contains("file identity/extent/mode differs")
        );
        assert!(!dir.path().join("replaced").exists());
    }
}

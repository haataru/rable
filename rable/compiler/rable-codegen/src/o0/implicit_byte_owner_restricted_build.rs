use super::*;

/// Explicit restricted original ByteBuffer Build authority, borrowing one
/// already-captured opaque artifact and its original verified proof. This
/// is not a general legacy CLI replacement: it cannot widen the finite
/// observer envelope (64-byte allocation extent, four allocation choices,
/// 256 source steps and 1024 histories), original source/ABI bounds or
/// reference budgets. The ordinary original proof/reference and independent
/// retained-image model remain mandatory. No Run/Validate authority,
/// generated program execution, raw bytes or publication path is exposed.
pub struct OwnO0OriginalByteBuildArtifact<'a, 'p> {
    artifact: &'a OwnO0OriginalByteModelArtifact<'p>,
    proof: &'p VerifiedByteBuffer,
}

/// Prepare explicit model-only Build authority from the exact sealed original
/// proof and retained image. Original CLI Build requires the verified proof
/// plus the independent reference before production; this restricted route
/// rechecks that relation and every admitted model history without emitting
/// or linking again. The caller supplies the original verified proof; this neither loads source
/// files nor replaces the existing CLI source selector.
pub fn prepare_own_original_byte_build<'a, 'p>(
    artifact: &'a OwnO0OriginalByteModelArtifact<'p>,
    proof: &'p VerifiedByteBuffer,
) -> R<OwnO0OriginalByteBuildArtifact<'a, 'p>> {
    artifact.inner.replay(proof)?;
    Ok(OwnO0OriginalByteBuildArtifact { artifact, proof })
}

fn check_source(artifact: &Artifact<'_>, proof: &VerifiedByteBuffer) -> R<()> {
    if !std::ptr::eq(artifact.proof, proof) {
        return Err(err("restricted original Build detached artifact/proof"));
    }
    artifact.replay(proof)?;
    Ok(())
}

struct BuildStage<'a, 'p> {
    staged: Staged<'a, 'p>,
}
impl<'a, 'p> BuildStage<'a, 'p> {
    fn prepare(
        artifact: &'a Artifact<'p>,
        proof: &VerifiedByteBuffer,
        root: &'a OwnO0ByteOutputDirectory,
        leaf: &str,
    ) -> R<Self> {
        // The 0600 stage is itself source/model checked by the existing
        // nonexec route before creation and again by exact held readback.
        let staged = Staged::prepare(artifact, proof, root, leaf)?;
        Ok(Self { staged })
    }
    fn seal_read_only(&self) -> R<()> {
        self.staged.check()?;
        self.staged
            .file
            .set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(io_error)?;
        self.staged.check_mode(StagedMode::BuildReadOnly)
    }
    fn make_executable(
        self,
        artifact: &Artifact<'_>,
        proof: &VerifiedByteBuffer,
    ) -> R<ExecutableStage<'a, 'p>> {
        if !std::ptr::eq(self.staged.artifact, artifact) || !std::ptr::eq(artifact.proof, proof) {
            return Err(err("restricted original Build detached stage/proof"));
        }
        // Check the held read-only bytes, independent exact original
        // source/caller/runtime/loader/CPU/policy replay and readback again.
        self.staged.check_mode(StagedMode::BuildReadOnly)?;
        check_source(artifact, proof)?;
        self.staged.check_mode(StagedMode::BuildReadOnly)?;
        // Fixed own Build publication policy, not a claim about legacy ld's
        // output mode. No caller-supplied permissions.
        self.staged
            .file
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(io_error)?;
        self.staged.check_mode(StagedMode::BuildExecutable)?;
        Ok(ExecutableStage {
            staged: self.staged,
        })
    }
    fn install(self, artifact: &Artifact<'_>, proof: &VerifiedByteBuffer) -> R<()> {
        self.seal_read_only()?;
        self.make_executable(artifact, proof)?.publish_executable()
    }
}

// This type can be constructed only after successful read-only same-image
// source/CPU replay and checked transition to 0500.
struct ExecutableStage<'a, 'p> {
    staged: Staged<'a, 'p>,
}
impl ExecutableStage<'_, '_> {
    fn publish_executable(self) -> R<()> {
        self.staged.check_mode(StagedMode::BuildExecutable)?;
        fs::hard_link(self.staged.path(), &self.staged.destination)
            .map_err(|why| err(&format!("restricted original Build cannot publish: {why}")))?;
        // The exact same inode is installed. No fallible step follows; the
        // private stage drops its own name just as in the data-only route.
        Ok(())
    }
}
impl OwnO0OriginalByteBuildArtifact<'_, '_> {
    /// Install a new checked ELF leaf, mode 0500, in the held private
    /// directory. Every finite original model relation is replayed on the
    /// same captured bytes before entering the private stage and before
    /// the atomic no-clobber installation. Does not launch this artifact.
    /// No promise against same-uid/root or hostile mounts beyond the
    /// documented directory capability guarantees.
    pub fn publish(
        &self,
        proof: &VerifiedByteBuffer,
        root: &OwnO0ByteOutputDirectory,
        leaf: &str,
    ) -> R<()> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(err("restricted original Build detached proof"));
        }
        BuildStage::prepare(&self.artifact.inner, proof, root, leaf)?
            .install(&self.artifact.inner, proof)
    }
}

#[cfg(test)]
#[test]
fn original_byte_restricted_build_stage_transitions_and_negative_controls_no_launch() {
    let source = Case::OwningResult.source();
    let p = source_proof(&source);
    let detached = source_proof(&source.replace("255", "254"));
    let a = Artifact::stage(&p).unwrap();
    let b = Artifact::stage(&detached).unwrap();
    assert_eq!(
        p.observed_normal_observations(),
        detached.observed_normal_observations()
    );
    let tmp = tempfile::tempdir().unwrap();
    fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).unwrap();
    let root = OwnO0ByteOutputDirectory::open_private(tmp.path()).unwrap();
    let stage = BuildStage::prepare(&a, &p, &root, "exact").unwrap();
    assert_eq!(stage.staged.image_id.mode & 0o7777, 0o600);
    stage.seal_read_only().unwrap();
    assert_eq!(stage.staged.file.metadata().unwrap().mode() & 0o7777, 0o400);
    let stage = stage.make_executable(&a, &p).unwrap();
    assert_eq!(stage.staged.file.metadata().unwrap().mode() & 0o7777, 0o500);
    let expected = Id {
        mode: (stage.staged.image_id.mode & !0o7777) | 0o500,
        ..stage.staged.image_id
    };
    stage.publish_executable().unwrap();
    assert!(Id::of(&fs::symlink_metadata(tmp.path().join("exact")).unwrap()) == expected);
    assert_eq!(fs::read(tmp.path().join("exact")).unwrap(), a.image);
    assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 1);

    // All negative cases use private fixtures. No generated process and no
    // partial output: the stage is removed on each failure.
    let stage = BuildStage::prepare(&a, &p, &root, "out").unwrap();
    assert!(
        stage
            .install(&b, &detached)
            .unwrap_err()
            .contains("detached")
    );
    let stage = BuildStage::prepare(&a, &p, &root, "out").unwrap();
    stage.staged.file.write_at(&[a.image[0] ^ 1], 0).unwrap();
    assert!(
        stage
            .install(&a, &p)
            .unwrap_err()
            .contains("readback differs")
    );
    let stage = BuildStage::prepare(&a, &p, &root, "out").unwrap();
    stage.seal_read_only().unwrap();
    stage.staged.file.write_at(&[a.image[0] ^ 1], 0).unwrap();
    assert!(stage.make_executable(&a, &p).is_err());
    let stage = BuildStage::prepare(&a, &p, &root, "out").unwrap();
    stage.seal_read_only().unwrap();
    let stage = stage.make_executable(&a, &p).unwrap();
    stage
        .staged
        .file
        .set_permissions(fs::Permissions::from_mode(0o600))
        .unwrap();
    assert!(stage.publish_executable().is_err());
    let stage = BuildStage::prepare(&a, &p, &root, "out").unwrap();
    stage.seal_read_only().unwrap();
    let stage = stage.make_executable(&a, &p).unwrap();
    stage.staged.file.write_at(&[a.image[0] ^ 1], 0).unwrap();
    assert!(stage.publish_executable().is_err());
    let stage = BuildStage::prepare(&a, &p, &root, "out").unwrap();
    stage.seal_read_only().unwrap();
    let stage = stage.make_executable(&a, &p).unwrap();
    fs::hard_link(
        stage.staged.path(),
        fd_path(&stage.staged.directory).join("alias"),
    )
    .unwrap();
    assert!(stage.publish_executable().is_err());
    let stage = BuildStage::prepare(&a, &p, &root, "out").unwrap();
    stage.seal_read_only().unwrap();
    let stage = stage.make_executable(&a, &p).unwrap();
    fs::rename(
        stage.staged.path(),
        fd_path(&stage.staged.directory).join("old"),
    )
    .unwrap();
    fs::write(stage.staged.path(), &a.image).unwrap();
    fs::set_permissions(stage.staged.path(), fs::Permissions::from_mode(0o500)).unwrap();
    assert!(stage.publish_executable().is_err());
    assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 1);
    let stage = BuildStage::prepare(&a, &p, &root, "out").unwrap();
    stage.seal_read_only().unwrap();
    let stage = stage.make_executable(&a, &p).unwrap();
    fs::write(tmp.path().join("out"), b"late").unwrap();
    let before = Id::of(&fs::symlink_metadata(tmp.path().join("out")).unwrap());
    assert!(
        stage
            .publish_executable()
            .unwrap_err()
            .contains("cannot publish")
    );
    assert!(Id::of(&fs::symlink_metadata(tmp.path().join("out")).unwrap()) == before);
    assert_eq!(fs::read(tmp.path().join("out")).unwrap(), b"late");
    assert_eq!(fs::read_dir(tmp.path()).unwrap().count(), 2);
    let private = tmp.path().join("private");
    let swapped = tmp.path().join("swapped");
    fs::create_dir(&private).unwrap();
    fs::set_permissions(&private, fs::Permissions::from_mode(0o700)).unwrap();
    let held = OwnO0ByteOutputDirectory::open_private(&private).unwrap();
    let stage = BuildStage::prepare(&a, &p, &held, "out").unwrap();
    stage.seal_read_only().unwrap();
    let stage = stage.make_executable(&a, &p).unwrap();
    fs::rename(&private, &swapped).unwrap();
    fs::create_dir(&private).unwrap();
    fs::set_permissions(&private, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(stage.publish_executable().is_err());
    assert_eq!(fs::read_dir(&private).unwrap().count(), 0);
    assert_eq!(fs::read_dir(&swapped).unwrap().count(), 0);
    assert!(a.replay(&p).is_ok());
}

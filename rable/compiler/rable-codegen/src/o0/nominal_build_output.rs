// Explicit narrow Build-output authority. No admission of generated execution.
use super::*;

#[derive(Debug, Eq, PartialEq)]
struct BuildAdmission {
    root: usize,
    edges: Vec<BTreeSet<usize>>,
    sites: Vec<(usize, usize, usize, usize, usize)>,
}
impl BuildAdmission {
    fn derive(proof: &VerifiedProgram) -> PublicationResult<Self> {
        // Match the ordinary CLI entry contract, then independently check the
        // original codegen entry constraints and this smaller nominal envelope.
        original_entry(proof)?;
        let functions = &proof.program().functions;
        let ids = functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), i))
            .collect::<BTreeMap<_, _>>();
        if ids.len() != functions.len() || !(2..=64).contains(&functions.len()) {
            return Err("nominal Build requires unique bounded original source graph".into());
        }
        let root = *ids
            .get("main")
            .ok_or("nominal Build original main absent")?;
        let main = &functions[root];
        if !main.verified
            || !main.total
            || !main.params.is_empty()
            || main
                .requires
                .iter()
                .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true))
        {
            return Err("nominal Build entry proof or literal precondition differs".into());
        }
        // Unit is allowed by ordinary Build, but not by this existing closed
        // nominal word observer. Do not silently use the ordinary Unit route.
        if WordKind::from_ty(&main.ret).is_err() {
            return Err(
                "nominal Build requires existing integer or Bool result; Unit stays separate"
                    .into(),
            );
        }
        let mut edges = vec![BTreeSet::new(); functions.len()];
        let mut sites = vec![];
        for (i, f) in functions.iter().enumerate() {
            if !f.verified || !f.total {
                return Err("nominal Build original total proof required".into());
            }
            let mut params = BTreeSet::new();
            for &n in &f.params {
                if f.locals.get(n).is_none_or(|x| x.mutable) || !params.insert(n) {
                    return Err("nominal Build original immutable unique formal required".into());
                }
            }
            for (block, b) in f.blocks.iter().enumerate() {
                for (statement, s) in b.statements.iter().enumerate() {
                    let dest = match s {
                        Statement::Assign {
                            place:
                                Place::Local(n)
                                | Place::Index { local: n, .. }
                                | Place::Field { local: n, .. }
                                | Place::FieldIndex { local: n, .. },
                            ..
                        } => Some(*n),
                        Statement::Call {
                            function,
                            args,
                            dest,
                        } => {
                            let j = *ids
                                .get(function.as_str())
                                .ok_or("nominal Build original callee absent")?;
                            let callee = &functions[j];
                            if j == root
                                || !callee.total
                                || args.len() != callee.params.len()
                                || f.locals.get(*dest).is_none_or(|d| d.ty != callee.ret)
                            {
                                return Err(
                                    "nominal Build original call target/destination differs".into(),
                                );
                            }
                            if args.iter().zip(&callee.params).any(|(arg, n)| {
                                callee
                                    .locals
                                    .get(*n)
                                    .is_none_or(|l| l.mutable || l.ty != arg.ty)
                            }) {
                                return Err("nominal Build original call argument differs".into());
                            }
                            edges[i].insert(j);
                            sites.push((i, j, block, statement, *dest));
                            Some(*dest)
                        }
                        Statement::Check { id, .. }
                            if !proof.block_unreachable(&f.name, block)
                                && !proof.check_proved(&f.name, *id) =>
                        {
                            return Err("nominal Build original check not proved".into());
                        }
                        _ => None,
                    };
                    if dest.is_some_and(|n| params.contains(&n)) {
                        return Err("nominal Build cannot assign original parameter".into());
                    }
                }
            }
        }
        // The source-selected own graph must be the same complete connected
        // acyclic closure. An unreachable helper is not another route.
        let mut reachable = BTreeSet::new();
        let mut pending = vec![root];
        while let Some(i) = pending.pop() {
            if reachable.insert(i) {
                pending.extend(&edges[i]);
            }
        }
        let mut incoming = vec![0usize; functions.len()];
        for targets in &edges {
            for &j in targets {
                incoming[j] += 1;
            }
        }
        let mut pending = incoming
            .iter()
            .enumerate()
            .filter_map(|(i, n)| (*n == 0).then_some(i))
            .collect::<Vec<_>>();
        let mut count = 0;
        while let Some(i) = pending.pop() {
            count += 1;
            for &j in &edges[i] {
                incoming[j] -= 1;
                if incoming[j] == 0 {
                    pending.push(j);
                }
            }
        }
        if reachable.len() != functions.len() || count != functions.len() {
            return Err("nominal Build original graph disconnected or recursive".into());
        }
        Ok(Self { root, edges, sites })
    }
    fn bind(&self, h: &Held<'_>, proof: &VerifiedProgram) -> PublicationResult<()> {
        if !std::ptr::eq(h.proof, proof) || &Self::derive(proof)? != self {
            return Err("nominal Build detached original admission".into());
        }
        let c = &h.candidate;
        if c.catalog.entry() != self.root
            || c.catalog
                .sites()
                .iter()
                .map(|s| (s.caller, s.callee, s.block, s.statement, s.destination))
                .collect::<Vec<_>>()
                != self.sites
            || c.ranges
                .iter()
                .map(|r| r.function.index())
                .collect::<BTreeSet<_>>()
                != (0..self.edges.len()).collect()
        {
            return Err("nominal Build admitted source graph/held caller geometry differs".into());
        }
        Ok(())
    }
}

/// Separate explicitly selected restricted ordinary Build-output authority.
/// Source admission is limited to the existing six nominal pure/Copy-local
/// register/stack profiles (integer/Bool entry only, Unit separate). It binds
/// the original source file/proof and exact independent CPU observation. It
/// may install only a new owner-executable 0500 file under the already held
/// private directory. No Run/Validate, general Build parity, CLI selection,
/// conversion, raw byte/path getter or fallback is granted.
///
/// ```compile_fail
/// use rable_codegen::{OwnO0NominalBuildArtifact, OwnO0Route, publish_experimental_own_o0};
/// fn cannot_publish(model: &OwnO0NominalBuildArtifact<'_, '_>, proof: &rable_logic::VerifiedProgram) {
///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
/// }
/// ```
pub struct OwnO0NominalBuildArtifact<'p, 'd> {
    inner: OwnO0NominalNonexecutingArtifact<'p, 'd>,
    admission: BuildAdmission,
}
impl std::fmt::Debug for OwnO0NominalBuildArtifact<'_, '_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0NominalBuildArtifact")
            .field("report", self.report())
            .finish_non_exhaustive()
    }
}
pub fn prepare_experimental_own_o0_nominal_build<'p, 'd>(
    proof: &'p VerifiedProgram,
    root: &'d OwnO0NominalOutputDirectory,
    source_leaf: &str,
) -> PublicationResult<OwnO0NominalBuildArtifact<'p, 'd>> {
    let admission = BuildAdmission::derive(proof)?;
    // Fresh original source/proof and one held candidate, not a conversion
    // from a caller-supplied nonexecuting artifact. The inner carrier remains
    // private; only the narrow Build admission grants this final mode.
    let inner = prepare_experimental_own_o0_nominal_nonexecuting(proof, root, source_leaf)?;
    admission.bind(&inner.held, proof)?;
    Ok(OwnO0NominalBuildArtifact { inner, admission })
}
impl OwnO0NominalBuildArtifact<'_, '_> {
    pub fn report(&self) -> &OwnO0UnifiedNominalCallModelReport {
        self.inner.report()
    }
    pub fn check_binding(&self, proof: &VerifiedProgram) -> PublicationResult<()> {
        self.admission.bind(&self.inner.held, proof)?;
        self.inner.check_binding(proof)
    }
    /// Installs the exact retained image with owner read/execute only (0500).
    /// The mode is a deliberate restricted policy, not the legacy linker mode.
    /// No generated program is launched. The caller cannot supply image bytes,
    /// a different mode, path, backend fallback or a nonexec artifact.
    pub fn publish_build(
        &self,
        proof: &VerifiedProgram,
        destination_leaf: &str,
    ) -> PublicationResult<()> {
        self.check_binding(proof)?;
        Staged::prepare(&self.inner, proof, destination_leaf)?.install_build(self, proof)
    }
}
impl Staged<'_, '_, '_> {
    fn install_build(
        mut self,
        a: &OwnO0NominalBuildArtifact<'_, '_>,
        proof: &VerifiedProgram,
    ) -> PublicationResult<()> {
        if !self.artifact.matches_nominal(&a.inner) || !std::ptr::eq(a.inner.held.proof, proof) {
            return Err("nominal Build detached staged artifact/proof".into());
        }
        self.check()?;
        a.check_binding(proof)?;
        self.check()?;
        // Only this fresh original Build authority may set execute permission,
        // and only after exact retained source/geometry/CPU replay + readback.
        // The expected identity is changed solely by the fixed mode bits;
        // observed inode, extent or owner may not redefine the seal.
        self.file
            .set_permissions(fs::Permissions::from_mode(0o500))
            .map_err(io)?;
        self.image_id.mode = (self.image_id.mode & !0o7777) | 0o500;
        self.check_mode(0o500)?;
        fs::hard_link(self.path(), &self.destination)
            .map_err(|e| format!("nominal Build cannot publish: {e}"))?;
        Ok(())
    }
}

#[cfg(test)]
#[test]
fn exact_six_nominal_build_admission_matches_legacy_graph_object_and_held_output_metadata() {
    for (src, route, full, stack) in [
        (
            register_tests::NOMINAL.to_owned(),
            UnifiedNominalModelRoute::PureRegister6,
            (-12345i64) as u64,
            0,
        ),
        (
            SOURCE.to_owned(),
            UnifiedNominalModelRoute::PureStack13,
            42,
            6,
        ),
        (
            wide_tests::source(32, -12345),
            UnifiedNominalModelRoute::PureStack32,
            (-12345i64) as u64,
            52,
        ),
        (
            register_tests::mixed(),
            UnifiedNominalModelRoute::CopyLocalRegister6,
            (-32768i64) as u64,
            0,
        ),
        (
            copy_local_tests::MIXED.to_owned(),
            UnifiedNominalModelRoute::CopyLocalStack13,
            (-32768i64) as u64,
            6,
        ),
        (
            copy_local_tests::wide_source(),
            UnifiedNominalModelRoute::CopyLocalStack32,
            (-12345i64) as u64,
            52,
        ),
    ] {
        let p = proof(&src);
        let dir = tempfile::tempdir().unwrap();
        fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o700)).unwrap();
        fs::write(dir.path().join("source.rb"), &src).unwrap();
        let root = OwnO0NominalOutputDirectory::open_private(dir.path()).unwrap();
        let a = prepare_experimental_own_o0_nominal_build(&p, &root, "source.rb").unwrap();
        // The original legacy admission/ET_REL producer is an independent
        // test reference only. No original or own generated image is launched.
        let g = crate::graph(p.program()).unwrap();
        assert_eq!(g.entry, a.admission.root);
        assert_eq!(g.edges, a.admission.edges);
        assert_eq!(g.reachable, (0..p.program().functions.len()).collect());
        let old = crate::object_for_graph(
            p.program(),
            g,
            crate::NativeTarget::Linux,
            |name, id| p.check_proved(name, id),
            |name, block| p.block_unreachable(name, block),
        )
        .unwrap();
        assert_eq!(&old[..4], b"\x7fELF");
        assert_eq!(a.report().route, route);
        assert_eq!(a.inner.held.evidence.full, full);
        assert_eq!(a.inner.held.evidence.observed.stack_count(), stack);
        let stage = Staged::prepare(&a.inner, &p, "out").unwrap();
        let before = stage.image_id;
        assert_eq!(before.mode & 0o7777, 0o600);
        stage.install_build(&a, &p).unwrap();
        let path = dir.path().join("out");
        let after = Identity::of(&fs::symlink_metadata(&path).unwrap());
        assert!(
            after
                == Identity {
                    mode: (before.mode & !0o7777) | 0o500,
                    ..before
                }
        );
        assert_eq!(fs::read(path).unwrap(), a.inner.held.sealed_image);
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
    }
}
#[cfg(test)]
#[test]
fn exact_nominal_build_stage_checks_before_execute_mode_and_refuses_detached_mutations() {
    let src = register_tests::NOMINAL;
    let p = proof(src);
    let detached = proof(src);
    let outer = tempfile::tempdir().unwrap();
    let dir = outer.path().join("private");
    let renamed = outer.path().join("renamed");
    fs::create_dir(&dir).unwrap();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
    let source = dir.join("source.rb");
    fs::write(&source, src).unwrap();
    let root = OwnO0NominalOutputDirectory::open_private(&dir).unwrap();
    let a = prepare_experimental_own_o0_nominal_build(&p, &root, "source.rb").unwrap();
    let b = prepare_experimental_own_o0_nominal_build(&detached, &root, "source.rb").unwrap();
    let s = Staged::prepare(&a.inner, &p, "out").unwrap();
    assert!(
        s.install_build(&b, &detached)
            .unwrap_err()
            .contains("detached")
    );
    for case in 0..5 {
        let s = Staged::prepare(&a.inner, &p, "out").unwrap();
        let read = s.file.try_clone().unwrap();
        match case {
            0 => {
                s.file
                    .write_at(&[a.inner.held.sealed_image[0] ^ 1], 0)
                    .unwrap();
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
                fs::rename(s.path(), fd_path(&s.directory).join("old")).unwrap();
                fs::write(s.path(), &a.inner.held.sealed_image).unwrap();
                fs::set_permissions(s.path(), fs::Permissions::from_mode(0o600)).unwrap();
            }
            4 => {
                let mut changed = src.as_bytes().to_vec();
                changed[0] ^= 1;
                fs::write(&source, changed).unwrap();
            }
            _ => unreachable!(),
        }
        assert!(s.install_build(&a, &p).is_err());
        assert_eq!(read.metadata().unwrap().mode() & 0o100, 0);
        assert!(!dir.join("out").exists());
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 1);
        fs::write(&source, src).unwrap();
    }
    let s = Staged::prepare(&a.inner, &p, "out").unwrap();
    fs::write(dir.join("out"), b"late").unwrap();
    assert!(
        s.install_build(&a, &p)
            .unwrap_err()
            .contains("cannot publish")
    );
    assert_eq!(fs::read(dir.join("out")).unwrap(), b"late");
    let s = Staged::prepare(&a.inner, &p, "new").unwrap();
    let read = s.file.try_clone().unwrap();
    fs::rename(&dir, &renamed).unwrap();
    fs::create_dir(&dir).unwrap();
    fs::set_permissions(&dir, fs::Permissions::from_mode(0o700)).unwrap();
    assert!(s.install_build(&a, &p).is_err());
    assert_eq!(read.metadata().unwrap().mode() & 0o100, 0);
    assert!(!renamed.join("new").exists());
    assert_eq!(fs::read_dir(&dir).unwrap().count(), 0);
}

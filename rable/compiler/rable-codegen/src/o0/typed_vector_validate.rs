//! Independent model-only acceptance for fixed own-O0 composed typed Vec.
//! Uses the unchanged source/byte correspondence and actual x86 observer;
//! never runs the linked output or changes the runtime or public profiles.
use crate::composed_typed_compare::{self as compare, CompleteObservation};
use rable_logic::PreparedComposedTypedMachineLayout;
use rable_semantics::{
    ComposedTypedEvent, ComposedTypedFixturePlan, ComposedTypedObservation, ComposedTypedPhase,
    ResourceFixtureAllocation as A, ResourceFixturePrimitive as P, model_closed_composed_typed_elf,
};
use std::{
    fs::{self, File},
    io::Read,
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::PathBuf,
};

const FUEL: u64 = 5_000_000;
const IMAGE_LIMIT: u64 = 16 * 1024 * 1024;
const RECORD: &str =
    include_str!("../../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb");
const FRESH: &str = include_str!("../../../../examples/closed-typed-sequence/fresh-owner.rb");
const TAKE: &str = include_str!("../../../rable-logic/tests/fixtures/typed_sample_take_return.rb");
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("own O0 typed Vec actual model: {s}")
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Fixture {
    Record,
    Fresh,
    Nominal,
    Repeated,
}
impl Fixture {
    fn source(self) -> String {
        match self {
            Self::Record => RECORD.into(),
            Self::Fresh => FRESH.into(),
            Self::Nominal => RECORD
                .replace(
                    "struct Sample { valid:bool, reading:i16, code:u8 }",
                    "struct Sample { valid:bool, reading:i16, code:u8 }\nstruct Twin { valid:bool, reading:i16, code:u8 }",
                )
                .replace("let peer:Vec<Sample>=vec_empty::<Sample>();", "let peer:Vec<Twin>=vec_empty::<Twin>();"),
            Self::Repeated => TAKE
                .replace("let observed:Sample=vec_at(&expanded,0);", "let repeated:Vec<Sample>=expand(expanded);let observed:Sample=vec_at(&repeated,0);")
                .replace("vec_drop(expanded)", "vec_drop(repeated)"),
        }
    }
    fn code(self) -> u8 {
        if self == Self::Fresh { 181 } else { 173 }
    }
    fn growth(self) -> usize {
        if self == Self::Repeated { 3 } else { 2 }
    }
    fn peer(self) -> bool {
        self != Self::Repeated
    }
    fn packed(self) -> [u8; 4] {
        [1, 0, 128, self.code()]
    }
    fn literal(self, schedule: &[A]) -> Option<(u8, usize, u64)> {
        match schedule {
            [A::Denied, ..] => Some((17, 1, 0)),
            [A::Available, A::Available, ..] => Some((self.code(), 2, 8)),
            [A::Available, A::Denied, A::Available] if self == Self::Repeated => {
                Some((self.code(), 3, 8))
            }
            [A::Available, A::Denied, A::Denied] if self == Self::Repeated => {
                Some((self.code(), 3, 4))
            }
            [A::Available, A::Denied, ..] if self != Self::Repeated => Some((self.code(), 2, 4)),
            _ => None,
        }
    }
}

/// Owns the originally linked regular file, retains a directory and an open
/// inode, and permits only read-only comparison. There is no path getter or
/// model-to-execution conversion. For every history, read the held inode and
/// check the directory entry independently both before and after the model.
pub(super) struct Retained {
    directory: tempfile::TempDir,
    directory_file: File,
    path: PathBuf,
    file: File,
    pub(super) bytes: Vec<u8>,
}
impl Retained {
    pub(super) fn link(object: &[u8], runtime: &[u8]) -> R<Self> {
        let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
        let directory_file = File::open(directory.path()).map_err(|e| e.to_string())?;
        let path = directory.path().join("private-own-o0-typed-vector-model");
        if path.exists() {
            return Err(err("unexpected preexisting output"));
        }
        crate::link_parts(object, Some(runtime), None, &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
        let file = File::open(&path).map_err(|e| e.to_string())?;
        let metadata = file.metadata().map_err(|e| e.to_string())?;
        if metadata.len() == 0 || metadata.len() > IMAGE_LIMIT {
            return Err(err("original retained image length outside bound"));
        }
        let mut bytes = Vec::new();
        (&file)
            .take(IMAGE_LIMIT + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        let this = Self {
            directory,
            directory_file,
            path,
            file,
            bytes,
        };
        this.check()?;
        Ok(this)
    }
    pub(super) fn check(&self) -> R<()> {
        let dir = self.directory_file.metadata().map_err(|e| e.to_string())?;
        let named_dir = fs::symlink_metadata(self.directory.path()).map_err(|e| e.to_string())?;
        let held = self.file.metadata().map_err(|e| e.to_string())?;
        let named = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        if !dir.is_dir()
            || !named_dir.is_dir()
            || dir.dev() != named_dir.dev()
            || dir.ino() != named_dir.ino()
            || named_dir.mode() & 0o7777 != 0o700
            || !held.is_file()
            || !named.is_file()
            || held.dev() != named.dev()
            || held.ino() != named.ino()
            || held.nlink() != 1
            || named.nlink() != 1
            || named.mode() & 0o7777 != 0o400
            || held.len() != self.bytes.len() as u64
            || held.len() == 0
            || held.len() > IMAGE_LIMIT
        {
            return Err(err("retained directory, inode, mode or length differs"));
        }
        let mut actual = vec![0; self.bytes.len()];
        std::os::unix::fs::FileExt::read_exact_at(&self.file, &mut actual, 0)
            .map_err(|e| e.to_string())?;
        if actual != self.bytes {
            return Err(err("retained original bytes changed"));
        }
        Ok(())
    }
    fn observe(
        &self,
        desc: &ComposedTypedFixturePlan,
        schedule: &[A],
    ) -> R<ComposedTypedObservation> {
        self.check()?;
        let result = model_closed_composed_typed_elf(&self.bytes, FUEL, desc, schedule);
        self.check()?;
        result
    }
}

/// Small literal oracle deliberately independent of the source lowering,
/// emitter, descriptor and generic comparison. In addition to exact exit,
/// verifies packed signed minimum and Bool, intact owner generation across
/// growth and deny, unchanged peer and complete releases. Full byte-by-byte
/// call/marker/activation chronology remains the existing compare_all oracle.
fn literal_check(kind: Fixture, schedule: &[A], actual: &ComposedTypedObservation) -> R<()> {
    let (status, consumed, capacity) = kind
        .literal(schedule)
        .ok_or_else(|| err("unexpected complete prefix"))?;
    if actual.elf.exit != status
        || actual.elf.exit_arg != u64::from(status)
        || actual.allocations_consumed != consumed
        || actual.unused_allocations != schedule.len() - consumed
    {
        return Err(err("literal status or response consumption differs"));
    }
    let released = actual
        .events
        .iter()
        .filter_map(|e| match e {
            ComposedTypedEvent::Primitive(p) if p.site.operation == P::Release => Some(p),
            _ => None,
        })
        .collect::<Vec<_>>();
    let id = if kind.peer() { 2 } else { 1 };
    let bytes = kind.packed();
    let expected = if status == 17 {
        &[][..]
    } else {
        bytes.as_slice()
    };
    if released.len() != if kind.peer() { 2 } else { 1 } || released[0].owner_id != id {
        return Err(err("literal released owner inventory differs"));
    }
    let old = released[0]
        .before
        .iter()
        .find(|h| h.id == id)
        .ok_or_else(|| err("released owner missing"))?;
    if old.bytes != expected
        || old.capacity != capacity
        || released[0].after.iter().any(|h| h.id == id)
    {
        return Err(err("literal old packed bytes or release differs"));
    }
    if kind.peer() {
        let peer = |h: &rable_semantics::ResourceFixtureSnapshot| {
            h.id == 1 && h.capacity == 0 && h.bytes.is_empty()
        };
        if released[1].owner_id != 1
            || !released[0].before.iter().any(peer)
            || !released[0].after.iter().any(peer)
            || !released[1].before.iter().any(peer)
            || !released[1].after.is_empty()
        {
            return Err(err("literal independent peer changed or retained"));
        }
    }
    if status != 17 {
        let pushes = actual
            .events
            .iter()
            .filter_map(|e| match e {
                ComposedTypedEvent::Primitive(p) if p.site.operation == P::Push => Some(p),
                _ => None,
            })
            .collect::<Vec<_>>();
        let reads = actual
            .events
            .iter()
            .filter_map(|e| match e {
                ComposedTypedEvent::Primitive(p) if p.site.operation == P::Read => Some(p),
                _ => None,
            })
            .collect::<Vec<_>>();
        if pushes.len() != 4 || reads.len() != 4 {
            return Err(err("literal element lane count differs"));
        }
        for (i, (push, read)) in pushes.iter().zip(reads).enumerate() {
            if push.owner_id != id
                || push.argument != Some(u64::from(bytes[i]))
                || read.owner_id != id
                || read.argument != Some(i as u64)
                || read.result != i64::from(bytes[i])
            {
                return Err(err("literal packed push/read lane differs"));
            }
        }
    }
    for event in &actual.events {
        if let ComposedTypedEvent::Primitive(p) = event
            && p.site.operation == P::Grow
            && p.result == -7
            && p.before != p.after
        {
            return Err(err("denied growth modified old contents or peer"));
        }
    }
    Ok(())
}

fn compare_retained(
    kind: Fixture,
    plan: &PreparedComposedTypedMachineLayout<'_>,
    desc: &ComposedTypedFixturePlan,
    retained: &Retained,
) -> R<Vec<CompleteObservation>> {
    if plan.max_growth_responses() != kind.growth() || plan.capacity_limit() != 64 {
        return Err(err("proof profile outside exact fixture horizon"));
    }
    compare::check_descriptor(plan, desc).map_err(|e| e.to_string())?;
    let facts = compare::compare_all(plan, desc, |s| {
        let actual = retained.observe(desc, s)?;
        literal_check(kind, s, &actual)?;
        Ok(actual)
    })
    .map_err(|e| e.to_string())?;
    if facts.len() != 1usize << kind.growth() {
        return Err(err("full proof history inventory differs"));
    }
    Ok(facts)
}

#[test]
fn exact_own_typed_vector_paths_compare_original_machine_and_all_allocation_histories() {
    use super::{
        typed_resource_abi::{TypedProfile, TypedResourceAbi},
        typed_vector_reloc::TypedVectorObject,
    };
    use cranelift_object::object::{Object, ObjectSection, ObjectSymbol};
    use rable_logic::{
        prepare_composed_byte_graph, prepare_composed_typed_machine_layout, verify_sequence_module,
    };
    use rable_mir::{Ty, owned_sequence as ir};
    for kind in [
        Fixture::Record,
        Fixture::Fresh,
        Fixture::Nominal,
        Fixture::Repeated,
    ] {
        let source = ir::lower_module(&rable_syntax::parse(&kind.source()).unwrap()).unwrap();
        let verified = verify_sequence_module(&source).unwrap();
        let graph = prepare_composed_byte_graph(&verified).unwrap();
        let plan = prepare_composed_typed_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&plan)).unwrap();
        let candidate = TypedVectorObject::build(&abi).unwrap();
        let runtime = crate::buffer_link::compile_buffer_runtime(false, false).unwrap();
        candidate.validate_fixed_runtime(&runtime).unwrap();
        let retained = Retained::link(candidate.object(), &runtime).unwrap();
        candidate.bind_linked_image(&retained.bytes).unwrap();
        let desc = candidate.descriptor();
        let facts = compare_retained(kind, &plan, desc, &retained).unwrap();
        assert!(facts.iter().any(|f| f.status == kind.code()));
        assert!(facts.iter().any(|f| f.status == 17));
        let k = kind.growth();
        eprintln!(
            "own O0 typed Vec {kind:?}: {} bytes, {} full and {} short histories; exits 17 and {}",
            retained.bytes.len(),
            1usize << k,
            (1usize << k) - 1,
            kind.code()
        );

        if kind == Fixture::Record {
            // Corrupt a marker's actual machine bytes, not its metadata;
            // the binding and independent decoder must both fail. In-memory
            // only: no write, executable permission or process operation.
            let file = cranelift_object::object::File::parse(&*retained.bytes).unwrap();
            let sym = file
                .symbols()
                .find(|s| s.name() == Ok("rable_main"))
                .unwrap();
            let sec = file.section_by_index(sym.section_index().unwrap()).unwrap();
            let (file_offset, file_len) = sec.file_range().unwrap();
            let main_offset = file_offset + sym.address() - sec.address();
            let f = desc
                .frames
                .iter()
                .find(|f| f.function == desc.entry)
                .unwrap();
            let m = f
                .markers
                .iter()
                .find(|m| m.phase == ComposedTypedPhase::Enter)
                .unwrap();
            let offset = main_offset + u64::from(m.start);
            assert!(offset < file_offset + file_len);
            let mut altered = retained.bytes.clone();
            altered[offset as usize] = 0xcc;
            assert!(candidate.bind_linked_image(&altered).is_err());
            assert!(
                model_closed_composed_typed_elf(&altered, FUEL, desc, &[A::Available; 2]).is_err()
            );
            retained.check().unwrap();
        }
        if kind == Fixture::Nominal {
            let record = verified
                .module()
                .shapes
                .iter()
                .position(|t| matches!(t, Ty::Record {name,..} if name == "Sample"))
                .unwrap() as u16;
            let twin = verified
                .module()
                .shapes
                .iter()
                .position(|t| matches!(t, Ty::Record {name,..} if name == "Twin"))
                .unwrap() as u16;
            assert_ne!(record, twin);
            assert_eq!(
                compare::stride(verified.module(), usize::from(record)).unwrap(),
                4
            );
            assert_eq!(
                compare::stride(verified.module(), usize::from(twin)).unwrap(),
                4
            );
            let mut wrong = desc.clone();
            let peer = wrong
                .frames
                .iter_mut()
                .flat_map(|f| &mut f.owners)
                .find(|o| o.shape == twin)
                .unwrap();
            peer.shape = record;
            assert!(compare::check_descriptor(&plan, &wrong).is_err());
            let schedule = [A::Available, A::Denied];
            let actual = retained.observe(desc, &schedule).unwrap();
            assert_eq!(actual.elf.exit, 173);
            // Same result and raw bytes, wrong nominal identity.
            let mut wrong = actual.clone();
            let owner = wrong
                .events
                .iter_mut()
                .find_map(|e| match e {
                    ComposedTypedEvent::Boundary(b) if b.site.phase == ComposedTypedPhase::Call => {
                        b.owners.iter_mut().find(|o| o.shape == twin)
                    }
                    _ => None,
                })
                .unwrap();
            owner.shape = record;
            assert!(matches!(
                compare::compare_case(&plan, desc, &schedule, |_| Ok(wrong)),
                Err(compare::CompareFailure::Mismatch(_))
            ));
            // Exact actual trace retained the old signed byte after failed
            // growth. A forged stale snapshot with the same final code is not
            // accepted, even when both pre/post failure snapshots agree.
            let mut wrong = actual.clone();
            let failed = wrong
                .events
                .iter_mut()
                .find_map(|e| match e {
                    ComposedTypedEvent::Primitive(p)
                        if p.site.operation == P::Grow && p.result == -7 =>
                    {
                        Some(p)
                    }
                    _ => None,
                })
                .unwrap();
            for owners in [&mut failed.before, &mut failed.after] {
                let old = owners.iter_mut().find(|o| o.id == failed.owner_id).unwrap();
                assert_eq!(old.bytes[2], 128);
                old.bytes[2] ^= 1;
            }
            assert!(matches!(
                compare::compare_case(&plan, desc, &schedule, |_| Ok(wrong)),
                Err(compare::CompareFailure::Mismatch(_))
            ));
        }
        retained.check().unwrap();
    }
}

// The common private migration seam retains the original borrowed proof and
// actual image; no caller can supply a file, allocation schedule or evidence.
use super::{
    typed_resource_abi::{TypedProfile, TypedResourceAbi},
    typed_vector_reloc::TypedVectorObject,
};

#[derive(Debug)]
struct TypedHistory {
    schedule: Vec<A>,
    observation: R<ComposedTypedObservation>,
}

#[derive(Debug)]
pub(super) struct FixedTypedVectorModel<'a, 'g> {
    candidate: TypedVectorObject<'a, 'g>,
    kind: Fixture,
    bytes: Vec<u8>,
    facts: Vec<CompleteObservation>,
    histories: Vec<TypedHistory>,
}
impl<'a, 'g> FixedTypedVectorModel<'a, 'g> {
    pub(super) fn build(abi: &'a TypedResourceAbi<'g>) -> R<Self> {
        let TypedProfile::Vector(plan) = abi.profile() else {
            return Err(err(
                "explicit fixed Vector model requires original Vector proof",
            ));
        };
        // Same four original fixtures, including nominal distinction even
        // when packed bytes match. No admission of other verified graphs.
        let mut selected = None;
        for kind in [
            Fixture::Record,
            Fixture::Fresh,
            Fixture::Nominal,
            Fixture::Repeated,
        ] {
            let exact = rable_mir::owned_sequence::lower_module(
                &rable_syntax::parse(&kind.source()).map_err(|why| format!("{why:?}"))?,
            )
            .map_err(|why| format!("{why:?}"))?;
            if abi.verified_module().module() == &exact && selected.replace(kind).is_some() {
                return Err(err("ambiguous exact Vector fixture"));
            }
        }
        let kind =
            selected.ok_or_else(|| err("original Vector proof outside four fixed fixtures"))?;
        if plan.max_growth_responses() != kind.growth() || plan.capacity_limit() != 64 {
            return Err(err("proof profile outside exact fixture horizon"));
        }
        let candidate = TypedVectorObject::build(abi)?;
        let runtime = crate::buffer_link::compile_buffer_runtime(false, false)?;
        candidate.validate_fixed_runtime(&runtime)?;
        let retained = Retained::link(candidate.object(), &runtime)?;
        candidate.bind_linked_image(&retained.bytes)?;
        let mut histories = vec![];
        let facts = compare::compare_all(plan, candidate.descriptor(), |schedule| {
            let actual = retained.observe(candidate.descriptor(), schedule);
            if let Ok(ref actual) = actual {
                literal_check(kind, schedule, actual)?;
            }
            // Keep the actual machine observation or exact source-checked
            // exhausted prefix diagnostic, not just projected exit statuses.
            histories.push(TypedHistory {
                schedule: schedule.to_vec(),
                observation: actual.clone(),
            });
            actual
        })
        .map_err(|why| why.to_string())?;
        retained.check()?;
        candidate.bind_linked_image(&retained.bytes)?;
        let artifact = Self {
            candidate,
            kind,
            bytes: retained.bytes.clone(),
            facts,
            histories,
        };
        if artifact.history_counts() != (1usize << kind.growth(), (1usize << kind.growth()) - 1) {
            return Err(err("complete and short Vector history inventory differs"));
        }
        artifact.check_binding(abi)?;
        Ok(artifact)
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn check_binding(&self, abi: &TypedResourceAbi<'_>) -> R<()> {
        self.candidate.check(abi)?;
        self.candidate.bind_linked_image(&self.bytes)
    }
    pub(super) fn history_counts(&self) -> (usize, usize) {
        let full = self
            .histories
            .iter()
            .filter(|h| h.schedule.len() == self.kind.growth())
            .count();
        let short = self.histories.len() - full;
        (full, short)
    }
    pub(super) fn checked_statuses(&self) -> std::collections::BTreeSet<u8> {
        // Full observations and source/byte correspondence both remain.
        let from_actual: std::collections::BTreeSet<u8> = self
            .histories
            .iter()
            .filter_map(|h| h.observation.as_ref().ok())
            .map(|actual| actual.elf.exit)
            .collect();
        let from_proof: std::collections::BTreeSet<u8> =
            self.facts.iter().map(|f| f.status).collect();
        assert_eq!(from_actual, from_proof);
        from_actual
    }
}

pub(super) fn fixed_vector_fixtures() -> [(String, usize, u8); 4] {
    [
        Fixture::Record,
        Fixture::Fresh,
        Fixture::Nominal,
        Fixture::Repeated,
    ]
    .map(|kind| (kind.source(), kind.growth(), kind.code()))
}

#[path = "typed_vector_fixed_smoke.rs"]
mod fixed_smoke;

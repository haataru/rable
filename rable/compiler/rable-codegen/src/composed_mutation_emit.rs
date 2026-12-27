//! Closed composed mutation emission. Only model-matched originals may be
//! published; the separate test-only fixed physical regression retains a new original.
use super::*;
use crate::typed_mutation_fixture::{
    compile_mutation_runtime, model_guard, model_outcome, model_primitive, model_site,
};
use rable_logic::{
    ByteMutationExit, ComposedMutationSite, PreparedComposedMutationMachineLayout,
    TypedMutationCallGuard as Guard, TypedMutationExitOperation as Operation,
    TypedMutationMarkerOutcome as Outcome, TypedMutationPrimitive as M, TypedMutationProfile,
};
use rable_semantics::{
    ComposedMutationFixturePlan, ComposedMutationObservation, TypedMutationCallSite,
    TypedMutationMarkerSite, model_closed_composed_mutation_elf,
};

#[cfg(test)]
#[path = "composed_mutation_native.rs"]
mod native;

#[path = "composed_mutation_publication.rs"]
mod publication;
pub use publication::{build_composed_mixed_mutation_elf, composed_mixed_mutation_profile};

pub(super) const EXTRAS: [&str; 2] = ["rable_buffer_write", "rable_buffer_truncate_tail"];
type Extras = [Option<(FuncId, ir::FuncRef)>; 2];

fn primitive(
    lower: &mut Lower<'_, '_, '_>,
    meta: &ComposedMutationSite,
    extras: &Extras,
    p: M,
    owner: usize,
    lane: Option<u16>,
    args: &[Value],
) -> Result<Value, String> {
    let (id, reference, arity) = match p {
        M::Cap | M::Len | M::Read => {
            let i = primitive_index(match p {
                M::Cap => P::Cap,
                M::Len => P::Len,
                _ => P::Read,
            })?;
            (
                lower.runtime_ids[i].ok_or("missing mutation base import")?,
                lower.runtime[i].ok_or("missing mutation base function")?,
                buffer_link::FUNCTIONS[PRIMITIVES[i].1].1,
            )
        }
        M::Write | M::TruncateTail => {
            let n = usize::from(p == M::TruncateTail);
            let (id, reference) = extras[n].ok_or("missing mutation append import")?;
            (id, reference, 3)
        }
        _ => return Err("unsupported composed mutation primitive".into()),
    };
    let guard = if lower.ordinal < 2 {
        Guard::Always
    } else {
        Guard::Some
    };
    let expected = meta
        .calls
        .get(lower.ordinal)
        .ok_or("absent sealed composed mutation primitive")?;
    if args.len() != arity
        || expected.owner != narrow(owner)?
        || expected.site != meta.exit.site()
        || expected.primitive != p
        || expected.ordinal != narrow(lower.ordinal)?
        || expected.lane != lane
        || expected.guard != guard
    {
        return Err("composed mutation primitive differs from sealed site".into());
    }
    let site = TypedMutationCallSite {
        offset: 0,
        site: model_site(expected.site),
        owner: expected.owner,
        primitive: model_primitive(p),
        ordinal: expected.ordinal,
        lane,
        guard: model_guard(guard),
    };
    lower.ordinal += 1;
    lower.source_loc(Tag::MutationCall { id, site })?;
    let inst = lower.b.ins().call(reference, args);
    lower.b.set_srcloc(ir::SourceLoc::default());
    let [v] = lower.b.inst_results(inst) else {
        return Err("mutation primitive result arity".into());
    };
    Ok(*v)
}
fn finish_site(lower: &Lower<'_, '_, '_>, meta: &ComposedMutationSite) -> Result<(), String> {
    if lower.ordinal != meta.calls.len() {
        return Err("composed mutation call coverage differs".into());
    }
    Ok(())
}
fn marker(
    lower: &mut Lower<'_, '_, '_>,
    meta: &ComposedMutationSite,
    outcome: Outcome,
) -> Result<(), String> {
    let value = match outcome {
        Outcome::Some => meta.some_marker.ok_or("absent Some marker")?,
        Outcome::None => meta.none_marker,
        _ => return Err("invalid mutation marker outcome".into()),
    };
    let word = lower.constant(u64::from(value));
    lower.source_loc(Tag::MutationMarker(TypedMutationMarkerSite {
        start: 0,
        end: 0,
        site: model_site(meta.exit.site()),
        outcome: model_outcome(outcome),
        value,
    }))?;
    lower
        .b
        .ins()
        .stack_store(word, lower.slot, lower.plan.frame_bytes() as i32);
    lower.b.set_srcloc(ir::SourceLoc::default());
    Ok(())
}
pub(super) fn lower_exit(
    lower: &mut Lower<'_, '_, '_>,
    meta: &ComposedMutationSite,
    exit: &ByteMutationExit,
    extras: &Extras,
) -> Result<(), String> {
    lower.ordinal = 0;
    let owner = usize::from(meta.exit.owner);
    let dest = usize::from(meta.exit.dest);
    let shape = lower.owner_shape(owner, true)?;
    let stride = lower.stride(shape)?;
    if shape != usize::from(meta.exit.shape)
        || stride != u64::from(meta.exit.stride)
        || lower.copy_shape(dest)? != shape
    {
        return Err("mutation slot or shape mismatch".into());
    }
    // Replacement operand is read and canonicalized even on None.
    let replacement = match (exit, meta.exit.operation) {
        (
            ByteMutationExit::TryPop {
                owner: o,
                dest: d,
                some_block,
                none_block,
            },
            Operation::Pop,
        ) if *o == owner
            && *d == dest
            && *some_block == usize::from(meta.exit.some_block)
            && *none_block == usize::from(meta.exit.none_block) =>
        {
            None
        }
        (
            ByteMutationExit::TryReplace {
                owner: o,
                dest: d,
                value,
                some_block,
                none_block,
                ..
            },
            Operation::Replace { .. },
        ) if *o == owner
            && *d == dest
            && *some_block == usize::from(meta.exit.some_block)
            && *none_block == usize::from(meta.exit.none_block) =>
        {
            let (actual, bytes) = lower.operand(value)?;
            if actual != shape {
                return Err("replacement shape mismatch".into());
            }
            Some(bytes)
        }
        _ => return Err("mutation exit differs from sealed site".into()),
    };
    let token = lower.handle(owner, true)?;
    let cap = primitive(lower, meta, extras, M::Cap, owner, None, &[token])?;
    lower.multiple(cap, stride);
    let len = primitive(lower, meta, extras, M::Len, owner, None, &[token])?;
    lower.multiple(len, stride);
    let valid = lower.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, len, cap);
    lower.require(valid);
    let none_target = *lower
        .blocks
        .get(&usize::from(meta.exit.none_block))
        .ok_or("missing None block")?;
    if !meta.exit.operation.some_possible() {
        finish_site(lower, meta)?;
        marker(lower, meta, Outcome::None)?;
        lower.b.ins().jump(none_target, &[]);
        return Ok(());
    }
    let some_target = *lower
        .blocks
        .get(&usize::from(meta.exit.some_block))
        .ok_or("missing Some block")?;
    let minimum = match meta.exit.operation {
        Operation::Pop => stride,
        Operation::Replace {
            range: Some((start, end)),
            ..
        } if start.checked_add(stride) == Some(end) && end <= CAP => end,
        _ => return Err("invalid bounded mutation range".into()),
    };
    let has_value = lower
        .b
        .ins()
        .icmp_imm(IntCC::UnsignedGreaterThanOrEqual, len, minimum as i64);
    let some = lower.b.create_block();
    let none = lower.b.create_block();
    lower.b.ins().brif(has_value, some, &[], none, &[]);
    lower.b.switch_to_block(some);
    let start = match meta.exit.operation {
        Operation::Pop => lower.b.ins().iadd_imm(len, -(stride as i64)),
        Operation::Replace {
            range: Some((start, _)),
            ..
        } => lower.constant(start),
        _ => return Err("invalid Some range".into()),
    };
    let mut old = Vec::new();
    for lane in 0..stride {
        let at = lower.b.ins().iadd_imm(start, lane as i64);
        let byte = primitive(
            lower,
            meta,
            extras,
            M::Read,
            owner,
            Some(narrow(lane as usize)?),
            &[token, at],
        )?;
        lower.upper(byte, 255);
        old.push(byte);
    }
    lower.canonical(shape, &old)?;
    let expected_len = if let Some(bytes) = replacement {
        for (lane, byte) in bytes.into_iter().enumerate() {
            let at = lower.b.ins().iadd_imm(start, lane as i64);
            let result = primitive(
                lower,
                meta,
                extras,
                M::Write,
                owner,
                Some(narrow(lane)?),
                &[token, at, byte],
            )?;
            lower.exact(result, 0);
        }
        len
    } else {
        let count = lower.constant(stride);
        let result = primitive(
            lower,
            meta,
            extras,
            M::TruncateTail,
            owner,
            None,
            &[token, len, count],
        )?;
        lower.exact(result, 0);
        start
    };
    let actual_len = primitive(lower, meta, extras, M::Len, owner, None, &[token])?;
    let exact_len = lower.b.ins().icmp(IntCC::Equal, actual_len, expected_len);
    lower.require(exact_len);
    let actual_cap = primitive(lower, meta, extras, M::Cap, owner, None, &[token])?;
    let exact_cap = lower.b.ins().icmp(IntCC::Equal, actual_cap, cap);
    lower.require(exact_cap);
    lower.copy_store(dest, shape, &old)?;
    finish_site(lower, meta)?;
    marker(lower, meta, Outcome::Some)?;
    lower.b.ins().jump(some_target, &[]);
    // No destination or owner write on None; only the distinct marker.
    lower.b.switch_to_block(none);
    marker(lower, meta, Outcome::None)?;
    lower.b.ins().jump(none_target, &[]);
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RetainedMode {
    Model,
    #[cfg(test)]
    FixedPhysical,
}
impl RetainedMode {
    fn mode(self) -> u32 {
        match self {
            Self::Model => 0o400,
            #[cfg(test)]
            Self::FixedPhysical => 0o500,
        }
    }
    fn name(self) -> &'static str {
        match self {
            Self::Model => "model-only-composed-mutation",
            #[cfg(test)]
            Self::FixedPhysical => "private-composed-mutation-regression",
        }
    }
}
struct Retained<'p, 'g> {
    mode: RetainedMode,
    plan: &'p PreparedComposedMutationMachineLayout<'g>,
    descriptor: ComposedMutationFixturePlan,
    bytes: Vec<u8>,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
    file: fs::File,
    device: u64,
    inode: u64,
}
impl<'p, 'g> Retained<'p, 'g> {
    #[cfg(test)]
    fn new(plan: &'p PreparedComposedMutationMachineLayout<'g>) -> Result<Self, String> {
        Self::link_original(plan, RetainedMode::Model)
    }
    // Construction always links into a new private directory. No conversion
    // of an existing model-only original to a physical image.
    #[cfg(test)]
    fn link_original(
        plan: &'p PreparedComposedMutationMachineLayout<'g>,
        mode: RetainedMode,
    ) -> Result<Self, String> {
        let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
        Self::link_original_in(plan, mode, directory)
    }
    fn link_original_in(
        plan: &'p PreparedComposedMutationMachineLayout<'g>,
        mode: RetainedMode,
        directory: tempfile::TempDir,
    ) -> Result<Self, String> {
        use std::os::unix::fs::{MetadataExt, PermissionsExt};
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
        let (object, captured) = object_inner(Plan::Mutation(plan))?;
        let path = directory.path().join(mode.name());
        let runtime = compile_mutation_runtime(TypedMutationProfile::Mixed)?;
        link_parts(&object, Some(&runtime), None, &path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(mode.mode()))
            .map_err(|e| e.to_string())?;
        let path = fs::canonicalize(path).map_err(|e| e.to_string())?;
        let file = fs::File::open(&path).map_err(|e| e.to_string())?;
        let bytes = read_image(&path)?;
        for c in &captured {
            c.bind(&bytes, plan.entry(), true)?;
        }
        let mutations = captured.iter().filter_map(|c| c.mutation.clone()).collect();
        let composed = descriptor_inner(Plan::Mutation(plan), captured)?;
        let meta = fs::symlink_metadata(&path).map_err(|e| e.to_string())?;
        let result = Self {
            mode,
            plan,
            descriptor: ComposedMutationFixturePlan {
                composed,
                mutations,
            },
            bytes,
            directory,
            path,
            file,
            device: meta.dev(),
            inode: meta.ino(),
        };
        result.check_bytes()?;
        Ok(result)
    }
    fn check_bytes(&self) -> Result<(), String> {
        self.check_mode(self.mode.mode())
    }
    fn check_mode(&self, mode: u32) -> Result<(), String> {
        use std::os::unix::fs::{FileExt, MetadataExt, PermissionsExt};
        let exact_meta = |meta: &fs::Metadata| {
            meta.is_file()
                && meta.dev() == self.device
                && meta.ino() == self.inode
                && meta.nlink() == 1
                && meta.len() == self.bytes.len() as u64
                && meta.permissions().mode() & 0o7777 == mode
        };
        let meta = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        if !exact_meta(&meta) || !exact_meta(&self.file.metadata().map_err(|e| e.to_string())?) {
            return Err("retained composed mutation image identity or mode differs".into());
        }
        let mut held = vec![0; self.bytes.len()];
        self.file
            .read_exact_at(&mut held, 0)
            .map_err(|e| e.to_string())?;
        if held != self.bytes || !exact_meta(&self.file.metadata().map_err(|e| e.to_string())?) {
            return Err("held composed mutation image identity or bytes differs".into());
        }
        check_image(&self.path, &self.directory, &self.bytes)
    }
    fn observe(
        &self,
        schedule: &[ResourceFixtureAllocation],
    ) -> Result<ComposedMutationObservation, String> {
        if self.plan.capacity_limit() != CAP || schedule.len() > self.plan.max_growth_responses() {
            return Err("composed mutation model observation outside sealed bound".into());
        }
        self.model(&self.descriptor, schedule)
    }
    fn model(
        &self,
        descriptor: &ComposedMutationFixturePlan,
        schedule: &[ResourceFixtureAllocation],
    ) -> Result<ComposedMutationObservation, String> {
        self.check_bytes()?;
        let result = model_closed_composed_mutation_elf(&self.bytes, FUEL, descriptor, schedule);
        self.check_bytes()?;
        result
    }
}
#[cfg(test)]
const SOURCE: &str = include_str!("../../rable-logic/tests/fixtures/composed_mixed_mutation.rb");
#[test]
fn private_composed_mutation_exact_compiled_histories_without_launch() {
    use rable_semantics::ResourceFixtureAllocation as A;
    let module =
        rable_mir::owned_sequence::lower_module(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let verified = rable_logic::verify_sequence_module(&module).unwrap();
    assert!(rable_logic::prepare_composed_byte_graph(&verified).is_err());
    let graph = rable_logic::prepare_composed_mutation_graph(&verified).unwrap();
    let plan = rable_logic::prepare_composed_mutation_machine_layout(&graph).unwrap();
    let retained = Retained::new(&plan).unwrap();
    let mut observed = 0;
    let complete =
        crate::composed_typed_compare::compare_mixed_all(&plan, &retained.descriptor, |schedule| {
            observed += 1;
            retained.observe(schedule)
        })
        .unwrap();
    assert_eq!((complete.len(), observed), (8, 15));
    assert_eq!(
        complete
            .iter()
            .find(|f| f.schedule == [A::Available; 3])
            .unwrap()
            .status,
        41
    );
    assert_eq!(
        complete
            .iter()
            .find(|f| f.schedule == [A::Denied; 3])
            .unwrap()
            .status,
        17
    );
    assert_eq!(
        complete
            .iter()
            .find(|f| f.schedule == [A::Available, A::Denied, A::Available])
            .unwrap()
            .status,
        19
    );

    // Independent comparator must reject corrupted observed payload and chronology.
    for field in 0..2 {
        let rejected = crate::composed_typed_compare::compare_mixed_all(
            &plan,
            &retained.descriptor,
            |schedule| {
                let mut observed = retained.observe(schedule)?;
                if let Some(b) = observed.mutations.iter_mut().find(|b| {
                    b.primitives
                        .iter()
                        .any(|p| p.site.primitive == rable_semantics::TypedMutationPrimitive::Write)
                }) {
                    if field == 0 {
                        b.primitives
                            .iter_mut()
                            .find(|p| {
                                p.site.primitive == rable_semantics::TypedMutationPrimitive::Write
                            })
                            .unwrap()
                            .second_argument = Some(255);
                    } else {
                        b.ordinary_events_before += 1;
                    }
                }
                Ok(observed)
            },
        );
        assert!(rejected.is_err());
    }
    // Same-image mode/identity check rejects changed path even with identical bytes.
    use std::os::unix::fs::PermissionsExt;
    let other = retained.directory.path().join("replacement");
    fs::write(&other, &retained.bytes).unwrap();
    fs::set_permissions(&other, fs::Permissions::from_mode(0o400)).unwrap();
    fs::rename(&other, &retained.path).unwrap();
    assert!(retained.observe(&[A::Available; 3]).is_err());
}

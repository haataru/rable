//! Source-bound precondition for the original multi-frame Vector Build.
//! Hold the read-only original link and real initial stdio descriptors during
//! replay. There is deliberately no native observation or publication here.
use super::{
    CheckedTypedVector, OwnO0EffectObjectRoute, OwnO0Error, OwnO0TypedVectorOutcome, TypedProfile,
    TypedResourceAbi, TypedVectorObject, bind_fixed_runtime, bind_startup, checked_model_candidate,
};
use crate::{
    OwnO0OriginalTypedSequenceRoute as Route, classify_experimental_own_original_typed_sequence,
    o0::held_sequence_descriptors::Descriptors,
};
use rable_logic::{
    PreparedComposedTypedMachineLayout, VerifiedSequenceModule, prepare_composed_byte_graph,
    prepare_composed_typed_machine_layout,
};
use rable_semantics::{ComposedTypedEvent, ComposedTypedPhase, ResourceFixtureAllocation as A};
use std::time::Duration;

type R<T> = Result<T, OwnO0Error>;
const LABEL: &str = "composed ordinary held preflight";
fn reject(why: impl std::fmt::Display) -> OwnO0Error {
    OwnO0Error::BindingRejected(format!("{LABEL}: {why}"))
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Summary {
    counts: (usize, usize, usize),
    exit: u8,
    instructions: u64,
    consumed: (usize, usize),
    normal_activations: usize,
}

fn replay(
    source: &VerifiedSequenceModule,
    plan: &PreparedComposedTypedMachineLayout<'_>,
    original: &CheckedTypedVector<'_>,
    caller: &TypedVectorObject<'_, '_>,
    descriptors: &Descriptors,
) -> R<Summary> {
    if !std::ptr::eq(plan.graph().verified_module(), source)
        || !matches!(caller.abi().profile(), TypedProfile::Vector(bound) if std::ptr::eq(bound, plan))
    {
        return Err(reject("detached source or original layout"));
    }
    let report = &original.report;
    report.check_binding(plan, OwnO0EffectObjectRoute::TypedVector)?;
    let held = &original.held;
    let check_descriptors = || {
        held.check_descriptor_parent(&descriptors.directory)
            .map_err(reject)?;
        descriptors.check()
    };
    let check_link = || {
        check_descriptors()?;
        held.check().map_err(reject)?;
        caller
            .validate_fixed_runtime(&original.runtime)
            .map_err(reject)?;
        caller.bind_linked_image(&held.bytes).map_err(reject)?;
        bind_startup(&held.bytes).map_err(reject)?;
        if bind_fixed_runtime(&original.runtime, &held.bytes).map_err(reject)? != report.runtime {
            return Err(reject("original runtime correspondence changed"));
        }
        Ok(())
    };
    check_link()?;
    report
        .replay_histories(plan, caller.descriptor(), |schedule| {
            check_descriptors().map_err(|why| why.to_string())?;
            let actual = held.observe(caller.descriptor(), schedule);
            check_descriptors().map_err(|why| why.to_string())?;
            actual
        })
        .map_err(reject)?;
    check_link()?;
    let k = plan.max_growth_responses();
    let (full, short) = report.history_counts();
    let incomplete = report
        .histories()
        .iter()
        .filter(|h| matches!(h.outcome(), OwnO0TypedVectorOutcome::Incomplete { .. }))
        .count();
    let mut normal = report
        .histories()
        .iter()
        .filter(|h| h.schedule().len() == k && h.schedule().iter().all(|a| *a == A::Available));
    let Some(OwnO0TypedVectorOutcome::Returned(actual)) = normal.next().map(|h| h.outcome()) else {
        return Err(reject("no complete all-available original observation"));
    };
    if normal.next().is_some()
        || actual.elf.instructions == 0
        || actual.elf.exit_arg != u64::from(actual.elf.exit)
        || k.checked_sub(actual.allocations_consumed) != Some(actual.unused_allocations)
    {
        return Err(reject("ambiguous or invalid all-available observation"));
    }
    Ok(Summary {
        counts: (full, short.checked_sub(incomplete).ok_or_else(|| reject("invalid prefix inventory"))?, incomplete),
        exit: actual.elf.exit,
        instructions: actual.elf.instructions,
        consumed: (actual.allocations_consumed, actual.unused_allocations),
        // Counts actual decoded entry boundaries (including repeated calls),
        // not statically declared helpers. Unreached functions are not counted.
        normal_activations: actual.events.iter().filter(|evt|
            matches!(evt, ComposedTypedEvent::Boundary(b) if b.site.phase == ComposedTypedPhase::Enter)).count(),
    })
}

/// Scoped finite evidence and the legacy normal-run expectations; no raw
/// bytes, borrowed descriptor, executable path, launch or publication method.
pub struct OwnO0ComposedOrdinaryHeldPreflightData<'p, 'a> {
    proof: &'p VerifiedSequenceModule,
    summary: &'a Summary,
    replay: &'a dyn Fn() -> R<Summary>,
}
impl OwnO0ComposedOrdinaryHeldPreflightData<'_, '_> {
    pub fn route(&self) -> Route {
        Route::ComposedOrdinary
    }
    /// Full, shorter-complete and shorter-incomplete response schedules.
    pub fn history_counts(&self) -> (usize, usize, usize) {
        self.summary.counts
    }
    /// Expected exit for a future controlled normal run, not an observed native exit.
    pub fn expected_normal_exit(&self) -> u8 {
        self.summary.exit
    }
    pub fn modeled_instruction_count(&self) -> u64 {
        self.summary.instructions
    }
    pub fn modeled_allocation_consumption(&self) -> (usize, usize) {
        self.summary.consumed
    }
    pub fn modeled_normal_activations(&self) -> usize {
        self.summary.normal_activations
    }
    pub fn expected_stdin_contents(&self) -> &'static [u8] {
        b""
    }
    pub fn expected_initial_offsets(&self) -> (u64, u64, u64) {
        (0, 0, 0)
    }
    pub fn expected_output_lengths(&self) -> (u64, u64) {
        (0, 0)
    }
    pub fn legacy_deadline(&self) -> Duration {
        Duration::from_secs(5)
    }
    pub fn legacy_core_limit(&self) -> u64 {
        0
    }
    pub fn legacy_file_size_limit(&self) -> u64 {
        4096
    }

    /// Reject a detached proof even for identical source. Independently check
    /// the held original inode, descriptor set, source/byte histories and CPU
    /// observations, not just expected exit or a clone of the summary.
    pub fn check_binding(&self, source: &VerifiedSequenceModule, route: Route) -> R<()> {
        if !std::ptr::eq(source, self.proof) || route != self.route() {
            return Err(reject("detached verified source or wrong route"));
        }
        if (self.replay)()? != *self.summary {
            return Err(reject("fresh original evidence differs"));
        }
        Ok(())
    }
}

/// Prepare exactly the original composed nonmutating Vector graph from its
/// source proof. Replays before and after the callback use the same held inode
/// and initial descriptor fixture. No conversion from immutable model bytes,
/// single-frame artifact, arbitrary path or replacement runtime is provided.
///
/// ```compile_fail
/// use rable_codegen::with_experimental_own_composed_ordinary_held_preflight;
/// use rable_logic::VerifiedSequenceModule;
/// fn escape(source: &VerifiedSequenceModule) {
///     let _ = with_experimental_own_composed_ordinary_held_preflight(source, |d| Ok(d));
/// }
/// ```
pub fn with_experimental_own_composed_ordinary_held_preflight<'p, T>(
    source: &'p VerifiedSequenceModule,
    callback: impl for<'a> FnOnce(&OwnO0ComposedOrdinaryHeldPreflightData<'p, 'a>) -> R<T>,
) -> R<T> {
    if classify_experimental_own_original_typed_sequence(source)
        .map_err(OwnO0Error::RouteRejected)?
        != Route::ComposedOrdinary
    {
        return Err(OwnO0Error::RouteRejected(
            "requires original composed nonmutating Vector".into(),
        ));
    }
    let graph = prepare_composed_byte_graph(source)
        .map_err(|e| OwnO0Error::RouteRejected(format!("original composed byte graph: {e:?}")))?;
    let plan = prepare_composed_typed_machine_layout(&graph).map_err(|e| {
        OwnO0Error::RouteRejected(format!("original composed machine layout: {e:?}"))
    })?;
    let original = checked_model_candidate(&plan, OwnO0EffectObjectRoute::TypedVector)?;
    let result = (|| {
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&plan)).map_err(reject)?;
        let caller = TypedVectorObject::build(&abi).map_err(reject)?;
        let descriptors = Descriptors::new(
            original
                .held
                .initial_mutation_descriptor_dir()
                .map_err(reject)?,
            b"",
            LABEL,
        )?;
        let observe = || replay(source, &plan, &original, &caller, &descriptors);
        let summary = observe()?;
        let data = OwnO0ComposedOrdinaryHeldPreflightData {
            proof: source,
            summary: &summary,
            replay: &observe,
        };
        let result = callback(&data);
        data.check_binding(source, Route::ComposedOrdinary)?;
        descriptors.finish()?;
        result
    })();
    let closed = original.held.readback_and_close().map_err(reject)?;
    if closed.bytes != closed.readback {
        return Err(reject("final held readback differs"));
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::owned_sequence;
    use rable_semantics::ResourceFixturePrimitive;
    use std::{
        io::{Seek, SeekFrom},
        os::unix::fs::FileExt,
    };

    #[test]
    fn exact_composed_held_replay_rejects_detached_schedule_transfer_lane_and_descriptor_no_launch()
    {
        let s = include_str!(
            "../../../../rable-logic/tests/fixtures/typed_sample_fresh_take_return.rb"
        );
        let p = rable_logic::verify_sequence_module(
            &owned_sequence::lower_module(&rable_syntax::parse(s).unwrap()).unwrap(),
        )
        .unwrap();
        let g = prepare_composed_byte_graph(&p).unwrap();
        let plan = prepare_composed_typed_machine_layout(&g).unwrap();
        let alternate = prepare_composed_typed_machine_layout(&g).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&plan)).unwrap();
        let caller = TypedVectorObject::build(&abi).unwrap();
        let wrong_abi = TypedResourceAbi::new(TypedProfile::Vector(&alternate)).unwrap();
        let wrong_caller = TypedVectorObject::build(&wrong_abi).unwrap();
        let mut candidate =
            checked_model_candidate(&plan, OwnO0EffectObjectRoute::TypedVector).unwrap();
        let descriptors = Descriptors::new(
            candidate.held.initial_mutation_descriptor_dir().unwrap(),
            b"",
            LABEL,
        )
        .unwrap();
        let run = |o: &CheckedTypedVector<'_>| replay(&p, &plan, o, &caller, &descriptors);
        let expected = run(&candidate).unwrap();
        assert!(replay(&p, &plan, &candidate, &wrong_caller, &descriptors).is_err());
        let pristine = candidate.report.histories.clone();

        // Equal full exit bytes and status inventory are insufficient when any
        // per-activation nominal identity or packed byte from the source differs.
        let row = candidate
            .report
            .histories
            .iter_mut()
            .find(|h| h.schedule() == [A::Available, A::Available])
            .unwrap();
        let OwnO0TypedVectorOutcome::Returned(actual) = &mut row.outcome else {
            panic!("missing full row")
        };
        let binding = actual
            .events
            .iter_mut()
            .find_map(|e| match e {
                ComposedTypedEvent::Boundary(b) if b.site.phase == ComposedTypedPhase::Resume => {
                    b.owners.first_mut()
                }
                _ => None,
            })
            .unwrap();
        binding.shape ^= 1;
        assert!(run(&candidate).is_err());
        candidate.report.histories.clone_from(&pristine);
        let lane = candidate
            .report
            .histories
            .iter_mut()
            .find_map(|h| {
                let OwnO0TypedVectorOutcome::Returned(a) = &mut h.outcome else {
                    return None;
                };
                a.events.iter_mut().find_map(|e| match e {
                    ComposedTypedEvent::Primitive(p)
                        if p.site.operation == ResourceFixturePrimitive::Push =>
                    {
                        p.argument.as_mut()
                    }
                    _ => None,
                })
            })
            .unwrap();
        *lane ^= 1;
        assert!(run(&candidate).is_err());
        candidate.report.histories.clone_from(&pristine);
        candidate.report.histories.swap(0, 1);
        assert!(run(&candidate).is_err());
        candidate.report.histories.clone_from(&pristine);
        let msg = candidate
            .report
            .histories
            .iter_mut()
            .find_map(|h| match &mut h.outcome {
                OwnO0TypedVectorOutcome::Incomplete { diagnostic, .. } => Some(diagnostic),
                _ => None,
            })
            .unwrap();
        msg.push_str(" substituted");
        assert!(run(&candidate).is_err());
        candidate.report.histories.clone_from(&pristine);

        let other_directory = tempfile::tempdir().unwrap();
        let other = Descriptors::new(
            tempfile::Builder::new()
                .permissions(std::os::unix::fs::PermissionsExt::from_mode(0o700))
                .tempdir_in(other_directory.path())
                .unwrap(),
            b"",
            LABEL,
        )
        .unwrap();
        assert!(replay(&p, &plan, &candidate, &caller, &other).is_err());
        other.finish().unwrap();
        let mut input = &descriptors.files[0];
        input.seek(SeekFrom::Start(1)).unwrap();
        assert!(run(&candidate).is_err());
        input.seek(SeekFrom::Start(0)).unwrap();
        descriptors.files[2].write_all_at(b"x", 0).unwrap();
        assert!(run(&candidate).is_err());
        descriptors.files[2].set_len(0).unwrap();
        candidate.held.bytes[0] ^= 1;
        assert!(run(&candidate).is_err());
        candidate.held.bytes[0] ^= 1;
        assert_eq!(run(&candidate).unwrap(), expected);
        descriptors.finish().unwrap();
        let closed = candidate.held.readback_and_close().unwrap();
        assert_eq!(closed.bytes, closed.readback);
    }
}

//! Private closed typed graph fixtures through the unchanged byte runtime.
//! Generic candidates are model-only; the existing physical Sample fixture
//! remains independently bound to its exact source. No public admission.
use super::*;
use rable_logic::PreparedTypedMachineLayout;
use rable_mir::owned_sequence as seq;
use rable_semantics::{
    ResourceFixtureAllocation, TypedGraphFixtureFrame, TypedGraphFixtureObservation,
    TypedSampleFixtureFrame, TypedSampleFixtureObservation, model_closed_typed_graph_elf,
    model_closed_typed_sample_fixture_elf,
};

#[path = "typed_sequence_kernel.rs"]
mod kernel;
// Keep the existing private fixture names for sibling/descendant test modules;
// no kernel type is exported at the crate boundary.
use kernel::{
    CAP, Captured, LinkedImage, PRIMITIVES, check_image, graph_frame, link_image, object_model,
    required_primitives,
};

#[path = "typed_sample_fixture_cases.rs"]
mod cases;
#[path = "typed_graph_fixture_cases.rs"]
mod graph_cases;
#[path = "typed_graph_compare.rs"]
mod graph_compare;

const SAMPLE: &str = include_str!("../../rable-logic/tests/fixtures/native_sequence_sample.rb");
const FUEL: u64 = 5_000_000;

fn object(plan: &PreparedTypedMachineLayout<'_>) -> Result<(Vec<u8>, Captured), String> {
    let expected = seq::lower_module(
        &rable_syntax::parse(SAMPLE).map_err(|e| format!("typed fixture parse: {e:?}"))?,
    )
    .map_err(|e| format!("typed fixture lowering: {e:?}"))?;
    if plan.graph().prepared().verified_module().module() != &expected
        || plan.capacity_limit() != CAP
        || plan.max_growth_responses() != 3
    {
        return Err("not the exact sealed private typed Sample fixture".into());
    }
    let required = required_primitives(plan)?;
    if required != PRIMITIVES.into_iter().map(|(p, _)| p).collect() {
        return Err("fixed Sample primitive set changed".into());
    }
    object_model(plan, "rable-private-typed-sample", &required)
}

/// Internal test-only candidate. The only consumer is the independent model
/// comparison test; no artifact path or host process API is exposed.
pub(super) struct PreparedFixture<'p, 'g> {
    plan: &'p PreparedTypedMachineLayout<'g>,
    bytes: Vec<u8>,
    frame: TypedSampleFixtureFrame,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
}
pub(super) fn prepare_fixture<'p, 'g>(
    plan: &'p PreparedTypedMachineLayout<'g>,
) -> Result<PreparedFixture<'p, 'g>, String> {
    // The existing physical regression may only obtain this fixed type
    // through the exact Sample source equality gate in `object`.
    let (object, captured) = object(plan)?;
    let LinkedImage {
        bytes,
        frame,
        directory,
        path,
    } = link_image(&object, captured, "model-only-typed-sample")?;
    let fixture = PreparedFixture {
        plan,
        bytes,
        frame,
        directory,
        path,
    };
    fixture.check_bytes()?;
    Ok(fixture)
}
impl PreparedFixture<'_, '_> {
    fn check_bytes(&self) -> Result<(), String> {
        check_image(&self.path, &self.directory, &self.bytes)
    }
    pub(super) fn observe(
        &self,
        schedule: &[ResourceFixtureAllocation],
    ) -> Result<TypedSampleFixtureObservation, String> {
        if self.plan.capacity_limit() != CAP || schedule.len() > self.plan.max_growth_responses() {
            return Err("typed fixture observation outside sealed bound".into());
        }
        self.check_bytes()?;
        let observed =
            model_closed_typed_sample_fixture_elf(&self.bytes, FUEL, &self.frame, schedule);
        self.check_bytes()?;
        observed
    }
}

/// A separate model-only candidate with no conversion to the exact Sample
/// physical-test type. Only complete decoded observations can be requested;
/// there is no executable admission, external output or native-run method.
pub(super) struct PreparedTypedModelFixture<'p, 'g> {
    plan: &'p PreparedTypedMachineLayout<'g>,
    bytes: Vec<u8>,
    frame: TypedGraphFixtureFrame,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
}
pub(super) fn prepare_model_fixture<'p, 'g>(
    plan: &'p PreparedTypedMachineLayout<'g>,
) -> Result<PreparedTypedModelFixture<'p, 'g>, String> {
    use std::os::unix::fs::PermissionsExt;
    let required = required_primitives(plan)?;
    let (object, captured) = object_model(plan, "rable-private-typed-graph", &required)?;
    let LinkedImage {
        bytes,
        frame,
        directory,
        path,
    } = link_image(&object, captured, "model-only-typed-graph")?;
    // The model reads bytes, not a process. Do not retain execute permission
    // on the generic candidate, even inside its private temporary directory.
    fs::set_permissions(&path, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
    let frame = graph_frame(plan, frame)?;
    let fixture = PreparedTypedModelFixture {
        plan,
        bytes,
        frame,
        directory,
        path,
    };
    fixture.check_bytes()?;
    Ok(fixture)
}
impl PreparedTypedModelFixture<'_, '_> {
    fn check_bytes(&self) -> Result<(), String> {
        use std::os::unix::fs::PermissionsExt;
        check_image(&self.path, &self.directory, &self.bytes)?;
        if fs::symlink_metadata(&self.path)
            .map_err(|e| e.to_string())?
            .permissions()
            .mode()
            & 0o111
            != 0
        {
            return Err("model-only typed graph image acquired execute permission".into());
        }
        Ok(())
    }
    pub(super) fn observe(
        &self,
        schedule: &[ResourceFixtureAllocation],
    ) -> Result<TypedGraphFixtureObservation, String> {
        if self.plan.capacity_limit() != CAP || schedule.len() > self.plan.max_growth_responses() {
            return Err("typed graph observation outside sealed bound".into());
        }
        self.check_bytes()?;
        let observed = model_closed_typed_graph_elf(&self.bytes, FUEL, &self.frame, schedule);
        self.check_bytes()?;
        observed
    }
}

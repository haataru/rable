//! Immutable model evidence for the original controlled-normal Build policies.
//! No process, pathname, executable bytes, actual native result or publication.
use super::{
    OwnO0Error, OwnO0OriginalSingleTypedSequenceModelArtifact,
    OwnO0OriginalTypedSequenceModelReport, Route, VerifiedSequenceModule,
};
use rable_semantics::{ElfObservation, ResourceFixtureAllocation as A};
use std::{collections::BTreeSet, time::Duration};

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::o0) struct NormalData {
    elf: ElfObservation,
    consumed: usize,
    unused: usize,
    image_len: usize,
}

fn rejected(why: &str) -> OwnO0Error {
    OwnO0Error::BindingRejected(format!(
        "single typed-sequence native preflight data: {why}"
    ))
}

// Used only after a fresh independent replay of the retained image. Extract
// exactly one complete all-available CPU observation, never a shorter prefix
// or a status-only summary. Preserve the actual full exit and consumption.
pub(in crate::o0) fn normal_data<'a, T: 'a>(
    k: usize,
    image_len: usize,
    observations: &'a [(Vec<A>, Result<T, String>)],
    project: impl Fn(&'a T) -> (&'a ElfObservation, usize, usize),
) -> Result<NormalData, OwnO0Error> {
    if k > 3 || image_len == 0 || observations.len() != (1usize << (k + 1)) - 1 {
        return Err(rejected("normal observation inventory differs"));
    }
    let mut seen = BTreeSet::new();
    for (schedule, actual) in observations {
        if schedule.len() > k || (schedule.len() == k && actual.is_err()) {
            return Err(rejected("normal observation inventory differs"));
        }
        let mask = schedule.iter().fold(0usize, |n, &response| {
            2 * n + usize::from(response == A::Available)
        });
        if !seen.insert((schedule.len(), mask)) {
            return Err(rejected("duplicate normal observation inventory"));
        }
    }
    let mut matching = observations
        .iter()
        .filter(|(s, _)| s.len() == k && s.iter().all(|&r| r == A::Available));
    let (_, actual) = matching
        .next()
        .ok_or_else(|| rejected("all-available observation absent"))?;
    if matching.next().is_some() {
        return Err(rejected("all-available observation not unique"));
    }
    let actual = actual
        .as_ref()
        .map_err(|_| rejected("all-available observation did not return"))?;
    let (elf, consumed, unused) = project(actual);
    if elf.exit_arg != u64::from(elf.exit)
        || elf.instructions == 0
        || k.checked_sub(consumed) != Some(unused)
    {
        return Err(rejected("all-available full exit or consumption differs"));
    }
    Ok(NormalData {
        elf: elf.clone(),
        consumed,
        unused,
        image_len,
    })
}

fn check_report(
    report: &OwnO0OriginalTypedSequenceModelReport<'_>,
    data: &NormalData,
) -> Result<(), OwnO0Error> {
    if data.elf.exit != report.modeled_normal_status()
        || !report.checked_full_statuses().contains(&data.elf.exit)
        || report.max_growth_responses().checked_sub(data.consumed) != Some(data.unused)
    {
        return Err(rejected("all-available retained model differs from report"));
    }
    Ok(())
}

/// Data-only scoped evidence of the original full model gate and its expected
/// normal process observations. The physical observation is still required;
/// no native readiness assertion, process recipe object or authority exists.
/// The bound image is retained only inside the original artifact callback.
pub struct OwnO0SingleTypedSequenceNativePreflightData<'p, 'a> {
    report: &'a OwnO0OriginalTypedSequenceModelReport<'p>,
    replay: &'a dyn Fn() -> Result<NormalData, OwnO0Error>,
    data: NormalData,
}
impl OwnO0SingleTypedSequenceNativePreflightData<'_, '_> {
    pub fn route(&self) -> Route {
        self.report.route()
    }
    pub fn history_counts(&self) -> (usize, usize, usize) {
        self.report.history_counts()
    }
    pub fn expected_normal_exit(&self) -> u8 {
        self.data.elf.exit
    }
    pub fn modeled_full_exit_arg(&self) -> u64 {
        self.data.elf.exit_arg
    }
    pub fn modeled_instruction_count(&self) -> u64 {
        self.data.elf.instructions
    }
    pub fn modeled_allocation_consumption(&self) -> (usize, usize) {
        (self.data.consumed, self.data.unused)
    }
    pub fn retained_image_len(&self) -> usize {
        self.data.image_len
    }
    /// Original descriptor expectation, not an observed physical descriptor.
    /// The one-kind mutation policy has a nonempty untouched input sentinel.
    pub fn expected_stdin_contents(&self) -> &'static [u8] {
        match self.route() {
            Route::SingleOrdinary => b"",
            Route::SinglePop | Route::SingleReplace => b"unused typed mutation input",
            _ => unreachable!("native preflight only covers three original routes"),
        }
    }
    pub fn expected_stdin_offset(&self) -> u64 {
        0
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
    pub fn legacy_file_size_limit(&self) -> Option<u64> {
        match self.route() {
            Route::SingleOrdinary => None,
            Route::SinglePop | Route::SingleReplace => Some(4096),
            _ => unreachable!("native preflight only covers three original routes"),
        }
    }
    /// Freshly replay the immutable original data, including the complete
    /// history set and original negative controls; reject a detached proof or
    /// route. This still does not obtain the required physical observation.
    pub fn check_binding(
        &self,
        proof: &VerifiedSequenceModule,
        route: Route,
    ) -> Result<(), OwnO0Error> {
        self.report.check_proof_identity(proof, route)?;
        let actual = (self.replay)()?;
        check_report(self.report, &actual)?;
        if actual != self.data {
            return Err(rejected("fresh normal projection differs"));
        }
        Ok(())
    }
}

impl<'p> OwnO0OriginalSingleTypedSequenceModelArtifact<'p, '_> {
    /// Model-only preflight of a selected original Ordinary/Pop/Replace;
    /// unlike those three, Mixed has a separate original model-only Build
    /// policy. This gate therefore refuses Mixed without any alternate route.
    pub fn native_preflight_data<'a>(
        &'a self,
        proof: &VerifiedSequenceModule,
        route: Route,
    ) -> Result<OwnO0SingleTypedSequenceNativePreflightData<'p, 'a>, OwnO0Error> {
        self.report.check_proof_identity(proof, route)?;
        if !matches!(
            route,
            Route::SingleOrdinary | Route::SinglePop | Route::SingleReplace
        ) {
            return Err(OwnO0Error::RouteRejected(
                "original single Mixed has no controlled native Build requirement".into(),
            ));
        }
        let replay = self.access.native_preflight;
        let data = replay()?;
        check_report(&self.report, &data)?;
        Ok(OwnO0SingleTypedSequenceNativePreflightData {
            report: &self.report,
            replay,
            data,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normal_projection_requires_exact_full_inventory_and_full_exit_no_launch() {
        // Negative tests for the projection alone, not machine evidence.
        let valid = ElfObservation {
            exit: 73,
            exit_arg: 73,
            instructions: 123,
        };
        let rows = vec![
            (vec![A::Denied], Ok((valid.clone(), 1, 0))),
            (vec![A::Available], Ok((valid, 1, 0))),
            (vec![], Err("missing response".into())),
        ];
        type ProjectionRow = (Vec<A>, Result<(ElfObservation, usize, usize), String>);
        let check = |rows: &[ProjectionRow]| {
            normal_data(1, 123, rows, |a| (&a.0, a.1, a.2))
        };
        assert_eq!(check(&rows).unwrap().elf.exit, 73);
        let mut bad = rows.clone();
        bad[0].0 = bad[1].0.clone();
        assert!(check(&bad).is_err());
        let mut bad = rows.clone();
        bad[1].0.clear();
        assert!(check(&bad).is_err());
        let mut bad = rows.clone();
        bad[1].1 = Err("missing full response".into());
        assert!(check(&bad).is_err());
        let mut bad = rows.clone();
        bad[1].1.as_mut().unwrap().0.exit_arg += 256;
        assert!(check(&bad).is_err());
        let mut bad = rows.clone();
        bad[1].1.as_mut().unwrap().2 = 1;
        assert!(check(&bad).is_err());
        let mut bad = rows;
        bad[1].1.as_mut().unwrap().0.instructions = 0;
        assert!(check(&bad).is_err());
    }
}

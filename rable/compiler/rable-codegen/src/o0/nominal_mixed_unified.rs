use super::*;
/// Selected original by-value mixed ABI envelope, not a publication
/// route or a caller-provided override.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MixedNominalByValueRoute {
    Register6,
    Stack13,
    Stack32,
}

impl MixedProfile {
    fn route(self) -> MixedNominalByValueRoute {
        match self {
            Self::Register6 => MixedNominalByValueRoute::Register6,
            Self::Stack13 => MixedNominalByValueRoute::Stack13,
            Self::Stack32 => MixedNominalByValueRoute::Stack32,
        }
    }
    fn mode(self) -> PacketMode {
        match self {
            Self::Register6 => PacketMode::Register,
            Self::Stack13 => PacketMode::Narrow,
            Self::Stack32 => PacketMode::Wide,
        }
    }
    fn boundary(self) -> CopyBoundary {
        match self {
            Self::Register6 => CopyBoundary::MixedByValueRegister,
            Self::Stack13 => CopyBoundary::MixedByValue,
            Self::Stack32 => CopyBoundary::MixedByValueWide,
        }
    }
}

/// Only typed source values and counts from complete matching independent
/// machine chronology. No raw image, path, executable authority or
/// conversion into the older ordinary/nominal artifact types.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnO0UnifiedMixedByValueModelReport {
    pub route: MixedNominalByValueRoute,
    pub largest_stored_signature_words: usize,
    pub largest_live_mixed_packet_words: usize,
    pub matched: OwnO0NominalCallModelReport,
}
#[derive(Debug, Eq, PartialEq)]
enum Observed {
    Register(rable_semantics::OrdinaryCopyObservation),
    Stack(rable_semantics::OrdinaryStackCopyObservation),
}
impl Observed {
    fn ordinary(&self) -> &rable_semantics::OrdinaryCopyObservation {
        match self {
            Self::Register(o) => o,
            Self::Stack(o) => &o.ordinary,
        }
    }
    fn stack_count(&self) -> usize {
        match self {
            Self::Register(_) => 0,
            Self::Stack(o) => o.stack_words.len(),
        }
    }
}
#[derive(Debug, Eq, PartialEq)]
struct Evidence {
    full: u64,
    source_trace: Vec<Event>,
    expected: Vec<Actual>,
    traffic: Vec<OrdinaryStackWord>,
    observed: Observed,
    report: OwnO0UnifiedMixedByValueModelReport,
}
fn evaluate(
    c: &Candidate<'_>,
    proof: &VerifiedProgram,
    selection: &Selected,
    sealed_image: &[u8],
) -> Result<Evidence, String> {
    let profile = selection.profile;
    if c.image != sealed_image
        || c.mode != profile.mode()
        || c.copy_boundary != profile.boundary()
        || c.local_mode != LocalMode::CopyLocals
    {
        return Err(err("unified mixed original profile/image differs"));
    }
    // Reconstruct original source/call geometry and chronology with
    // the retained candidate; geometry verifies exact source catalog
    // and image readback. The independent watcher receives only the
    // same retained image. No candidate emission or linking here.
    let mut plan = c.geometry_with_boundary(proof, profile.boundary())?;
    let (full, expected, traffic) = required(c, &mut plan)?;
    let observed = match profile {
        MixedProfile::Register6 => Observed::Register(compare_register(
            sealed_image,
            &plan,
            full,
            &expected,
            &traffic,
        )?),
        MixedProfile::Stack13 | MixedProfile::Stack32 => {
            Observed::Stack(compare(sealed_image, &plan, full, &expected, &traffic)?)
        }
    };
    let source = c.catalog.source_model();
    let report = OwnO0UnifiedMixedByValueModelReport {
        route: profile.route(),
        largest_stored_signature_words: selection
            .widths
            .iter()
            .copied()
            .max()
            .ok_or_else(|| err("unified mixed original signature absent"))?,
        largest_live_mixed_packet_words: selection
            .live
            .iter()
            .map(|s| s.4)
            .max()
            .ok_or_else(|| err("unified mixed original live packet absent"))?,
        matched: OwnO0NominalCallModelReport {
            result: source.source_result().clone(),
            calls: source.calls().to_vec(),
            machine_events: observed.ordinary().events.len(),
            stack_word_events: observed.stack_count(),
            hidden_store_events: observed
                .ordinary()
                .events
                .iter()
                .filter(|e| matches!(e, Actual::HiddenStore { .. }))
                .count(),
        },
    };
    Ok(Evidence {
        full,
        source_trace: source.source_trace().to_vec(),
        expected,
        traffic,
        observed,
        report,
    })
}

/// Model-only original mixed nominal/Copy by-value calls covering one
/// source-selected Register6, Stack13 or Stack32 packet envelope. This
/// opaque handle cannot publish machine bytes or execute a program.
///
/// ```compile_fail
/// use rable_codegen::{OwnO0UnifiedMixedByValueModel, OwnO0Route, publish_experimental_own_o0};
/// fn cannot_publish(model: &OwnO0UnifiedMixedByValueModel<'_>, proof: &rable_logic::VerifiedProgram) {
///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
/// }
/// ```
pub struct OwnO0UnifiedMixedByValueModel<'p> {
    proof: &'p VerifiedProgram,
    selection: Selected,
    candidate: Candidate<'p>,
    sealed_image: Vec<u8>,
    evidence: Evidence,
}
impl std::fmt::Debug for OwnO0UnifiedMixedByValueModel<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0UnifiedMixedByValueModel")
            .field("report", self.report())
            .finish_non_exhaustive()
    }
}
impl OwnO0UnifiedMixedByValueModel<'_> {
    pub fn report(&self) -> &OwnO0UnifiedMixedByValueModelReport {
        &self.evidence.report
    }
    pub fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof)
            || self.candidate.image != self.sealed_image
            || select_unified(proof).map_err(OwnO0Error::BindingRejected)? != self.selection
        {
            return Err(OwnO0Error::BindingRejected(err(
                "unified mixed retained original proof/image/selection differs",
            )));
        }
        let fresh = evaluate(&self.candidate, proof, &self.selection, &self.sealed_image)
            .map_err(OwnO0Error::BindingRejected)?;
        if self.evidence != fresh {
            return Err(OwnO0Error::BindingRejected(err(
                "unified mixed full retained source/CPU evidence differs",
            )));
        }
        Ok(())
    }
}
pub fn model_experimental_own_o0_unified_mixed_byvalue(
    proof: &VerifiedProgram,
) -> Result<OwnO0UnifiedMixedByValueModel<'_>, OwnO0Error> {
    // Selection is deterministic and occurs before any machine lowering.
    // Exactly one Candidate is produced; errors propagate without retry.
    let selection = select_unified(proof).map_err(OwnO0Error::RouteRejected)?;
    capture_selected(proof, selection)
}
// Internal fresh construction from a private original source selection.
// Never takes an existing model or a caller-declared route.
fn capture_selected(
    proof: &VerifiedProgram,
    selection: Selected,
) -> Result<OwnO0UnifiedMixedByValueModel<'_>, OwnO0Error> {
    let candidate = Candidate::new_modes_with_boundary(
        proof,
        selection.profile.mode(),
        LocalMode::CopyLocals,
        selection.profile.boundary(),
    )
    .map_err(OwnO0Error::RouteRejected)?;
    let sealed_image = candidate.image.clone();
    let evidence = evaluate(&candidate, proof, &selection, &sealed_image)
        .map_err(OwnO0Error::ModelRejected)?;
    Ok(OwnO0UnifiedMixedByValueModel {
        proof,
        selection,
        candidate,
        sealed_image,
        evidence,
    })
}

#[cfg(feature = "own-o0-nominal-mixed-build-admission-model")]
mod build_admission {
    include!("nominal_mixed_build_admission.rs");
}
#[cfg(feature = "own-o0-nominal-mixed-build-admission-model")]
pub use build_admission::{
    OwnO0MixedBuildAdmissionModel, OwnO0MixedBuildAdmissionReport,
    model_experimental_own_o0_mixed_build_admission,
};

#[cfg(test)]
mod tests {
    use super::*;
    fn src(width: usize) -> String {
        let pad = width - 6;
        let formals = (0..pad).map(|i| format!(",w{i}:u64")).collect::<String>();
        let args = (0..pad).map(|i| format!(",{}", 22 + i)).collect::<String>();
        format!(
            r#"
enum Choice {{Missing,Value(i16),Present(bool)}}
struct UnifiedPair {{a:i16,b:i16}}
#[verified] #[total] fn transport(v:Choice{formals},p:UnifiedPair)->UnifiedPair ensures{{result.a==old(p).a && result.b==old(p).b}}{{return p;}}
#[verified] #[total] fn main()->i16 ensures{{result==-1234}}{{
 let v:Choice=Choice::Present(true);let p:UnifiedPair=new UnifiedPair{{a:-1234,b:57}};
 let q:UnifiedPair=transport(v{args},p);return q.a;
}}
"#
        )
    }
    #[test]
    fn exact_unified_mixed_actual_same_image_replay_and_wrong_tier_or_same_result_peer_mutation() {
        for (width, route) in [
            (6, MixedNominalByValueRoute::Register6),
            (7, MixedNominalByValueRoute::Stack13),
            (13, MixedNominalByValueRoute::Stack13),
            (14, MixedNominalByValueRoute::Stack32),
            (32, MixedNominalByValueRoute::Stack32),
        ] {
            let p = proof(&src(width));
            let mut h = model_experimental_own_o0_unified_mixed_byvalue(&p).unwrap();
            h.check_binding(&p).unwrap();
            assert_eq!(h.report().route, route);
            assert_eq!(h.report().largest_stored_signature_words, width);
            assert_eq!(h.report().largest_live_mixed_packet_words, width);
            let full = (-1234i64) as u64;
            assert_eq!(h.evidence.full, full);
            assert_eq!(h.report().matched.calls[0].result.words, [full, 57]);
            assert_eq!(
                h.report().matched.stack_word_events,
                2 * width.saturating_sub(6)
            );
            assert_eq!(h.report().matched.hidden_store_events, 2);
            // Claimed profile, full summary and retained expected events
            // are not self-authenticating.
            let saved = h.selection.profile;
            h.selection.profile = if saved == MixedProfile::Register6 {
                MixedProfile::Stack13
            } else {
                MixedProfile::Register6
            };
            assert!(matches!(
                h.check_binding(&p),
                Err(OwnO0Error::BindingRejected(_))
            ));
            h.selection.profile = saved;
            let report = h.evidence.report.clone();
            h.evidence.report.matched.calls[0].result.words[1] += 1;
            assert!(matches!(
                h.check_binding(&p),
                Err(OwnO0Error::BindingRejected(_))
            ));
            h.evidence.report = report;
            let e = h.evidence.expected.pop().unwrap();
            assert!(matches!(
                h.check_binding(&p),
                Err(OwnO0Error::BindingRejected(_))
            ));
            h.evidence.expected.push(e);
            h.check_binding(&p).unwrap();
            h.sealed_image[0] ^= 1;
            assert!(matches!(
                h.check_binding(&p),
                Err(OwnO0Error::BindingRejected(_))
            ));
            h.sealed_image[0] ^= 1;
            assert!(h.check_binding(&proof(&src(width))).is_err());
            // Exact paired emitted text/ELF seal change, no changed
            // scalar outcome. Actual register or stack observer must
            // independently reject the original peer value mismatch.
            let c = &mut h.candidate;
            let site = c
                .catalog
                .sites()
                .iter()
                .find(|s| s.wire_words == width)
                .unwrap();
            let call = &c.frames[site.caller].calls[&(site.block, site.statement)];
            let range = c
                .ranges
                .iter()
                .find(|r| r.function.index() == site.caller)
                .unwrap();
            let f = c.catalog.frame(site.caller);
            let ordinal = width - 1;
            let at = if width == 6 {
                range.start + call.opcode - 7
            } else {
                range.start + call.opcode - 42 - 14
            };
            let mut raw = c.text.bytes.clone();
            let opcode = if width == 6 {
                [0x4c, 0x8b, 0x8d]
            } else {
                [0x48, 0x8b, 0x85]
            };
            assert_eq!(&raw[at..at + 3], &opcode);
            assert_eq!(
                &raw[at + 3..at + 7],
                &f.staging(ordinal).unwrap().displacement().to_le_bytes()
            );
            raw[at + 3..at + 7]
                .copy_from_slice(&f.staging(ordinal - 1).unwrap().displacement().to_le_bytes());
            c.text = Text::new(raw, 0).unwrap();
            c.image = image(&c.text).unwrap();
            h.sealed_image = c.image.clone();
            assert_eq!(
                rable_semantics::model_linux_elf(&h.sealed_image, FUEL)
                    .unwrap()
                    .exit_arg,
                full
            );
            assert!(c.geometry_with_boundary(&p, saved.boundary()).is_ok());
            assert!(matches!(
                h.check_binding(&p),
                Err(OwnO0Error::BindingRejected(_))
            ));
        }
    }
    #[test]
    fn exact_unified_mixed_source_classifier_rejects_dead_wider_or_wrong_declared_tier() {
        let narrow = src(7);
        let wide = src(32);
        let unused = wide
            .lines()
            .find(|s| s.contains("fn transport("))
            .unwrap()
            .replace("fn transport(", "fn unused(");
        let dead = narrow.replace(
            "#[verified] #[total] fn main()",
            &format!("{unused} #[verified] #[total] fn main()"),
        );
        let p = proof(&dead);
        let widths = source_widths(&p, MixedProfile::Stack32).unwrap();
        assert_eq!(widths.iter().copied().max(), Some(32));
        assert!(
            select_unified(&p)
                .unwrap_err()
                .contains("requires live mixed aggregate-return Stack32")
        );
        assert!(matches!(
            model_experimental_own_o0_unified_mixed_byvalue(&p),
            Err(OwnO0Error::RouteRejected(_))
        ));
        for (size, wrong) in [
            (6, MixedProfile::Stack13),
            (7, MixedProfile::Register6),
            (13, MixedProfile::Stack32),
            (14, MixedProfile::Stack13),
            (32, MixedProfile::Stack13),
        ] {
            let p = proof(&src(size));
            let chosen = select_unified(&p).unwrap();
            assert_ne!(chosen.profile, wrong);
            assert!(
                Candidate::new_modes_with_boundary(
                    &p,
                    wrong.mode(),
                    LocalMode::CopyLocals,
                    wrong.boundary()
                )
                .is_err()
            );
        }
    }
}

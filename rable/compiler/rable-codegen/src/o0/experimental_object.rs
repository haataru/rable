//! Explicit non-default normal-library own O0 selected object routes.
//! ET_REL bytes and finite source/machine observations only, never executable
//! production or publication authority. No legacy producer or fallback.
use super::{
    experimental::OwnO0Error, freestanding_object, freestanding_wide_direct_object,
    freestanding_width_unit_object, scalar_wide_object, width_abi::ScalarTransport,
};
use rable_logic::VerifiedProgram;
use rable_semantics::{ElfObservation, O0MachineObservation, ScalarObservation};

/// Separate original external object ABI routes. A rejected route never
/// retries another route; these are the currently supported body subsets,
/// not the entire existing public object language.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnO0ObjectRoute {
    /// Original parameterless single-body u64/Bool selected entry.
    ClosedScalar,
    /// Original parameterless noncalling acyclic selected body across all
    /// eight integer widths and Bool.
    ClosedWidth,
    /// Original parameterless, one-block empty Unit body, canonical wire 0.
    /// No statements, locals, calls or additional graph blocks.
    ClosedEmptyUnit,
    /// Original parameterless u64/Bool acyclic direct-call closure.
    ClosedScalarDirect,
    /// Original parameterless all-width scalar acyclic direct-call closure,
    /// each internal call limited to the six System V register words.
    ClosedWideDirect,
    /// Same original selected scalar closure with at most eight internal
    /// words, including the seventh and eighth canonical stack arguments.
    ClosedWideDirectStack8,
    /// Same original selected scalar closure with at most thirty-two
    /// internal words; no aggregates, references or external arguments.
    ClosedWideDirectStack32,
    /// Original noncalling acyclic checked scalar body across eight integer
    /// widths and Bool, at most eight raw System V words. The provided model
    /// words select one finite invocation, not all future external calls.
    CheckedScalar,
}
#[derive(Debug)]
enum Candidate {
    Closed(freestanding_object::Candidate, ElfObservation),
    ClosedWidth(freestanding_width_unit_object::Candidate, ElfObservation),
    ClosedEmptyUnit(freestanding_width_unit_object::Candidate, ElfObservation),
    Direct(freestanding_object::DirectCandidate, O0MachineObservation),
    WideDirect(
        freestanding_wide_direct_object::Candidate,
        O0MachineObservation,
    ),
    Checked(scalar_wide_object::Candidate, ScalarObservation),
}
/// Immutable proof-bound ET_REL and the exact modeled invocation. Unlike
/// the existing public publishing APIs this has no filesystem or host action.
/// The result is not an executable program; a successful checked sample is
/// not a universal proof about arbitrary future external machine words.
#[derive(Debug)]
pub struct OwnO0ObjectArtifact<'proof> {
    proof: &'proof VerifiedProgram,
    entry: String,
    selected: usize,
    words: Vec<u64>,
    candidate: Candidate,
}
fn selected_id(
    proof: &VerifiedProgram,
    entry: &str,
    route: OwnO0ObjectRoute,
) -> Result<usize, String> {
    let source = match route {
        OwnO0ObjectRoute::ClosedScalar
        | OwnO0ObjectRoute::ClosedWidth
        | OwnO0ObjectRoute::ClosedEmptyUnit
        | OwnO0ObjectRoute::ClosedScalarDirect
        | OwnO0ObjectRoute::ClosedWideDirect
        | OwnO0ObjectRoute::ClosedWideDirectStack8
        | OwnO0ObjectRoute::ClosedWideDirectStack32 => {
            rable_mir::freestanding_entry(proof.program(), entry)?
        }
        OwnO0ObjectRoute::CheckedScalar => {
            rable_mir::freestanding_scalar_entry(proof.program(), entry)?
        }
    };
    proof
        .program()
        .functions
        .iter()
        .position(|f| std::ptr::eq(f, source))
        .ok_or_else(|| "selected source not in original proof".into())
}
impl OwnO0ObjectArtifact<'_> {
    pub fn route(&self) -> OwnO0ObjectRoute {
        match self.candidate {
            Candidate::Closed(..) => OwnO0ObjectRoute::ClosedScalar,
            Candidate::ClosedWidth(..) => OwnO0ObjectRoute::ClosedWidth,
            Candidate::ClosedEmptyUnit(..) => OwnO0ObjectRoute::ClosedEmptyUnit,
            Candidate::Direct(..) => OwnO0ObjectRoute::ClosedScalarDirect,
            Candidate::WideDirect(ref c, _) => match c.transport() {
                ScalarTransport::Register6 => OwnO0ObjectRoute::ClosedWideDirect,
                ScalarTransport::Stack8 => OwnO0ObjectRoute::ClosedWideDirectStack8,
                ScalarTransport::Stack32 => OwnO0ObjectRoute::ClosedWideDirectStack32,
            },
            Candidate::Checked(..) => OwnO0ObjectRoute::CheckedScalar,
        }
    }
    /// Exact ET_REL bytes, never the temporary independent model caller ELF.
    pub fn bytes(&self) -> &[u8] {
        match &self.candidate {
            Candidate::Closed(c, _) => c.bytes(),
            Candidate::ClosedWidth(c, _) | Candidate::ClosedEmptyUnit(c, _) => c.bytes(),
            Candidate::Direct(c, _) => c.bytes(),
            Candidate::WideDirect(c, _) => c.bytes(),
            Candidate::Checked(c, _) => c.bytes(),
        }
    }
    pub fn selected_entry(&self) -> &str {
        &self.entry
    }
    pub fn selected_source_id(&self) -> usize {
        self.selected
    }
    /// Modeled raw arguments, empty for every closed route. The checked
    /// `{status,value}` below describes exactly these retained words.
    pub fn modeled_words(&self) -> &[u64] {
        &self.words
    }
    /// Full original return of the closed entry, not Linux's eight-bit exit.
    pub fn closed_return_word(&self) -> Option<u64> {
        match &self.candidate {
            Candidate::Closed(_, o)
            | Candidate::ClosedWidth(_, o)
            | Candidate::ClosedEmptyUnit(_, o) => Some(o.exit_arg),
            Candidate::Direct(_, o) | Candidate::WideDirect(_, o) => Some(o.elf.exit_arg),
            Candidate::Checked(..) => None,
        }
    }
    /// Actual independent direct-call trace for the explicit closed direct
    /// routes. Its ELF field belongs to the data-only model caller.
    pub fn direct_observation(&self) -> Option<&O0MachineObservation> {
        match &self.candidate {
            Candidate::Direct(_, o) | Candidate::WideDirect(_, o) => Some(o),
            _ => None,
        }
    }
    /// Full RAX status and RDX value for the explicitly retained sample.
    /// Status 1 means noncanonical input rejected before the body.
    pub fn checked_observation(&self) -> Option<&ScalarObservation> {
        match &self.candidate {
            Candidate::Checked(_, o) => Some(o),
            _ => None,
        }
    }
    /// The original exact proof instance, selected original function, route
    /// and sample words must still match. No byte-only/detached proof token.
    pub fn check_binding(
        &self,
        proof: &VerifiedProgram,
        route: OwnO0ObjectRoute,
        entry: &str,
        words: &[u64],
    ) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof)
            || route != self.route()
            || self.entry != entry
            || self.words != words
            || selected_id(proof, entry, route).map_err(OwnO0Error::BindingRejected)?
                != self.selected
        {
            return Err(OwnO0Error::BindingRejected(
                "original proof, selected source, object route or modeled words differ".into(),
            ));
        }
        let result = match &self.candidate {
            Candidate::Closed(c, _) => c.check_binding(proof, entry),
            Candidate::ClosedWidth(c, _) => {
                c.check_binding(proof, entry, freestanding_width_unit_object::Kind::Width)
            }
            Candidate::ClosedEmptyUnit(c, _) => c.check_binding(
                proof,
                entry,
                freestanding_width_unit_object::Kind::EmptyUnit,
            ),
            Candidate::Direct(c, _) => c.check_binding(proof, entry),
            Candidate::WideDirect(c, _) => c.check_binding(proof, entry),
            Candidate::Checked(c, _) => c.check_binding(proof, entry),
        };
        result.map_err(OwnO0Error::BindingRejected)
    }
}
/// Compile and independently model the explicitly selected original object
/// route. No external compiler, startup object, filesystem, loader, or
/// process. The default routes and existing publishing APIs are unchanged.
/// A checked request with noncanonical full input words may succeed as a
/// finite *rejection observation*; wrong arity is rejected as a route error.
pub fn compile_experimental_own_o0_object<'proof>(
    proof: &'proof VerifiedProgram,
    route: OwnO0ObjectRoute,
    entry: &str,
    modeled_words: &[u64],
) -> Result<OwnO0ObjectArtifact<'proof>, OwnO0Error> {
    let selected = selected_id(proof, entry, route).map_err(OwnO0Error::RouteRejected)?;
    let source = &proof.program().functions[selected];
    if modeled_words.len() != source.params.len()
        || (route != OwnO0ObjectRoute::CheckedScalar && !modeled_words.is_empty())
    {
        return Err(OwnO0Error::RouteRejected(
            "modeled words differ from exact original ABI arity".into(),
        ));
    }
    let candidate = match route {
        OwnO0ObjectRoute::ClosedScalar => {
            let artifact = freestanding_object::Candidate::build(proof, entry)
                .map_err(OwnO0Error::RouteRejected)?;
            let observed = artifact
                .observe(proof, entry)
                .map_err(OwnO0Error::ModelRejected)?;
            Candidate::Closed(artifact, observed)
        }
        OwnO0ObjectRoute::ClosedWidth | OwnO0ObjectRoute::ClosedEmptyUnit => {
            use freestanding_width_unit_object::Kind;
            let kind = match route {
                OwnO0ObjectRoute::ClosedWidth => Kind::Width,
                OwnO0ObjectRoute::ClosedEmptyUnit => Kind::EmptyUnit,
                _ => {
                    return Err(OwnO0Error::RouteRejected(
                        "explicit closed body route required".into(),
                    ));
                }
            };
            let artifact = freestanding_width_unit_object::Candidate::build(proof, entry, kind)
                .map_err(OwnO0Error::RouteRejected)?;
            let observed = artifact
                .observe(proof, entry, kind)
                .map_err(OwnO0Error::ModelRejected)?;
            match kind {
                Kind::Width => Candidate::ClosedWidth(artifact, observed),
                Kind::EmptyUnit => Candidate::ClosedEmptyUnit(artifact, observed),
            }
        }
        OwnO0ObjectRoute::ClosedScalarDirect => {
            let artifact = freestanding_object::DirectCandidate::build(proof, entry)
                .map_err(OwnO0Error::RouteRejected)?;
            let observed = artifact
                .observe(proof, entry)
                .map_err(OwnO0Error::ModelRejected)?;
            Candidate::Direct(artifact, observed)
        }
        OwnO0ObjectRoute::ClosedWideDirect
        | OwnO0ObjectRoute::ClosedWideDirectStack8
        | OwnO0ObjectRoute::ClosedWideDirectStack32 => {
            let transport = match route {
                OwnO0ObjectRoute::ClosedWideDirect => ScalarTransport::Register6,
                OwnO0ObjectRoute::ClosedWideDirectStack8 => ScalarTransport::Stack8,
                OwnO0ObjectRoute::ClosedWideDirectStack32 => ScalarTransport::Stack32,
                _ => {
                    return Err(OwnO0Error::RouteRejected(
                        "explicit wide direct route required".into(),
                    ));
                }
            };
            let artifact =
                freestanding_wide_direct_object::Candidate::build_mode(proof, entry, transport)
                    .map_err(OwnO0Error::RouteRejected)?;
            let observed = artifact
                .observe(proof, entry)
                .map_err(OwnO0Error::ModelRejected)?;
            Candidate::WideDirect(artifact, observed)
        }
        OwnO0ObjectRoute::CheckedScalar => {
            let artifact = scalar_wide_object::Candidate::build(proof, entry)
                .map_err(OwnO0Error::RouteRejected)?;
            let observed = artifact
                .observe(proof, entry, modeled_words)
                .map_err(OwnO0Error::ModelRejected)?;
            Candidate::Checked(artifact, observed)
        }
    };
    let result = OwnO0ObjectArtifact {
        proof,
        entry: entry.into(),
        selected,
        words: modeled_words.to_vec(),
        candidate,
    };
    result.check_binding(proof, route, entry, modeled_words)?;
    Ok(result)
}

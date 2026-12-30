//! Exact original own scoped caller descriptor from retained source roles,
//! actual ET_REL call sites and loan markers. No fixture equality or producer.
#[cfg(any(test, feature = "own-o0-scoped-original-model"))]
use super::typed_resource_abi::LoanFormal;
use super::{
    asm::typed_resource::Target,
    typed_resource_abi::{Phase, TypedAbi, TypedProfile},
    typed_text_loan_emit::Kind,
    typed_text_loan_reloc::{Candidate, FrameCatalog},
    typed_vector_reloc::{offset, phase, runtime, small},
};
use rable_logic::PreparedScopedLoanMachineLayout;
#[cfg(any(test, feature = "own-o0-scoped-original-model"))]
use rable_logic::PreparedScopedPairMachineLayout;
use rable_mir::owned_sequence::{LoanMode, LocalKind, OwnerFlavor};
use rable_semantics::{
    ComposedTypedAbi, ComposedTypedCallSite, ComposedTypedFixtureFrame, ComposedTypedFixturePlan,
    ComposedTypedMarkerSite, PairMachineCallSite, ScopedMachineAccess, ScopedMachineEdge,
    ScopedMachineHelper, TypedSampleCallSite, TypedSampleCopy, TypedSampleOwner,
};
#[cfg(any(test, feature = "own-o0-scoped-original-model"))]
use rable_semantics::{
    PairMachineAbi, PairMachineEdge, PairMachineFrame, PairMachineHolder, PairMachinePlan,
};

type ResultOf<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("own O0 scoped model: {s}")
}

fn access(mode: LoanMode) -> ScopedMachineAccess {
    match mode {
        LoanMode::Shared => ScopedMachineAccess::Shared,
        LoanMode::Exclusive => ScopedMachineAccess::Exclusive,
    }
}
#[cfg(any(test, feature = "own-o0-scoped-original-model"))]
fn holder(f: LoanFormal) -> ResultOf<PairMachineHolder> {
    Ok(PairMachineHolder {
        local: small(f.local)?,
        shape: small(f.shape)?,
        access: access(f.mode),
    })
}
#[derive(Default)]
struct Captures {
    owners: Vec<TypedSampleOwner>,
    copies: Vec<TypedSampleCopy>,
    markers: Vec<ComposedTypedMarkerSite>,
    edges: Vec<ScopedMachineEdge>,
    primitives: Vec<TypedSampleCallSite>,
    single_calls: Vec<ComposedTypedCallSite>,
    pair_calls: Vec<PairMachineCallSite>,
}
fn captures(candidate: &Candidate<'_, '_>, f: &FrameCatalog) -> ResultOf<Captures> {
    let mut c = Captures::default();
    let abi = candidate.abi();
    let source = abi
        .frame(f.id)
        .ok_or_else(|| err("original frame absent"))?;
    for r in &f.roles {
        match r.source.kind {
            LocalKind::Value(shape) => c.copies.push(TypedSampleCopy {
                local: small(r.local)?,
                slot: r.observer_word(),
                shape: small(shape)?,
                width: small(r.width as usize)?,
            }),
            LocalKind::Owner(owner) if owner.flavor == OwnerFlavor::Vector => {
                c.owners.push(TypedSampleOwner {
                    local: small(r.local)?,
                    slot: r.observer_word(),
                    shape: small(owner.shape)?,
                    stride: small(
                        abi.shape(owner.shape)
                            .ok_or_else(|| err("owner shape absent"))?
                            .layout()
                            .stride() as usize,
                    )?,
                });
            }
            LocalKind::Shared(shape) | LocalKind::Exclusive(shape) => {
                c.owners.push(TypedSampleOwner {
                    local: small(r.local)?,
                    slot: r.observer_word(),
                    shape: small(shape)?,
                    stride: small(
                        abi.shape(shape)
                            .ok_or_else(|| err("holder shape absent"))?
                            .layout()
                            .stride() as usize,
                    )?,
                });
            }
            _ => return Err(err("unexpected scoped source role")),
        }
    }
    for m in &f.markers {
        let s = m.site;
        if usize::from(s.function) != f.id || !source.markers().contains(&s) {
            return Err(err("marker source differs"));
        }
        if matches!(s.phase, Phase::LoanStart | Phase::LoanEnd) {
            c.edges.push(ScopedMachineEdge {
                function: s.function,
                block: s.block,
                op: s.op,
                start: offset(m.start)?,
                end: offset(m.end)?,
                value: s.value,
                begin: s.phase == Phase::LoanStart,
            });
        } else {
            c.markers.push(ComposedTypedMarkerSite {
                start: offset(m.start)?,
                end: offset(m.end)?,
                block: s.block,
                op: s.op,
                phase: phase(s.phase)?,
                value: s.value,
            });
        }
    }
    for r in &f.relocations {
        let a = r.call;
        let block = small(a.block)?;
        let op = small(a.op.ok_or_else(|| err("missing original call operation"))?)?;
        if a.function != f.id {
            return Err(err("call source function differs"));
        }
        match a.target {
            Target::Runtime {
                primitive,
                owner,
                lane,
                ordinal,
            } => {
                let (_, operation) = runtime(primitive)?;
                c.primitives.push(TypedSampleCallSite {
                    offset: offset(a.offset)?,
                    operation,
                    owner: small(owner)?,
                    block,
                    instruction: op,
                    ordinal: small(ordinal)?,
                    lane: lane.map(small).transpose()?,
                });
            }
            Target::LoanCall { callee, bindings } => match (candidate.kind(), bindings) {
                (Kind::SingleLoan, [Some(x), None]) => c.single_calls.push(ComposedTypedCallSite {
                    offset: offset(a.offset)?,
                    block,
                    op,
                    callee: small(callee)?,
                    take: Some(small(x.lender)?),
                    dest: small(x.lender)?,
                }),
                (Kind::PairLoan, [Some(x), Some(y)]) => c.pair_calls.push(PairMachineCallSite {
                    offset: offset(a.offset)?,
                    block,
                    op,
                    callee: small(callee)?,
                    lenders: [small(x.lender)?, small(y.lender)?],
                }),
                _ => return Err(err("source loan packet arity/order differs")),
            },
            _ => return Err(err("non-scoped call in exact object")),
        }
    }
    Ok(c)
}
pub(super) struct SingleDescriptor {
    pub(super) plan: ComposedTypedFixturePlan,
    pub(super) helpers: Vec<ScopedMachineHelper>,
    pub(super) edges: Vec<ScopedMachineEdge>,
}
pub(super) fn single(
    candidate: &Candidate<'_, '_>,
    plan: &PreparedScopedLoanMachineLayout<'_>,
) -> ResultOf<SingleDescriptor> {
    candidate.check(candidate.abi())?;
    if !matches!(candidate.abi().profile(), TypedProfile::Loan(p) if std::ptr::eq(p,plan)) {
        return Err(err("exact single sealed profile differs"));
    }
    let mut frames = Vec::new();
    let mut helpers = Vec::new();
    let mut edges = Vec::new();
    for f in candidate.frames() {
        let c = captures(candidate, f)?;
        let function = small(f.id)?;
        let abi = match &f.source_abi {
            TypedAbi::EntryU8 => ComposedTypedAbi::EntryU8,
            TypedAbi::LoanTokens(formals) => {
                let [h] = formals.as_slice() else {
                    return Err(err("single formal extent differs"));
                };
                let holder = small(h.local)?;
                let shape = small(h.shape)?;
                helpers.push(ScopedMachineHelper {
                    function,
                    holder,
                    shape,
                    access: access(h.mode),
                });
                // Compatibility descriptor only. Actual object retains the
                // distinct hidden loan result wire; no source owner conversion.
                ComposedTypedAbi::TakeReturnOwner {
                    shape,
                    param: holder,
                    return_local: holder,
                }
            }
            _ => return Err(err("non-single ABI")),
        };
        if !c.pair_calls.is_empty() {
            return Err(err("pair call in single profile"));
        }
        edges.extend(c.edges);
        frames.push(ComposedTypedFixtureFrame {
            function,
            frame_size: f.frame_size,
            slot_offset: f.slot_offset,
            slot_words: f.slot_words,
            marker_slot: f.marker_slot,
            owners: c.owners,
            copies: c.copies,
            markers: c.markers,
            primitives: c.primitives,
            calls: c.single_calls,
            abi,
        });
    }
    Ok(SingleDescriptor {
        plan: ComposedTypedFixturePlan {
            entry: plan.entry(),
            frames,
            shapes: candidate.shapes().to_vec(),
            max_growth_responses: small(plan.max_growth_responses())?,
            event_bound: plan.event_bound(),
            max_depth: plan.max_depth(),
            max_activations: plan.max_activations(),
        },
        helpers,
        edges,
    })
}
#[cfg(any(test, feature = "own-o0-scoped-original-model"))]
pub(super) fn pair(
    candidate: &Candidate<'_, '_>,
    plan: &PreparedScopedPairMachineLayout<'_>,
) -> ResultOf<PairMachinePlan> {
    candidate.check(candidate.abi())?;
    if !matches!(candidate.abi().profile(), TypedProfile::Pair(p) if std::ptr::eq(p,plan)) {
        return Err(err("exact pair sealed profile differs"));
    }
    let mut frames = Vec::new();
    for f in candidate.frames() {
        let c = captures(candidate, f)?;
        let abi = match &f.source_abi {
            TypedAbi::EntryU8 => PairMachineAbi::EntryU8,
            TypedAbi::LoanTokens(formals) => {
                let [x, y] = formals.as_slice() else {
                    return Err(err("pair formal extent differs"));
                };
                PairMachineAbi::UnitPair([holder(*x)?, holder(*y)?])
            }
            _ => return Err(err("non-pair ABI")),
        };
        if !c.single_calls.is_empty() {
            return Err(err("single call in pair profile"));
        }
        let edges = c
            .edges
            .into_iter()
            .map(|e| PairMachineEdge {
                start: e.start,
                end: e.end,
                value: e.value,
                block: e.block,
                op: e.op,
                begin: e.begin,
            })
            .collect();
        frames.push(PairMachineFrame {
            function: small(f.id)?,
            frame_size: f.frame_size,
            slot_offset: f.slot_offset,
            slot_words: f.slot_words,
            marker_slot: f.marker_slot,
            owners: c.owners,
            copies: c.copies,
            markers: c.markers,
            edges,
            primitives: c.primitives,
            calls: c.pair_calls,
            abi,
        });
    }
    Ok(PairMachinePlan {
        entry: plan.entry(),
        frames,
        shapes: candidate.shapes().to_vec(),
        max_growth_responses: small(plan.max_growth_responses())?,
        event_bound: plan.event_bound(),
        max_depth: plan.max_depth(),
        max_activations: plan.max_activations(),
    })
}

pub(super) fn exhausted(why: &str) -> bool {
    let expected = "resource fixture allocation schedule exhausted (inconclusive)";
    why == expected
        || why
            .strip_prefix(expected)
            .and_then(|s| s.strip_prefix(" at 0x"))
            .and_then(|s| s.strip_suffix(" (Syscall)"))
            .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
}

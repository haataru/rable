// Separate private/opt-in model-only mixed nominal + nonempty fixed by-value aggregate ABI.
// First envelope: real stack packet 7..13 words, original scalar root,
// no shared/exclusive references, dynamic indices, partial writes or widening
// of any existing local-only nominal, register or Stack32 route.
use super::*;
use crate::o0::ordinary_nominal_source_model::model_experimental_own_o0_nominal_call_source;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum MixedProfile {
    #[cfg(any(
        all(test, feature = "own-o0-nominal-mixed-register-private"),
        feature = "own-o0-nominal-mixed-unified-model"
    ))]
    Register6,
    Stack13,
    #[cfg(any(
        all(test, feature = "own-o0-nominal-mixed-stack32-private"),
        feature = "own-o0-nominal-mixed-unified-model"
    ))]
    Stack32,
}
impl MixedProfile {
    fn cap(self) -> usize {
        match self {
            #[cfg(any(
                all(test, feature = "own-o0-nominal-mixed-register-private"),
                feature = "own-o0-nominal-mixed-unified-model"
            ))]
            Self::Register6 => 6,
            Self::Stack13 => 13,
            #[cfg(any(
                all(test, feature = "own-o0-nominal-mixed-stack32-private"),
                feature = "own-o0-nominal-mixed-unified-model"
            ))]
            Self::Stack32 => 32,
        }
    }
    fn floor(self) -> usize {
        match self {
            #[cfg(any(
                all(test, feature = "own-o0-nominal-mixed-register-private"),
                feature = "own-o0-nominal-mixed-unified-model"
            ))]
            Self::Register6 => 3,
            Self::Stack13 => 7,
            #[cfg(any(
                all(test, feature = "own-o0-nominal-mixed-stack32-private"),
                feature = "own-o0-nominal-mixed-unified-model"
            ))]
            Self::Stack32 => 14,
        }
    }
}
fn signature(f: &Function, profile: MixedProfile) -> Result<usize, String> {
    let width = |t: &Ty| -> Result<usize, String> {
        if matches!(t,Ty::Array(elem,n) if WordKind::from_ty(elem).is_ok() && *n>16) {
            return Err(err("mixed by-value scalar array outside original ABI"));
        }
        Ok(LocalMode::CopyLocals.shape(t)?.words)
    };
    width(&f.ret)?;
    let mut total = usize::from(matches!(
        f.ret,
        Ty::Sum { .. } | Ty::Array(..) | Ty::Record { .. }
    ));
    let mut formals = BTreeSet::new();
    for &p in &f.params {
        let local = f
            .locals
            .get(p)
            .ok_or_else(|| err("mixed by-value original formal absent"))?;
        if local.mutable || !formals.insert(p) {
            return Err(err("mixed by-value original formal mode/identity"));
        }
        total = total
            .checked_add(width(&local.ty)?)
            .filter(|n| *n <= profile.cap())
            .ok_or_else(|| {
                err(match profile {
                    #[cfg(any(
                        all(test, feature = "own-o0-nominal-mixed-register-private"),
                        feature = "own-o0-nominal-mixed-unified-model"
                    ))]
                    MixedProfile::Register6 => "mixed by-value original Register6 width exceeded",
                    MixedProfile::Stack13 => "mixed by-value original Stack13 width exceeded",
                    #[cfg(any(
                        all(test, feature = "own-o0-nominal-mixed-stack32-private"),
                        feature = "own-o0-nominal-mixed-unified-model"
                    ))]
                    MixedProfile::Stack32 => "mixed by-value original Stack32 width exceeded",
                })
            })?;
    }
    #[cfg(test)]
    if total != crate::signature_words(f)? {
        return Err(err("mixed by-value source/legacy signature width differs"));
    }
    Ok(total)
}

// The normal route deliberately admits a conservative source-only subset.
// Verified MIR establishes types, original nominal layout and proof safety;
// this scan adds the original ordinary native admission exclusions, even in
// contracts, omitted checks, dead blocks and unexecuted stored functions.
// No legacy module is needed by normal (own-only or dual) builds.
fn source_policy(proof: &VerifiedProgram) -> Result<(), String> {
    let program = proof.program();
    if !(2..=64).contains(&program.functions.len()) {
        return Err(err("mixed by-value stored graph bound"));
    }
    let names = program
        .functions
        .iter()
        .map(|f| f.name.as_str())
        .collect::<BTreeSet<_>>();
    if names.len() != program.functions.len() {
        return Err(err("mixed by-value duplicate original name"));
    }
    let mut budget = 100_000usize;
    let mut layouts = BTreeMap::<&str, &Ty>::new();
    fn register<'a>(
        t: &'a Ty,
        names: &BTreeSet<&str>,
        layouts: &mut BTreeMap<&'a str, &'a Ty>,
        budget: &mut usize,
    ) -> Result<(), String> {
        let shape = LocalMode::CopyLocals.shape(t)?;
        let weight = match t {
            Ty::Record { .. } => {
                let layout = t
                    .record_layout()
                    .ok_or_else(|| err("mixed by-value original record layout"))?;
                1 + layout.words * (layout.depth + 1) * (1 + 2 * rable_mir::MAX_RECORD_FIELDS)
            }
            Ty::Sum { .. } => 2 + rable_mir::MAX_SUM_WORDS,
            _ => 1 + shape.words,
        };
        *budget = budget
            .checked_sub(weight)
            .ok_or_else(|| err("mixed by-value source layout budget"))?;
        match t {
            Ty::Record { name, .. } | Ty::Enum { name, .. } | Ty::Sum { name, .. } => {
                if names.contains(name.as_str())
                    || layouts.get(name.as_str()).is_some_and(|old| *old != t)
                {
                    return Err(err(
                        "mixed by-value conflicting original nominal declaration",
                    ));
                }
                if layouts.insert(name, t).is_some() {
                    return Ok(());
                }
                if layouts.len() > 1024 {
                    return Err(err("mixed by-value original nominal declaration bound"));
                }
                if let Ty::Record { fields, .. } = t {
                    for (_, field) in fields {
                        register(field, names, layouts, budget)?;
                    }
                }
            }
            Ty::Array(element, _) => register(element, names, layouts, budget)?,
            _ => {}
        }
        Ok(())
    }
    fn inspect<'a>(
        root: &'a Expr,
        names: &BTreeSet<&str>,
        layouts: &mut BTreeMap<&'a str, &'a Ty>,
        budget: &mut usize,
    ) -> Result<(), String> {
        let mut todo = vec![root];
        while let Some(e) = todo.pop() {
            register(&e.ty, names, layouts, budget)?;
            match &e.kind {
                ExprKind::ValueEq(..) => {
                    return Err(err(
                        "owned value equality is proof-only; native admission is not implemented",
                    ));
                }
                ExprKind::Binary(_, a, b)
                    if is_copy_aggregate(&a.ty) || is_copy_aggregate(&b.ty) =>
                {
                    return Err(err("native whole-record operators are not supported"));
                }
                ExprKind::Binary(op, a, b) => {
                    let nominal = |t: &Ty| matches!(t, Ty::Enum { .. } | Ty::Sum { .. });
                    if (nominal(&a.ty) || nominal(&b.ty))
                        && (a.ty != b.ty
                            || e.ty != Ty::Bool
                            || !matches!(op, BinOp::Eq | BinOp::Ne))
                    {
                        return Err(err("mixed by-value invalid original nominal operator"));
                    }
                    todo.extend([a.as_ref(), b.as_ref()]);
                }
                ExprKind::Index(base, index) => {
                    if !matches!(&base.ty, Ty::Array(t,_) if t.as_ref()==&e.ty)
                        || !matches!(index.ty, Ty::I64 | Ty::U64)
                    {
                        return Err(err("mixed by-value original index shape"));
                    }
                    todo.extend([base.as_ref(), index.as_ref()]);
                }
                ExprKind::Int(_)
                | ExprKind::Bool(_)
                | ExprKind::Local(_)
                | ExprKind::Old(_)
                | ExprKind::Result
                | ExprKind::EnumVariant(_) => {}
                ExprKind::Unary(_, x)
                | ExprKind::Cast(x)
                | ExprKind::Len(x)
                | ExprKind::Field(x, _)
                | ExprKind::SumTag(x)
                | ExprKind::SumField { base: x, .. } => todo.push(x),
                ExprKind::Record(values)
                | ExprKind::Array(values)
                | ExprKind::SumVariant { fields: values, .. } => todo.extend(values.iter()),
                ExprKind::Fits { ty, value } => {
                    register(ty, names, layouts, budget)?;
                    todo.push(value);
                }
                ExprKind::Unit
                | ExprKind::Borrow { .. }
                | ExprKind::BorrowSlice { .. }
                | ExprKind::BorrowSharedSubslice { .. }
                | ExprKind::BorrowExclusiveSubslice { .. }
                | ExprKind::Deref(..)
                | ExprKind::SliceIndex { .. }
                | ExprKind::Quantifier { .. } => {
                    return Err(err(
                        "mixed by-value unsupported reference/specification shape",
                    ));
                }
            }
        }
        Ok(())
    }
    for f in &program.functions {
        if !f.verified || !f.total || f.locals.len() > 256 || f.blocks.len() > 256 {
            return Err(err("mixed by-value original verified total source extent"));
        }
        for e in f.requires.iter().chain(&f.ensures) {
            inspect(e, &names, &mut layouts, &mut budget)?;
        }
        for block in &f.blocks {
            if block.statements.len() > 4096 {
                return Err(err("mixed by-value source block extent"));
            }
            for e in block.invariants.iter().chain(&block.decreases) {
                inspect(e, &names, &mut layouts, &mut budget)?;
            }
            for stmt in &block.statements {
                match stmt {
                    Statement::Call { dest, args, .. } => {
                        if f.params.contains(dest) {
                            return Err(err("mixed by-value assignment to native formal"));
                        }
                        for e in args {
                            inspect(e, &names, &mut layouts, &mut budget)?;
                        }
                    }
                    Statement::Assign {
                        place: Place::Local(dest),
                        value,
                    } => {
                        if f.params.contains(dest) {
                            return Err(err("mixed by-value assignment to native formal"));
                        }
                        inspect(value, &names, &mut layouts, &mut budget)?;
                    }
                    Statement::Assign { .. } => {
                        return Err(err("mixed by-value partial or reference write excluded"));
                    }
                    Statement::Check {
                        kind, predicate, ..
                    } => {
                        if predicate.ty != Ty::Bool
                            || (*kind == rable_mir::CheckKind::Shift
                                && !matches!(&predicate.kind,ExprKind::Binary(BinOp::Lt,count,width) if count.ty==Ty::U64 && width.ty==Ty::U64 && matches!(width.kind,ExprKind::Int(8|16|32|64))))
                        {
                            return Err(err("mixed by-value original check shape"));
                        }
                        inspect(predicate, &names, &mut layouts, &mut budget)?;
                    }
                }
            }
            match &block.terminator {
                Terminator::Branch { condition, .. } => {
                    inspect(condition, &names, &mut layouts, &mut budget)?
                }
                Terminator::Return(e) => inspect(e, &names, &mut layouts, &mut budget)?,
                Terminator::Goto(..) | Terminator::Unreachable => {}
            }
        }
    }
    for f in &program.functions {
        for t in f
            .locals
            .iter()
            .map(|l| &l.ty)
            .chain(std::iter::once(&f.ret))
        {
            register(t, &names, &mut layouts, &mut budget)?;
        }
    }
    Ok(())
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct Selected {
    profile: MixedProfile,
    widths: Vec<usize>,
    live: Vec<(usize, usize, usize, usize, usize)>,
}
fn select(proof: &VerifiedProgram) -> Result<Selected, String> {
    select_in(proof, MixedProfile::Stack13)
}
#[cfg(any(
    all(test, feature = "own-o0-nominal-mixed-register-private"),
    feature = "own-o0-nominal-mixed-unified-model"
))]
fn select_register(proof: &VerifiedProgram) -> Result<Selected, String> {
    select_in(proof, MixedProfile::Register6)
}
#[cfg(any(
    all(test, feature = "own-o0-nominal-mixed-stack32-private"),
    feature = "own-o0-nominal-mixed-unified-model"
))]
fn select_wide(proof: &VerifiedProgram) -> Result<Selected, String> {
    select_in(proof, MixedProfile::Stack32)
}
fn select_in(proof: &VerifiedProgram, profile: MixedProfile) -> Result<Selected, String> {
    select_checked(proof, profile, source_widths(proof, profile)?)
}
fn source_widths(proof: &VerifiedProgram, profile: MixedProfile) -> Result<Vec<usize>, String> {
    source_policy(proof)?;
    // Independent legacy cross-check is test evidence, never runtime routing.
    #[cfg(test)]
    crate::graph(proof.program())?;
    let widths = proof
        .program()
        .functions
        .iter()
        .map(|f| signature(f, profile))
        .collect::<Result<Vec<_>, _>>()?;
    for f in &proof.program().functions {
        for local in &f.locals {
            LocalMode::CopyLocals.shape(&local.ty)?;
        }
    }
    Ok(widths)
}
#[cfg(feature = "own-o0-nominal-mixed-unified-model")]
fn select_unified(proof: &VerifiedProgram) -> Result<Selected, String> {
    // Measure every stored source signature within the maximum supported
    // envelope, then select exactly one tier. There is no emitter probing,
    // rejection-based retry or fallback; live source must justify that tier.
    let widths = source_widths(proof, MixedProfile::Stack32)?;
    let profile = match widths.iter().copied().max() {
        Some(3..=6) => MixedProfile::Register6,
        Some(7..=13) => MixedProfile::Stack13,
        Some(14..=32) => MixedProfile::Stack32,
        _ => return Err(err("unified mixed original packet width outside 3..32")),
    };
    select_checked(proof, profile, widths)
}
fn select_checked(
    proof: &VerifiedProgram,
    profile: MixedProfile,
    widths: Vec<usize>,
) -> Result<Selected, String> {
    let source =
        model_experimental_own_o0_nominal_call_source(proof).map_err(|why| format!("{why:?}"))?;
    let mut live = vec![];
    for call in source.calls() {
        let words = usize::from(matches!(
            call.result.ty,
            Ty::Sum { .. } | Ty::Array(..) | Ty::Record { .. }
        )) + call
            .arguments
            .iter()
            .map(|arg| arg.words.len())
            .sum::<usize>();
        if widths.get(call.callee) != Some(&words) {
            return Err(err("mixed by-value source call width differs"));
        }
        let nominal = call
            .arguments
            .iter()
            .any(|a| matches!(a.ty, Ty::Enum { .. } | Ty::Sum { .. }));
        let copy = call.arguments.iter().any(|a| is_copy_aggregate(&a.ty));
        if nominal
            && copy
            && is_copy_aggregate(&call.result.ty)
            && (profile.floor()..=profile.cap()).contains(&words)
        {
            // Exact executed original call site and width; not a dead larger
            // declaration or a different scalar-only wide packet.
            live.push((call.caller, call.callee, call.block, call.statement, words));
        }
    }
    if live.is_empty() || live.iter().map(|s| s.4).max() != widths.iter().copied().max() {
        return Err(err(match profile {
            #[cfg(any(
                all(test, feature = "own-o0-nominal-mixed-register-private"),
                feature = "own-o0-nominal-mixed-unified-model"
            ))]
            MixedProfile::Register6 => {
                "mixed by-value requires live mixed aggregate-return Register6 call"
            }
            MixedProfile::Stack13 => {
                "mixed by-value requires live mixed aggregate-return Stack13 call"
            }
            #[cfg(any(
                all(test, feature = "own-o0-nominal-mixed-stack32-private"),
                feature = "own-o0-nominal-mixed-unified-model"
            ))]
            MixedProfile::Stack32 => {
                "mixed by-value requires live mixed aggregate-return Stack32 call"
            }
        }));
    }
    Ok(Selected {
        profile,
        widths,
        live,
    })
}
// Check the selected source's exact physical ingress, all stored call packets,
// and independent mixed facts before emitting any body and on retained replay.
pub(super) fn validate(
    catalog: &NominalCatalog<'_>,
    proof: &VerifiedProgram,
) -> Result<(), String> {
    validate_selection(catalog, proof, select(proof)?)
}
#[cfg(any(
    all(test, feature = "own-o0-nominal-mixed-stack32-private"),
    feature = "own-o0-nominal-mixed-unified-model"
))]
pub(in crate::o0) fn validate_wide(
    catalog: &NominalCatalog<'_>,
    proof: &VerifiedProgram,
) -> Result<(), String> {
    validate_selection(catalog, proof, select_wide(proof)?)
}
#[cfg(any(
    all(test, feature = "own-o0-nominal-mixed-register-private"),
    feature = "own-o0-nominal-mixed-unified-model"
))]
pub(super) fn validate_register(
    catalog: &NominalCatalog<'_>,
    proof: &VerifiedProgram,
) -> Result<(), String> {
    validate_selection(catalog, proof, select_register(proof)?)?;
    // This distinct source capability has no positive incoming RBP or
    // outgoing stack slot authority. Recheck every stored packet, even
    // unexecuted ones, and use only original six-register ingress.
    for id in 0..proof.program().functions.len() {
        let ingress = Ingress::from_frame(catalog.frame(id))?;
        if !ingress.stack_ordinals.is_empty() || ingress.register_ordinals.len() > 6 {
            return Err(err("mixed Register6 original no-stack ingress differs"));
        }
    }
    for site in catalog.sites() {
        let packet =
            Packet::from_site(catalog.frame(site.caller), catalog.frame(site.callee), site)?;
        if packet.wire_words > 6
            || !packet.stack_install.is_empty()
            || packet.transfers.iter().any(|t| t.outgoing.is_some())
        {
            return Err(err("mixed Register6 original no-stack packet differs"));
        }
    }
    Ok(())
}
fn validate_selection(
    catalog: &NominalCatalog<'_>,
    proof: &VerifiedProgram,
    selected: Selected,
) -> Result<(), String> {
    catalog.check(proof)?;
    for (i, f) in proof.program().functions.iter().enumerate() {
        let frame = catalog.frame(i);
        let ingress = Ingress::from_frame(frame)?;
        let width = selected.widths[i];
        if !std::ptr::eq(f, frame.source())
            || !ingress
                .register_ordinals
                .iter()
                .copied()
                .eq(0..width.min(6))
            || !ingress.stack_ordinals.iter().copied().eq(6..width)
        {
            return Err(err("mixed by-value original ingress/width differs"));
        }
    }
    for s in catalog.sites() {
        let caller = catalog.frame(s.caller);
        let callee = catalog.frame(s.callee);
        let packet = Packet::from_site(caller, callee, s)?;
        let original = &caller.source().blocks[s.block].statements[s.statement];
        if !std::ptr::eq(packet.source, original)
            || packet.wire_words != selected.widths[s.callee]
            || !packet
                .register_install
                .iter()
                .copied()
                .eq(0..packet.wire_words.min(6))
            || !packet
                .stack_install
                .iter()
                .copied()
                .eq(6..packet.wire_words)
        {
            return Err(err("mixed by-value original caller/packet differs"));
        }
    }
    for (caller, callee, block, statement, words) in selected.live {
        let s = catalog
            .sites()
            .iter()
            .find(|s| {
                (s.caller, s.callee, s.block, s.statement) == (caller, callee, block, statement)
            })
            .ok_or_else(|| err("mixed by-value original live site absent"))?;
        if s.wire_words != words
            || !matches!(&s.result,SiteResult::Hidden(h) if is_copy_aggregate(h.shape.ty()))
        {
            return Err(err(
                "mixed by-value original hidden aggregate result differs",
            ));
        }
    }
    Ok(())
}
struct Mixed<'p> {
    candidate: Candidate<'p>,
    selection: Selected,
    seal: Vec<u8>,
}
impl<'p> Mixed<'p> {
    #[cfg(all(test, feature = "own-o0-nominal-mixed-byvalue-private"))]
    fn capture(proof: &'p VerifiedProgram) -> Result<Self, String> {
        Self::capture_observed(proof).map(|(held, _)| held)
    }
    fn capture_observed(
        proof: &'p VerifiedProgram,
    ) -> Result<(Self, rable_semantics::OrdinaryStackCopyObservation), String> {
        let selection = select(proof)?;
        let candidate = Candidate::new_modes_with_boundary(
            proof,
            PacketMode::Narrow,
            LocalMode::CopyLocals,
            CopyBoundary::MixedByValue,
        )?;
        let seal = candidate.image.clone();
        let c = Self {
            candidate,
            selection,
            seal,
        };
        let observed = c.observe(proof)?;
        Ok((c, observed))
    }
    fn observe(
        &self,
        proof: &VerifiedProgram,
    ) -> Result<rable_semantics::OrdinaryStackCopyObservation, String> {
        if self.candidate.image != self.seal || select(proof)? != self.selection {
            return Err(err("mixed by-value retained image/selection differs"));
        }
        let mut plan = self
            .candidate
            .geometry_with_boundary(proof, CopyBoundary::MixedByValue)?;
        let (full, expected, traffic) = required(&self.candidate, &mut plan)?;
        compare(&self.seal, &plan, full, &expected, &traffic)
    }
}

#[cfg(feature = "own-o0-nominal-mixed-byvalue-model")]
use crate::o0::{OwnO0NominalCallModelReport, experimental::OwnO0Error};

#[cfg(feature = "own-o0-nominal-mixed-byvalue-model")]
fn summary(
    c: &Mixed<'_>,
    observed: &rable_semantics::OrdinaryStackCopyObservation,
) -> OwnO0NominalCallModelReport {
    let source = c.candidate.catalog.source_model();
    OwnO0NominalCallModelReport {
        result: source.source_result().clone(),
        calls: source.calls().to_vec(),
        machine_events: observed.ordinary.events.len(),
        stack_word_events: observed.stack_words.len(),
        hidden_store_events: observed
            .ordinary
            .events
            .iter()
            .filter(|e| matches!(e, Actual::HiddenStore { .. }))
            .count(),
    }
}

/// Model-only mixed original nominal and fixed Copy by-value call, 7-13
/// ABI words including a hidden aggregate return pointer. The original
/// proof and independently checked machine image remain private.
/// No output, executable or generic publication authority.
///
/// ```compile_fail
/// use rable_codegen::{OwnO0MixedNominalByValueModel, OwnO0Route, publish_experimental_own_o0};
/// fn cannot_publish(model: &OwnO0MixedNominalByValueModel<'_>, proof: &rable_logic::VerifiedProgram) {
///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
/// }
/// ```
#[cfg(feature = "own-o0-nominal-mixed-byvalue-model")]
pub struct OwnO0MixedNominalByValueModel<'p> {
    held: Mixed<'p>,
    observed: rable_semantics::OrdinaryStackCopyObservation,
    report: OwnO0NominalCallModelReport,
}
#[cfg(feature = "own-o0-nominal-mixed-byvalue-model")]
impl std::fmt::Debug for OwnO0MixedNominalByValueModel<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0MixedNominalByValueModel")
            .field("report", self.report())
            .finish_non_exhaustive()
    }
}
#[cfg(feature = "own-o0-nominal-mixed-byvalue-model")]
impl OwnO0MixedNominalByValueModel<'_> {
    pub fn report(&self) -> &OwnO0NominalCallModelReport {
        &self.report
    }
    pub fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), OwnO0Error> {
        let fresh = self
            .held
            .observe(proof)
            .map_err(OwnO0Error::BindingRejected)?;
        if fresh != self.observed || summary(&self.held, &fresh) != self.report {
            return Err(OwnO0Error::BindingRejected(err(
                "mixed by-value retained original observation/report differs",
            )));
        }
        Ok(())
    }
}
#[cfg(feature = "own-o0-nominal-mixed-byvalue-model")]
pub fn model_experimental_own_o0_mixed_nominal_byvalue(
    proof: &VerifiedProgram,
) -> Result<OwnO0MixedNominalByValueModel<'_>, OwnO0Error> {
    let (held, observed) = Mixed::capture_observed(proof).map_err(OwnO0Error::RouteRejected)?;
    let report = summary(&held, &observed);
    Ok(OwnO0MixedNominalByValueModel {
        held,
        observed,
        report,
    })
}
#[cfg(all(
    test,
    any(
        feature = "own-o0-nominal-mixed-byvalue-private",
        feature = "own-o0-nominal-mixed-byvalue-model"
    )
))]
const RECORD: &str = r#"
enum M { Empty, Signed(i16), Flag(bool) }
struct Pair { x:i16, peer:i16 }
#[verified] #[total] fn mix(v:M,p0:u64,p:Pair)->Pair ensures{result.x==old(p).x && result.peer==old(p).peer}{return p;}
#[verified] #[total] fn main()->i16 ensures{result==-32768}{
 let m:M=M::Signed(123);let p:Pair=new Pair{x:-32768,peer:77};
 let q:Pair=mix(m,100,p);return q.x;
}
"#;
#[cfg(all(test, feature = "own-o0-nominal-mixed-byvalue-private"))]
const ARRAY: &str = r#"
enum M { Empty, Signed(i16), Flag(bool) }
#[verified] #[total] fn mix(v:M,p0:u64,p1:u64,p2:u64,p3:u64,p4:u64,p5:u64,p6:u64,a:[i16;2])->[i16;2] ensures{result[0]==old(a)[0] && result[1]==old(a)[1]}{return a;}
#[verified] #[total] fn main()->i16 ensures{result==-12345}{
 let m:M=M::Flag(true);let a:[i16;2]=[-12345,88];
 let b:[i16;2]=mix(m,100,101,102,103,104,105,106,a);return b[0];
}
"#;
#[cfg(all(test, feature = "own-o0-nominal-mixed-byvalue-private"))]
#[test]
fn exact_mixed_byvalue_record_and_array_caller_hidden_result_source_cpu_no_launch() {
    for (src, width, full, peer, nominal) in [
        (RECORD, 7, (-32768i64) as u64, 77, [1, 123, 0]),
        (ARRAY, 13, (-12345i64) as u64, 88, [2, 0, 1]),
    ] {
        let p = proof(src);
        let c = Mixed::capture(&p).unwrap();
        let obs = c.observe(&p).unwrap();
        let call = &c.candidate.catalog.source_model().calls()[0];
        assert_eq!(call.arguments[0].words, nominal);
        assert_eq!(call.arguments.last().unwrap().words, [full, peer]);
        assert_eq!(call.result.words, [full, peer]);
        assert!(is_copy_aggregate(&call.result.ty));
        assert_eq!(call.result.ty, call.arguments.last().unwrap().ty);
        assert_eq!(obs.ordinary.elf.exit_arg, full);
        assert_eq!(obs.stack_words.len(), 2 * (width - 6));
        assert_eq!(
            obs.ordinary
                .events
                .iter()
                .filter(|e| matches!(e, Actual::HiddenStore { .. }))
                .count(),
            2
        );
        assert!(
            obs.ordinary
                .events
                .iter()
                .any(|e| matches!(e,Actual::Destination{words,..} if words==&[full,peer]))
        );
        assert_eq!(c.selection.live[0].4, width);
        assert_eq!(c.selection.widths.iter().copied().max(), Some(width));
        // Independent legacy source graph and existing object producer admit
        // these real original signatures. The result is only test evidence.
        let graph = crate::graph(p.program()).unwrap();
        let old = crate::object_for_graph(
            p.program(),
            graph,
            crate::NativeTarget::Linux,
            |name, id| p.check_proved(name, id),
            |name, block| p.block_unreachable(name, block),
        )
        .unwrap();
        assert_eq!(&old[..4], b"\x7fELF");
        assert!(c.observe(&proof(src)).is_err());
        assert!(c.candidate.geometry(&p).is_err());
        assert!(Candidate::new_modes(&p, PacketMode::Narrow, LocalMode::CopyLocals).is_err());
    }
}
#[cfg(all(test, feature = "own-o0-nominal-mixed-byvalue-private"))]
#[test]
fn exact_mixed_byvalue_peer_stack_mutations_same_full_result_and_unsupported_shapes() {
    for (src, width) in [(RECORD, 7), (ARRAY, 13)] {
        let p = proof(src);
        let mut h = Mixed::capture(&p).unwrap();
        let c = &mut h.candidate;
        let mut plan = c
            .geometry_with_boundary(&p, CopyBoundary::MixedByValue)
            .unwrap();
        let (full, expected, traffic) = required(c, &mut plan).unwrap();
        compare(&c.image, &plan, full, &expected, &traffic).unwrap();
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
        let at = range.start + call.opcode - 42 - 14 * (width - ordinal);
        let original = f.staging(ordinal).unwrap().displacement();
        let replacement = f.staging(ordinal - 1).unwrap().displacement();
        let mut raw = c.text.bytes.clone();
        assert_eq!(&raw[at..at + 3], &[0x48, 0x8b, 0x85]);
        assert_eq!(&raw[at + 3..at + 7], &original.to_le_bytes());
        raw[at + 3..at + 7].copy_from_slice(&replacement.to_le_bytes());
        c.text = Text::new(raw, 0).unwrap();
        c.image = image(&c.text).unwrap();
        h.seal = c.image.clone();
        assert_eq!(
            rable_semantics::model_linux_elf(&h.seal, FUEL)
                .unwrap()
                .exit_arg,
            full
        );
        assert!(
            c.geometry_with_boundary(&p, CopyBoundary::MixedByValue)
                .is_ok()
        );
        assert!(compare(&h.seal, &plan, full, &expected, &traffic).is_err());
        assert!(h.observe(&p).is_err());
    }
    // Real original proved out-of-scope sources, no attempt to widen local
    // access or fabricate a reference as a Copy word.
    let empty = RECORD.replace(
        "let m:M=M::Signed(123);",
        "let empty:[i16;0]=[];let m:M=M::Signed(123);",
    );
    assert!(Mixed::capture(&proof(&empty)).is_err());
    let partial = RECORD.replace(
        "let p:Pair=new Pair{x:-32768,peer:77};",
        "let mut p:Pair=new Pair{x:-32768,peer:77};p.peer=78;",
    );
    assert!(Mixed::capture(&proof(&partial)).is_err());
    let dynamic = ARRAY.replace("return b[0];", "let i:u64=0;return b[i];");
    assert!(Mixed::capture(&proof(&dynamic)).is_err());
    let borrowed=ARRAY.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn read(a:&[i16;2])->i16 ensures{result==old(*a)[0]}{return (*a)[0];} #[verified] #[total] fn main()").replace("return b[0];","return read(&b);");
    assert!(Mixed::capture(&proof(&borrowed)).is_err());
    let owned_equality = RECORD.replace(
        "ensures{result.x==old(p).x && result.peer==old(p).peer}",
        "ensures{result==old(p)}",
    );
    let p = proof(&owned_equality);
    assert!(crate::graph(p.program()).is_err());
    assert!(
        Mixed::capture(&p)
            .err()
            .unwrap()
            .contains("owned value equality is proof-only")
    );
    let array_equality = ARRAY.replace(
        "ensures{result[0]==old(a)[0] && result[1]==old(a)[1]}",
        "ensures{result==old(a)}",
    );
    let diagnostics = rable_mir::lower(&rable_syntax::parse(&array_equality).unwrap()).unwrap_err();
    assert!(diagnostics.iter().any(|d| {
        d.message
            .contains("Eq cannot compare or compute values of type Array")
    }));
    assert!(Mixed::capture(&proof(SOURCE)).is_err());
    // The identical live mixed packet without a true stack lane is outside
    // this first private envelope, not rerouted to the old register model.
    let register = RECORD
        .replace(",p0:u64,p:Pair", ",p:Pair")
        .replace("mix(m,100,p)", "mix(m,p)");
    assert!(Mixed::capture(&proof(&register)).is_err());
}

#[cfg(all(test, feature = "own-o0-nominal-mixed-byvalue-model"))]
#[test]
fn exact_normal_mixed_held_replay_rejects_report_seal_and_paired_peer_mutation() {
    let p = proof(RECORD);
    let mut model = model_experimental_own_o0_mixed_nominal_byvalue(&p).unwrap();
    model.check_binding(&p).unwrap();
    let old_report = model.report.clone();
    model.report.calls[0].result.words[1] += 1;
    assert!(matches!(
        model.check_binding(&p),
        Err(OwnO0Error::BindingRejected(_))
    ));
    model.report = old_report;
    model.held.seal[0] ^= 1;
    assert!(matches!(
        model.check_binding(&p),
        Err(OwnO0Error::BindingRejected(_))
    ));
    model.held.seal[0] ^= 1;
    let c = &mut model.held.candidate;
    let site = c
        .catalog
        .sites()
        .iter()
        .find(|s| s.wire_words == 7)
        .unwrap();
    let call = &c.frames[site.caller].calls[&(site.block, site.statement)];
    let range = c
        .ranges
        .iter()
        .find(|r| r.function.index() == site.caller)
        .unwrap();
    let f = c.catalog.frame(site.caller);
    let at = range.start + call.opcode - 42 - 14;
    let mut raw = c.text.bytes.clone();
    assert_eq!(&raw[at..at + 3], &[0x48, 0x8b, 0x85]);
    assert_eq!(
        &raw[at + 3..at + 7],
        &f.staging(6).unwrap().displacement().to_le_bytes()
    );
    raw[at + 3..at + 7].copy_from_slice(&f.staging(5).unwrap().displacement().to_le_bytes());
    c.text = Text::new(raw, 0).unwrap();
    c.image = image(&c.text).unwrap();
    model.held.seal = c.image.clone();
    assert_eq!(
        rable_semantics::model_linux_elf(&model.held.seal, FUEL)
            .unwrap()
            .exit_arg,
        (-32768i64) as u64
    );
    assert!(
        c.geometry_with_boundary(&p, CopyBoundary::MixedByValue)
            .is_ok()
    );
    assert!(matches!(
        model.check_binding(&p),
        Err(OwnO0Error::BindingRejected(_))
    ));
}

#[cfg(all(test, feature = "own-o0-nominal-mixed-byvalue-model"))]
#[test]
fn exact_independent_mixed_policy_rejects_nested_value_eq_before_legacy_reference() {
    let invalid = RECORD.replace(
        "result.x==old(p).x && result.peer==old(p).peer",
        "result.x==old(p).x && (true && result==old(p))",
    );
    let p = proof(&invalid);
    assert!(
        source_policy(&p)
            .unwrap_err()
            .contains("owned value equality is proof-only")
    );
    assert!(crate::graph(p.program()).is_err());
    let dead=RECORD.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn unused(a:Pair)->Pair ensures{true && result==old(a)}{return a;} #[verified] #[total] fn main()");
    let p = proof(&dead);
    assert!(
        source_policy(&p)
            .unwrap_err()
            .contains("owned value equality is proof-only")
    );
    assert!(crate::graph(p.program()).is_err());
}

#[cfg(feature = "own-o0-nominal-mixed-unified-model")]
mod unified_mixed {
    include!("nominal_mixed_unified.rs");
}
#[cfg(feature = "own-o0-nominal-mixed-unified-model")]
pub use unified_mixed::{
    MixedNominalByValueRoute, OwnO0UnifiedMixedByValueModel, OwnO0UnifiedMixedByValueModelReport,
    model_experimental_own_o0_unified_mixed_byvalue,
};
#[cfg(feature = "own-o0-nominal-mixed-build-admission-model")]
pub use unified_mixed::{
    OwnO0MixedBuildAdmissionModel, OwnO0MixedBuildAdmissionReport,
    model_experimental_own_o0_mixed_build_admission,
};

#[cfg(all(test, feature = "own-o0-nominal-mixed-stack32-private"))]
mod wide_tests {
    use super::*;
    // Independent private wide envelope; held candidate cannot be consumed
    // by the old narrow opaque API, old direct/Copy-local ABI, or any public
    // artifact authority. No reemit/link in observation.
    struct HeldWide<'p> {
        candidate: Candidate<'p>,
        selection: Selected,
        seal: Vec<u8>,
    }
    impl<'p> HeldWide<'p> {
        fn capture(proof: &'p VerifiedProgram) -> Result<Self, String> {
            let selection = select_wide(proof)?;
            let candidate = Candidate::new_modes_with_boundary(
                proof,
                PacketMode::Wide,
                LocalMode::CopyLocals,
                CopyBoundary::MixedByValueWide,
            )?;
            let seal = candidate.image.clone();
            let held = Self {
                candidate,
                selection,
                seal,
            };
            held.observe(proof)?;
            Ok(held)
        }
        fn observe(
            &self,
            proof: &VerifiedProgram,
        ) -> Result<rable_semantics::OrdinaryStackCopyObservation, String> {
            if self.candidate.image != self.seal || select_wide(proof)? != self.selection {
                return Err(err("mixed Stack32 retained image/selection differs"));
            }
            let mut plan = self
                .candidate
                .geometry_with_boundary(proof, CopyBoundary::MixedByValueWide)?;
            let (full, expected, traffic) = required(&self.candidate, &mut plan)?;
            compare(&self.seal, &plan, full, &expected, &traffic)
        }
    }

    fn source(width: usize, array: bool, peer: i16) -> String {
        let formals = (0..width - 6)
            .map(|i| format!(",w{i}:u64"))
            .collect::<String>();
        let args = (0..width - 6)
            .map(|i| format!(",{}", 22 + i))
            .collect::<String>();
        let (decl, ty, val, contract, project) = if array {
            (
                "",
                "[i16;2]",
                format!("[-1234,{peer}]"),
                "result[0]==old(p)[0] && result[1]==old(p)[1]",
                "q[0]",
            )
        } else {
            (
                "struct WidePair{a:i16,b:i16}",
                "WidePair",
                format!("new WidePair{{a:-1234,b:{peer}}}"),
                "result.a==old(p).a && result.b==old(p).b",
                "q.a",
            )
        };
        format!(
            r#"
enum Choice {{Missing,Value(i16),Present(bool)}}
{decl}
#[verified] #[total] fn transport(v:Choice{formals},p:{ty})->{ty} ensures{{{contract}}}{{return p;}}
#[verified] #[total] fn main()->i16 ensures{{result==-1234}}{{
 let v:Choice=Choice::Present(true);let p:{ty}={val};let q:{ty}=transport(v{args},p);return {project};
}}
"#
        )
    }
    #[test]
    fn exact_original_mixed_stack32_four_record_array_boundaries_and_full_cpu() {
        for (width, array) in [(14, false), (14, true), (32, false), (32, true)] {
            let src = source(width, array, 57);
            let p = proof(&src);
            let c = HeldWide::capture(&p).unwrap();
            let obs = c.observe(&p).unwrap();
            let call = &c.candidate.catalog.source_model().calls()[0];
            let full = (-1234i64) as u64;
            assert_eq!(call.arguments[0].words, [2, 0, 1]);
            assert_eq!(call.arguments.last().unwrap().words, [full, 57]);
            assert_eq!(call.result.words, [full, 57]);
            assert_eq!(call.result.ty, call.arguments.last().unwrap().ty);
            assert!(is_copy_aggregate(&call.result.ty));
            assert_eq!(obs.ordinary.elf.exit_arg, full);
            assert_eq!(obs.stack_words.len(), 2 * (width - 6));
            assert_eq!(
                obs.ordinary
                    .events
                    .iter()
                    .filter(|e| matches!(e, Actual::HiddenStore { .. }))
                    .count(),
                2
            );
            assert!(
                obs.ordinary
                    .events
                    .iter()
                    .any(|e| matches!(e,Actual::Destination{words,..} if words==&[full,57]))
            );
            assert_eq!(c.selection.profile, MixedProfile::Stack32);
            assert_eq!(c.selection.live[0].4, width);
            assert_eq!(c.selection.widths.iter().copied().max(), Some(width));
            // Test-only original backend/source admission: actual ET_REL
            // independently accepted; no generated output is executed.
            let graph = crate::graph(p.program()).unwrap();
            let old = crate::object_for_graph(
                p.program(),
                graph,
                crate::NativeTarget::Linux,
                |name, id| p.check_proved(name, id),
                |name, b| p.block_unreachable(name, b),
            )
            .unwrap();
            assert_eq!(&old[..4], b"\x7fELF");
            assert!(c.observe(&proof(&src)).is_err());
            assert!(c.candidate.geometry(&p).is_err());
            assert!(
                c.candidate
                    .geometry_with_boundary(&p, CopyBoundary::MixedByValue)
                    .is_err()
            );
            assert!(Mixed::capture(&p).is_err());
            assert!(Candidate::new_modes(&p, PacketMode::Wide, LocalMode::CopyLocals).is_err());
            let alt = proof(&source(width, array, 58));
            let other = HeldWide::capture(&alt).unwrap();
            assert_eq!(other.observe(&alt).unwrap().ordinary.elf.exit_arg, full);
            assert_ne!(
                other.candidate.catalog.source_model().calls(),
                c.candidate.catalog.source_model().calls()
            );
            assert!(c.observe(&alt).is_err());
        }
    }

    #[test]
    fn exact_original_mixed_stack32_same_result_peer_offset_and_unsupported_shapes() {
        for (width, array) in [(14, false), (32, true)] {
            let p = proof(&source(width, array, 57));
            let mut h = HeldWide::capture(&p).unwrap();
            let c = &mut h.candidate;
            let mut plan = c
                .geometry_with_boundary(&p, CopyBoundary::MixedByValueWide)
                .unwrap();
            let (full, expected, traffic) = required(c, &mut plan).unwrap();
            compare(&c.image, &plan, full, &expected, &traffic).unwrap();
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
            let at = range.start + call.opcode - 42 - 14;
            let mut raw = c.text.bytes.clone();
            assert_eq!(&raw[at..at + 3], &[0x48, 0x8b, 0x85]);
            assert_eq!(
                &raw[at + 3..at + 7],
                &f.staging(ordinal).unwrap().displacement().to_le_bytes()
            );
            raw[at + 3..at + 7]
                .copy_from_slice(&f.staging(ordinal - 1).unwrap().displacement().to_le_bytes());
            c.text = Text::new(raw, 0).unwrap();
            c.image = image(&c.text).unwrap();
            h.seal = c.image.clone();
            assert_eq!(
                rable_semantics::model_linux_elf(&h.seal, FUEL)
                    .unwrap()
                    .exit_arg,
                full
            );
            assert!(
                c.geometry_with_boundary(&p, CopyBoundary::MixedByValueWide)
                    .is_ok()
            );
            assert!(compare(&h.seal, &plan, full, &expected, &traffic).is_err());
            assert!(h.observe(&p).is_err());
        }
        let record = source(14, false, 57);
        let array = source(32, true, 57);
        for src in [
            source(6,false,57),
            source(13,true,57),
            record.replace("let v:Choice=","let empty:[i16;0]=[];let v:Choice="),
            record.replace("let p:WidePair=new WidePair{a:-1234,b:57};", "let mut p:WidePair=new WidePair{a:-1234,b:57};p.b=58;"),
            array.replace("return q[0];","let i:u64=0;return q[i];"),
            array.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn read(a:&[i16;2])->i16 ensures{result==old(*a)[0]}{return (*a)[0];} #[verified] #[total] fn main()").replace("return q[0];","return read(&q);"),
            record.replace("result.a==old(p).a && result.b==old(p).b","result==old(p)"),
        ] {
            let p=proof(&src);
            assert!(HeldWide::capture(&p).is_err(),"{src}");
        }
        let too_large = source(33, true, 57);
        let diagnostics = rable_mir::lower(&rable_syntax::parse(&too_large).unwrap()).unwrap_err();
        assert!(
            diagnostics
                .iter()
                .any(|d| d.message.contains("exceeds 32 flattened ABI words"))
        );
        // Narrow route is still independently usable, and wide is not
        // selected by an unexecuted wide declaration.
        let narrow = source(13, false, 57);
        let p = proof(&narrow);
        assert!(Mixed::capture(&p).is_ok());
        let formals = (0..26).map(|i| format!(",w{i}:u64")).collect::<String>();
        let unused = format!(
            "#[verified] #[total] fn unused(v:Choice{formals},p:WidePair)->WidePair ensures{{result.a==old(p).a && result.b==old(p).b}}{{return p;}} #[verified] #[total] fn main()"
        );
        let dead = narrow.replace("#[verified] #[total] fn main()", &unused);
        let p = proof(&dead);
        assert!(
            select_wide(&p)
                .unwrap_err()
                .contains("requires live mixed aggregate-return")
        );
    }
}

#[cfg(all(test, feature = "own-o0-nominal-mixed-register-private"))]
mod register_mixed_tests {
    use super::*;
    struct HeldRegister<'p> {
        candidate: Candidate<'p>,
        selection: Selected,
        seal: Vec<u8>,
    }
    impl<'p> HeldRegister<'p> {
        fn capture(proof: &'p VerifiedProgram) -> Result<Self, String> {
            let selection = select_register(proof)?;
            let candidate = Candidate::new_modes_with_boundary(
                proof,
                PacketMode::Register,
                LocalMode::CopyLocals,
                CopyBoundary::MixedByValueRegister,
            )?;
            let seal = candidate.image.clone();
            let held = Self {
                candidate,
                selection,
                seal,
            };
            held.observe(proof)?;
            Ok(held)
        }
        fn observe(
            &self,
            proof: &VerifiedProgram,
        ) -> Result<rable_semantics::OrdinaryCopyObservation, String> {
            if self.candidate.image != self.seal || select_register(proof)? != self.selection {
                return Err(err("mixed Register6 retained image/selection differs"));
            }
            let mut plan = self
                .candidate
                .geometry_with_boundary(proof, CopyBoundary::MixedByValueRegister)?;
            let (full, expected, traffic) = required(&self.candidate, &mut plan)?;
            compare_register(&self.seal, &plan, full, &expected, &traffic)
        }
    }

    fn source(width: usize, array: bool, peer: i16) -> String {
        let singleton = width == 3;
        let sum = width >= 6;
        let minimum = if singleton {
            3
        } else if sum {
            6
        } else {
            4
        };
        let formals = (0..width - minimum)
            .map(|i| format!(",w{i}:u64"))
            .collect::<String>();
        let args = (0..width - minimum)
            .map(|i| format!(",{}", 22 + i))
            .collect::<String>();
        let (choice, value) = if sum {
            (
                "enum Choice {Missing,Value(i16),Present(bool)}",
                "Choice::Present(true)",
            )
        } else {
            ("enum Choice {Missing,Present}", "Choice::Present")
        };
        let (decl, ty, val, contract, project) = match (array, singleton) {
            (true, true) => (
                "",
                "[i16;1]",
                "[-1234]".to_owned(),
                "result[0]==old(p)[0]",
                "q[0]",
            ),
            (true, false) => (
                "",
                "[i16;2]",
                format!("[-1234,{peer}]"),
                "result[0]==old(p)[0] && result[1]==old(p)[1]",
                "q[0]",
            ),
            (false, true) => (
                "struct RegisterPair{a:i16}",
                "RegisterPair",
                "new RegisterPair{a:-1234}".to_owned(),
                "result.a==old(p).a",
                "q.a",
            ),
            (false, false) => (
                "struct RegisterPair{a:i16,b:i16}",
                "RegisterPair",
                format!("new RegisterPair{{a:-1234,b:{peer}}}"),
                "result.a==old(p).a && result.b==old(p).b",
                "q.a",
            ),
        };
        format!(
            r#"
{choice}
{decl}
#[verified] #[total] fn transport(v:Choice{formals},p:{ty})->{ty} ensures{{{contract}}}{{return p;}}
#[verified] #[total] fn main()->i16 ensures{{result==-1234}}{{
 let v:Choice={value};let p:{ty}={val};let q:{ty}=transport(v{args},p);return {project};
}}
"#
        )
    }
    #[test]
    fn exact_original_mixed_register_three_to_six_words_record_array_and_full_cpu() {
        for width in 3..=6 {
            for array in [false, true] {
                let src = source(width, array, 57);
                let p = proof(&src);
                let h = HeldRegister::capture(&p).unwrap();
                let obs = h.observe(&p).unwrap();
                let call = &h.candidate.catalog.source_model().calls()[0];
                let full = (-1234i64) as u64;
                let values = if width == 3 {
                    vec![full]
                } else {
                    vec![full, 57]
                };
                let nominal = if width == 6 { vec![2, 0, 1] } else { vec![1] };
                assert_eq!(call.arguments[0].words, nominal);
                assert_eq!(call.arguments.last().unwrap().words, values);
                assert_eq!(call.result.words, values);
                assert_eq!(call.result.ty, call.arguments.last().unwrap().ty);
                assert!(is_copy_aggregate(&call.result.ty));
                assert_eq!(obs.elf.exit_arg, full);
                assert_eq!(
                    obs.events
                        .iter()
                        .filter(|e| matches!(e, Actual::HiddenStore { .. }))
                        .count(),
                    values.len()
                );
                assert!(
                    obs.events
                        .iter()
                        .any(|e| matches!(e,Actual::Destination{words,..} if words==&values))
                );
                assert_eq!(h.selection.profile, MixedProfile::Register6);
                assert_eq!(h.selection.live[0].4, width);
                assert_eq!(h.selection.widths.iter().copied().max(), Some(width));
                let mut plan = h
                    .candidate
                    .geometry_with_boundary(&p, CopyBoundary::MixedByValueRegister)
                    .unwrap();
                let (_, _, traffic) = required(&h.candidate, &mut plan).unwrap();
                assert!(traffic.is_empty());
                assert!(plan.sites.iter().all(|s| s.stage.len() <= 6));
                // Test-only original backend admission, no legacy generation
                // in the actual mixed capability or generated-host execution.
                let graph = crate::graph(p.program()).unwrap();
                let old = crate::object_for_graph(
                    p.program(),
                    graph,
                    crate::NativeTarget::Linux,
                    |name, id| p.check_proved(name, id),
                    |name, b| p.block_unreachable(name, b),
                )
                .unwrap();
                assert_eq!(&old[..4], b"\x7fELF");
                assert!(h.observe(&proof(&src)).is_err());
                assert!(h.candidate.geometry(&p).is_err());
                assert!(
                    h.candidate
                        .geometry_with_boundary(&p, CopyBoundary::MixedByValue)
                        .is_err()
                );
                assert!(Mixed::capture(&p).is_err());
                assert!(
                    Candidate::new_modes(&p, PacketMode::Register, LocalMode::CopyLocals).is_err()
                );
                if width > 3 {
                    let alt = proof(&source(width, array, 58));
                    let changed = HeldRegister::capture(&alt).unwrap();
                    assert_eq!(changed.observe(&alt).unwrap().elf.exit_arg, full);
                    assert_ne!(
                        changed.candidate.catalog.source_model().calls(),
                        h.candidate.catalog.source_model().calls()
                    );
                    assert!(h.observe(&alt).is_err());
                }
            }
        }
    }
    #[test]
    fn exact_mixed_register_same_result_peer_and_distinct_call_target_mutations() {
        for (width, array) in [(4, false), (5, true), (6, false), (6, true)] {
            let p = proof(&source(width, array, 57));
            let mut h = HeldRegister::capture(&p).unwrap();
            let c = &mut h.candidate;
            let mut plan = c
                .geometry_with_boundary(&p, CopyBoundary::MixedByValueRegister)
                .unwrap();
            let (full, expected, traffic) = required(c, &mut plan).unwrap();
            compare_register(&c.image, &plan, full, &expected, &traffic).unwrap();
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
            let at = range.start + call.opcode - 7;
            let mut raw = c.text.bytes.clone();
            let opcode = match width {
                4 => [0x48, 0x8b, 0x8d],
                5 => [0x4c, 0x8b, 0x85],
                6 => [0x4c, 0x8b, 0x8d],
                _ => unreachable!(),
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
            h.seal = c.image.clone();
            assert_eq!(
                rable_semantics::model_linux_elf(&h.seal, FUEL)
                    .unwrap()
                    .exit_arg,
                full
            );
            assert!(
                c.geometry_with_boundary(&p, CopyBoundary::MixedByValueRegister)
                    .is_ok()
            );
            assert!(compare_register(&h.seal, &plan, full, &expected, &traffic).is_err());
            assert!(h.observe(&p).is_err());
        }
        // Both actual callees have the same proven behavior and type.
        // Retargeting the second live call to the first preserves complete
        // scalar outcome but violates original call-site/function identity.
        let src = source(6, false, 57);
        let alternate = src
            .lines()
            .find(|s| s.contains("fn transport("))
            .unwrap()
            .replace("fn transport(", "fn alternate(");
        let dual=src.replace("#[verified] #[total] fn main()",&format!("{alternate} #[verified] #[total] fn main()"))
            .replace("let q:RegisterPair=transport(v,p);return q.a;","let prior:RegisterPair=alternate(v,p);let q:RegisterPair=transport(v,p);return q.a;");
        assert!(dual.contains("let prior:RegisterPair=alternate"));
        let p = proof(&dual);
        let mut h = HeldRegister::capture(&p).unwrap();
        let c = &mut h.candidate;
        assert_eq!(c.catalog.source_model().calls().len(), 2);
        let mut plan = c
            .geometry_with_boundary(&p, CopyBoundary::MixedByValueRegister)
            .unwrap();
        let (full, expected, traffic) = required(c, &mut plan).unwrap();
        compare_register(&c.image, &plan, full, &expected, &traffic).unwrap();
        let site = c
            .catalog
            .sites()
            .iter()
            .find(|s| c.catalog.frame(s.callee).source().name == "transport")
            .unwrap();
        let alt = c
            .catalog
            .sites()
            .iter()
            .find(|s| c.catalog.frame(s.callee).source().name == "alternate")
            .unwrap();
        let call = &c.frames[site.caller].calls[&(site.block, site.statement)];
        let caller = c
            .ranges
            .iter()
            .find(|r| r.function.index() == site.caller)
            .unwrap();
        let original = c
            .ranges
            .iter()
            .find(|r| r.function.index() == site.callee)
            .unwrap();
        let dest = c
            .ranges
            .iter()
            .find(|r| r.function.index() == alt.callee)
            .unwrap();
        let at = caller.start + call.opcode;
        let mut raw = c.text.bytes.clone();
        assert_eq!(raw[at], 0xe8);
        let old = i32::from_le_bytes(raw[at + 1..at + 5].try_into().unwrap());
        assert_eq!(at as i64 + 5 + i64::from(old), original.start as i64);
        let rel = i32::try_from(dest.start as i64 - at as i64 - 5).unwrap();
        raw[at + 1..at + 5].copy_from_slice(&rel.to_le_bytes());
        c.text = Text::new(raw, 0).unwrap();
        c.image = image(&c.text).unwrap();
        h.seal = c.image.clone();
        assert_eq!(
            rable_semantics::model_linux_elf(&h.seal, FUEL)
                .unwrap()
                .exit_arg,
            full
        );
        assert!(
            c.geometry_with_boundary(&p, CopyBoundary::MixedByValueRegister)
                .is_ok()
        );
        assert!(compare_register(&h.seal, &plan, full, &expected, &traffic).is_err());
        assert!(h.observe(&p).is_err());
    }
    #[test]
    fn exact_original_mixed_register_rejects_dead_only_stack_partial_reference_and_unsupported_shapes()
     {
        let record = source(6, false, 57);
        let array = source(6, true, 57);
        for src in [
            source(7,false,57),
            source(14,true,57),
            record.replace("let v:Choice=","let empty:[i16;0]=[];let v:Choice="),
            record.replace("let p:RegisterPair=new RegisterPair{a:-1234,b:57};", "let mut p:RegisterPair=new RegisterPair{a:-1234,b:57};p.b=58;"),
            array.replace("return q[0];","let i:u64=0;return q[i];"),
            array.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn read(a:&[i16;2])->i16 ensures{result==old(*a)[0]}{return (*a)[0];} #[verified] #[total] fn main()").replace("return q[0];","return read(&q);"),
            record.replace("result.a==old(p).a && result.b==old(p).b","result==old(p)"),
        ]{
            let p=proof(&src);
            assert!(HeldRegister::capture(&p).is_err(),"{src}");
        }
        let dead = record.replace(
            "let q:RegisterPair=transport(v,p);return q.a;",
            "if false {let q:RegisterPair=transport(v,p);} return -1234;",
        );
        assert!(dead.contains("if false"));
        let p = proof(&dead);
        assert!(
            p.program()
                .functions
                .iter()
                .flat_map(|f| &f.blocks)
                .flat_map(|b| &b.statements)
                .any(|s| matches!(s,Statement::Call{function,..} if function=="transport"))
        );
        assert!(HeldRegister::capture(&p).is_err());
        // Narrow source is still accepted by the old narrow mixed route.
        let p = proof(&source(7, true, 57));
        assert!(Mixed::capture(&p).is_ok());
        assert!(HeldRegister::capture(&p).is_err());
    }
}

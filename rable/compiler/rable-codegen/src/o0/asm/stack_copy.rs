//! First scoped aggregate stack packet encoding, bounded to 13 wire words.
//! Rebind exact proof-derived frame/formal and call witness before any bytes;
//! no arbitrary positive RBP displacement or source pointer is accepted.
use super::*;
use crate::o0::copy_call_abi::{
    CallSite, CopyCallFrame, WirePosition,
    stack_packet::{Ingress, Packet},
};
use crate::o0::word_width::WordKind;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private aggregate stack packet encoding: {s}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|e| err(&e.to_string()))
}
#[cfg(any(
    test,
    feature = "own-o0-stream-report-model",
    feature = "own-o0-nominal-call-model"
))]
const MAX_WIRES: usize = 13;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct StackIngressCapture {
    pub(in super::super) formal: usize,
    pub(in super::super) projection: usize,
    pub(in super::super) ordinal: usize,
    pub(in super::super) kind: WordKind,
    pub(in super::super) incoming_offset: usize,
    pub(in super::super) home: StackSlot,
    pub(in super::super) load: usize,
    pub(in super::super) store: usize,
    pub(in super::super) end: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct StackInstallCapture {
    pub(in super::super) ordinal: usize,
    pub(in super::super) kind: WordKind,
    pub(in super::super) stage: StackSlot,
    pub(in super::super) outgoing: StackSlot,
    pub(in super::super) caller_rsp_offset: usize,
    pub(in super::super) load: usize,
    pub(in super::super) store: usize,
    pub(in super::super) end: usize,
}
impl Assembler {
    /// This capability is not the selected external scalar stack accessor.
    /// The positive word exists only as a checked original aggregate formal.
    #[cfg(any(
        test,
        feature = "own-o0-stream-report-model",
        feature = "own-o0-nominal-call-model"
    ))]
    pub(in super::super) fn spill_stack_formal(
        &mut self,
        frame: &CopyCallFrame<'_>,
        formal: usize,
        projection: usize,
        ordinal: usize,
    ) -> R<StackIngressCapture> {
        self.spill_stack_formal_limit(frame, formal, projection, ordinal, MAX_WIRES)
    }
    // Private encoding primitive only. The existing selected caller always
    // passes 13; the sealed ordinary capability below binds 32 separately.
    fn spill_stack_formal_limit(
        &mut self,
        frame: &CopyCallFrame<'_>,
        formal: usize,
        projection: usize,
        ordinal: usize,
        limit: usize,
    ) -> R<StackIngressCapture> {
        let ingress = Ingress::from_frame(frame)?;
        if self.frame != Some(frame.layout())
            || ingress.layout != frame.layout()
            || !std::ptr::eq(ingress.source, frame.source())
            || ingress.register_ordinals.len() + ingress.stack_ordinals.len() > limit
            || !ingress.stack_ordinals.contains(&ordinal)
        {
            return Err(err("incoming exact frame/ordinal envelope"));
        }
        let l = ingress.lane(ordinal)?;
        let WirePosition::Stack {
            caller_rsp_offset,
            callee_rbp_offset,
        } = l.position
        else {
            return Err(err("incoming original lane not stack"));
        };
        if l.formal != formal
            || l.projection != projection
            || l.ordinal != ordinal
            || l.home != frame.local_word(formal, projection)?
            || !(6..limit).contains(&ordinal)
            || caller_rsp_offset != 8 * (ordinal - 6)
            || callee_rbp_offset != 16 + caller_rsp_offset
        {
            return Err(err("incoming exact source/nominal/home/positive offset"));
        }
        let disp = i32::try_from(callee_rbp_offset)
            .map_err(|_| err("incoming displacement"))?
            .to_le_bytes();
        let home_disp = asm(self.frame_disp(l.home))?;
        let load = self.position();
        // Atomic capacity check for both exact full-word instructions:
        // mov rax,[rbp+disp32], mov [rbp-negative home],rax.
        asm(self.emit(&[
            0x48,
            0x8b,
            0x85,
            disp[0],
            disp[1],
            disp[2],
            disp[3],
            0x48,
            0x89,
            0x85,
            home_disp[0],
            home_disp[1],
            home_disp[2],
            home_disp[3],
        ]))?;
        Ok(StackIngressCapture {
            formal,
            projection,
            ordinal,
            kind: l.kind,
            incoming_offset: callee_rbp_offset,
            home: l.home,
            load,
            store: load + 7,
            end: load + 14,
        })
    }
    /// Reconstruct packet from the exact original caller/callee/site. No
    /// detached Transfer record is accepted as machine address authority.
    #[cfg(any(
        test,
        feature = "own-o0-stream-report-model",
        feature = "own-o0-nominal-call-model"
    ))]
    pub(in super::super) fn install_copy_stack_word(
        &mut self,
        caller: &CopyCallFrame<'_>,
        callee: &CopyCallFrame<'_>,
        site: &CallSite<'_>,
        ordinal: usize,
    ) -> R<StackInstallCapture> {
        self.install_copy_stack_word_limit(caller, callee, site, ordinal, MAX_WIRES)
    }
    fn install_copy_stack_word_limit(
        &mut self,
        caller: &CopyCallFrame<'_>,
        callee: &CopyCallFrame<'_>,
        site: &CallSite<'_>,
        ordinal: usize,
        limit: usize,
    ) -> R<StackInstallCapture> {
        let packet = Packet::from_site(caller, callee, site)?;
        if self.frame != Some(caller.layout())
            || !std::ptr::eq(packet.caller, caller.source())
            || !std::ptr::eq(packet.callee, callee.source())
            || packet.wire_words > limit
            || !packet.stack_install.contains(&ordinal)
        {
            return Err(err("outgoing exact caller/callee/site envelope"));
        }
        let t = packet
            .transfers
            .iter()
            .find(|t| t.incoming.ordinal == ordinal)
            .ok_or_else(|| err("outgoing exact source ordinal absent"))?;
        let WirePosition::Stack {
            caller_rsp_offset,
            callee_rbp_offset,
        } = t.incoming.position
        else {
            return Err(err("outgoing original lane not stack"));
        };
        let outgoing = t
            .outgoing
            .ok_or_else(|| err("outgoing exact slot absent"))?;
        if !(6..limit).contains(&ordinal)
            || caller_rsp_offset != 8 * (ordinal - 6)
            || callee_rbp_offset != 16 + caller_rsp_offset
            || t.stage != caller.staging(ordinal)?
            || outgoing != caller.outgoing_word(ordinal)?
            || outgoing == t.stage
            || outgoing.displacement()
                != -(caller.layout().frame_bytes() as i32) + caller_rsp_offset as i32
        {
            return Err(err("outgoing exact stage/address/nominal wire differs"));
        }
        let src = asm(self.frame_disp(t.stage))?;
        let dst = asm(self.frame_disp(outgoing))?;
        let load = self.position();
        asm(self.emit(&[
            0x48, 0x8b, 0x85, src[0], src[1], src[2], src[3], 0x48, 0x89, 0x85, dst[0], dst[1],
            dst[2], dst[3],
        ]))?;
        Ok(StackInstallCapture {
            ordinal,
            kind: t.incoming.kind,
            stage: t.stage,
            outgoing,
            caller_rsp_offset,
            load,
            store: load + 7,
            end: load + 14,
        })
    }
}

/// A separate proof-bound envelope tied to the exact original ordinary proof.
/// No selected callback may derive this capability. No unbound raw offset,
/// external pointer, native execution or public backend entry is exposed.
#[cfg(any(test, feature = "own-o0-experimental"))]
pub(in super::super) struct OrdinaryStack32<'a, 'p> {
    plan: &'a crate::o0::copy_lower::selected::ordinary::OrdinaryAggregatePlan<'p>,
}
#[cfg(any(test, feature = "own-o0-experimental"))]
impl<'a, 'p> OrdinaryStack32<'a, 'p> {
    const CAP: usize = 32;

    pub(in super::super) fn new(
        plan: &'a crate::o0::copy_lower::selected::ordinary::OrdinaryAggregatePlan<'p>,
        proof: &rable_logic::VerifiedProgram,
    ) -> R<Self> {
        plan.check_binding(proof)?;
        let abi = plan.abi();
        let entry = abi
            .frame(abi.entry())
            .ok_or_else(|| err("ordinary root absent"))?;
        if entry.source().name != "main"
            || !entry.parameters().is_empty()
            || !matches!(
                entry.result_kind(),
                crate::o0::copy_call_abi::ReturnKind::Scalar(_)
            )
            || !abi.sites().iter().any(|s| s.wire_words > 6)
        {
            return Err(err("ordinary stack32 root/profile"));
        }
        let capability = Self { plan };
        for (&id, body) in plan.bodies() {
            if body
                .source
                .requires
                .iter()
                .any(|e| e.ty != rable_mir::Ty::Bool || e.kind != rable_mir::ExprKind::Bool(true))
                || body
                    .source
                    .blocks
                    .iter()
                    .any(|b| !b.invariants.is_empty() || b.decreases.is_some())
            {
                return Err(err(
                    "ordinary stack32 unconditional acyclic source envelope",
                ));
            }
            capability.ingress(id)?;
        }
        for ordinal in 0..abi.sites().len() {
            capability.packet(ordinal)?;
        }
        Ok(capability)
    }

    pub(in super::super) fn ingress(&self, id: usize) -> R<Ingress<'p>> {
        let frame = self
            .plan
            .abi()
            .frame(id)
            .ok_or_else(|| err("ordinary stack32 original frame"))?;
        let ingress = Ingress::from_frame(frame)?;
        if ingress.register_ordinals.len() + ingress.stack_ordinals.len() > Self::CAP {
            return Err(err("ordinary stack32 incoming cap"));
        }
        Ok(ingress)
    }

    pub(in super::super) fn packet(&self, ordinal: usize) -> R<Packet<'p>> {
        let abi = self.plan.abi();
        let s = abi
            .sites()
            .get(ordinal)
            .ok_or_else(|| err("ordinary stack32 exact source site"))?;
        let caller = abi
            .frame(s.caller)
            .ok_or_else(|| err("ordinary stack32 caller"))?;
        let callee = abi
            .frame(s.callee)
            .ok_or_else(|| err("ordinary stack32 callee"))?;
        let packet = Packet::from_site(caller, callee, s)?;
        let original = caller
            .source()
            .blocks
            .get(s.block)
            .and_then(|block| block.statements.get(s.statement))
            .ok_or_else(|| err("ordinary stack32 original source call"))?;
        let scalar = match &s.result {
            crate::o0::copy_call_abi::SiteResult::Scalar { kind, destination } => {
                Some((*kind, *destination))
            }
            crate::o0::copy_call_abi::SiteResult::Hidden(_) => None,
        };
        if packet.wire_words > Self::CAP
            || !std::ptr::eq(packet.source, original)
            || packet.scalar != scalar
            || !packet
                .register_install
                .iter()
                .copied()
                .eq(0..packet.wire_words.min(6))
        {
            return Err(err(
                "ordinary stack32 outgoing exact source/register/result cap",
            ));
        }
        Ok(packet)
    }

    pub(in super::super) fn spill(
        &self,
        a: &mut Assembler,
        id: usize,
        frame: &CopyCallFrame<'p>,
        ordinal: usize,
    ) -> R<StackIngressCapture> {
        let original = self
            .plan
            .abi()
            .frame(id)
            .ok_or_else(|| err("ordinary stack32 original ingress frame"))?;
        if !std::ptr::eq(original, frame) {
            return Err(err("ordinary stack32 detached ingress frame"));
        }
        let ingress = self.ingress(id)?;
        let lane = ingress.lane(ordinal)?;
        a.spill_stack_formal_limit(original, lane.formal, lane.projection, ordinal, Self::CAP)
    }

    pub(in super::super) fn install(
        &self,
        a: &mut Assembler,
        frame: &CopyCallFrame<'p>,
        site: &CallSite<'p>,
        index: usize,
        ordinal: usize,
    ) -> R<StackInstallCapture> {
        let abi = self.plan.abi();
        let original = abi
            .sites()
            .get(index)
            .ok_or_else(|| err("ordinary stack32 original site absent"))?;
        let caller = abi
            .frame(original.caller)
            .ok_or_else(|| err("ordinary stack32 original caller absent"))?;
        let callee = abi
            .frame(original.callee)
            .ok_or_else(|| err("ordinary stack32 original callee absent"))?;
        if !std::ptr::eq(original, site) || !std::ptr::eq(caller, frame) {
            return Err(err("ordinary stack32 detached call/frame"));
        }
        self.packet(index)?;
        a.install_copy_stack_word_limit(caller, callee, original, ordinal, Self::CAP)
    }
}

// Derive from original MIR alone, not observed packet width or any
// generated code. The optional old compiler remains an additional
// independently evaluated check in dual/test configurations.
#[cfg(any(
    all(test, feature = "own-o0-nominal-call-wide-private"),
    feature = "own-o0-nominal-call-wide-model",
    feature = "own-o0-nominal-register-model"
))]
pub(in crate::o0) fn nominal_direct_signature_words(f: &rable_mir::Function) -> R<usize> {
    use rable_mir::Ty;
    fn words(t: &Ty) -> R<usize> {
        match t {
            Ty::Enum { .. } => crate::o0::sum_copy::enum_variants(t).map(|_| 1),
            Ty::Sum { .. } => t
                .sum_layout()
                .filter(|l| l.scalar_only && l.words <= 32)
                .map(|l| l.words)
                .ok_or_else(|| err("nominal stack32 direct scalar-payload source shape")),
            _ => WordKind::from_ty(t)
                .map(|_| 1)
                .map_err(|_| err("nominal stack32 direct scalar source shape")),
        }
    }
    words(&f.ret)?;
    let mut total = usize::from(matches!(f.ret, Ty::Sum { .. }));
    for &formal in &f.params {
        let local = f
            .locals
            .get(formal)
            .ok_or_else(|| err("nominal stack32 original formal absent"))?;
        if local.mutable {
            return Err(err("nominal stack32 mutable original formal"));
        }
        total = total
            .checked_add(words(&local.ty)?)
            .filter(|n| *n <= 32)
            .ok_or_else(|| err("nominal stack32 source width exceeds 32"))?;
    }
    #[cfg(any(test, feature = "legacy-cranelift"))]
    if total != crate::signature_words(f)? {
        return Err(err("nominal stack32 legacy/source signature differs"));
    }
    Ok(total)
}

/// Separate private nominal capability. It cannot be made from an ordinary
/// aggregate plan, a raw word count or an arbitrary stack address.
#[cfg(any(
    all(test, feature = "own-o0-nominal-call-wide-private"),
    feature = "own-o0-nominal-call-wide-model"
))]
pub(in crate::o0) struct NominalStack32<'a, 'p> {
    catalog: &'a crate::o0::copy_call_abi::nominal_abi_catalog::NominalCatalog<'p>,
}
#[cfg(any(
    all(test, feature = "own-o0-nominal-call-wide-private"),
    feature = "own-o0-nominal-call-wide-model"
))]
impl<'a, 'p> NominalStack32<'a, 'p> {
    const CAP: usize = 32;

    pub(in crate::o0) fn new(
        catalog: &'a crate::o0::copy_call_abi::nominal_abi_catalog::NominalCatalog<'p>,
        proof: &rable_logic::VerifiedProgram,
    ) -> R<Self> {
        catalog.check(proof)?;
        // Independent source-only flattened ABI words against exact own
        // ingress geometry, including the hidden result pointer.
        for (id, original) in proof.program().functions.iter().enumerate() {
            let frame = catalog.frame(id);
            let ingress = Ingress::from_frame(frame)?;
            let n = ingress.register_ordinals.len() + ingress.stack_ordinals.len();
            if !std::ptr::eq(original, frame.source())
                || n != nominal_direct_signature_words(original)?
                || n > Self::CAP
            {
                return Err(err("nominal stack32 original signature/ingress cap"));
            }
        }
        let capability = Self { catalog };
        for index in 0..catalog.sites().len() {
            capability.packet(index)?;
        }
        // A merely stored/dead wide site does not select this profile.
        let mut wide = false;
        for call in catalog.source_model().calls() {
            let site = catalog
                .sites()
                .iter()
                .position(|s| {
                    (s.caller, s.callee, s.block, s.statement)
                        == (call.caller, call.callee, call.block, call.statement)
                })
                .ok_or_else(|| err("nominal stack32 source call site"))?;
            let nominal =
                call.arguments.iter().any(|a| {
                    matches!(a.ty, rable_mir::Ty::Enum { .. } | rable_mir::Ty::Sum { .. })
                }) || matches!(
                    call.result.ty,
                    rable_mir::Ty::Enum { .. } | rable_mir::Ty::Sum { .. }
                );
            wide |= nominal && capability.packet(site)?.wire_words > 13;
        }
        if !wide {
            return Err(err(
                "nominal stack32 requires actually executed wide original site",
            ));
        }
        Ok(capability)
    }

    fn packet(&self, index: usize) -> R<Packet<'p>> {
        let s = self
            .catalog
            .sites()
            .get(index)
            .ok_or_else(|| err("nominal stack32 exact source site"))?;
        let caller = self.catalog.frame(s.caller);
        let callee = self.catalog.frame(s.callee);
        let p = Packet::from_site(caller, callee, s)?;
        let original = caller
            .source()
            .blocks
            .get(s.block)
            .and_then(|b| b.statements.get(s.statement))
            .ok_or_else(|| err("nominal stack32 original source call"))?;
        if !std::ptr::eq(p.source, original)
            || p.wire_words > Self::CAP
            || p.wire_words != nominal_direct_signature_words(callee.source())?
            || !p
                .register_install
                .iter()
                .copied()
                .eq(0..p.wire_words.min(6))
        {
            return Err(err("nominal stack32 original source/register cap"));
        }
        Ok(p)
    }

    pub(in crate::o0) fn spill(
        &self,
        a: &mut Assembler,
        id: usize,
        frame: &CopyCallFrame<'p>,
        ordinal: usize,
    ) -> R<StackIngressCapture> {
        let original = self.catalog.frame(id);
        if !std::ptr::eq(original, frame) {
            return Err(err("nominal stack32 detached ingress frame"));
        }
        let ingress = Ingress::from_frame(original)?;
        let lane = ingress.lane(ordinal)?;
        a.spill_stack_formal_limit(original, lane.formal, lane.projection, ordinal, Self::CAP)
    }

    pub(in crate::o0) fn install(
        &self,
        a: &mut Assembler,
        frame: &CopyCallFrame<'p>,
        callee: &CopyCallFrame<'p>,
        site: &CallSite<'p>,
        index: usize,
        ordinal: usize,
    ) -> R<StackInstallCapture> {
        let original = self
            .catalog
            .sites()
            .get(index)
            .ok_or_else(|| err("nominal stack32 exact install site"))?;
        let c = self.catalog.frame(original.caller);
        let d = self.catalog.frame(original.callee);
        if !std::ptr::eq(original, site) || !std::ptr::eq(c, frame) || !std::ptr::eq(d, callee) {
            return Err(err("nominal stack32 detached install source/frame"));
        }
        self.packet(index)?;
        a.install_copy_stack_word_limit(c, d, original, ordinal, Self::CAP)
    }
}

/// Separate sealed mixed nominal + fixed Copy argument/hidden-result model ABI.
/// A validated live 14--32-word original mixed graph is required before any
/// positive stack offset is available. The old direct-nominal and normal
/// Stack13 capabilities are not widened and cannot construct this type.
#[cfg(any(
    all(test, feature = "own-o0-nominal-mixed-stack32-private"),
    feature = "own-o0-nominal-mixed-unified-model"
))]
pub(in crate::o0) struct MixedStack32<'a, 'p> {
    catalog: &'a crate::o0::copy_call_abi::nominal_abi_catalog::NominalCatalog<'p>,
}
#[cfg(any(
    all(test, feature = "own-o0-nominal-mixed-stack32-private"),
    feature = "own-o0-nominal-mixed-unified-model"
))]
impl<'a, 'p> MixedStack32<'a, 'p> {
    const CAP: usize = 32;
    pub(in crate::o0) fn new(
        catalog: &'a crate::o0::copy_call_abi::nominal_abi_catalog::NominalCatalog<'p>,
        proof: &rable_logic::VerifiedProgram,
    ) -> R<Self> {
        crate::o0::sum_copy::nominal_call_emit::mixed_byvalue::validate_wide(catalog, proof)?;
        Ok(Self { catalog })
    }
    pub(in crate::o0) fn spill(
        &self,
        a: &mut Assembler,
        id: usize,
        frame: &CopyCallFrame<'p>,
        ordinal: usize,
    ) -> R<StackIngressCapture> {
        let original = self.catalog.frame(id);
        if !std::ptr::eq(original, frame) {
            return Err(err("mixed Stack32 detached ingress frame"));
        }
        let ingress = Ingress::from_frame(original)?;
        let lane = ingress.lane(ordinal)?;
        a.spill_stack_formal_limit(original, lane.formal, lane.projection, ordinal, Self::CAP)
    }
    pub(in crate::o0) fn install(
        &self,
        a: &mut Assembler,
        frame: &CopyCallFrame<'p>,
        callee: &CopyCallFrame<'p>,
        site: &CallSite<'p>,
        index: usize,
        ordinal: usize,
    ) -> R<StackInstallCapture> {
        let original = self
            .catalog
            .sites()
            .get(index)
            .ok_or_else(|| err("mixed Stack32 exact install site"))?;
        let c = self.catalog.frame(original.caller);
        let d = self.catalog.frame(original.callee);
        if !std::ptr::eq(original, site) || !std::ptr::eq(c, frame) || !std::ptr::eq(d, callee) {
            return Err(err("mixed Stack32 detached install source/frame"));
        }
        // The sealed constructor checked every original stored packet.
        // Reconstruct that exact source and its physical lane here too.
        let packet = Packet::from_site(c, d, original)?;
        let source = &c.source().blocks[site.block].statements[site.statement];
        if !std::ptr::eq(packet.source, source)
            || packet.wire_words > Self::CAP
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
            return Err(err("mixed Stack32 original outgoing packet differs"));
        }
        a.install_copy_stack_word_limit(c, d, original, ordinal, Self::CAP)
    }
}

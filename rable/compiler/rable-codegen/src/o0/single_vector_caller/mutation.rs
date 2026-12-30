//! Original one-frame Pop/Replace/Mixed caller, not a composed adapter.
//! Private model-only, never an executable admission or host launch.
use super::{Lower, OriginalLayout, PRIVATE_WORDS, asm, err, linked, narrow, target};
#[cfg(test)]
use crate::o0::single_mutation_caller::with_caller;
#[cfg(feature = "own-o0-typed-sequence-profile-model")]
use crate::o0::{experimental::OwnO0Error, single_mutation_caller::with_selected_caller};
use crate::{
    o0::{
        asm::{
            Assembler, Condition as C, FrameLayout, FunctionId, Register as R, RelocatableFunction,
            StackSlot,
        },
        fixed_runtime_image::{loads, mapped},
        reloc_object::{
            CallSite, Definition, Flavor, Import, RelocObject, RelocText, RuntimeImport, Signature,
            TYPED_TRUNCATE_TAIL_IMPORT, TYPED_TRUNCATE_TAIL_NAME, Word,
            typed_truncate_tail_signature,
        },
        single_mutation_caller::SingleMutationCaller,
        typed_vector_retained::{FUEL, Retained},
        typed_vector_runtime_binding::{
            RuntimeCorrespondence, bind_fixed_runtime, bind_startup, bind_typed_tail_runtime,
        },
    },
    typed_mutation_common::{
        compile_mutation_runtime, exit_descriptor, model_guard, model_outcome, model_primitive,
        model_site,
    },
};

#[cfg(test)]
use object_reader::ObjectSection;
use object_reader::{Object, ObjectSymbol, SymbolKind, read::elf::ElfFile64};
use rable_logic::{
    ByteMutationExit, ByteSequenceExit, PreparedTypedMutationMachineLayout, TypedMachineRole,
    TypedMutationCallGuard as G, TypedMutationExitOperation as E, TypedMutationMachineSite as S,
    TypedMutationMarkerOutcome as O, TypedMutationPrimitive as P, TypedMutationProfile as Profile,
    VerifiedSequenceModule,
};
use rable_mir::Ty;
use rable_semantics::{
    self as model, ResourceFixtureAllocation as A, ResourceFixturePrimitive as Ordinary,
    TypedGraphShape, TypedMutationCallSite, TypedMutationFixtureFrame, TypedMutationMarkerSite,
    TypedMutationObservation, TypedSampleCopy, TypedSampleOwner,
};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;

// Independent explicit source roles followed by the shared 64-byte operand,
// cap and saved scratch, then separate length/start and 64-byte old payload.
// All scratch is outside the observer role/marker area.
const MUTATION_WORDS: usize = PRIVATE_WORDS + 2 + 8;

fn operation(p: Ordinary) -> P {
    match p {
        Ordinary::New => P::New,
        Ordinary::Cap => P::Cap,
        Ordinary::Grow => P::Grow,
        Ordinary::Push => P::Push,
        Ordinary::Len => P::Len,
        Ordinary::Read => P::Read,
        Ordinary::Release => P::Release,
    }
}
fn target_id(p: P) -> FunctionId {
    match p {
        P::New => target(Ordinary::New),
        P::Cap => target(Ordinary::Cap),
        P::Grow => target(Ordinary::Grow),
        P::Push => target(Ordinary::Push),
        P::Len => target(Ordinary::Len),
        P::Read => target(Ordinary::Read),
        P::Release => target(Ordinary::Release),
        P::Write => FunctionId::new(8),
        P::TruncateTail => FunctionId::new(9),
    }
}
fn wire(p: model::TypedMutationPrimitive) -> (usize, &'static str, Signature, FunctionId) {
    use model::TypedMutationPrimitive as M;
    let (rt, op) = match p {
        M::New => (RuntimeImport::New, P::New),
        M::Cap => (RuntimeImport::Cap, P::Cap),
        M::Grow => (RuntimeImport::Grow, P::Grow),
        M::Push => (RuntimeImport::Push, P::Push),
        M::Len => (RuntimeImport::Len, P::Len),
        M::Read => (RuntimeImport::Read, P::Read),
        M::Release => (RuntimeImport::Release, P::Release),
        M::Write => (RuntimeImport::Write, P::Write),
        M::TruncateTail => {
            return (
                TYPED_TRUNCATE_TAIL_IMPORT,
                TYPED_TRUNCATE_TAIL_NAME,
                typed_truncate_tail_signature(),
                target_id(P::TruncateTail),
            );
        }
    };
    (rt.graph_id(), rt.name(), rt.signature(), target_id(op))
}

struct Emitter<'a, 'g> {
    plan: &'a PreparedTypedMutationMachineLayout<'g>,
    core: Lower<'a, 'g>,
    calls: Vec<TypedMutationCallSite>,
    markers: Vec<TypedMutationMarkerSite>,
    seen: BTreeSet<(S, O)>,
    site: S,
    ordinal: usize,
}
impl Emitter<'_, '_> {
    fn len_slot(&self) -> Result<StackSlot> {
        self.core.slot(self.core.stage() + 80)
    }
    fn start_slot(&self) -> Result<StackSlot> {
        self.core.slot(self.core.stage() + 88)
    }
    fn old_base(&self) -> usize {
        self.core.stage() + 96
    }

    fn capture(&mut self, p: P, owner: usize, lane: Option<u16>, at: usize) -> Result<()> {
        let guard = match self.site {
            S::Exit { .. } if self.ordinal >= 2 => G::Some,
            _ if p == P::Grow => G::GrowNeeded,
            _ if p == P::Push => G::PushFits,
            _ => G::Always,
        };
        let original = self
            .plan
            .call_sites(self.site)
            .get(self.ordinal)
            .ok_or_else(|| err("mutation missing original primitive tag"))?;
        if original.site != self.site
            || original.primitive != p
            || original.owner != narrow(owner)?
            || original.lane != lane
            || original.ordinal != narrow(self.ordinal)?
            || original.guard != guard
        {
            return Err(err("mutation actual call differs from original site/guard"));
        }
        self.calls.push(TypedMutationCallSite {
            offset: u32::try_from(at).map_err(|_| err("mutation call offset"))?,
            site: model_site(self.site),
            owner: original.owner,
            primitive: model_primitive(p),
            ordinal: original.ordinal,
            lane,
            guard: model_guard(guard),
        });
        self.ordinal += 1;
        Ok(())
    }
    fn call(&mut self, p: P, owner: usize, lane: Option<u16>) -> Result<()> {
        let call = asm(self.core.a.call_local(target_id(p)))?;
        self.capture(p, owner, lane, call.opcode_offset)
    }
    fn finish_site(&self) -> Result<()> {
        if self.ordinal != self.plan.call_sites(self.site).len() {
            return Err(err("mutation call inventory incomplete"));
        }
        Ok(())
    }
    fn marker(&mut self, outcome: O) -> Result<()> {
        let original = self
            .plan
            .marker(self.site, outcome)
            .ok_or_else(|| err("mutation original marker absent"))?;
        if original.site != self.site
            || original.outcome != outcome
            || !self.seen.insert((self.site, outcome))
        {
            return Err(err("mutation marker identity differs"));
        }
        self.core.imm(u64::from(original.value))?;
        let slot = self.core.slot(self.plan.marker_offset() as usize)?;
        let start = self.core.a.position();
        asm(self.core.a.store(slot, R::Rax))?;
        self.markers.push(TypedMutationMarkerSite {
            start: start as u32,
            end: self.core.a.position() as u32,
            site: model_site(self.site),
            outcome: model_outcome(outcome),
            value: original.value,
        });
        Ok(())
    }
    fn begin(&mut self, site: S) {
        self.site = site;
        self.ordinal = 0;
        self.core.ordinal = 0;
    }
    fn instruction(
        &mut self,
        index: usize,
        instruction: &rable_logic::ByteSequenceInstruction,
    ) -> Result<()> {
        self.core.op = index;
        self.begin(S::Instruction {
            block: narrow(self.core.block)?,
            op: narrow(index)?,
        });
        self.core.instruction(instruction)?;
        for c in std::mem::take(&mut self.core.calls) {
            if usize::from(c.block) != self.core.block
                || usize::from(c.instruction) != index
                || usize::from(c.ordinal) != self.ordinal
            {
                return Err(err("shared ordinary mutation instruction capture differs"));
            }
            self.capture(
                operation(c.operation),
                usize::from(c.owner),
                c.lane,
                c.offset as usize,
            )?;
        }
        self.finish_site()?;
        self.marker(O::Ordinary)
    }
    fn label(&self, id: usize) -> Result<crate::o0::asm::Label> {
        self.core
            .labels
            .get(&id)
            .copied()
            .ok_or_else(|| err("mutation successor outside original schedule"))
    }
    fn offset_arg(&mut self, slot: StackSlot, lane: usize) -> Result<()> {
        self.core.token_arg(slot)?;
        let start = self.start_slot()?;
        asm(self.core.a.load(R::Rax, start))?;
        asm(self.core.a.mov_imm(R::Rcx, lane as u64))?;
        asm(self.core.a.add(R::Rax, R::Rcx))?;
        asm(self.core.a.mov_reg(R::Rsi, R::Rax))
    }
    fn mutation(&mut self, exit: &ByteMutationExit) -> Result<()> {
        let meta = self
            .plan
            .mutation_exit(self.core.block)
            .ok_or_else(|| err("mutation exact exit absent"))?;
        self.begin(meta.site());
        let owner = usize::from(meta.owner);
        let dest = usize::from(meta.dest);
        let (shape, slot) = self.core.owner(owner, true)?;
        let stride = self.core.stride(shape)?;
        if shape != usize::from(meta.shape)
            || stride != usize::from(meta.stride)
            || self.core.copy(dest)?.0 != shape
        {
            return Err(err("mutation exit owner/destination shape differs"));
        }
        let replaced = match (exit, meta.operation) {
            (
                ByteMutationExit::TryPop {
                    owner: o,
                    dest: d,
                    some_block,
                    none_block,
                },
                E::Pop,
            ) if (*o, *d, *some_block, *none_block)
                == (
                    owner,
                    dest,
                    meta.some_block as usize,
                    meta.none_block as usize,
                ) =>
            {
                false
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
                E::Replace { .. },
            ) if (*o, *d, *some_block, *none_block)
                == (
                    owner,
                    dest,
                    meta.some_block as usize,
                    meta.none_block as usize,
                ) =>
            {
                // Evaluate even on None, preserving old source operand snapshot semantics.
                if self.core.operand(value)? != shape {
                    return Err(err("replacement source shape differs"));
                }
                true
            }
            _ => return Err(err("mutation original exit differs")),
        };
        self.core.token_arg(slot)?;
        self.call(P::Cap, owner, None)?;
        self.core.multiple(stride)?;
        let cap = self.core.cap()?;
        asm(self.core.a.store(cap, R::Rax))?;
        self.core.token_arg(slot)?;
        self.call(P::Len, owner, None)?;
        self.core.multiple(stride)?;
        asm(self.core.a.load(R::Rcx, cap))?;
        asm(self.core.a.cmp(R::Rax, R::Rcx))?;
        asm(self.core.a.jcc(C::Above, self.core.trap))?;
        let len = self.len_slot()?;
        asm(self.core.a.store(len, R::Rax))?;
        let successors = self
            .plan
            .successors(self.core.block)
            .ok_or_else(|| err("mutation original successor inventory absent"))?;
        let none_target = self.label(meta.none_block as usize)?;
        let minimum = match meta.operation {
            E::Replace { range: None, .. } => {
                if successors != [None, Some(meta.none_block as usize)] {
                    return Err(err("impossible Some successor differs"));
                }
                self.finish_site()?;
                self.marker(O::None)?;
                return asm(self.core.a.jmp(none_target));
            }
            E::Pop => stride as u64,
            E::Replace {
                range: Some((start, end)),
                ..
            } if start.checked_add(stride as u64) == Some(end) && end <= 64 => end,
            _ => return Err(err("mutation source extent differs")),
        };
        if successors
            != [
                Some(meta.some_block as usize),
                Some(meta.none_block as usize),
            ]
        {
            return Err(err("mutation original Some/None successors differ"));
        }
        let some_target = self.label(meta.some_block as usize)?;
        let none = asm(self.core.a.new_label())?;
        self.core.cmp(minimum)?;
        asm(self.core.a.jcc(C::Below, none))?;
        match meta.operation {
            E::Pop => {
                asm(self.core.a.load(R::Rax, len))?;
                asm(self.core.a.mov_imm(R::Rcx, stride as u64))?;
                asm(self.core.a.sub(R::Rax, R::Rcx))?;
            }
            E::Replace {
                range: Some((start, _)),
                ..
            } => self.core.imm(start)?,
            _ => return Err(err("mutation Some range absent")),
        }
        let start = self.start_slot()?;
        asm(self.core.a.store(start, R::Rax))?;
        let old_base = self.old_base();
        for lane in 0..stride {
            self.offset_arg(slot, lane)?;
            self.call(P::Read, owner, Some(narrow(lane)?))?;
            self.core.require(255, C::Above)?;
            self.core.store_byte(old_base + lane)?;
        }
        self.core.canonical(shape, old_base)?;
        if replaced {
            for lane in 0..stride {
                self.offset_arg(slot, lane)?;
                self.core.load_byte(self.core.stage() + lane)?;
                asm(self.core.a.mov_reg(R::Rdx, R::Rax))?;
                self.call(P::Write, owner, Some(narrow(lane)?))?;
                self.core.require(0, C::Ne)?;
            }
        } else {
            self.core.token_arg(slot)?;
            asm(self.core.a.load(R::Rsi, len))?;
            self.core.imm(stride as u64)?;
            asm(self.core.a.mov_reg(R::Rdx, R::Rax))?;
            self.call(P::TruncateTail, owner, None)?;
            self.core.require(0, C::Ne)?;
        }
        self.core.token_arg(slot)?;
        self.call(P::Len, owner, None)?;
        asm(self.core.a.load(R::Rcx, if replaced { len } else { start }))?;
        asm(self.core.a.cmp(R::Rax, R::Rcx))?;
        asm(self.core.a.jcc(C::Ne, self.core.trap))?;
        self.core.token_arg(slot)?;
        self.call(P::Cap, owner, None)?;
        asm(self.core.a.load(R::Rcx, cap))?;
        asm(self.core.a.cmp(R::Rax, R::Rcx))?;
        asm(self.core.a.jcc(C::Ne, self.core.trap))?;
        let (actual, off, width) = self.core.copy(dest)?;
        if actual != shape || width != stride {
            return Err(err("old payload destination differs"));
        }
        for lane in 0..stride {
            self.core.load_byte(old_base + lane)?;
            self.core.store_byte(off + lane)?;
        }
        self.finish_site()?;
        self.marker(O::Some)?;
        asm(self.core.a.jmp(some_target))?;
        asm(self.core.a.bind(none))?;
        self.marker(O::None)?;
        asm(self.core.a.jmp(none_target))
    }

    fn ordinary_exit(
        &mut self,
        exit: &ByteSequenceExit,
        owners: &[TypedSampleOwner],
    ) -> Result<()> {
        match exit {
            ByteSequenceExit::Goto(next) => {
                let label = self.label(*next)?;
                asm(self.core.a.jmp(label))
            }
            ByteSequenceExit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let shape = self.core.operand(condition)?;
                if !self.core.ty(shape, Ty::Bool) {
                    return Err(err("mutation branch not Bool"));
                }
                self.core.load_byte(self.core.stage())?;
                let successors = self
                    .plan
                    .successors(self.core.block)
                    .ok_or_else(|| err("mutation branch successors absent"))?;
                match successors {
                    [Some(t), Some(f)] if (t, f) == (*then_block, *else_block) => {
                        self.core.cmp(0)?;
                        let yes = self.label(t)?;
                        asm(self.core.a.jcc(C::Ne, yes))?;
                        let no = self.label(f)?;
                        asm(self.core.a.jmp(no))
                    }
                    [Some(t), None] if t == *then_block => {
                        self.core.require(1, C::Ne)?;
                        let yes = self.label(t)?;
                        asm(self.core.a.jmp(yes))
                    }
                    [None, Some(f)] if f == *else_block => {
                        self.core.require(0, C::Ne)?;
                        let no = self.label(f)?;
                        asm(self.core.a.jmp(no))
                    }
                    _ => Err(err(
                        "mutation branch differs from original pruned successors",
                    )),
                }
            }
            ByteSequenceExit::Return(value) => {
                let shape = self.core.operand(value)?;
                if !self.core.ty(shape, Ty::U8) {
                    return Err(err("mutation return not u8"));
                }
                for owner in owners {
                    let (_, slot) = self.core.owner(owner.local as usize, false)?;
                    self.core.vacant(slot)?;
                }
                self.begin(S::Return {
                    block: narrow(self.core.block)?,
                });
                self.finish_site()?;
                self.marker(O::Ordinary)?;
                self.core.load_byte(self.core.stage())?;
                asm(self.core.a.explicit_resource_epilogue())
            }
        }
    }
}

struct Emitted {
    body: RelocatableFunction,
    frame: TypedMutationFixtureFrame,
}
fn emit(caller: &SingleMutationCaller<'_, '_>) -> Result<Emitted> {
    caller.check_inventory()?;
    let plan = caller.plan();
    let profile = match plan.profile() {
        Profile::Pop => model::TypedMutationProfile::Pop,
        Profile::Replace => model::TypedMutationProfile::Replace,
        Profile::Mixed => model::TypedMutationProfile::Mixed,
    };
    let extent = plan.explicit_frame_bytes() as usize;
    let words = extent / 8;
    let total = (words + MUTATION_WORDS + 1) & !1;
    let frame = asm(FrameLayout::new(total))?;
    let mut owners = Vec::new();
    let mut copies = Vec::new();
    let mut offset = 0usize;
    for (id, slot) in plan.slots().iter().enumerate() {
        if slot.offset() as usize != offset || !offset.is_multiple_of(8) {
            return Err(err("mutation role extent differs"));
        }
        match slot.role() {
            TypedMachineRole::Owner { shape, .. } => owners.push(TypedSampleOwner {
                local: narrow(id)?,
                slot: narrow(offset / 8)?,
                shape: narrow(shape)?,
                stride: narrow(
                    plan.layout(shape)
                        .ok_or_else(|| err("owner shape absent"))?
                        .stride() as usize,
                )?,
            }),
            TypedMachineRole::Copy { shape, .. } => copies.push(TypedSampleCopy {
                local: narrow(id)?,
                slot: narrow(offset / 8)?,
                shape: narrow(shape)?,
                width: narrow(slot.width() as usize)?,
            }),
        }
        offset += slot.reserved_width() as usize;
    }
    if offset + 8 != extent || offset != plan.marker_offset() as usize {
        return Err(err("mutation exact source/marker extent differs"));
    }
    let mut a = Assembler::new();
    let trap = asm(a.new_label())?;
    let mut labels = BTreeMap::new();
    for &id in plan.schedule() {
        if labels.insert(id, asm(a.new_label())?).is_some() {
            return Err(err("duplicate original mutation block"));
        }
    }
    asm(a.prologue(frame))?;
    let core = Lower {
        plan: OriginalLayout::Mutation(plan),
        frame,
        a,
        labels,
        trap,
        calls: vec![],
        markers: vec![],
        block: 0,
        op: 0,
        ordinal: 0,
    };
    let mut e = Emitter {
        plan,
        core,
        calls: vec![],
        markers: vec![],
        seen: BTreeSet::new(),
        site: S::Return { block: 0 },
        ordinal: 0,
    };
    // Verify nonoverlap and physical coordinate geometry independently of actual stores.
    let ranges = [
        extent..extent + 64,
        extent + 64..extent + 72,
        extent + 72..extent + 80,
        extent + 80..extent + 88,
        extent + 88..extent + 96,
        extent + 96..extent + 160,
    ];
    if ranges[5].end > frame.frame_bytes() as usize
        || ranges.windows(2).any(|p| p[0].end != p[1].start)
    {
        return Err(err("mutation private scratch geometry differs"));
    }
    for range in ranges {
        for at in range.step_by(8) {
            if e.core.slot(at)?.displacement() != -(frame.frame_bytes() as i32) + at as i32 {
                return Err(err("mutation scratch physical displacement differs"));
            }
        }
    }
    for owner in &owners {
        let (_, slot) = e.core.owner(owner.local as usize, false)?;
        e.core.imm(0)?;
        asm(e.core.a.store(slot, R::Rax))?;
    }
    for &id in plan.schedule() {
        e.core.block = id;
        let label = e.label(id)?;
        asm(e.core.a.bind(label))?;
        let block = &plan.blocks()[id];
        for (index, instruction) in block.instructions.iter().enumerate() {
            e.instruction(index, instruction)?;
        }
        match &block.exit {
            ByteMutationExit::Ordinary(exit) => e.ordinary_exit(exit, &owners)?,
            exit => e.mutation(exit)?,
        }
    }
    asm(e.core.a.bind(trap))?;
    asm(e.core.a.trap())?;
    if e.calls.len() + e.markers.len() != plan.tag_bound()
        || e.seen != plan.markers().map(|m| (m.site, m.outcome)).collect()
    {
        return Err(err("mutation actual tag inventory differs"));
    }
    let body = asm(e.core.a.finish_relocatable(FunctionId::new(0)))?;
    let shapes = (0..plan.verified_module().module().shapes.len())
        .map(|shape| {
            let layout = plan
                .layout(shape)
                .ok_or_else(|| err("mutation layout absent"))?;
            Ok(TypedGraphShape {
                shape: narrow(shape)?,
                width: narrow(layout.stride() as usize)?,
                bool_lanes: layout
                    .leaves()
                    .iter()
                    .filter(|l| l.ty() == &Ty::Bool)
                    .map(|l| narrow(l.offset() as usize))
                    .collect::<Result<Vec<_>>>()?,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    let frame = TypedMutationFixtureFrame {
        profile,
        frame_size: frame.frame_bytes(),
        slot_offset: 0,
        slot_words: narrow(words)?,
        owners,
        copies,
        marker_slot: narrow(words - 1)?,
        markers: e.markers,
        calls: e.calls,
        exits: plan
            .schedule()
            .iter()
            .filter_map(|&id| plan.mutation_exit(id))
            .map(exit_descriptor)
            .collect(),
        shapes,
        max_growth_responses: narrow(plan.max_growth_responses())?,
        tag_bound: plan.tag_bound(),
    };
    let this = Emitted { body, frame };
    check_capture(plan, &this)?;
    Ok(this)
}
fn check_capture(plan: &PreparedTypedMutationMachineLayout<'_>, emitted: &Emitted) -> Result<()> {
    crate::typed_mutation_compare::check_descriptor(plan, &emitted.frame)?;
    let bytes = emitted.body.raw_text();
    if emitted.body.frame().frame_bytes() != emitted.frame.frame_size
        || emitted.body.call_sites().len() != emitted.frame.calls.len()
    {
        return Err(err("mutation relocatable frame/call inventory differs"));
    }
    for (c, s) in emitted.body.call_sites().iter().zip(&emitted.frame.calls) {
        let at = s.offset as usize;
        if c.opcode_offset != at
            || c.return_offset != at + 5
            || c.target != wire(s.primitive).3
            || bytes.get(at..at + 5) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err("mutation exact unresolved E8 differs"));
        }
    }
    let displacement = (-(emitted.frame.frame_size as i32)
        + i32::from(emitted.frame.marker_slot) * 8)
        .to_le_bytes();
    for m in &emitted.frame.markers {
        let at = m.start as usize;
        let end = m.end as usize;
        if at < 10
            || end != at + 7
            || bytes.get(at..at + 3) != Some(&[0x48, 0x89, 0x85])
            || bytes.get(at + 3..end) != Some(&displacement)
            || bytes.get(at - 10..at - 8) != Some(&[0x48, 0xb8])
            || bytes.get(at - 8..at) != Some(&u64::from(m.value).to_le_bytes())
        {
            return Err(err("mutation exact source marker bytes differ"));
        }
    }
    Ok(())
}

struct Catalog {
    definitions: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
}
impl Catalog {
    fn new(plan: &PreparedTypedMutationMachineLayout<'_>, emitted: &Emitted) -> Result<Self> {
        check_capture(plan, emitted)?;
        let mut imports = BTreeMap::new();
        let mut calls = Vec::new();
        for c in &emitted.frame.calls {
            let (id, _, signature, _) = wire(c.primitive);
            let (block, statement) = match c.site {
                model::TypedMutationSite::Instruction { block, op } => {
                    (block as usize, op as usize)
                }
                model::TypedMutationSite::Exit { block, .. } => (
                    block as usize,
                    plan.blocks()[block as usize].instructions.len(),
                ),
                _ => return Err(err("mutation call outside original ordered source site")),
            };
            imports.insert(id, signature.clone());
            let start = c.offset as usize;
            calls.push(CallSite {
                caller: 0,
                block,
                statement,
                callee: id,
                opcode_offset: start,
                next_offset: start + 5,
                signature,
            });
        }
        Ok(Self {
            definitions: vec![Definition {
                id: 0,
                start: 0,
                end: emitted.body.raw_text().len(),
                signature: Signature {
                    params: vec![],
                    result: Word::U8,
                },
                export: true,
            }],
            imports: imports
                .into_iter()
                .map(|(id, signature)| Import { id, signature })
                .collect(),
            calls,
        })
    }
    fn view<'a>(&'a self, emitted: &'a Emitted) -> RelocText<'a> {
        RelocText {
            text: emitted.body.raw_text(),
            definitions: &self.definitions,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::TypedMutationGraph { entry_id: 0 },
        }
    }
}

fn bind(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    emitted: &Emitted,
    runtime: &[u8],
    image: &[u8],
) -> Result<RuntimeCorrespondence> {
    check_capture(plan, emitted)?;
    let file =
        ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
    let segments = loads(image)?;
    linked::physical_sections(&file, image, &segments)?;
    let tail = match plan.profile() {
        Profile::Pop | Profile::Mixed => true,
        Profile::Replace => false,
    };
    let mut names = crate::buffer_link::FUNCTIONS
        .map(|(name, _)| name)
        .into_iter()
        .chain(["rable_main", "_start"])
        .collect::<BTreeSet<_>>();
    if tail {
        names.insert(TYPED_TRUNCATE_TAIL_NAME);
    }
    let actual = file
        .symbols()
        .filter(|s| s.is_definition() && s.kind() == SymbolKind::Text)
        .map(|s| s.name().map_err(|why| why.to_string()))
        .collect::<Result<Vec<_>>>()?;
    if actual.len() != names.len() || actual.into_iter().collect::<BTreeSet<_>>() != names {
        return Err(err(
            "mutation linked exact runtime mode/symbol inventory differs",
        ));
    }
    bind_startup(image)?;
    let facts = if tail {
        bind_typed_tail_runtime(runtime, image)?
    } else {
        bind_fixed_runtime(runtime, image)?
    };
    let (main, body) = linked::text(&file, "rable_main")?;
    let mut expected = emitted.body.raw_text().to_vec();
    if expected.len() != body.len() {
        return Err(err("mutation linked caller extent differs"));
    }
    for c in &emitted.frame.calls {
        let (_, name, _, _) = wire(c.primitive);
        let (target, _) = linked::text(&file, name)?;
        let a = c.offset as usize;
        let next = main
            .checked_add((a + 5) as u64)
            .ok_or_else(|| err("mutation E8 next overflow"))?;
        let disp = i32::try_from(i128::from(target) - i128::from(next))
            .map_err(|_| err("mutation E8 span"))?;
        expected[a + 1..a + 5].copy_from_slice(&disp.to_le_bytes());
    }
    if expected != body || mapped(image, &segments, main, body.len() as u64, 5)? != body {
        return Err(err("mutation exact linked caller or target bytes differ"));
    }
    Ok(facts)
}

pub(crate) struct LinkedMutation<'a, 'g> {
    plan: &'a PreparedTypedMutationMachineLayout<'g>,
    emitted: Emitted,
    catalog: Catalog,
    object: RelocObject,
    runtime: Vec<u8>,
    held: Retained,
    facts: RuntimeCorrespondence,
}
impl<'a, 'g> LinkedMutation<'a, 'g> {
    fn new(caller: &'a SingleMutationCaller<'_, 'g>) -> Result<Self> {
        let plan = caller.plan();
        let emitted = emit(caller)?;
        let catalog = Catalog::new(plan, &emitted)?;
        let object = RelocObject::new(catalog.view(&emitted))?;
        let runtime = compile_mutation_runtime(plan.profile())?;
        let held = Retained::link(object.bytes(), &runtime)?;
        let facts = bind(plan, &emitted, &runtime, &held.bytes)?;
        let this = Self {
            plan,
            emitted,
            catalog,
            object,
            runtime,
            held,
            facts,
        };
        this.check()?;
        Ok(this)
    }
    pub(crate) fn descriptor(&self) -> &TypedMutationFixtureFrame {
        &self.emitted.frame
    }
    pub(crate) fn check(&self) -> Result<()> {
        self.held.check()?;
        self.object
            .check_binding(self.catalog.view(&self.emitted))?;
        if bind(self.plan, &self.emitted, &self.runtime, &self.held.bytes)? != self.facts {
            return Err(err("mutation same held runtime facts differ"));
        }
        Ok(())
    }
    pub(crate) fn observe(&self, schedule: &[A]) -> Result<TypedMutationObservation> {
        if schedule.len() > self.plan.max_growth_responses() {
            return Err("mutation allocation schedule outside sealed bound".into());
        }
        self.check()?;
        let outcome = model::model_closed_typed_mutation_elf(
            &self.held.bytes,
            FUEL,
            self.descriptor(),
            schedule,
        );
        self.check()?;
        outcome
    }
    fn finish(self) -> Result<()> {
        self.check()?;
        let closed = self.held.readback_and_close()?;
        if closed.bytes != closed.readback {
            return Err(err("mutation final held readback differs"));
        }
        Ok(())
    }
    #[cfg(test)]
    pub(crate) fn runtime_counts(&self) -> (usize, usize, usize, usize, u64, usize) {
        let f = self.facts;
        (
            f.functions,
            f.relative,
            f.absolute,
            f.signed_absolute,
            f.state_bytes,
            f.unwind_relocations,
        )
    }
    #[cfg(test)]
    pub(crate) fn rejection_controls(&self) {
        let image = &self.held.bytes;
        let file = ElfFile64::<object_reader::Endianness>::parse(image).unwrap();
        let sec = file.section_by_name(".text").unwrap();
        let (at, _) = sec.file_range().unwrap();
        let (main, _) = linked::text(&file, "rable_main").unwrap();
        let base = (at + main - sec.address()) as usize;
        let required = match self.plan.profile() {
            Profile::Pop => &[model::TypedMutationPrimitive::TruncateTail][..],
            Profile::Replace => &[model::TypedMutationPrimitive::Write][..],
            Profile::Mixed => &[
                model::TypedMutationPrimitive::Write,
                model::TypedMutationPrimitive::TruncateTail,
            ][..],
        };
        for primitive in required {
            let mutation = self
                .descriptor()
                .calls
                .iter()
                .find(|c| c.primitive == *primitive)
                .unwrap();
            let mut wrong_call = image.clone();
            wrong_call[base + mutation.offset as usize + 1] ^= 1;
            assert!(
                bind(self.plan, &self.emitted, &self.runtime, &wrong_call)
                    .unwrap_err()
                    .contains("exact linked caller")
            );
        }
        let mut wrong_marker = image.clone();
        let marker = self
            .descriptor()
            .markers
            .iter()
            .find(|m| m.outcome == model::TypedMutationMarkerOutcome::Some)
            .unwrap();
        wrong_marker[base + marker.start as usize - 8] ^= 1;
        assert!(
            bind(self.plan, &self.emitted, &self.runtime, &wrong_marker)
                .unwrap_err()
                .contains("exact linked caller")
        );
        let other_profile = if self.plan.profile() != Profile::Replace {
            Profile::Replace
        } else {
            Profile::Pop
        };
        let other_runtime = compile_mutation_runtime(other_profile).unwrap();
        assert!(bind(self.plan, &self.emitted, &other_runtime, image).is_err());
        let data = file.section_by_name(".data").unwrap();
        let (at, size) = data.file_range().unwrap();
        let mut wrong_state = image.clone();
        wrong_state[at as usize] ^= 1;
        assert!(
            bind(self.plan, &self.emitted, &self.runtime, &wrong_state)
                .unwrap_err()
                .contains("STATE initializer")
        );
        let mut detached = image.clone();
        let dup = detached.len() as u64;
        detached.extend_from_slice(&image[at as usize..(at + size) as usize]);
        let shoff = u64::from_le_bytes(image[40..48].try_into().unwrap()) as usize;
        let shsize = u16::from_le_bytes(image[58..60].try_into().unwrap()) as usize;
        let field = shoff + data.index().0 * shsize + 24;
        detached[field..field + 8].copy_from_slice(&dup.to_le_bytes());
        assert_eq!(
            ElfFile64::<object_reader::Endianness>::parse(&*detached)
                .unwrap()
                .section_by_name(".data")
                .unwrap()
                .data()
                .unwrap(),
            data.data().unwrap()
        );
        assert!(
            bind(self.plan, &self.emitted, &self.runtime, &detached)
                .unwrap_err()
                .contains("physical section/load")
        );
        self.check().unwrap();
    }
}

/// Select the genuine one-frame original layout once. No alternative producer,
/// combined graph adapter, output file or generated host launch.
#[cfg(test)]
pub(crate) fn with_linked<T>(
    proof: &VerifiedSequenceModule,
    f: impl FnOnce(&PreparedTypedMutationMachineLayout<'_>, &LinkedMutation<'_, '_>) -> Result<T>,
) -> Result<T> {
    with_caller(proof, |caller| {
        let linked = LinkedMutation::new(caller)?;
        let value = f(caller.plan(), &linked)?;
        linked.finish()?;
        Ok(value)
    })
}

// Private model evidence only. Keep the actual full decoded observations and
// exact incomplete diagnostics until the second same-image replay agrees;
// only then reduce them to nonpublishable summary rows.
#[cfg(feature = "own-o0-typed-sequence-profile-model")]
type MutationEvidence = Vec<(Vec<A>, Result<TypedMutationObservation>)>;
#[cfg(feature = "own-o0-typed-sequence-profile-model")]
pub(in crate::o0) struct MutationRows {
    pub(in crate::o0) growth: usize,
    pub(in crate::o0) rows: Vec<(Vec<A>, Option<u64>)>,
    pub(in crate::o0) statuses: BTreeSet<u8>,
}
#[cfg(feature = "own-o0-typed-sequence-profile-model")]
fn replay(linked: &LinkedMutation<'_, '_>) -> std::result::Result<MutationEvidence, OwnO0Error> {
    use crate::typed_mutation_compare::{
        CompareFailure, compare_all, compare_case, is_exhausted_diagnostic,
    };
    let plan = linked.plan;
    let k = plan.max_growth_responses();
    let mut called = false;
    let excess = vec![A::Available; k + 1];
    if !matches!(
        compare_case(plan, linked.descriptor(), &excess, |_| {
            called = true;
            Err("unexpected excessive callback".into())
        }),
        Err(CompareFailure::OutsideSchedule)
    ) || called
    {
        return Err(OwnO0Error::ModelRejected(err(
            "mutation excessive preflight did not reject before decode",
        )));
    }
    let mut evidence = MutationEvidence::new();
    let coverage = compare_all(plan, linked.descriptor(), |schedule| {
        let actual = linked.observe(schedule);
        evidence.push((schedule.to_vec(), actual.clone()));
        actual
    })
    .map_err(|why| OwnO0Error::ModelRejected(why.to_string()))?;
    // The original comparator admits a negative decoder result only for the
    // independently established exact missing-response case. Check the
    // callback inventory, including full-value and consumption evidence.
    let mut seen = BTreeSet::new();
    let mut complete = 0;
    let mut incomplete = 0;
    for (schedule, actual) in &evidence {
        let mask = schedule.iter().fold(0usize, |n, &response| {
            2 * n + usize::from(response == A::Available)
        });
        if schedule.len() > k || !seen.insert((schedule.len(), mask)) {
            return Err(OwnO0Error::BindingRejected(err(
                "mutation replay schedule inventory differs",
            )));
        }
        if schedule.len() == k {
            let Some(full) = coverage.full.iter().find(|f| f.schedule == *schedule) else {
                return Err(OwnO0Error::BindingRejected(err(
                    "mutation full proof history absent",
                )));
            };
            let Ok(a) = actual else {
                return Err(OwnO0Error::ModelRejected(err("mutation full row rejected")));
            };
            if a.elf.exit_arg != u64::from(full.status) || a.allocations_consumed != full.consumed {
                return Err(OwnO0Error::BindingRejected(err(
                    "mutation full actual/proof row differs",
                )));
            }
        } else {
            match actual {
                Ok(_) => complete += 1,
                Err(why) if is_exhausted_diagnostic(why) => incomplete += 1,
                Err(_) => {
                    return Err(OwnO0Error::ModelRejected(err(
                        "mutation nonexhaustion rejection in replay",
                    )));
                }
            }
        }
    }
    if evidence.len() != (1usize << (k + 1)) - 1
        || coverage.full.len() != 1usize << k
        || (complete, incomplete) != (coverage.shorter_complete, coverage.shorter_incomplete)
    {
        return Err(OwnO0Error::BindingRejected(err(
            "mutation exact complete/prefix coverage differs",
        )));
    }
    Ok(evidence)
}

#[cfg(feature = "own-o0-typed-sequence-profile-model")]
pub(in crate::o0) fn model_rows(
    proof: &VerifiedSequenceModule,
    selected: Profile,
) -> std::result::Result<MutationRows, OwnO0Error> {
    if !matches!(selected, Profile::Pop | Profile::Replace) {
        return Err(OwnO0Error::RouteRejected(err(
            "original SingleMixed model unavailable",
        )));
    }
    // The enclosing original typed-sequence dispatch selected the stored-site
    // route already; prepare only that plan. Separate preflight/binding/model
    // diagnostics without retrying another producer.
    with_selected_caller(proof, selected, |caller| {
        let result = (|| {
            let linked = LinkedMutation::new(caller).map_err(OwnO0Error::BindingRejected)?;
            let evidence = replay(&linked)?;
            if replay(&linked)? != evidence {
                return Err(OwnO0Error::BindingRejected(err(
                    "mutation exact same-held replay differs",
                )));
            }
            let growth = linked.plan.max_growth_responses();
            let statuses = evidence
                .iter()
                .filter(|(s, _)| s.len() == growth)
                .filter_map(|(_, a)| a.as_ref().ok().map(|a| a.elf.exit))
                .collect();
            let rows = evidence
                .into_iter()
                .map(|(s, actual)| (s, actual.ok().map(|a| a.elf.exit_arg)))
                .collect();
            linked.finish().map_err(OwnO0Error::BindingRejected)?;
            Ok(MutationRows {
                growth,
                rows,
                statuses,
            })
        })();
        Ok(result)
    })
    .map_err(OwnO0Error::RouteRejected)?
}

//! Private original one-frame typed Vector caller. This does not
//! construct an object/ELF, link a runtime, run a CPU, or authorize output.
//! Unlike the composed route, this uses the exact original single-frame plan.
use super::asm::{
    Assembler, CellWidth, Condition as C, FrameLayout, FunctionId, Label, RawCell, Register as R,
    RelocatableFunction, StackSlot,
};
use crate::typed_graph_common::{CAP, MAX_EVENTS, graph_frame, required_primitives};
use rable_logic::{
    ByteSequenceExit as Exit, ByteSequenceInstruction as I, ByteSequenceOperand as O,
    PreparedTypedMachineLayout, TypedMachineRole as Role, VerifiedSequenceModule,
};
use rable_mir::{Ty, owned_sequence as ir};
use rable_semantics::{
    ResourceFixturePrimitive as P, TypedGraphFixtureFrame, TypedSampleCallSite, TypedSampleCopy,
    TypedSampleFixtureFrame, TypedSampleMarker, TypedSampleOwner,
};
use std::collections::{BTreeMap, BTreeSet};

type Result<T> = std::result::Result<T, String>;
fn err(s: &str) -> String {
    format!("private single Vector caller: {s}")
}
fn narrow(n: usize) -> Result<u16> {
    u16::try_from(n).map_err(|_| err("source index overflow"))
}
fn asm<T>(v: std::result::Result<T, super::asm::AsmError>) -> Result<T> {
    v.map_err(|e| err(&e.to_string()))
}
const CATALOG: [P; 7] = [
    P::New,
    P::Cap,
    P::Grow,
    P::Push,
    P::Len,
    P::Read,
    P::Release,
];
// Function IDs are private unresolved relocation identities, NOT addresses.
fn target(p: P) -> FunctionId {
    FunctionId::new(CATALOG.iter().position(|v| *v == p).unwrap() + 1)
}
const PRIVATE_WORDS: usize = 10; // 64-byte stage, capacity, saved return/token

#[derive(Debug)]
pub(crate) struct SingleVectorCaller<'a, 'g> {
    plan: &'a PreparedTypedMachineLayout<'g>,
    body: RelocatableFunction,
    descriptor: TypedGraphFixtureFrame,
}
impl<'a, 'g> SingleVectorCaller<'a, 'g> {
    pub(crate) fn descriptor(&self) -> &TypedGraphFixtureFrame {
        &self.descriptor
    }
    pub(crate) fn text(&self) -> &[u8] {
        self.body.raw_text()
    }
    /// Validate captured machine locations and source-role identity again.
    /// This does not establish semantic correctness of the remaining bytes.
    pub(crate) fn check_capture(
        &self,
        bytes: &[u8],
        descriptor: &TypedGraphFixtureFrame,
    ) -> Result<()> {
        if descriptor != &self.descriptor || bytes != self.text() {
            return Err(err("detached caller bytes or descriptor"));
        }
        if self.body.frame().frame_bytes() != descriptor.frame_size
            || descriptor.slot_offset != 0
            || descriptor.marker_slot as u32 * 8 != self.plan.frame_bytes()
            || descriptor.slot_words != descriptor.marker_slot + 1
            || self.body.call_sites().len() != descriptor.calls.len()
        {
            return Err(err("caller frame/call inventory differs"));
        }
        let mut ranges = Vec::new();
        for (c, s) in self.body.call_sites().iter().zip(&descriptor.calls) {
            let start = s.offset as usize;
            if c.opcode_offset != start
                || c.return_offset != start + 5
                || c.target != target(s.operation)
                || bytes.get(start..start + 5) != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err(err("unresolved caller call target/site differs"));
            }
            ranges.push((start, start + 5));
        }
        let disp =
            (-(descriptor.frame_size as i32) + i32::from(descriptor.marker_slot) * 8).to_le_bytes();
        let mut values = BTreeSet::new();
        for m in &descriptor.markers {
            let start = m.start as usize;
            let end = m.end as usize;
            if end != start + 7
                || start < 10
                || !values.insert(m.value)
                || bytes.get(start..start + 3) != Some(&[0x48, 0x89, 0x85])
                || bytes.get(start + 3..end) != Some(&disp)
                || bytes.get(start - 10..start - 8) != Some(&[0x48, 0xb8])
                || bytes.get(start - 8..start) != Some(&m.value.to_le_bytes())
            {
                return Err(err("exact marker store/constant differs"));
            }
            ranges.push((start, end));
        }
        ranges.sort_unstable();
        if ranges.windows(2).any(|p| p[0].1 > p[1].0) || ranges.len() + 2 > MAX_EVENTS {
            return Err(err("overlapping/beyond-bound machine captures"));
        }
        Ok(())
    }
}
#[derive(Clone, Copy)]
enum OriginalLayout<'a, 'g> {
    Ordinary(&'a PreparedTypedMachineLayout<'g>),
    #[cfg(any(
        all(test, feature = "own-o0-typed-mutation-model"),
        feature = "own-o0-typed-sequence-profile-model"
    ))]
    Mutation(&'a rable_logic::PreparedTypedMutationMachineLayout<'g>),
}
impl OriginalLayout<'_, '_> {
    fn slots(&self) -> &[rable_logic::TypedMachineSlot] {
        match self {
            Self::Ordinary(p) => p.slots(),
            #[cfg(any(
                all(test, feature = "own-o0-typed-mutation-model"),
                feature = "own-o0-typed-sequence-profile-model"
            ))]
            Self::Mutation(p) => p.slots(),
        }
    }
    fn layout(&self, shape: usize) -> Option<&rable_logic::NativeSequenceLayout<'_>> {
        match self {
            Self::Ordinary(p) => p.graph().prepared().layout(shape),
            #[cfg(any(
                all(test, feature = "own-o0-typed-mutation-model"),
                feature = "own-o0-typed-sequence-profile-model"
            ))]
            Self::Mutation(p) => p.layout(shape),
        }
    }
    fn frame_bytes(&self) -> u32 {
        match self {
            Self::Ordinary(p) => p.frame_bytes(),
            #[cfg(any(
                all(test, feature = "own-o0-typed-mutation-model"),
                feature = "own-o0-typed-sequence-profile-model"
            ))]
            Self::Mutation(p) => p.frame_bytes(),
        }
    }
    fn reserve_byte_target(&self, block: usize, op: usize) -> Option<u64> {
        match self {
            Self::Ordinary(p) => p.reserve_byte_target(block, op),
            #[cfg(any(
                all(test, feature = "own-o0-typed-mutation-model"),
                feature = "own-o0-typed-sequence-profile-model"
            ))]
            Self::Mutation(p) => p.reserve_byte_target(block, op),
        }
    }
    fn read_byte_range(&self, block: usize, op: usize) -> Option<std::ops::Range<u64>> {
        match self {
            Self::Ordinary(p) => p.read_byte_range(block, op),
            #[cfg(any(
                all(test, feature = "own-o0-typed-mutation-model"),
                feature = "own-o0-typed-sequence-profile-model"
            ))]
            Self::Mutation(p) => p.read_byte_range(block, op),
        }
    }
}

struct Lower<'a, 'g> {
    plan: OriginalLayout<'a, 'g>,
    frame: FrameLayout,
    a: Assembler,
    labels: BTreeMap<usize, Label>,
    trap: Label,
    calls: Vec<TypedSampleCallSite>,
    markers: Vec<TypedSampleMarker>,
    block: usize,
    op: usize,
    ordinal: usize,
}
impl Lower<'_, '_> {
    fn slot(&self, offset: usize) -> Result<StackSlot> {
        if !offset.is_multiple_of(8) || offset >= self.frame.frame_bytes() as usize {
            return Err(err("unaligned or outside private frame"));
        }
        asm(self
            .frame
            .slot(self.frame.frame_bytes() as usize / 8 - 1 - offset / 8))
    }
    fn cell(&self, offset: usize) -> Result<RawCell> {
        if offset >= self.frame.frame_bytes() as usize {
            return Err(err("byte outside private frame"));
        }
        let word = self.frame.frame_bytes() as usize / 8 - 1 - offset / 8;
        let region = asm(self.frame.region(word, 1))?;
        asm(region.raw_cell(0, offset % 8, CellWidth::B1))
    }
    fn role(&self, i: usize) -> Result<rable_logic::TypedMachineSlot> {
        self.plan
            .slots()
            .get(i)
            .copied()
            .ok_or_else(|| err("missing source role"))
    }
    fn owner(&self, i: usize, write: bool) -> Result<(usize, StackSlot)> {
        let slot = self.role(i)?;
        if let Role::Owner { shape, mutable } = slot.role()
            && (!write || mutable)
            && slot.width() == 8
        {
            Ok((shape, self.slot(slot.offset() as usize)?))
        } else {
            Err(err("wrong original owner role"))
        }
    }
    fn copy(&self, i: usize) -> Result<(usize, usize, usize)> {
        let slot = self.role(i)?;
        if let Role::Copy { shape, .. } = slot.role() {
            Ok((shape, slot.offset() as usize, slot.width() as usize))
        } else {
            Err(err("wrong original Copy role"))
        }
    }
    fn stride(&self, shape: usize) -> Result<usize> {
        self.plan
            .layout(shape)
            .map(|p| p.stride() as usize)
            .filter(|n| (1..=64).contains(n))
            .ok_or_else(|| err("shape stride outside bound"))
    }
    fn ty(&self, shape: usize, ty: Ty) -> bool {
        self.plan.layout(shape).is_some_and(|p| p.ty() == &ty)
    }
    fn stage(&self) -> usize {
        self.plan.frame_bytes() as usize + 8
    }
    fn cap(&self) -> Result<StackSlot> {
        self.slot(self.stage() + 64)
    }
    fn saved(&self) -> Result<StackSlot> {
        self.slot(self.stage() + 72)
    }
    fn imm(&mut self, n: u64) -> Result<()> {
        asm(self.a.mov_imm(R::Rax, n))
    }
    fn cmp(&mut self, n: u64) -> Result<()> {
        asm(self.a.mov_imm(R::Rcx, n))?;
        asm(self.a.cmp(R::Rax, R::Rcx))
    }
    fn require(&mut self, n: u64, bad: C) -> Result<()> {
        self.cmp(n)?;
        asm(self.a.jcc(bad, self.trap))
    }
    fn multiple(&mut self, stride: usize) -> Result<()> {
        let ok = asm(self.a.new_label())?;
        for n in (0..=CAP as usize).step_by(stride) {
            self.cmp(n as u64)?;
            asm(self.a.jcc(C::Eq, ok))?;
        }
        asm(self.a.jmp(self.trap))?;
        asm(self.a.bind(ok))
    }
    fn load_byte(&mut self, off: usize) -> Result<()> {
        let c = self.cell(off)?;
        asm(self.a.load_raw_cell(R::Rax, c))
    }
    fn store_byte(&mut self, off: usize) -> Result<()> {
        let c = self.cell(off)?;
        asm(self.a.store_raw_cell(c, R::Rax))
    }
    fn canonical(&mut self, shape: usize, base: usize) -> Result<()> {
        let offsets = self
            .plan
            .layout(shape)
            .ok_or_else(|| err("shape absent"))?
            .leaves()
            .iter()
            .filter(|l| l.ty() == &Ty::Bool)
            .map(|l| l.offset() as usize)
            .collect::<Vec<_>>();
        for i in offsets {
            self.load_byte(base + i)?;
            self.require(1, C::Above)?;
        }
        Ok(())
    }
    // Snapshot the complete active operand, including aliases, before any
    // write to a source role or runtime call.
    fn operand(&mut self, value: &O) -> Result<usize> {
        let stage = self.stage();
        let shape = match value {
            O::Literal(v) => {
                if v.bytes.len() != self.stride(v.shape)? {
                    return Err(err("literal extent"));
                }
                for (i, b) in v.bytes.iter().enumerate() {
                    self.imm(u64::from(*b))?;
                    self.store_byte(stage + i)?;
                }
                v.shape
            }
            O::Local(i) => {
                let (shape, offset, width) = self.copy(*i)?;
                if width != self.stride(shape)? {
                    return Err(err("Copy extent"));
                }
                for i in 0..width {
                    self.load_byte(offset + i)?;
                    self.store_byte(stage + i)?;
                }
                shape
            }
        };
        self.canonical(shape, stage)?;
        Ok(shape)
    }
    fn copy_from_stage(&mut self, dest: usize, shape: usize, start: usize) -> Result<()> {
        let (actual, offset, width) = self.copy(dest)?;
        if actual != shape || width != self.stride(shape)? || start + width > 64 {
            return Err(err("destination shape or range"));
        }
        let base = self.stage() + start;
        self.canonical(shape, base)?;
        for i in 0..width {
            self.load_byte(base + i)?;
            self.store_byte(offset + i)?;
        }
        Ok(())
    }
    fn put_bool(&mut self, dest: usize) -> Result<()> {
        let (shape, off, width) = self.copy(dest)?;
        if width != 1 || !self.ty(shape, Ty::Bool) {
            return Err(err("not a Bool result"));
        }
        self.require(1, C::Above)?;
        self.store_byte(off)
    }
    fn vacant(&mut self, slot: StackSlot) -> Result<()> {
        asm(self.a.load(R::Rax, slot))?;
        self.require(0, C::Ne)
    }
    fn token_arg(&mut self, slot: StackSlot) -> Result<()> {
        asm(self.a.load(R::Rax, slot))?;
        self.require(0, C::LessEq)?;
        asm(self.a.mov_reg(R::Rdi, R::Rax))
    }
    fn call(&mut self, p: P, owner: usize, lane: Option<u16>) -> Result<()> {
        let call = asm(self.a.call_local(target(p)))?;
        self.calls.push(TypedSampleCallSite {
            offset: u32::try_from(call.opcode_offset).map_err(|_| err("call offset"))?,
            operation: p,
            owner: narrow(owner)?,
            block: narrow(self.block)?,
            instruction: narrow(self.op)?,
            ordinal: narrow(self.ordinal)?,
            lane,
        });
        self.ordinal += 1;
        Ok(())
    }
    fn marker(&mut self, instruction: Option<usize>) -> Result<()> {
        let value = (self.calls.len() + self.markers.len() + 1) as u64;
        self.imm(value)?;
        let slot = self.slot(self.plan.frame_bytes() as usize)?;
        let start = self.a.position() as u32;
        asm(self.a.store(slot, R::Rax))?;
        self.markers.push(TypedSampleMarker {
            start,
            end: self.a.position() as u32,
            block: narrow(self.block)?,
            instruction: instruction.map(narrow).transpose()?,
            value,
        });
        Ok(())
    }
    fn instruction(&mut self, op: &I) -> Result<()> {
        match op {
            I::Copy { dest, value } => {
                let shape = self.operand(value)?;
                self.copy_from_stage(*dest, shape, 0)?;
            }
            I::Project {
                source,
                dest,
                start,
                end,
                ..
            } => {
                let shape = self.operand(&O::Local(*source))?;
                let (ds, _, width) = self.copy(*dest)?;
                if *end > self.stride(shape)? || start.checked_add(width) != Some(*end) {
                    return Err(err("projection range"));
                }
                self.copy_from_stage(*dest, ds, *start)?;
            }
            I::Empty { owner } => {
                let (_, slot) = self.owner(*owner, false)?;
                self.vacant(slot)?;
                self.imm(0)?;
                asm(self.a.mov_reg(R::Rdi, R::Rax))?;
                self.call(P::New, *owner, None)?;
                self.require(0, C::LessEq)?;
                asm(self.a.store(slot, R::Rax))?;
            }
            I::Reserve { owner, success, .. } => {
                let (shape, slot) = self.owner(*owner, true)?;
                let stride = self.stride(shape)?;
                let count = self
                    .plan
                    .reserve_byte_target(self.block, self.op)
                    .filter(|n| *n <= CAP && n.is_multiple_of(stride as u64))
                    .ok_or_else(|| err("reserve extent"))?;
                self.token_arg(slot)?;
                self.call(P::Cap, *owner, None)?;
                self.multiple(stride)?;
                if count == 0 {
                    self.imm(1)?;
                } else {
                    let yes = asm(self.a.new_label())?;
                    let join = asm(self.a.new_label())?;
                    self.cmp(count)?;
                    asm(self.a.jcc(C::AboveEq, yes))?;
                    self.token_arg(slot)?;
                    self.imm(count)?;
                    asm(self.a.mov_reg(R::Rsi, R::Rax))?;
                    self.call(P::Grow, *owner, None)?;
                    self.cmp(0)?;
                    asm(self.a.jcc(C::Eq, yes))?;
                    self.require((-7i64) as u64, C::Ne)?;
                    self.imm(0)?;
                    asm(self.a.jmp(join))?;
                    asm(self.a.bind(yes))?;
                    self.imm(1)?;
                    asm(self.a.bind(join))?;
                }
                self.put_bool(*success)?;
            }
            I::Push {
                owner,
                value,
                success,
            } => {
                let (shape, slot) = self.owner(*owner, true)?;
                let stride = self.stride(shape)?;
                if self.operand(value)? != shape {
                    return Err(err("push source shape"));
                }
                self.token_arg(slot)?;
                self.call(P::Cap, *owner, None)?;
                self.multiple(stride)?;
                let cap = self.cap()?;
                asm(self.a.store(cap, R::Rax))?;
                self.token_arg(slot)?;
                self.call(P::Len, *owner, None)?;
                self.multiple(stride)?;
                asm(self.a.load(R::Rcx, cap))?;
                asm(self.a.cmp(R::Rax, R::Rcx))?;
                asm(self.a.jcc(C::Above, self.trap))?;
                asm(self.a.mov_imm(R::Rcx, stride as u64))?;
                asm(self.a.add(R::Rax, R::Rcx))?;
                asm(self.a.load(R::Rcx, cap))?;
                asm(self.a.cmp(R::Rax, R::Rcx))?;
                let no = asm(self.a.new_label())?;
                let join = asm(self.a.new_label())?;
                asm(self.a.jcc(C::Above, no))?;
                for i in 0..stride {
                    self.token_arg(slot)?;
                    self.load_byte(self.stage() + i)?;
                    asm(self.a.mov_reg(R::Rsi, R::Rax))?;
                    self.call(P::Push, *owner, Some(narrow(i)?))?;
                    self.require(0, C::Ne)?;
                }
                self.imm(1)?;
                asm(self.a.jmp(join))?;
                asm(self.a.bind(no))?;
                self.imm(0)?;
                asm(self.a.bind(join))?;
                self.put_bool(*success)?;
            }
            I::At { owner, dest, .. } => {
                let (shape, slot) = self.owner(*owner, false)?;
                let stride = self.stride(shape)?;
                let range = self
                    .plan
                    .read_byte_range(self.block, self.op)
                    .filter(|r| r.end <= CAP && r.start.checked_add(stride as u64) == Some(r.end))
                    .ok_or_else(|| err("read extent"))?;
                self.token_arg(slot)?;
                self.call(P::Len, *owner, None)?;
                self.multiple(stride)?;
                self.require(range.end, C::Below)?;
                for (i, offset) in range.enumerate() {
                    self.token_arg(slot)?;
                    self.imm(offset)?;
                    asm(self.a.mov_reg(R::Rsi, R::Rax))?;
                    self.call(P::Read, *owner, Some(narrow(i)?))?;
                    self.require(255, C::Above)?;
                    self.store_byte(self.stage() + i)?;
                }
                self.copy_from_stage(*dest, shape, 0)?;
            }
            I::Len { owner, dest } => {
                let (shape, slot) = self.owner(*owner, false)?;
                let stride = self.stride(shape)?;
                let (result, off, width) = self.copy(*dest)?;
                if !self.ty(result, Ty::U64) || width != 8 {
                    return Err(err("Len result"));
                }
                self.token_arg(slot)?;
                self.call(P::Len, *owner, None)?;
                let join = asm(self.a.new_label())?;
                // Exactly enumerate aligned finite lengths; no division or truncation.
                for n in 0..=CAP as usize / stride {
                    let next = asm(self.a.new_label())?;
                    self.cmp((n * stride) as u64)?;
                    asm(self.a.jcc(C::Ne, next))?;
                    self.imm(n as u64)?;
                    asm(self.a.jmp(join))?;
                    asm(self.a.bind(next))?;
                }
                asm(self.a.jmp(self.trap))?;
                asm(self.a.bind(join))?;
                let s = self.slot(off)?;
                asm(self.a.store(s, R::Rax))?;
            }
            I::Move { source, dest } => {
                let (s, src) = self.owner(*source, false)?;
                let (d, dst) = self.owner(*dest, false)?;
                if s != d {
                    return Err(err("move shape"));
                }
                self.token_arg(src)?;
                let saved = self.saved()?;
                asm(self.a.store(saved, R::Rax))?;
                self.vacant(dst)?;
                self.imm(0)?;
                asm(self.a.store(src, R::Rax))?;
                asm(self.a.load(R::Rax, saved))?;
                asm(self.a.store(dst, R::Rax))?;
            }
            I::Drop { owner } => {
                let (_, slot) = self.owner(*owner, false)?;
                self.token_arg(slot)?;
                self.call(P::Release, *owner, None)?;
                self.require(0, C::Ne)?;
                self.imm(0)?;
                asm(self.a.store(slot, R::Rax))?;
            }
        }
        Ok(())
    }
    fn op(&mut self, op: &I) -> Result<()> {
        self.instruction(op)?;
        self.marker(Some(self.op))
    }
}

pub(crate) fn emit<'a, 'g>(
    proof: &'a VerifiedSequenceModule,
    plan: &'a PreparedTypedMachineLayout<'g>,
) -> Result<SingleVectorCaller<'a, 'g>> {
    let source = proof.module();
    if !std::ptr::eq(proof, plan.graph().prepared().verified_module())
        || source.functions.len() != 1
        || source.entry != 0
    {
        return Err(err("detached or not original single frame"));
    }
    let f = &source.functions[0];
    if f.name != "main"
        || !f.params.is_empty()
        || f.effects != [ir::Effect::Alloc]
        || !matches!(f.result,ir::FunctionResult::Copy(s) if source.shapes.get(s)==Some(&Ty::U8))
        || f.entry != plan.graph().entry()
        || f.locals.len() != plan.slots().len()
        || f.blocks.len() != plan.graph().blocks().len()
    {
        return Err(err("original closed caller ABI differs"));
    }
    let required = required_primitives(plan)?;
    if !plan.frame_bytes().is_multiple_of(8)
        || plan.schedule().first() != Some(&plan.graph().entry())
    {
        return Err(err("original frame/order"));
    }
    let words = plan.frame_bytes() as usize / 8 + 1;
    // Keep the full original explicit region plus disjoint scratch within
    // the existing assembler limit. No widened frame admission.
    let total = (words + PRIVATE_WORDS + 1) & !1;
    let frame = asm(FrameLayout::new(total))?;
    let mut owners = Vec::new();
    let mut copies = Vec::new();
    let mut offset = 0;
    for (i, (decl, slot)) in f.locals.iter().zip(plan.slots()).enumerate() {
        let (shape, role) = match decl.kind {
            ir::LocalKind::Owner(o) if o.flavor == ir::OwnerFlavor::Vector => (
                o.shape,
                Role::Owner {
                    shape: o.shape,
                    mutable: decl.mutable,
                },
            ),
            ir::LocalKind::Value(s) => (
                s,
                Role::Copy {
                    shape: s,
                    mutable: decl.mutable,
                },
            ),
            _ => return Err(err("not original ordinary Vector role")),
        };
        let layout = plan
            .graph()
            .prepared()
            .layout(shape)
            .ok_or_else(|| err("role shape absent"))?;
        let stride = layout.stride() as u32;
        let width = if matches!(role, Role::Owner { .. }) {
            8
        } else {
            stride
        };
        if !(1..=64).contains(&stride)
            || source.shapes.get(shape) != Some(layout.ty())
            || slot.role() != role
            || slot.offset() != offset
            || slot.width() != width
            || slot.reserved_width() != ((width + 7) & !7)
        {
            return Err(err("exact original role geometry"));
        }
        let local = narrow(i)?;
        let cell = narrow(offset as usize / 8)?;
        let shape = narrow(shape)?;
        match role {
            Role::Owner { .. } => owners.push(TypedSampleOwner {
                local,
                slot: cell,
                shape,
                stride: narrow(stride as usize)?,
            }),
            Role::Copy { .. } => copies.push(TypedSampleCopy {
                local,
                slot: cell,
                shape,
                width: narrow(width as usize)?,
            }),
        };
        offset += slot.reserved_width();
    }
    if offset != plan.frame_bytes() {
        return Err(err("explicit source extent differs"));
    }
    let mut a = Assembler::new();
    let trap = asm(a.new_label())?;
    let mut labels = BTreeMap::new();
    for &i in plan.schedule() {
        if labels.insert(i, asm(a.new_label())?).is_some() {
            return Err(err("duplicate source block"));
        }
    }
    asm(a.prologue(frame))?;
    let mut lower = Lower {
        plan: OriginalLayout::Ordinary(plan),
        frame,
        a,
        labels,
        trap,
        calls: Vec::new(),
        markers: Vec::new(),
        block: 0,
        op: 0,
        ordinal: 0,
    };
    for owner in &owners {
        let (_, slot) = lower.owner(owner.local as usize, false)?;
        lower.imm(0)?;
        asm(lower.a.store(slot, R::Rax))?;
    }
    for &id in plan.schedule() {
        lower.block = id;
        asm(lower.a.bind(lower.labels[&id]))?;
        let block = plan
            .graph()
            .blocks()
            .get(id)
            .ok_or_else(|| err("source block missing"))?;
        for (i, op) in block.instructions.iter().enumerate() {
            lower.op = i;
            lower.ordinal = 0;
            lower.op(op)?;
        }
        match &block.exit {
            Exit::Goto(next) => asm(lower
                .a
                .jmp(*lower.labels.get(next).ok_or_else(|| err("goto target"))?))?,
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let shape = lower.operand(condition)?;
                if !lower.ty(shape, Ty::Bool) {
                    return Err(err("branch not Bool"));
                }
                lower.load_byte(lower.stage())?;
                lower.cmp(0)?;
                asm(lower.a.jcc(
                    C::Ne,
                    *lower
                        .labels
                        .get(then_block)
                        .ok_or_else(|| err("then target"))?,
                ))?;
                asm(lower.a.jmp(
                    *lower
                        .labels
                        .get(else_block)
                        .ok_or_else(|| err("else target"))?,
                ))?;
            }
            Exit::Return(value) => {
                let shape = lower.operand(value)?;
                if !lower.ty(shape, Ty::U8) {
                    return Err(err("return not u8"));
                }
                for owner in &owners {
                    let (_, slot) = lower.owner(owner.local as usize, false)?;
                    lower.vacant(slot)?;
                }
                lower.marker(None)?;
                lower.load_byte(lower.stage())?;
                asm(lower.a.explicit_resource_epilogue())?;
            }
        }
    }
    asm(lower.a.bind(trap))?;
    asm(lower.a.trap())?;
    let calls = lower.calls;
    let markers = lower.markers;
    if calls.iter().map(|c| c.operation).collect::<BTreeSet<_>>() != required {
        return Err(err("primitive inventory differs"));
    }
    let body = asm(lower.a.finish_relocatable(FunctionId::new(0)))?;
    let descriptor = graph_frame(
        plan,
        TypedSampleFixtureFrame {
            frame_size: frame.frame_bytes(),
            slot_offset: 0,
            slot_words: narrow(words)?,
            owners,
            calls,
            copies,
            marker_slot: narrow(words - 1)?,
            markers,
        },
    )?;
    let caller = SingleVectorCaller {
        plan,
        body,
        descriptor,
    };
    caller.check_capture(caller.text(), caller.descriptor())?;
    Ok(caller)
}

#[cfg(any(
    feature = "own-o0-single-mutation-held-preflight",
    feature = "own-o0-single-ordinary-held-preflight"
))]
use super::held_sequence_descriptors as held_descriptors;

// Linked observation is a separate private, feature-gated model prerequisite.
#[cfg(feature = "own-o0-typed-vector-model")]
pub(crate) mod linked;

#[cfg(any(
    all(test, feature = "own-o0-typed-mutation-model"),
    feature = "own-o0-typed-sequence-profile-model"
))]
pub(crate) mod mutation;

// Strictly private non-executing metadata fixture: no production publication
// authority, including for the legacy native-required original profiles.
#[cfg(all(test, feature = "own-o0-single-typed-sequence-artifact"))]
mod metadata_stage;

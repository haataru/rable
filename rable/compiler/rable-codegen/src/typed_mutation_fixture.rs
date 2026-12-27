//! Exact bounded typed mutation emitter, separate from legacy typed and resource entry paths.
//! The model-only test image and the production gate retain independent originals.
use super::*;
use cranelift_codegen::{
    CompiledCode, FinalizedRelocTarget,
    binemit::Reloc,
    ir::{
        InstBuilder, TrapCode, Value,
        condcodes::IntCC,
        types::{I8, I64},
    },
};
use cranelift_module::FuncId;
use cranelift_object::object::{
    Object, ObjectSection, ObjectSymbol, SymbolKind, read::elf::ElfFile64,
};
use rable_logic::{
    ByteMutationExit, ByteSequenceExit, ByteSequenceInstruction, ByteSequenceOperand,
    PreparedTypedMutationMachineLayout, TypedMachineRole, TypedMutationCallGuard as Guard,
    TypedMutationExitKind as Kind, TypedMutationExitOperation as Operation,
    TypedMutationMachineSite as Site, TypedMutationMarkerOutcome as Outcome,
    TypedMutationPrimitive as P, TypedMutationProfile as Profile,
};
use rable_semantics as model;
#[cfg(test)]
use rable_semantics::{
    ResourceFixtureAllocation, TypedMutationObservation, model_closed_typed_mutation_elf,
};
use rable_semantics::{
    TypedGraphShape, TypedMutationCallSite, TypedMutationExitSite, TypedMutationFixtureFrame,
    TypedMutationMarkerSite, TypedSampleCopy, TypedSampleOwner,
};

const CAP: u64 = 64;
const MAX_EVENTS: usize = 4096;
const TRAP: TrapCode = TrapCode::unwrap_user(1);
// Private closed ABI only: legacy byte table remains unchanged.
const PRIMITIVES: [(P, &str, usize); 9] = [
    (P::New, "rable_buffer_new", 1),
    (P::Cap, "rable_buffer_cap", 1),
    (P::Grow, "rable_buffer_grow", 2),
    (P::Push, "rable_buffer_push", 2),
    (P::Len, "rable_buffer_len", 1),
    (P::Read, "rable_buffer_read", 2),
    (P::Release, "rable_buffer_release", 1),
    (P::Write, "rable_buffer_write", 3),
    (P::TruncateTail, "rable_buffer_truncate_tail", 3),
];

pub(super) fn model_site(site: Site) -> model::TypedMutationSite {
    match site {
        Site::Instruction { block, op } => model::TypedMutationSite::Instruction { block, op },
        Site::Return { block } => model::TypedMutationSite::Return { block },
        Site::Exit { block, kind } => model::TypedMutationSite::Exit {
            block,
            kind: match kind {
                Kind::Pop => model::TypedMutationExitKind::Pop,
                Kind::Replace => model::TypedMutationExitKind::Replace,
            },
        },
    }
}
pub(super) fn model_primitive(p: P) -> model::TypedMutationPrimitive {
    use model::TypedMutationPrimitive as M;
    match p {
        P::New => M::New,
        P::Cap => M::Cap,
        P::Grow => M::Grow,
        P::Push => M::Push,
        P::Len => M::Len,
        P::Read => M::Read,
        P::Release => M::Release,
        P::Write => M::Write,
        P::TruncateTail => M::TruncateTail,
    }
}
pub(super) fn model_guard(g: Guard) -> model::TypedMutationCallGuard {
    use model::TypedMutationCallGuard as M;
    match g {
        Guard::Always => M::Always,
        Guard::GrowNeeded => M::GrowNeeded,
        Guard::PushFits => M::PushFits,
        Guard::Some => M::Some,
    }
}
pub(super) fn model_outcome(o: Outcome) -> model::TypedMutationMarkerOutcome {
    use model::TypedMutationMarkerOutcome as M;
    match o {
        Outcome::Ordinary => M::Ordinary,
        Outcome::Some => M::Some,
        Outcome::None => M::None,
    }
}
pub(super) fn exit_descriptor(e: rable_logic::TypedMutationExitSite) -> TypedMutationExitSite {
    TypedMutationExitSite {
        block: e.block,
        owner: e.owner,
        dest: e.dest,
        shape: e.shape,
        stride: e.stride,
        some_block: e.some_block,
        none_block: e.none_block,
        operation: match e.operation {
            Operation::Pop => model::TypedMutationExitOperation::Pop,
            Operation::Replace { index, range } => {
                model::TypedMutationExitOperation::Replace { index, range }
            }
        },
    }
}

fn primitive_index(p: P) -> Result<usize, String> {
    PRIMITIVES
        .iter()
        .position(|&(v, _, _)| v == p)
        .ok_or("unexpected typed fixture primitive".into())
}
fn narrow(v: usize) -> Result<u16, String> {
    u16::try_from(v).map_err(|_| "typed fixture index outside descriptor".into())
}

#[derive(Clone, Debug)]
enum Tag {
    Call {
        id: FuncId,
        site: TypedMutationCallSite,
    },
    Marker(TypedMutationMarkerSite),
}

struct Lower<'a, 'p, 'g> {
    b: FunctionBuilder<'a>,
    plan: &'p PreparedTypedMutationMachineLayout<'g>,
    slot: ir::StackSlot,
    blocks: BTreeMap<usize, ir::Block>,
    runtime_ids: &'p [Option<FuncId>; 9],
    runtime: &'p [Option<ir::FuncRef>; 9],
    tags: Vec<Tag>,
    block: usize,
    op: usize,
    ordinal: usize,
    site: Site,
    seen_markers: BTreeSet<(Site, Outcome)>,
}
impl Lower<'_, '_, '_> {
    fn constant(&mut self, n: u64) -> Value {
        self.b.ins().iconst(I64, n as i64)
    }
    fn require(&mut self, ok: Value) {
        self.b.ins().trapz(ok, TRAP);
    }
    fn equals(&mut self, v: Value, n: i64) -> Value {
        self.b.ins().icmp_imm(IntCC::Equal, v, n)
    }
    fn exact(&mut self, v: Value, n: i64) {
        let ok = self.equals(v, n);
        self.require(ok);
    }
    fn upper(&mut self, v: Value, n: u64) {
        let ok = self
            .b
            .ins()
            .icmp_imm(IntCC::UnsignedLessThanOrEqual, v, n as i64);
        self.require(ok);
    }
    fn slot_info(&self, local: usize) -> Result<(TypedMachineRole, u32, u32), String> {
        let s = self.plan.slots().get(local).ok_or("missing typed slot")?;
        Ok((s.role(), s.offset(), s.width()))
    }
    fn owner_shape(&self, local: usize, write: bool) -> Result<usize, String> {
        match self.slot_info(local)?.0 {
            TypedMachineRole::Owner { shape, mutable } if !write || mutable => Ok(shape),
            _ => Err("wrong typed fixture owner role".into()),
        }
    }
    fn copy_shape(&self, local: usize) -> Result<usize, String> {
        match self.slot_info(local)?.0 {
            TypedMachineRole::Copy { shape, .. } => Ok(shape),
            _ => Err("wrong typed fixture copy role".into()),
        }
    }
    fn offset(&self, local: usize, lane: u32, width: u32) -> Result<i32, String> {
        let (_, base, extent) = self.slot_info(local)?;
        if lane.checked_add(width).is_none_or(|end| end > extent) {
            return Err("typed lane outside role".into());
        }
        base.checked_add(lane)
            .and_then(|n| i32::try_from(n).ok())
            .ok_or("typed role offset overflow".into())
    }
    fn owner_load(&mut self, local: usize) -> Result<Value, String> {
        self.owner_shape(local, false)?;
        let off = self.offset(local, 0, 8)?;
        Ok(self.b.ins().stack_load(I64, self.slot, off))
    }
    fn owner_store(&mut self, local: usize, v: Value) -> Result<(), String> {
        self.owner_shape(local, false)?;
        let off = self.offset(local, 0, 8)?;
        self.b.ins().stack_store(v, self.slot, off);
        Ok(())
    }
    fn vacant(&mut self, local: usize) -> Result<(), String> {
        let v = self.owner_load(local)?;
        self.exact(v, 0);
        Ok(())
    }
    fn handle(&mut self, local: usize, write: bool) -> Result<Value, String> {
        self.owner_shape(local, write)?;
        let v = self.owner_load(local)?;
        let positive = self.b.ins().icmp_imm(IntCC::SignedGreaterThan, v, 0);
        self.require(positive);
        Ok(v)
    }
    fn clear(&mut self, local: usize) -> Result<(), String> {
        let zero = self.constant(0);
        self.owner_store(local, zero)
    }
    fn stride(&self, shape: usize) -> Result<u64, String> {
        let s = self
            .plan
            .layout(shape)
            .ok_or("missing typed fixture layout")?
            .stride();
        if !(1..=CAP).contains(&s) {
            return Err("unsupported typed stride".into());
        }
        Ok(s)
    }
    fn shape_is(&self, shape: usize, ty: Ty) -> bool {
        self.plan.layout(shape).is_some_and(|s| s.ty() == &ty)
    }
    fn canonical(&mut self, shape: usize, bytes: &[Value]) -> Result<(), String> {
        if bytes.len() as u64 != self.stride(shape)? {
            return Err("incomplete typed fixture value".into());
        }
        // Every lane is a zero-extended byte. Booleans additionally retain
        // exact canonical 0/1 representation within flat records.
        let bool_offsets = self
            .plan
            .layout(shape)
            .ok_or("missing typed layout")?
            .leaves()
            .iter()
            .filter(|leaf| leaf.ty() == &Ty::Bool)
            .map(|leaf| leaf.offset() as usize)
            .collect::<Vec<_>>();
        for i in bool_offsets {
            self.upper(*bytes.get(i).ok_or("missing bool lane")?, 1);
        }
        Ok(())
    }
    fn operand(&mut self, op: &ByteSequenceOperand) -> Result<(usize, Vec<Value>), String> {
        let (shape, bytes): (usize, Vec<Value>) = match op {
            ByteSequenceOperand::Literal(v) => (
                v.shape,
                v.bytes
                    .iter()
                    .map(|&byte| self.constant(u64::from(byte)))
                    .collect(),
            ),
            ByteSequenceOperand::Local(local) => {
                let shape = self.copy_shape(*local)?;
                let mut values = Vec::new();
                for lane in 0..self.stride(shape)? as u32 {
                    let off = self.offset(*local, lane, 1)?;
                    let byte = self.b.ins().stack_load(I8, self.slot, off);
                    values.push(self.b.ins().uextend(I64, byte));
                }
                (shape, values)
            }
        };
        self.canonical(shape, &bytes)?;
        Ok((shape, bytes))
    }
    fn copy_store(&mut self, dest: usize, shape: usize, bytes: &[Value]) -> Result<(), String> {
        if self.copy_shape(dest)? != shape {
            return Err("typed copy destination shape mismatch".into());
        }
        self.canonical(shape, bytes)?;
        for (lane, &v) in bytes.iter().enumerate() {
            let off = self.offset(dest, u32::try_from(lane).map_err(|_| "lane overflow")?, 1)?;
            let byte = self.b.ins().ireduce(I8, v);
            self.b.ins().stack_store(byte, self.slot, off);
        }
        Ok(())
    }
    fn put_bool(&mut self, dest: usize, v: Value) -> Result<(), String> {
        let shape = self.copy_shape(dest)?;
        if !self.shape_is(shape, Ty::Bool) {
            return Err("wrong typed result bool".into());
        }
        self.copy_store(dest, shape, &[v])
    }
    fn source_loc(&mut self, tag: Tag) -> Result<(), String> {
        if self.tags.len() >= MAX_EVENTS - 2 {
            return Err("typed fixture source tag budget exceeded".into());
        }
        let id = u32::try_from(self.tags.len() + 1).map_err(|_| "typed fixture tag budget")?;
        self.tags.push(tag);
        self.b.set_srcloc(ir::SourceLoc::new(id));
        Ok(())
    }
    fn primitive(
        &mut self,
        p: P,
        owner: usize,
        lane: Option<u16>,
        args: &[Value],
    ) -> Result<Value, String> {
        let i = primitive_index(p)?;
        let id = self.runtime_ids[i].ok_or("typed primitive absent from exact import set")?;
        let reference = self.runtime[i].ok_or("typed primitive absent from exact caller")?;
        if args.len() != PRIMITIVES[i].2 {
            return Err("typed primitive arity mismatch".into());
        }
        let guard = match self.site {
            Site::Exit { .. } if self.ordinal >= 2 => Guard::Some,
            _ if p == P::Grow => Guard::GrowNeeded,
            _ if p == P::Push => Guard::PushFits,
            _ => Guard::Always,
        };
        let expected = self
            .plan
            .call_sites(self.site)
            .get(self.ordinal)
            .ok_or("mutation call missing from sealed catalog")?;
        if expected.site != self.site
            || expected.primitive != p
            || expected.owner != narrow(owner)?
            || expected.lane != lane
            || expected.ordinal != narrow(self.ordinal)?
            || expected.guard != guard
        {
            return Err("mutation call differs from sealed catalog".into());
        }
        let site = TypedMutationCallSite {
            offset: 0,
            site: model_site(self.site),
            owner: expected.owner,
            primitive: model_primitive(p),
            ordinal: expected.ordinal,
            lane,
            guard: model_guard(guard),
        };
        self.ordinal = self
            .ordinal
            .checked_add(1)
            .ok_or("typed primitive ordinal overflow")?;
        self.source_loc(Tag::Call { id, site })?;
        let inst = self.b.ins().call(reference, args);
        self.b.set_srcloc(ir::SourceLoc::default());
        let [v] = self.b.inst_results(inst) else {
            return Err("typed runtime result arity".into());
        };
        Ok(*v)
    }
    fn finish_site(&self) -> Result<(), String> {
        if self.ordinal != self.plan.call_sites(self.site).len() {
            return Err("mutation site call catalog not completely emitted".into());
        }
        Ok(())
    }
    fn marker(&mut self, outcome: Outcome) -> Result<(), String> {
        let marker = *self
            .plan
            .marker(self.site, outcome)
            .ok_or("mutation marker missing from sealed catalog")?;
        if !self.seen_markers.insert((self.site, outcome)) {
            return Err("duplicate emitted mutation marker".into());
        }
        let word = self.constant(u64::from(marker.value));
        self.source_loc(Tag::Marker(TypedMutationMarkerSite {
            start: 0,
            end: 0,
            site: model_site(self.site),
            outcome: model_outcome(outcome),
            value: marker.value,
        }))?;
        self.b.ins().stack_store(
            word,
            self.slot,
            i32::try_from(self.plan.marker_offset()).map_err(|_| "marker offset overflow")?,
        );
        self.b.set_srcloc(ir::SourceLoc::default());
        Ok(())
    }
    fn multiple(&mut self, v: Value, stride: u64) {
        // Small finite byte domain, avoid a generic divide instruction or
        // trusting an allocator's reported capacity/length to be aligned.
        let mut ok = self.equals(v, 0);
        for n in 1..=CAP / stride {
            let next = self.equals(v, (n * stride) as i64);
            ok = self.b.ins().bor(ok, next);
        }
        self.require(ok);
    }
    fn reserve(&mut self, owner: usize, dest: usize) -> Result<(), String> {
        let shape = self.owner_shape(owner, true)?;
        let stride = self.stride(shape)?;
        let count = self
            .plan
            .reserve_byte_target(self.block, self.op)
            .ok_or("typed reserve is not a checked literal target")?;
        if count > CAP || !count.is_multiple_of(stride) {
            return Err("invalid typed reserve byte target".into());
        }
        let target = self.constant(count);
        let token = self.handle(owner, true)?;
        let cap = self.primitive(P::Cap, owner, None, &[token])?;
        self.multiple(cap, stride);
        // Literal zero is always a no-op in this checked unsigned profile.
        // Do not emit a statically impossible Grow call/tag: the finalized
        // compiler is free to remove it, and absence is not a missing call.
        if count == 0 {
            let yes = self.constant(1);
            return self.put_bool(dest, yes);
        }
        let enough = self
            .b
            .ins()
            .icmp(IntCC::UnsignedLessThanOrEqual, target, cap);
        let no_op = self.b.create_block();
        let grow = self.b.create_block();
        let join = self.b.create_block();
        self.b.append_block_param(join, I64);
        self.b.ins().brif(enough, no_op, &[], grow, &[]);
        self.b.switch_to_block(no_op);
        let yes = self.constant(1);
        self.b.ins().jump(join, &[yes]);
        self.b.switch_to_block(grow);
        let grew = self.primitive(P::Grow, owner, None, &[token, target])?;
        let ok = self.equals(grew, 0);
        let denied = self.equals(grew, -7);
        let known = self.b.ins().bor(ok, denied);
        self.require(known);
        let result = self.b.ins().uextend(I64, ok);
        self.b.ins().jump(join, &[result]);
        self.b.switch_to_block(join);
        let result = self.b.block_params(join)[0];
        self.put_bool(dest, result)
    }
    fn push(
        &mut self,
        owner: usize,
        value: &ByteSequenceOperand,
        dest: usize,
    ) -> Result<(), String> {
        let shape = self.owner_shape(owner, true)?;
        let stride = self.stride(shape)?;
        // Load the complete source value before any push call.
        let (actual, bytes) = self.operand(value)?;
        if actual != shape {
            return Err("typed push shape mismatch".into());
        }
        let token = self.handle(owner, true)?;
        let cap = self.primitive(P::Cap, owner, None, &[token])?;
        self.multiple(cap, stride);
        let len = self.primitive(P::Len, owner, None, &[token])?;
        self.multiple(len, stride);
        let valid = self.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, len, cap);
        self.require(valid);
        let end = self.b.ins().iadd_imm(len, stride as i64);
        let fits = self.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, end, cap);
        let yes = self.b.create_block();
        let no = self.b.create_block();
        let join = self.b.create_block();
        self.b.append_block_param(join, I64);
        self.b.ins().brif(fits, yes, &[], no, &[]);
        self.b.switch_to_block(no);
        let zero = self.constant(0);
        self.b.ins().jump(join, &[zero]);
        self.b.switch_to_block(yes);
        for (lane, byte) in bytes.into_iter().enumerate() {
            let result = self.primitive(P::Push, owner, Some(narrow(lane)?), &[token, byte])?;
            // After the complete-element precheck any per-byte failure is
            // non-admission (trap), never a partially successful false push.
            self.exact(result, 0);
        }
        let one = self.constant(1);
        self.b.ins().jump(join, &[one]);
        self.b.switch_to_block(join);
        let result = self.b.block_params(join)[0];
        self.put_bool(dest, result)
    }
    fn at(&mut self, owner: usize, dest: usize) -> Result<(), String> {
        let shape = self.owner_shape(owner, false)?;
        let stride = self.stride(shape)?;
        let range = self
            .plan
            .read_byte_range(self.block, self.op)
            .ok_or("missing checked typed read range")?;
        if range.end > CAP || range.start.checked_add(stride) != Some(range.end) {
            return Err("invalid typed read range".into());
        }
        let token = self.handle(owner, false)?;
        let len = self.primitive(P::Len, owner, None, &[token])?;
        self.multiple(len, stride);
        let enough =
            self.b
                .ins()
                .icmp_imm(IntCC::UnsignedGreaterThanOrEqual, len, range.end as i64);
        self.require(enough);
        let mut bytes = Vec::new();
        for (lane, index) in range.enumerate() {
            let offset = self.constant(index);
            let value = self.primitive(P::Read, owner, Some(narrow(lane)?), &[token, offset])?;
            self.upper(value, 255);
            bytes.push(value);
        }
        // No destination lane is published until all reads and canonical
        // shape validations have succeeded.
        self.copy_store(dest, shape, &bytes)
    }
    fn len(&mut self, owner: usize, dest: usize) -> Result<(), String> {
        let shape = self.owner_shape(owner, false)?;
        let stride = self.stride(shape)?;
        let token = self.handle(owner, false)?;
        let length = self.primitive(P::Len, owner, None, &[token])?;
        self.multiple(length, stride);
        // A bounded exact quotient of initialized bytes, with no arbitrary
        // division or truncated result. The admitted count is at most 64.
        let mut elements = self.constant(0);
        for n in 1..=CAP / stride {
            let present = self.b.ins().icmp_imm(
                IntCC::UnsignedGreaterThanOrEqual,
                length,
                (n * stride) as i64,
            );
            let bit = self.b.ins().uextend(I64, present);
            elements = self.b.ins().iadd(elements, bit);
        }
        self.upper(elements, CAP / stride);
        let result = self.copy_shape(dest)?;
        if !self.shape_is(result, Ty::U64) {
            return Err("typed Len result must be u64".into());
        }
        let zero = self.constant(0);
        self.copy_store(
            dest,
            result,
            &[elements, zero, zero, zero, zero, zero, zero, zero],
        )
    }
    fn op(&mut self, op: &ByteSequenceInstruction) -> Result<(), String> {
        use ByteSequenceInstruction as I;
        match op {
            I::Copy { dest, value } => {
                let (shape, bytes) = self.operand(value)?;
                self.copy_store(*dest, shape, &bytes)?;
            }
            I::Project {
                source,
                dest,
                start,
                end,
                ..
            } => {
                let (_, bytes) = self.operand(&ByteSequenceOperand::Local(*source))?;
                let shape = self.copy_shape(*dest)?;
                self.copy_store(
                    *dest,
                    shape,
                    bytes
                        .get(*start..*end)
                        .ok_or("projection outside typed value")?,
                )?;
            }
            I::Empty { owner } => {
                self.vacant(*owner)?;
                let zero = self.constant(0);
                let token = self.primitive(P::New, *owner, None, &[zero])?;
                let positive = self.b.ins().icmp_imm(IntCC::SignedGreaterThan, token, 0);
                self.require(positive);
                self.owner_store(*owner, token)?;
            }
            I::Reserve { owner, success, .. } => self.reserve(*owner, *success)?,
            I::Push {
                owner,
                value,
                success,
            } => self.push(*owner, value, *success)?,
            I::At { owner, dest, .. } => self.at(*owner, *dest)?,
            I::Len { owner, dest } => self.len(*owner, *dest)?,
            I::Move { source, dest } => {
                if self.owner_shape(*source, false)? != self.owner_shape(*dest, false)? {
                    return Err("typed move shape mismatch".into());
                }
                let token = self.handle(*source, false)?;
                self.vacant(*dest)?;
                self.clear(*source)?;
                self.owner_store(*dest, token)?;
            }
            I::Drop { owner } => {
                let token = self.handle(*owner, false)?;
                let result = self.primitive(P::Release, *owner, None, &[token])?;
                self.exact(result, 0);
                self.clear(*owner)?;
            }
        }
        self.finish_site()?;
        self.marker(Outcome::Ordinary)
    }
    fn mutation(&mut self, exit: &ByteMutationExit) -> Result<(), String> {
        let meta = self
            .plan
            .mutation_exit(self.block)
            .ok_or("missing mutation metadata")?;
        self.site = meta.site();
        self.ordinal = 0;
        let owner = usize::from(meta.owner);
        let dest = usize::from(meta.dest);
        let shape = self.owner_shape(owner, true)?;
        let stride = self.stride(shape)?;
        if shape != usize::from(meta.shape)
            || stride != u64::from(meta.stride)
            || self.copy_shape(dest)? != shape
        {
            return Err("mutation slot or shape mismatch".into());
        }
        // Replacement operand is read and canonicalized even on None.
        let replacement = match (exit, meta.operation) {
            (
                ByteMutationExit::TryPop {
                    owner: o,
                    dest: d,
                    some_block,
                    none_block,
                },
                Operation::Pop,
            ) if *o == owner
                && *d == dest
                && *some_block == usize::from(meta.some_block)
                && *none_block == usize::from(meta.none_block) =>
            {
                None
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
                Operation::Replace { .. },
            ) if *o == owner
                && *d == dest
                && *some_block == usize::from(meta.some_block)
                && *none_block == usize::from(meta.none_block) =>
            {
                let (actual, bytes) = self.operand(value)?;
                if actual != shape {
                    return Err("replacement shape mismatch".into());
                }
                Some(bytes)
            }
            _ => return Err("mutation exit differs from sealed site".into()),
        };
        let token = self.handle(owner, true)?;
        let cap = self.primitive(P::Cap, owner, None, &[token])?;
        self.multiple(cap, stride);
        let len = self.primitive(P::Len, owner, None, &[token])?;
        self.multiple(len, stride);
        let valid = self.b.ins().icmp(IntCC::UnsignedLessThanOrEqual, len, cap);
        self.require(valid);
        let successors = self
            .plan
            .successors(self.block)
            .ok_or("missing mutation successors")?;
        let none_target = *self
            .blocks
            .get(&usize::from(meta.none_block))
            .ok_or("missing None block")?;
        if !meta.operation.some_possible() {
            if successors != [None, Some(usize::from(meta.none_block))] {
                return Err("impossible Some graph differs from catalog".into());
            }
            self.finish_site()?;
            self.marker(Outcome::None)?;
            self.b.ins().jump(none_target, &[]);
            return Ok(());
        }
        if successors
            != [
                Some(usize::from(meta.some_block)),
                Some(usize::from(meta.none_block)),
            ]
        {
            return Err("mutation successor graph differs from catalog".into());
        }
        let some_target = *self
            .blocks
            .get(&usize::from(meta.some_block))
            .ok_or("missing Some block")?;
        let minimum = match meta.operation {
            Operation::Pop => stride,
            Operation::Replace {
                range: Some((start, end)),
                ..
            } if start.checked_add(stride) == Some(end) && end <= CAP => end,
            _ => return Err("invalid bounded mutation range".into()),
        };
        let has_value =
            self.b
                .ins()
                .icmp_imm(IntCC::UnsignedGreaterThanOrEqual, len, minimum as i64);
        let some = self.b.create_block();
        let none = self.b.create_block();
        self.b.ins().brif(has_value, some, &[], none, &[]);
        self.b.switch_to_block(some);
        let start = match meta.operation {
            Operation::Pop => self.b.ins().iadd_imm(len, -(stride as i64)),
            Operation::Replace {
                range: Some((start, _)),
                ..
            } => self.constant(start),
            _ => return Err("invalid Some range".into()),
        };
        let mut old = Vec::new();
        for lane in 0..stride {
            let at = self.b.ins().iadd_imm(start, lane as i64);
            let byte =
                self.primitive(P::Read, owner, Some(narrow(lane as usize)?), &[token, at])?;
            self.upper(byte, 255);
            old.push(byte);
        }
        self.canonical(shape, &old)?;
        let expected_len = if let Some(bytes) = replacement {
            for (lane, byte) in bytes.into_iter().enumerate() {
                let at = self.b.ins().iadd_imm(start, lane as i64);
                let result =
                    self.primitive(P::Write, owner, Some(narrow(lane)?), &[token, at, byte])?;
                self.exact(result, 0);
            }
            len
        } else {
            let count = self.constant(stride);
            let result = self.primitive(P::TruncateTail, owner, None, &[token, len, count])?;
            self.exact(result, 0);
            start
        };
        let actual_len = self.primitive(P::Len, owner, None, &[token])?;
        let exact_len = self.b.ins().icmp(IntCC::Equal, actual_len, expected_len);
        self.require(exact_len);
        let actual_cap = self.primitive(P::Cap, owner, None, &[token])?;
        let exact_cap = self.b.ins().icmp(IntCC::Equal, actual_cap, cap);
        self.require(exact_cap);
        self.copy_store(dest, shape, &old)?;
        self.finish_site()?;
        self.marker(Outcome::Some)?;
        self.b.ins().jump(some_target, &[]);
        // No destination or owner write on None; only the distinct marker.
        self.b.switch_to_block(none);
        self.marker(Outcome::None)?;
        self.b.ins().jump(none_target, &[]);
        Ok(())
    }
    fn close(&mut self, operand: &ByteSequenceOperand) -> Result<(), String> {
        let (shape, bytes) = self.operand(operand)?;
        if !self.shape_is(shape, Ty::U8) {
            return Err("wrong typed return shape".into());
        }
        let [value] = bytes.as_slice() else {
            return Err("wrong typed return width".into());
        };
        for i in 0..self.plan.slots().len() {
            if matches!(self.slot_info(i)?.0, TypedMachineRole::Owner { .. }) {
                self.vacant(i)?;
            }
        }
        self.finish_site()?;
        self.marker(Outcome::Ordinary)?;
        self.b.ins().return_(&[*value]);
        Ok(())
    }
}

fn lower_frame(
    module: &mut ObjectModule,
    ctx: &mut cranelift_codegen::Context,
    plan: &PreparedTypedMutationMachineLayout<'_>,
    runtime_ids: &[Option<FuncId>; 9],
) -> Result<Vec<Tag>, String> {
    let runtime = runtime_ids.map(|id| {
        id.map(|id| {
            let reference = module.declare_func_in_func(id, &mut ctx.func);
            ctx.func.dfg.ext_funcs[reference].colocated = true;
            reference
        })
    });
    let extent = plan
        .frame_bytes()
        .checked_add(8)
        .ok_or("typed marker frame overflow")?;
    if extent > 256 * 8
        || !extent.is_multiple_of(8)
        || plan.schedule().first() != Some(&plan.entry())
    {
        return Err("unsupported private typed frame extent or block order".into());
    }
    let mut fctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fctx);
    let slot = b.create_sized_stack_slot(ir::StackSlotData::new(
        ir::StackSlotKind::ExplicitSlot,
        extent,
        3,
    ));
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    let blocks = plan
        .schedule()
        .iter()
        .map(|&id| (id, b.create_block()))
        .collect();
    b.switch_to_block(entry);
    let mut lower = Lower {
        b,
        plan,
        slot,
        blocks,
        runtime_ids,
        runtime: &runtime,
        tags: Vec::new(),
        block: 0,
        op: 0,
        ordinal: 0,
        site: Site::Return { block: 0 },
        seen_markers: BTreeSet::new(),
    };
    // Only owner vacancy cells are initialized. Copy byte cells have no
    // physical writes before the corresponding actual source operation.
    for (i, s) in plan.slots().iter().enumerate() {
        if matches!(s.role(), TypedMachineRole::Owner { .. }) {
            lower.clear(i)?;
        }
    }
    let entry = lower.blocks[&plan.entry()];
    lower.b.ins().jump(entry, &[]);
    for &id in plan.schedule() {
        lower.block = id;
        lower.b.switch_to_block(lower.blocks[&id]);
        let block = plan.blocks().get(id).ok_or("missing typed source block")?;
        for (index, op) in block.instructions.iter().enumerate() {
            lower.op = index;
            lower.ordinal = 0;
            lower.site = Site::Instruction {
                block: narrow(id)?,
                op: narrow(index)?,
            };
            lower.op(op)?;
        }
        match &block.exit {
            ByteMutationExit::Ordinary(ByteSequenceExit::Goto(next)) => {
                if plan.successors(id) != Some([Some(*next), None]) {
                    return Err("mutation goto differs from catalog".into());
                }
                lower
                    .b
                    .ins()
                    .jump(*lower.blocks.get(next).ok_or("unknown typed goto")?, &[]);
            }
            ByteMutationExit::Ordinary(ByteSequenceExit::Branch {
                condition,
                then_block,
                else_block,
            }) => {
                let (shape, bytes) = lower.operand(condition)?;
                if !lower.shape_is(shape, Ty::Bool) {
                    return Err("typed branch is not Bool".into());
                }
                let [v] = bytes.as_slice() else {
                    return Err("typed branch width mismatch".into());
                };
                let successors = plan.successors(id).ok_or("missing branch successors")?;
                match successors {
                    [Some(then_id), Some(else_id)]
                        if then_id == *then_block && else_id == *else_block =>
                    {
                        lower.b.ins().brif(
                            *v,
                            *lower.blocks.get(then_block).ok_or("unknown then block")?,
                            &[],
                            *lower.blocks.get(else_block).ok_or("unknown else block")?,
                            &[],
                        );
                    }
                    [Some(next), None] if next == *then_block => {
                        // Only the sealed literal condition permits pruning. Still load and
                        // check the true actual literal before the pruned edge.
                        lower.exact(*v, 1);
                        lower
                            .b
                            .ins()
                            .jump(*lower.blocks.get(&next).ok_or("unknown literal edge")?, &[]);
                    }
                    [None, Some(next)] if next == *else_block => {
                        lower.exact(*v, 0);
                        lower
                            .b
                            .ins()
                            .jump(*lower.blocks.get(&next).ok_or("unknown false edge")?, &[]);
                    }
                    _ => return Err("typed branch differs from sealed successors".into()),
                }
            }
            ByteMutationExit::Ordinary(ByteSequenceExit::Return(value)) => {
                if plan.successors(id) != Some([None, None]) {
                    return Err("mutation return differs from catalog".into());
                }
                lower.site = Site::Return { block: narrow(id)? };
                lower.ordinal = 0;
                lower.close(value)?;
            }
            exit => lower.mutation(exit)?,
        }
    }
    if lower.tags.len() != plan.tag_bound()
        || lower.seen_markers != plan.markers().map(|m| (m.site, m.outcome)).collect()
    {
        return Err("mutation static call/marker count differs from sealed catalog".into());
    }
    lower.b.seal_all_blocks();
    lower.b.finalize();
    Ok(lower.tags)
}

pub(super) struct Captured {
    frame: TypedMutationFixtureFrame,
    bytes: Vec<u8>,
}
fn target_id(f: &ir::Function, name: &ir::ExternalName) -> Result<u32, String> {
    let ir::ExternalName::User(name) = name else {
        return Err("non-user typed call target".into());
    };
    let id = f
        .params
        .user_named_funcs()
        .get(*name)
        .ok_or("missing typed call target")?;
    if id.namespace != 0 {
        return Err("unexpected typed call namespace".into());
    }
    Ok(id.index)
}
fn capture(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    before: &ir::Function,
    code: &CompiledCode,
    tags: &[Tag],
) -> Result<Captured, String> {
    let extent = plan
        .frame_bytes()
        .checked_add(8)
        .ok_or("typed slot overflow")?;
    let mut sized = before.sized_stack_slots.iter();
    let (slot, data) = sized.next().ok_or("missing typed fixture slot")?;
    if sized.next().is_some()
        || data.kind != ir::StackSlotKind::ExplicitSlot
        || data.size != extent
        || data.align_shift < 3
        || code.sized_stackslot_offsets.len() != 1
        || !code.dynamic_stackslot_offsets.is_empty()
        || code.frame_size > 4096
    {
        return Err("unsupported compiled typed fixture frame".into());
    }
    let slot_offset = *code
        .sized_stackslot_offsets
        .get(slot)
        .ok_or("missing compiled typed stack slot offset")?;
    if !slot_offset.is_multiple_of(8)
        || slot_offset
            .checked_add(extent)
            .is_none_or(|end| end > code.frame_size)
    {
        return Err("typed explicit slot outside compiled frame".into());
    }
    let mut copies = Vec::new();
    let mut owners = Vec::new();
    for (local, s) in plan.slots().iter().enumerate() {
        let cell = narrow((s.offset() / 8) as usize)?;
        match s.role() {
            TypedMachineRole::Owner { shape, .. } => {
                owners.push(TypedSampleOwner {
                    local: narrow(local)?,
                    slot: cell,
                    shape: narrow(shape)?,
                    stride: narrow(
                        plan.layout(shape).ok_or("missing owner layout")?.stride() as usize
                    )?,
                })
            }
            TypedMachineRole::Copy { shape, .. } => copies.push(TypedSampleCopy {
                local: narrow(local)?,
                slot: cell,
                shape: narrow(shape)?,
                width: narrow(s.width() as usize)?,
            }),
        }
    }
    // Every CLIF call is uniquely associated with an exact primitive tag.
    // Markers are tied to the sole explicit stack slot and exact store, not
    // inferred from a matching numeric marker already in memory.
    let mut found = BTreeSet::new();
    for block in before.layout.blocks() {
        for inst in before.layout.block_insts(block) {
            let loc = before.srcloc(inst).bits();
            if let ir::InstructionData::Call {
                func_ref,
                opcode: ir::Opcode::Call,
                ..
            } = before.dfg.insts[inst]
            {
                let index =
                    usize::try_from(loc.checked_sub(1).ok_or("typed call lacks source tag")?)
                        .map_err(|_| "typed tag overflow")?;
                let Some(Tag::Call { id, .. }) = tags.get(index) else {
                    return Err("typed call has wrong source tag".into());
                };
                if !found.insert(index)
                    || target_id(before, &before.dfg.ext_funcs[func_ref].name)? != id.as_u32()
                {
                    return Err("typed call identity mismatch".into());
                }
            } else if let Some(index) = loc.checked_sub(1).map(|v| v as usize)
                && matches!(tags.get(index), Some(Tag::Marker(_)))
            {
                // Only marker stores carry a marker source location.
                let ir::InstructionData::StackStore {
                    opcode: ir::Opcode::StackStore,
                    stack_slot,
                    offset,
                    arg,
                } = before.dfg.insts[inst]
                else {
                    return Err("typed marker is not a stack store".into());
                };
                let Some(Tag::Marker(marker)) = tags.get(index) else {
                    return Err("missing sealed mutation marker".into());
                };
                let ir::ValueDef::Result(def, _) = before.dfg.value_def(arg) else {
                    return Err("mutation marker value not a constant result".into());
                };
                if !matches!(
                    before.dfg.insts[def],
                    ir::InstructionData::UnaryImm { opcode: ir::Opcode::Iconst, imm }
                        if imm.bits() == i64::from(marker.value)
                ) {
                    return Err("mutation marker value differs from sealed catalog".into());
                }
                if stack_slot != slot
                    || offset != ir::immediates::Offset32::new(plan.frame_bytes() as i32)
                    || before.dfg.value_type(arg) != I64
                    || !found.insert(index)
                {
                    return Err("typed marker store identity mismatch".into());
                }
            }
        }
    }
    if found.len() != tags.len() {
        return Err("missing typed CLIF call or marker tag".into());
    }
    let bytes = code.code_buffer();
    let locs = code.buffer.get_srclocs_sorted();
    let mut captured = BTreeSet::new();
    let mut calls = Vec::new();
    let mut relocs = code.buffer.relocs().iter().collect::<Vec<_>>();
    relocs.sort_unstable_by_key(|r| r.offset);
    for reloc in relocs {
        let FinalizedRelocTarget::ExternalName(name) = &reloc.target else {
            return Err("unsupported typed relocation target".into());
        };
        let at = reloc
            .offset
            .checked_sub(1)
            .ok_or("typed relocation lacks opcode")?;
        let end = at.checked_add(5).ok_or("typed relocation overflow")?;
        let mut matches = locs.iter().filter(|l| l.start <= at && end <= l.end);
        let loc = matches
            .next()
            .ok_or("typed finalized call lacks source binding")?;
        if matches.next().is_some() {
            return Err("ambiguous typed call location".into());
        }
        let index = loc
            .loc
            .bits()
            .checked_sub(1)
            .ok_or("typed call missing finalized tag")? as usize;
        let Some(Tag::Call { id, site }) = tags.get(index) else {
            return Err("typed finalized call has wrong tag".into());
        };
        if reloc.kind != Reloc::X86CallPCRel4
            || reloc.addend != -4
            || target_id(before, name)? != id.as_u32()
            || bytes
                .get(at as usize..end as usize)
                .is_none_or(|b| b != [0xe8, 0, 0, 0, 0])
            || !captured.insert(index)
        {
            return Err("unsupported or ambiguous typed direct call relocation".into());
        }
        let mut site = *site;
        site.offset = at;
        calls.push(site);
    }
    let mut markers = Vec::new();
    for (index, tag) in tags.iter().enumerate() {
        let Tag::Marker(marker) = tag else { continue };
        let mut matches = locs
            .iter()
            .filter(|loc| loc.loc.bits() == (index + 1) as u32 && loc.start < loc.end);
        let loc = matches
            .next()
            .ok_or("typed marker has no actual compiled instruction range")?;
        if matches.next().is_some() || loc.end as usize > bytes.len() || !captured.insert(index) {
            return Err("ambiguous typed marker range".into());
        }
        let mut marker = *marker;
        marker.start = loc.start;
        marker.end = loc.end;
        markers.push(marker);
    }
    if captured.len() != tags.len() {
        return Err("typed finalized call/marker set mismatch".into());
    }
    markers.sort_unstable_by_key(|m| m.start);
    let mut ranges = calls
        .iter()
        .map(|s| (s.offset, s.offset + 5))
        .chain(markers.iter().map(|m| (m.start, m.end)))
        .collect::<Vec<_>>();
    ranges.sort_unstable();
    if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
        return Err("typed call and marker instruction ranges overlap".into());
    }
    let shapes = (0..plan.verified_module().module().shapes.len())
        .map(|shape| {
            let layout = plan.layout(shape).ok_or("missing mutation shape")?;
            Ok(TypedGraphShape {
                shape: narrow(shape)?,
                width: narrow(layout.stride() as usize)?,
                bool_lanes: layout
                    .leaves()
                    .iter()
                    .filter(|l| l.ty() == &Ty::Bool)
                    .map(|l| narrow(l.offset() as usize))
                    .collect::<Result<Vec<_>, _>>()?,
            })
        })
        .collect::<Result<Vec<_>, String>>()?;
    let exits = plan
        .schedule()
        .iter()
        .filter_map(|&id| plan.mutation_exit(id))
        .map(exit_descriptor)
        .collect();
    Ok(Captured {
        frame: TypedMutationFixtureFrame {
            profile: match plan.profile() {
                Profile::Pop => model::TypedMutationProfile::Pop,
                Profile::Replace => model::TypedMutationProfile::Replace,
                Profile::Mixed => model::TypedMutationProfile::Mixed,
            },
            shapes,
            exits,
            max_growth_responses: narrow(plan.max_growth_responses())?,
            tag_bound: plan.tag_bound(),
            frame_size: code.frame_size,
            slot_offset,
            slot_words: narrow((extent / 8) as usize)?,
            owners,
            copies,
            marker_slot: narrow((plan.frame_bytes() / 8) as usize)?,
            markers,
            calls,
        },
        bytes: bytes.to_vec(),
    })
}

impl Captured {
    fn bind(&self, image: &[u8], linked: bool) -> Result<(), String> {
        let file = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
            .map_err(|e| e.to_string())?;
        let mut symbols = file.symbols().filter(|s| s.name() == Ok("rable_main"));
        let f = symbols.next().ok_or("missing exact typed fixture main")?;
        if symbols.next().is_some()
            || !f.is_definition()
            || !f.is_global()
            || f.kind() != SymbolKind::Text
        {
            return Err("typed fixture symbol identity changed".into());
        }
        let section = file
            .section_by_index(f.section_index().ok_or("missing typed fixture section")?)
            .map_err(|e| e.to_string())?;
        let actual = section
            .data_range(f.address(), f.size())
            .map_err(|e| e.to_string())?
            .ok_or("typed fixture outside section")?;
        if actual.len() != self.bytes.len() {
            return Err("typed fixture size changed".into());
        }
        let mut expected = self.bytes.clone();
        if linked {
            // Only compiler-identified direct call displacements may change;
            // the independent observer verifies the actual linked targets.
            for site in &self.frame.calls {
                let start = site.offset as usize + 1;
                let end = start + 4;
                expected
                    .get_mut(start..end)
                    .ok_or("typed call outside captured bytes")?
                    .copy_from_slice(
                        actual
                            .get(start..end)
                            .ok_or("typed call outside linked bytes")?,
                    );
            }
        }
        if actual != expected {
            return Err("typed fixture bytes differ from captured compiler output".into());
        }
        Ok(())
    }
}
fn object_model(
    plan: &PreparedTypedMutationMachineLayout<'_>,
    name: &'static str,
    required: &BTreeSet<P>,
) -> Result<(Vec<u8>, Captured), String> {
    let isa = isa::lookup_by_name("x86_64-unknown-linux-gnu")
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(settings::builder()))
        .map_err(|e| e.to_string())?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, name, default_libcall_names()).map_err(|e| e.to_string())?,
    );
    let mut sig = ir::Signature::new(isa::CallConv::SystemV);
    sig.returns.push(ir::AbiParam::new(I64));
    let main = module
        .declare_function("rable_main", Linkage::Export, &sig)
        .map_err(|e| e.to_string())?;
    let mut ids = [None; 9];
    for (index, (op, name, arity)) in PRIMITIVES.into_iter().enumerate() {
        if !required.contains(&op) {
            continue;
        }
        let mut sig = ir::Signature::new(isa::CallConv::SystemV);
        sig.params = vec![ir::AbiParam::new(I64); arity];
        sig.returns.push(ir::AbiParam::new(I64));
        ids[index] = Some(
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|e| e.to_string())?,
        );
    }
    let mut ctx = module.make_context();
    ctx.func = ir::Function::with_name_signature(ir::UserFuncName::user(0, main.as_u32()), sig);
    let tags = lower_frame(&mut module, &mut ctx, plan, &ids)?;
    let before = ctx.func.clone();
    ctx.verify(module.isa()).map_err(|e| e.to_string())?;
    module
        .define_function(main, &mut ctx)
        .map_err(|e| e.to_string())?;
    let captured = capture(
        plan,
        &before,
        ctx.compiled_code()
            .ok_or("missing typed compiled fixture")?,
        &tags,
    )?;
    let bytes = module.finish().emit().map_err(|e| e.to_string())?;
    buffer_link::validate_object(
        &bytes,
        &PRIMITIVES
            .into_iter()
            .filter(|(p, _, _)| required.contains(p))
            .map(|(_, name, _)| name)
            .collect(),
        &["rable_main"].into(),
    )?;
    captured.bind(&bytes, false)?;
    Ok((bytes, captured))
}

fn read_image(path: &Path) -> Result<Vec<u8>, String> {
    use std::io::Read;
    const LIMIT: u64 = 16 * 1024 * 1024;
    if !fs::symlink_metadata(path)
        .map_err(|e| e.to_string())?
        .is_file()
    {
        return Err("typed fixture image not regular".into());
    }
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.len() > LIMIT {
        return Err("typed fixture image outside budget".into());
    }
    let mut bytes = Vec::new();
    file.take(LIMIT + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 != meta.len() || bytes.len() as u64 > LIMIT {
        return Err("typed fixture image changed length".into());
    }
    Ok(bytes)
}

// Only this separate mutation gate may request the exact tail runtime.
// The legacy byte runtime link path and its imports are unchanged.
pub(super) fn compile_mutation_runtime(profile: Profile) -> Result<Vec<u8>, String> {
    if profile == Profile::Replace {
        return buffer_link::compile_buffer_runtime(false, false);
    }
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    fs::write(
        directory.path().join("runtime.rs"),
        include_str!("../../rable-runtime/native/linux-buffer.rs"),
    )
    .map_err(|e| e.to_string())?;
    run(Command::new("rustc").current_dir(directory.path()).args([
        "--edition",
        "2024",
        "--target",
        "x86_64-unknown-linux-gnu",
        "--crate-type",
        "lib",
        "--emit=obj",
        "-C",
        "opt-level=2",
        "-C",
        "panic=abort",
        "-C",
        "relocation-model=static",
        "-D",
        "warnings",
        "--cfg",
        "rable_buffer_typed_tail",
        "runtime.rs",
        "-o",
        "runtime.o",
    ]))?;
    let bytes = fs::read(directory.path().join("runtime.o")).map_err(|e| e.to_string())?;
    buffer_link::validate_object(
        &bytes,
        &BTreeSet::new(),
        &PRIMITIVES.iter().map(|(_, name, _)| *name).collect(),
    )?;
    Ok(bytes)
}

#[cfg(test)]
pub(super) struct PreparedMutationFixture<'p, 'g> {
    plan: &'p PreparedTypedMutationMachineLayout<'g>,
    bytes: Vec<u8>,
    frame: TypedMutationFixtureFrame,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
}
#[cfg(test)]
pub(super) fn prepare_mutation_fixture<'p, 'g>(
    plan: &'p PreparedTypedMutationMachineLayout<'g>,
) -> Result<PreparedMutationFixture<'p, 'g>, String> {
    use std::os::unix::fs::PermissionsExt;
    let required = plan.required_primitives();
    if plan.capacity_limit() != CAP
        || plan.max_growth_responses() > 3
        || plan.tag_bound() > MAX_EVENTS - 2
        || (plan.profile() == Profile::Replace && required.contains(&P::TruncateTail))
        || (plan.profile() == Profile::Pop && required.contains(&P::Write))
    {
        return Err("typed mutation profile outside exact machine bound".into());
    }
    let (object, captured) = object_model(plan, "rable-private-typed-mutation", required)?;
    let runtime = compile_mutation_runtime(plan.profile())?;
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    let output = directory.path().join("model-only-typed-mutation");
    link_parts(&object, Some(&runtime), None, &output)?;
    fs::set_permissions(&output, fs::Permissions::from_mode(0o400)).map_err(|e| e.to_string())?;
    let bytes = read_image(&output)?;
    captured.bind(&bytes, true)?;
    let fixture = PreparedMutationFixture {
        plan,
        bytes,
        frame: captured.frame,
        path: fs::canonicalize(&output).map_err(|e| e.to_string())?,
        directory,
    };
    fixture.check_bytes()?;
    Ok(fixture)
}
#[cfg(test)]
impl PreparedMutationFixture<'_, '_> {
    fn check_bytes(&self) -> Result<(), String> {
        use std::os::unix::fs::PermissionsExt;
        super::typed_sequence_kernel::check_image(&self.path, &self.directory, &self.bytes)?;
        if fs::symlink_metadata(&self.path)
            .map_err(|e| e.to_string())?
            .permissions()
            .mode()
            & 0o777
            != 0o400
        {
            return Err("mutation model-only artifact mode changed".into());
        }
        Ok(())
    }
    pub(super) fn observe(
        &self,
        schedule: &[ResourceFixtureAllocation],
    ) -> Result<TypedMutationObservation, String> {
        if schedule.len() > self.plan.max_growth_responses() {
            return Err("mutation allocation schedule outside sealed bound".into());
        }
        self.check_bytes()?;
        let result = model_closed_typed_mutation_elf(&self.bytes, 5_000_000, &self.frame, schedule);
        self.check_bytes()?;
        result
    }
}

#[cfg(test)]
#[path = "typed_mutation_fixture_cases.rs"]
mod cases;
#[path = "typed_mutation_compare.rs"]
mod compare;
#[path = "typed_mutation_gate.rs"]
mod gate;
pub use gate::{
    MixedMutationArtifactReport, TypedMutationArtifactReport, build_mixed_mutation_elf,
    build_typed_mutation_elf, typed_mutation_profile,
};

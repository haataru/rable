//! Private instruction emission for selected composed typed resource plans.
//! Outputs a source-tagged relocatable fragment only; no native gate, linking,
//! new runtime, public route, or observer changes.
use super::super::{
    typed_resource_abi::{
        ActiveByte, Marker, PackedStage, Phase, TypedAbi, TypedFrame, TypedPrimitive as P,
        TypedProfile, TypedResourceAbi,
    },
    typed_resource_lower::{
        self as plan, Binding, CallReturn, CopySource, CopyValue, Operation, ReturnValue, Role,
        Terminator,
    },
};
use super::{AsmError, Assembler, CellWidth, Condition, Label, RawCell, Register, StackSlot};
use rable_mir::{
    Ty,
    owned_sequence::{LoanMode, LocalKind, OwnerFlavor, OwnerOrigin},
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
const A: Register = Register::Rax;
const C: Register = Register::Rcx;
fn err(s: &str) -> String {
    format!("private typed resource O0 emission: {s}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|e| format!("typed resource O0 assembler: {e:?}"))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct LoanBindingCapture {
    pub(in super::super) lender: usize,
    pub(in super::super) holder: usize,
    pub(in super::super) shape: usize,
    pub(in super::super) mode: LoanMode,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) enum Target {
    Append {
        dest: usize,
        source: usize,
        success: usize,
    },
    LoanCall {
        callee: usize,
        bindings: [Option<LoanBindingCapture>; 2],
    },
    Runtime {
        primitive: P,
        owner: usize,
        lane: Option<usize>,
        ordinal: usize,
    },
    OwnerCall {
        callee: usize,
        take: Option<usize>,
        dest: usize,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct CallCapture {
    pub(in super::super) function: usize,
    pub(in super::super) block: usize,
    pub(in super::super) op: Option<usize>,
    pub(in super::super) target: Target,
    pub(in super::super) offset: usize,
    pub(in super::super) next: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct MarkerCapture {
    pub(in super::super) site: Marker,
    pub(in super::super) start: usize,
    pub(in super::super) end: usize,
}
#[derive(Debug)]
pub(in super::super) struct TypedRelocatable<'a, 'g> {
    pub(in super::super) frame: &'a TypedFrame<'g>,
    pub(in super::super) bytes: Vec<u8>,
    pub(in super::super) calls: Vec<CallCapture>,
    pub(in super::super) markers: Vec<MarkerCapture>,
}
struct Emit<'a, 'g> {
    abi: &'a TypedResourceAbi<'g>,
    frame: &'a TypedFrame<'g>,
    body: Assembler,
    labels: BTreeMap<usize, Label>,
    calls: Vec<CallCapture>,
    markers: Vec<MarkerCapture>,
    block: usize,
    op: Option<usize>,
    ordinal: usize,
}
impl Emit<'_, '_> {
    fn require(&mut self, cond: Condition) -> R<()> {
        let ok = asm(self.body.new_label())?;
        asm(self.body.jcc(cond, ok))?;
        asm(self.body.trap())?;
        asm(self.body.bind(ok))
    }
    fn compare(&mut self, v: u64) -> R<()> {
        asm(self.body.mov_imm(C, v))?;
        asm(self.body.cmp(A, C))
    }
    fn exact(&mut self, v: u64) -> R<()> {
        self.compare(v)?;
        self.require(Condition::Eq)
    }
    fn upper(&mut self, v: u64) -> R<()> {
        self.compare(v)?;
        self.require(Condition::BelowEq)
    }
    fn positive(&mut self) -> R<()> {
        self.compare(0)?;
        self.require(Condition::Greater)
    }
    fn imm(&mut self, v: u64) -> R<()> {
        asm(self.body.mov_imm(A, v))
    }
    fn slot(&self, role: Role) -> R<StackSlot> {
        self.role(role)?;
        role.machine.word(0)
    }
    fn role(&self, role: Role) -> R<()> {
        if self.frame.role(role.local)? != role.machine
            || role.source != role.machine.source
            || self
                .abi
                .layout(role.shape.id)
                .is_none_or(|s| s.stride() != role.shape.stride)
            || role.shape.id != role.source.kind.shape()
        {
            return Err(err("exact source role differs"));
        }
        Ok(())
    }
    fn cell(&self, b: ActiveByte) -> R<RawCell> {
        let d = b.slot.displacement();
        if d >= 0 || d % 8 != 0 {
            return Err(err("bad packed byte slot"));
        }
        let index = (-d / 8 - 1) as usize;
        if asm(self.frame.layout().slot(index))? != b.slot {
            return Err(err("packed byte frame differs"));
        }
        let r = asm(self.frame.layout().region(index, 1))?;
        asm(r.raw_cell(0, b.within_word as usize, CellWidth::B1))
    }
    fn load_byte(&mut self, b: ActiveByte) -> R<()> {
        let cell = self.cell(b)?;
        asm(self.body.load_raw_cell(A, cell))
    }
    fn store_byte(&mut self, b: ActiveByte) -> R<()> {
        let cell = self.cell(b)?;
        asm(self.body.store_raw_cell(cell, A))
    }
    fn canonical(&mut self, shape: plan::Shape, bank: PackedStage) -> R<()> {
        let s = self
            .abi
            .shape(shape.id)
            .ok_or_else(|| err("shape absent"))?;
        if s.layout().stride() != shape.stride || shape.stride as usize > bank.capacity_bytes() {
            return Err(err("exact packed stride exceeds bank"));
        }
        for &i in &s.observer().bool_lanes {
            self.load_byte(bank.byte(i as usize)?)?;
            self.upper(1)?;
        }
        Ok(())
    }
    fn stage_value(&mut self, v: &CopyValue<'_>) -> R<()> {
        let bank = self.frame.new_payload();
        match &v.bytes {
            CopySource::Local(role) => {
                self.role(*role)?;
                if role.shape != v.shape || !matches!(role.source.kind, LocalKind::Value(_)) {
                    return Err(err("packed source local shape differs"));
                }
                for i in 0..v.shape.stride as usize {
                    self.load_byte(role.machine.byte(i)?)?;
                    self.store_byte(bank.byte(i)?)?;
                }
            }
            CopySource::Literal(bytes) => {
                if bytes.len() != v.shape.stride as usize {
                    return Err(err("packed literal extent differs"));
                }
                self.abi
                    .shape(v.shape.id)
                    .ok_or_else(|| err("literal shape absent"))?
                    .decode(bytes)?;
                for (i, &byte) in bytes.iter().enumerate() {
                    self.imm(u64::from(byte))?;
                    self.store_byte(bank.byte(i)?)?;
                }
            }
        }
        self.canonical(v.shape, bank)
    }
    fn publish(&mut self, dest: Role, shape: plan::Shape, bank: PackedStage) -> R<()> {
        self.role(dest)?;
        if dest.shape != shape || !matches!(dest.source.kind, LocalKind::Value(_)) {
            return Err(err("packed destination nominal shape differs"));
        }
        self.canonical(shape, bank)?;
        for i in 0..shape.stride as usize {
            self.load_byte(bank.byte(i)?)?;
            self.store_byte(dest.machine.byte(i)?)?;
        }
        Ok(())
    }
    fn bool_store(&mut self, dest: Role) -> R<()> {
        self.role(dest)?;
        if self
            .abi
            .layout(dest.shape.id)
            .is_none_or(|s| s.ty() != &Ty::Bool)
        {
            return Err(err("not bool result"));
        }
        self.upper(1)?;
        self.store_byte(dest.machine.byte(0)?)
    }
    fn handle(&mut self, role: Role) -> R<()> {
        if role.source.kind.storage_type().is_none() {
            return Err(err("not owning or scoped holder role"));
        }
        asm(self.body.load(A, self.slot(role)?))?;
        self.positive()
    }
    fn owner(&mut self, role: Role) -> R<()> {
        if !matches!(role.source.kind, LocalKind::Owner(_)) {
            return Err(err("not owning role"));
        }
        self.handle(role)
    }
    fn vacant(&mut self, role: Role) -> R<()> {
        if role.source.kind.storage_type().is_none() {
            return Err(err("not resource vacancy"));
        }
        asm(self.body.load(A, self.slot(role)?))?;
        self.exact(0)
    }
    fn clear(&mut self, role: Role) -> R<()> {
        if role.source.kind.storage_type().is_none() {
            return Err(err("not resource clear"));
        }
        self.imm(0)?;
        asm(self.body.store(self.slot(role)?, A))
    }
    fn stage_arg(&mut self, n: usize) -> R<()> {
        asm(self.body.store(self.frame.stage(n)?, A))
    }
    fn arg_imm(&mut self, n: usize, v: u64) -> R<()> {
        self.imm(v)?;
        self.stage_arg(n)
    }
    fn capture(&mut self, target: Target, arity: usize) -> R<()> {
        for i in 0..arity {
            asm(self
                .body
                .load(asm(Register::sysv_argument(i))?, self.frame.stage(i)?))?;
        }
        let offset = self.body.position();
        asm(self.body.emit(&[0xe8, 0, 0, 0, 0]))?;
        self.calls.push(CallCapture {
            function: self.frame.id(),
            block: self.block,
            op: self.op,
            target,
            offset,
            next: self.body.position(),
        });
        Ok(())
    }
    fn primitive(&mut self, p: P, owner: Role, lane: Option<usize>) -> R<()> {
        self.role(owner)?;
        let spec = self.abi.profile().primitive(p)?;
        let target = Target::Runtime {
            primitive: p,
            owner: owner.local,
            lane,
            ordinal: self.ordinal,
        };
        self.capture(target, spec.signature().1)?;
        self.ordinal += 1;
        Ok(())
    }
    fn marker(&mut self, markers: &[Marker], phase: Phase) -> R<()> {
        let mut choices = markers.iter().filter(|m| m.phase == phase);
        let m = *choices.next().ok_or_else(|| err("missing source marker"))?;
        if choices.next().is_some()
            || m.function as usize != self.frame.id()
            || m.block as usize != self.block
            || m.op.map(usize::from) != self.op
            || self.markers.iter().any(|c| c.site == m)
        {
            return Err(err("duplicate/wrong source marker"));
        }
        self.imm(u64::from(m.value))?;
        let start = self.body.position();
        asm(self.body.store(self.frame.marker_slot(), A))?;
        self.markers.push(MarkerCapture {
            site: m,
            start,
            end: self.body.position(),
        });
        Ok(())
    }
    fn extent(&mut self, shape: plan::Shape, as_count: bool) -> R<()> {
        if shape.stride == 0 || shape.stride > 64 {
            return Err(err("bad stride"));
        }
        let limit = shape.machine_element_capacity.min(64 / shape.stride);
        let end = asm(self.body.new_label())?;
        for n in 0..=limit {
            let next = asm(self.body.new_label())?;
            self.compare(n * shape.stride)?;
            asm(self.body.jcc(Condition::Ne, next))?;
            if as_count {
                self.imm(n)?;
            }
            asm(self.body.jmp(end))?;
            asm(self.body.bind(next))?;
        }
        asm(self.body.trap())?;
        asm(self.body.bind(end))
    }
    fn bool_status(&mut self) -> R<()> {
        let yes = asm(self.body.new_label())?;
        let no = asm(self.body.new_label())?;
        let end = asm(self.body.new_label())?;
        self.compare(0)?;
        asm(self.body.jcc(Condition::Eq, yes))?;
        self.compare((-7i64) as u64)?;
        asm(self.body.jcc(Condition::Eq, no))?;
        asm(self.body.trap())?;
        asm(self.body.bind(yes))?;
        self.imm(1)?;
        asm(self.body.jmp(end))?;
        asm(self.body.bind(no))?;
        self.imm(0)?;
        asm(self.body.bind(end))
    }
    fn cap_len(&mut self, owner: Role) -> R<()> {
        self.handle(owner)?;
        self.stage_arg(0)?;
        self.primitive(P::Cap, owner, None)?;
        self.extent(owner.shape, false)?;
        asm(self.body.store(self.frame.scratch(0)?, A))?;
        self.primitive(P::Len, owner, None)?;
        self.extent(owner.shape, false)?;
        asm(self.body.store(self.frame.scratch(1)?, A))?;
        asm(self.body.load(C, self.frame.scratch(0)?))?;
        asm(self.body.cmp(A, C))?;
        self.require(Condition::BelowEq)
    }
    fn read_fixed(&mut self, owner: Role, start: u64, shape: plan::Shape) -> R<()> {
        for i in 0..shape.stride as usize {
            self.arg_imm(1, start + i as u64)?;
            self.primitive(P::Read, owner, Some(i))?;
            self.upper(255)?;
            self.store_byte(self.frame.old_result().byte(i)?)?;
        }
        self.canonical(shape, self.frame.old_result())
    }
    fn local(&mut self, i: &plan::Instruction<'_>) -> R<()> {
        self.op = Some(i.ordinal);
        self.ordinal = 0;
        match &i.operation {
            Operation::Copy { dest, value } => {
                self.stage_value(value)?;
                self.publish(*dest, value.shape, self.frame.new_payload())?;
            }
            Operation::Project {
                source,
                dest,
                bytes,
                ..
            } => {
                self.role(*source)?;
                self.role(*dest)?;
                if bytes.end - bytes.start != dest.shape.stride || bytes.end > source.shape.stride {
                    return Err(err("projection byte range differs"));
                }
                // Match existing complete source operand canonicality even
                // if the selected field does not include those Bool lanes.
                let nominal = self
                    .abi
                    .shape(source.shape.id)
                    .ok_or_else(|| err("projection source shape absent"))?;
                for &lane in &nominal.observer().bool_lanes {
                    self.load_byte(source.machine.byte(lane as usize)?)?;
                    self.upper(1)?;
                }
                for (n, index) in bytes.clone().enumerate() {
                    self.load_byte(source.machine.byte(index as usize)?)?;
                    self.store_byte(self.frame.new_payload().byte(n)?)?;
                }
                self.publish(*dest, dest.shape, self.frame.new_payload())?;
            }
            Operation::Empty { owner } => {
                self.vacant(*owner)?;
                self.arg_imm(0, 0)?;
                self.primitive(P::New, *owner, None)?;
                self.positive()?;
                asm(self.body.store(self.slot(*owner)?, A))?;
            }
            Operation::Reserve {
                owner,
                requested_bytes,
                success,
                ..
            } => {
                let role = owner.role;
                self.handle(role)?;
                self.stage_arg(0)?;
                self.primitive(P::Cap, role, None)?;
                self.extent(role.shape, false)?;
                if *requested_bytes == 0 {
                    self.imm(1)?;
                } else {
                    let enough = asm(self.body.new_label())?;
                    let done = asm(self.body.new_label())?;
                    self.compare(*requested_bytes)?;
                    asm(self.body.jcc(Condition::AboveEq, enough))?;
                    self.arg_imm(1, *requested_bytes)?;
                    self.primitive(P::Grow, role, None)?;
                    self.bool_status()?;
                    asm(self.body.jmp(done))?;
                    asm(self.body.bind(enough))?;
                    self.imm(1)?;
                    asm(self.body.bind(done))?;
                }
                self.bool_store(*success)?;
            }
            Operation::Push {
                owner,
                value,
                success,
            } => {
                let role = owner.role;
                if value.shape != role.shape {
                    return Err(err("push shape differs"));
                }
                self.stage_value(value)?;
                self.cap_len(role)?;
                asm(self.body.mov_imm(C, role.shape.stride))?;
                asm(self.body.add(A, C))?;
                asm(self.body.load(C, self.frame.scratch(0)?))?;
                asm(self.body.cmp(A, C))?;
                let no = asm(self.body.new_label())?;
                let end = asm(self.body.new_label())?;
                asm(self.body.jcc(Condition::Above, no))?;
                for n in 0..role.shape.stride as usize {
                    self.load_byte(self.frame.new_payload().byte(n)?)?;
                    self.stage_arg(1)?;
                    self.primitive(P::Push, role, Some(n))?;
                    self.exact(0)?;
                }
                self.imm(1)?;
                asm(self.body.jmp(end))?;
                asm(self.body.bind(no))?;
                self.imm(0)?;
                asm(self.body.bind(end))?;
                self.bool_store(*success)?;
            }
            Operation::Read {
                owner, bytes, dest, ..
            } => {
                let role = owner.role;
                if bytes.end - bytes.start != role.shape.stride || dest.shape != role.shape {
                    return Err(err("read shape differs"));
                }
                self.handle(role)?;
                self.stage_arg(0)?;
                self.primitive(P::Len, role, None)?;
                self.extent(role.shape, false)?;
                self.compare(bytes.end)?;
                self.require(Condition::AboveEq)?;
                self.read_fixed(role, bytes.start, role.shape)?;
                self.publish(*dest, role.shape, self.frame.old_result())?;
            }
            Operation::Length { owner, dest } => {
                let role = owner.role;
                if self
                    .abi
                    .layout(dest.shape.id)
                    .is_none_or(|s| s.ty() != &Ty::U64)
                {
                    return Err(err("length result not u64"));
                }
                self.handle(role)?;
                self.stage_arg(0)?;
                self.primitive(P::Len, role, None)?;
                self.extent(role.shape, true)?;
                self.store_byte(dest.machine.byte(0)?)?;
                self.imm(0)?;
                for n in 1..8 {
                    self.store_byte(dest.machine.byte(n)?)?;
                }
            }
            Operation::Move {
                source,
                dest,
                reclassify: false,
            } => {
                if source.shape != dest.shape
                    || source.source.kind != dest.source.kind
                    || source.local == dest.local
                {
                    return Err(err("owner move nominal shape differs"));
                }
                self.vacant(*dest)?;
                self.owner(*source)?;
                self.stage_arg(0)?;
                self.clear(*source)?;
                asm(self.body.load(A, self.frame.stage(0)?))?;
                asm(self.body.store(self.slot(*dest)?, A))?;
            }
            Operation::TextAppend { dst, src, success } => {
                self.append(dst.role, src.role, *success)?
            }
            Operation::Move {
                source,
                dest,
                reclassify: true,
            } => {
                let a = source.machine.owner_type()?;
                let b = dest.machine.owner_type()?;
                if a.flavor != OwnerFlavor::Utf8Text
                    || b.flavor != OwnerFlavor::Vector
                    || a.shape != b.shape
                    || source.shape != dest.shape
                    || source.local == dest.local
                    || self.abi.layout(a.shape).is_none_or(|s| s.ty() != &Ty::U8)
                {
                    return Err(err("IntoBytes exact flavor/shape differs"));
                }
                self.vacant(*dest)?;
                self.owner(*source)?;
                self.stage_arg(0)?;
                self.move_token(*source, *dest)?;
                self.marker(&i.markers, Phase::IntoBytes)?;
                return Ok(());
            }
            Operation::Drop { owner } => {
                self.owner(*owner)?;
                self.stage_arg(0)?;
                self.primitive(P::Release, *owner, None)?;
                self.exact(0)?;
                self.clear(*owner)?;
            }
            Operation::Call(call) => {
                self.user_call(call, &i.markers)?;
                return Ok(());
            }
        }
        self.marker(&i.markers, Phase::Local)
    }
    /// A staged positive token is moved between two original bound roles.
    /// No copying of resource bytes, reallocating or runtime call.
    fn move_token(&mut self, source: Role, dest: Role) -> R<()> {
        self.clear(source)?;
        asm(self.body.load(A, self.frame.stage(0)?))?;
        asm(self.body.store(self.slot(dest)?, A))
    }
    fn append(&mut self, dst: Role, src: Role, success: Role) -> R<()> {
        let TypedProfile::TextAppend(profile) = self.abi.profile() else {
            return Err(err("append outside selected original profile"));
        };
        let site = rable_logic::TextMachineSite {
            function: self.frame.id() as u16,
            block: self.block as u16,
            op: self.op.map(|v| v as u16),
        };
        let meta = profile
            .append()
            .site(site)
            .ok_or_else(|| err("append source site absent"))?;
        let owner = dst.machine.owner_type()?;
        if owner.flavor != OwnerFlavor::Utf8Text
            || src.machine.owner_type()? != owner
            || dst.local == src.local
            || !dst.source.mutable
            || meta.destination.local as usize != dst.local
            || meta.source.local as usize != src.local
            || meta.success.local as usize != success.local
            || meta.byte_shape as usize != owner.shape
            || meta.max_initialized_bytes != 64
            || meta.success_reply != 0
            || meta.allocation_denial_reply != -7
        {
            return Err(err("append source bound roles differ"));
        }
        self.owner(dst)?;
        self.stage_arg(0)?;
        self.owner(src)?;
        self.stage_arg(1)?;
        asm(self.body.load(C, self.frame.stage(0)?))?;
        asm(self.body.cmp(A, C))?;
        self.require(Condition::Ne)?;
        // Both actual tokens retained separately while Len clobbers registers.
        self.primitive(P::Len, dst, None)?;
        self.upper(64)?;
        asm(self.body.store(self.frame.scratch(0)?, A))?;
        asm(self.body.load(A, self.frame.stage(1)?))?;
        self.stage_arg(0)?;
        self.primitive(P::Len, src, None)?;
        self.upper(64)?;
        self.stage_arg(3)?;
        asm(self.body.load(C, self.frame.scratch(0)?))?;
        asm(self.body.add(A, C))?;
        self.compare(64)?;
        let no = asm(self.body.new_label())?;
        let end = asm(self.body.new_label())?;
        asm(self.body.jcc(Condition::Above, no))?;
        self.owner(dst)?;
        self.stage_arg(0)?;
        self.arg_imm(2, 0)?;
        let spec = self.abi.profile().primitive(P::Append)?;
        self.capture(
            Target::Append {
                dest: dst.local,
                source: src.local,
                success: success.local,
            },
            spec.signature().1,
        )?;
        self.bool_status()?;
        asm(self.body.jmp(end))?;
        asm(self.body.bind(no))?;
        self.imm(0)?;
        asm(self.body.bind(end))?;
        // The existing append observer snapshots this exact reserved word,
        // unlike ordinary packed Copy role stores. Write the canonical Bool
        // word including zeros in padding ONLY for this sealed operation.
        self.role(success)?;
        if success.machine.width != 1
            || success.machine.reserved != 8
            || self
                .abi
                .layout(success.shape.id)
                .is_none_or(|l| l.ty() != &Ty::Bool)
        {
            return Err(err("append success role differs"));
        }
        self.upper(1)?;
        asm(self.body.store(self.slot(success)?, A))
    }
    fn utf8(&mut self, b: &plan::Block<'_>) -> R<()> {
        let Terminator::FromUtf8 {
            source,
            ok_dest,
            err_dest,
            ok,
            err: bad,
        } = &b.exit
        else {
            return Err(err("not UTF8 terminator"));
        };
        let raw = source.machine.owner_type()?;
        let text = ok_dest.machine.owner_type()?;
        if raw.flavor != OwnerFlavor::Vector
            || text.flavor != OwnerFlavor::Utf8Text
            || raw.shape != text.shape
            || err_dest.machine.owner_type()? != raw
            || self.abi.layout(raw.shape).is_none_or(|s| s.ty() != &Ty::U8)
            || source.local == ok_dest.local
            || source.local == err_dest.local
            || ok_dest.local == err_dest.local
            || ok == bad
        {
            return Err(err("UTF8 exact source/branch roles differ"));
        }
        self.vacant(*ok_dest)?;
        self.vacant(*err_dest)?;
        self.owner(*source)?;
        self.stage_arg(0)?;
        self.marker(&b.exit_markers, Phase::Utf8Validate)?;
        self.primitive(P::Utf8Valid, *source, None)?;
        self.upper(1)?;
        let invalid = asm(self.body.new_label())?;
        self.compare(0)?;
        asm(self.body.jcc(Condition::Eq, invalid))?;
        self.move_token(*source, *ok_dest)?;
        self.marker(&b.exit_markers, Phase::Utf8Ok)?;
        self.jump(*ok)?;
        asm(self.body.bind(invalid))?;
        self.move_token(*source, *err_dest)?;
        self.marker(&b.exit_markers, Phase::Utf8Err)?;
        self.jump(*bad)
    }
    fn loan_call(
        &mut self,
        call: &plan::Call<'_>,
        loans: &[plan::LoanTransfer],
        markers: &[Marker],
    ) -> R<()> {
        let callee = self
            .abi
            .frame(call.callee)
            .ok_or_else(|| err("loan callee absent"))?;
        let TypedAbi::LoanTokens(formals) = callee.abi() else {
            return Err(err("not loan-return ABI"));
        };
        let count = formals.len();
        if count == 0 || count > 2 || loans.len() != count || call.bindings.len() != count {
            return Err(err("loan arity differs"));
        }
        let mut captures = [None; 2];
        for (i, ((loan, binding), formal)) in
            loans.iter().zip(&call.bindings).zip(formals).enumerate()
        {
            let (position, actual, holder, mode) = match binding {
                Binding::Share {
                    position,
                    actual,
                    formal,
                } => (*position, *actual, *formal, LoanMode::Shared),
                Binding::Mut {
                    position,
                    actual,
                    formal,
                } => (*position, *actual, *formal, LoanMode::Exclusive),
                _ => return Err(err("not original scoped binding")),
            };
            if position != i
                || loan.position != i
                || loan.lender != actual
                || loan.holder != holder
                || loan.mode != mode
                || formal.local != holder.local
                || formal.mode != mode
                || formal.shape != holder.shape.id
                || actual.shape.id != formal.shape
                || callee.role(formal.local)? != holder.machine
                || holder.source.kind.loan() != Some((mode, formal.shape))
                || actual.machine.owner_type()?.flavor != OwnerFlavor::Vector
                || mode == LoanMode::Exclusive && !actual.source.mutable
            {
                return Err(err("loan binding exact role/mode differs"));
            }
            self.owner(actual)?;
            self.stage_arg(i)?;
            captures[i] = Some(LoanBindingCapture {
                lender: actual.local,
                holder: holder.local,
                shape: formal.shape,
                mode,
            });
        }
        if count == 2 {
            if loans[0].lender.local == loans[1].lender.local {
                return Err(err("loan pair aliases source roles"));
            }
            asm(self.body.load(A, self.frame.stage(0)?))?;
            asm(self.body.load(C, self.frame.stage(1)?))?;
            asm(self.body.cmp(A, C))?;
            self.require(Condition::Ne)?;
        }
        self.marker(markers, Phase::Call)?;
        for loan in loans {
            self.clear(loan.lender)?;
        }
        self.capture(
            Target::LoanCall {
                callee: call.callee,
                bindings: captures,
            },
            count,
        )?;
        // Both actual hidden return registers captured before validation
        // clobbers either scratch register. Original tokens stage0/1 retained.
        asm(self.body.store(self.frame.stage(2)?, A))?;
        if count == 2 {
            asm(self.body.store(self.frame.stage(3)?, Register::Rdx))?;
        }
        for i in 0..count {
            asm(self.body.load(A, self.frame.stage(2 + i)?))?;
            self.positive()?;
            asm(self.body.load(C, self.frame.stage(i)?))?;
            asm(self.body.cmp(A, C))?;
            self.require(Condition::Eq)?;
        }
        for loan in loans {
            self.vacant(loan.lender)?;
        }
        for (i, loan) in loans.iter().enumerate() {
            asm(self.body.load(A, self.frame.stage(2 + i)?))?;
            asm(self.body.store(self.slot(loan.lender)?, A))?;
        }
        self.marker(markers, Phase::LoanEnd)?;
        self.marker(markers, Phase::Resume)
    }
    fn loan_close(&mut self, close: &plan::Close<'_>, markers: &[Marker]) -> R<()> {
        let TypedAbi::LoanTokens(formals) = self.frame.abi() else {
            return Err(err("source Unit without exact loan ABI"));
        };
        let count = formals.len();
        if count == 0 || count > 2 || close.end_loans.len() != count || close.clear_return.is_some()
        {
            return Err(err("loan return arity differs"));
        }
        for (i, (role, formal)) in close.end_loans.iter().zip(formals).enumerate() {
            if role.local != formal.local
                || role.source.kind.loan() != Some((formal.mode, formal.shape))
            {
                return Err(err("loan close original holder differs"));
            }
            self.handle(*role)?;
            self.stage_arg(i)?;
            asm(self.body.load(C, self.frame.incoming_snapshot(i)?))?;
            asm(self.body.cmp(A, C))?;
            self.require(Condition::Eq)?;
        }
        if count == 2 {
            asm(self.body.load(A, self.frame.stage(0)?))?;
            asm(self.body.load(C, self.frame.stage(1)?))?;
            asm(self.body.cmp(A, C))?;
            self.require(Condition::Ne)?;
        }
        for &role in &close.require_vacant {
            self.vacant(role)?;
        }
        self.marker(markers, Phase::Return)?;
        for &role in &close.end_loans {
            self.clear(role)?;
        }
        asm(self.body.load(A, self.frame.stage(0)?))?;
        if count == 2 {
            asm(self.body.load(Register::Rdx, self.frame.stage(1)?))?;
        }
        self.resource_epilogue()
    }
    fn resource_epilogue(&mut self) -> R<()> {
        let mut add = vec![0x48, 0x81, 0xc4];
        add.extend(self.frame.layout().frame_bytes().to_le_bytes());
        asm(self.body.emit(&add))?;
        asm(self.body.epilogue())
    }
    fn user_call(&mut self, call: &plan::Call<'_>, markers: &[Marker]) -> R<()> {
        if let CallReturn::UnitLoans(loans) = &call.returned {
            return self.loan_call(call, loans, markers);
        }
        let CallReturn::Owner {
            destination,
            origin,
            transferred_actual,
        } = call.returned
        else {
            return Err(err("not vector owner result"));
        };
        let callee = self
            .abi
            .frame(call.callee)
            .ok_or_else(|| err("callee absent"))?;
        let TypedAbi::Owner { owner, take, .. } = callee.abi() else {
            return Err(err("callee owner ABI differs"));
        };
        if destination.machine.owner_type()? != *owner {
            return Err(err("call destination owner differs"));
        }
        self.vacant(destination)?;
        let take_role = match (call.bindings.as_slice(), take, origin, transferred_actual) {
            ([], None, OwnerOrigin::Fresh, None) => None,
            (
                [
                    Binding::Take {
                        position: 0,
                        actual,
                        formal,
                    },
                ],
                Some(p),
                OwnerOrigin::TransferParam(param),
                Some(t),
            ) if formal.local == *p
                && param == *p
                && t == *actual
                && actual.local != destination.local
                && actual.machine.owner_type()? == *owner =>
            {
                self.owner(*actual)?;
                self.stage_arg(0)?;
                Some(*actual)
            }
            _ => return Err(err("call exact Take binding differs")),
        };
        self.marker(markers, Phase::Call)?;
        if let Some(role) = take_role {
            self.clear(role)?;
        }
        self.capture(
            Target::OwnerCall {
                callee: call.callee,
                take: take_role.map(|r| r.local),
                dest: destination.local,
            },
            usize::from(take_role.is_some()),
        )?;
        self.positive()?;
        if take_role.is_some() {
            asm(self.body.load(C, self.frame.stage(0)?))?;
            asm(self.body.cmp(A, C))?;
            self.require(Condition::Eq)?;
        }
        asm(self.body.store(self.frame.scratch(0)?, A))?;
        self.vacant(destination)?;
        asm(self.body.load(A, self.frame.scratch(0)?))?;
        asm(self.body.store(self.slot(destination)?, A))?;
        self.marker(markers, Phase::Resume)
    }
    fn mutation(&mut self, b: &plan::Block<'_>) -> R<()> {
        let (owner, dest, replacement, range, some_target, none_target) = match &b.exit {
            Terminator::Pop {
                owner,
                dest,
                some,
                none,
            } => (owner.role, *dest, None, None, *some, *none),
            Terminator::Replace {
                owner,
                dest,
                value,
                bytes,
                some,
                none,
                ..
            } => (owner.role, *dest, Some(value), bytes.clone(), *some, *none),
            _ => return Err(err("not mutation terminator")),
        };
        use rable_logic::{ComposedMachineSite, TypedMutationPrimitive as M};
        let super::super::typed_resource_abi::FrameEvidence::Mutation(frame) =
            self.frame.evidence()
        else {
            return Err(err("mutation outside selected original profile"));
        };
        let site = ComposedMachineSite {
            function: self.frame.id() as u16,
            block: self.block as u16,
            op: None,
        };
        let meta = frame
            .mutation(site)
            .ok_or_else(|| err("missing exact original mutation site"))?;
        let shape = owner.shape;
        if dest.shape != shape {
            return Err(err("mutation nominal destination differs"));
        }
        if let Some(value) = replacement {
            if value.shape != shape {
                return Err(err("replacement nominal shape differs"));
            }
            self.stage_value(value)?;
        }
        let first_call = self.calls.len();
        self.cap_len(owner)?;
        let impossible = replacement.is_some() && range.is_none();
        if impossible {
            self.marker(&b.exit_markers, Phase::MutationNone)?;
            self.jump(none_target)?;
        } else {
            let no = asm(self.body.new_label())?;
            let minimum = range.as_ref().map_or(shape.stride, |r| r.end);
            self.compare(minimum)?;
            asm(self.body.jcc(Condition::Below, no))?;
            // Scratch1 is original len; stage3 retains start (never ABI arg
            // for Read/Write/TruncateTail) through all primitive clobbers.
            if let Some(r) = &range {
                self.imm(r.start)?;
            } else {
                asm(self.body.mov_imm(C, shape.stride))?;
                asm(self.body.sub(A, C))?;
            }
            self.stage_arg(3)?;
            for i in 0..shape.stride as usize {
                asm(self.body.load(A, self.frame.stage(3)?))?;
                asm(self.body.mov_imm(C, i as u64))?;
                asm(self.body.add(A, C))?;
                self.stage_arg(1)?;
                self.primitive(P::Read, owner, Some(i))?;
                self.upper(255)?;
                self.store_byte(self.frame.old_result().byte(i)?)?;
            }
            self.canonical(shape, self.frame.old_result())?;
            if replacement.is_some() {
                for i in 0..shape.stride as usize {
                    asm(self.body.load(A, self.frame.stage(3)?))?;
                    asm(self.body.mov_imm(C, i as u64))?;
                    asm(self.body.add(A, C))?;
                    self.stage_arg(1)?;
                    self.load_byte(self.frame.new_payload().byte(i)?)?;
                    self.stage_arg(2)?;
                    self.primitive(P::Write, owner, Some(i))?;
                    self.exact(0)?;
                }
            } else {
                asm(self.body.load(A, self.frame.scratch(1)?))?;
                self.stage_arg(1)?;
                self.arg_imm(2, shape.stride)?;
                self.primitive(P::TruncateTail, owner, None)?;
                self.exact(0)?;
            }
            self.primitive(P::Len, owner, None)?;
            let expected_len = if replacement.is_some() {
                self.frame.scratch(1)?
            } else {
                self.frame.stage(3)?
            };
            asm(self.body.load(C, expected_len))?;
            asm(self.body.cmp(A, C))?;
            self.require(Condition::Eq)?;
            self.primitive(P::Cap, owner, None)?;
            asm(self.body.load(C, self.frame.scratch(0)?))?;
            asm(self.body.cmp(A, C))?;
            self.require(Condition::Eq)?;
            self.publish(dest, shape, self.frame.old_result())?;
            self.marker(&b.exit_markers, Phase::MutationSome)?;
            self.jump(some_target)?;
            asm(self.body.bind(no))?;
            self.marker(&b.exit_markers, Phase::MutationNone)?;
            self.jump(none_target)?;
        }
        let captures = &self.calls[first_call..];
        if captures.len() != meta.calls.len() {
            return Err(err("mutation primitive exact count differs"));
        }
        for (c, m) in captures.iter().zip(&meta.calls) {
            let primitive = match m.primitive {
                M::Cap => P::Cap,
                M::Len => P::Len,
                M::Read => P::Read,
                M::Write => P::Write,
                M::TruncateTail => P::TruncateTail,
                _ => return Err(err("mutation primitive outside sealed subset")),
            };
            let expected = Target::Runtime {
                primitive,
                owner: m.owner as usize,
                lane: m.lane.map(usize::from),
                ordinal: m.ordinal as usize,
            };
            if c.target != expected {
                return Err(err("mutation primitive source order differs"));
            }
        }
        Ok(())
    }
    fn jump(&mut self, target: usize) -> R<()> {
        asm(self.body.jmp(
            *self
                .labels
                .get(&target)
                .ok_or_else(|| err("target outside emission schedule"))?,
        ))
    }
    fn exit(&mut self, b: &plan::Block<'_>) -> R<()> {
        self.op = None;
        self.ordinal = 0;
        match &b.exit {
            Terminator::Jump(target) => self.jump(*target),
            Terminator::Branch { condition, yes, no } => {
                self.stage_value(condition)?;
                self.load_byte(self.frame.new_payload().byte(0)?)?;
                self.compare(0)?;
                let target = *self
                    .labels
                    .get(yes)
                    .ok_or_else(|| err("branch yes absent"))?;
                asm(self.body.jcc(Condition::Ne, target))?;
                self.jump(*no)
            }
            Terminator::Pop { .. } | Terminator::Replace { .. } => self.mutation(b),
            Terminator::FromUtf8 { .. } => self.utf8(b),
            Terminator::Close(close) => {
                if matches!(close.value, ReturnValue::Unit) {
                    return self.loan_close(close, &b.exit_markers);
                }
                if !close.end_loans.is_empty() {
                    return Err(err("loan close outside vector"));
                }
                match &close.value {
                    ReturnValue::Copy(v) => {
                        if !matches!(self.frame.abi(), TypedAbi::EntryU8) {
                            return Err(err("copy return outside entry"));
                        }
                        self.stage_value(v)?;
                        self.load_byte(self.frame.new_payload().byte(0)?)?;
                        self.stage_arg(0)?;
                    }
                    ReturnValue::Owner { role, origin } => {
                        self.owner(*role)?;
                        self.stage_arg(0)?;
                        if let OwnerOrigin::TransferParam(_) = origin {
                            asm(self.body.load(C, self.frame.incoming_snapshot(0)?))?;
                            asm(self.body.cmp(A, C))?;
                            self.require(Condition::Eq)?;
                        }
                    }
                    _ => return Err(err("close outside vector profile")),
                }
                for &role in &close.require_vacant {
                    self.vacant(role)?;
                }
                self.marker(&b.exit_markers, Phase::Return)?;
                if let Some(role) = close.clear_return {
                    self.clear(role)?;
                }
                asm(self.body.load(A, self.frame.stage(0)?))?;
                self.resource_epilogue()
            }
        }
    }
}

/// Replan from immutable selected proof inside emission; arbitrary mutable
/// packet tables never grant access to this machine emission route.
pub(in super::super) fn emit_typed_vector_frame<'a, 'g>(
    abi: &'a TypedResourceAbi<'g>,
    id: usize,
) -> R<TypedRelocatable<'a, 'g>> {
    if !matches!(
        abi.profile(),
        TypedProfile::Vector(_) | TypedProfile::Mutation(_)
    ) {
        return Err(err("only selected composed vector or mutation implemented"));
    }
    emit_selected_frame(abi, id)
}

/// Separate exact text / scoped-loan route. Existing vector entry retains
/// its original scope (no implicit widening or profile fallback).
#[cfg(test)]
pub(in super::super) fn emit_typed_text_loan_frame<'a, 'g>(
    abi: &'a TypedResourceAbi<'g>,
    id: usize,
) -> R<TypedRelocatable<'a, 'g>> {
    if !matches!(
        abi.profile(),
        TypedProfile::Text(_)
            | TypedProfile::TextAppend(_)
            | TypedProfile::Loan(_)
            | TypedProfile::Pair(_)
    ) {
        return Err(err("not selected text/loan profile"));
    }
    emit_selected_frame(abi, id)
}
fn emit_selected_frame<'a, 'g>(
    abi: &'a TypedResourceAbi<'g>,
    id: usize,
) -> R<TypedRelocatable<'a, 'g>> {
    let source = plan::plan_typed_resource(abi)?;
    let f = source
        .frames
        .get(id)
        .ok_or_else(|| err("source frame absent"))?;
    let frame = abi.frame(id).ok_or_else(|| err("machine frame absent"))?;
    if f.id != id
        || f.stages.new_bytes as usize > frame.new_payload().capacity_bytes()
        || f.stages.old_bytes as usize > frame.old_result().capacity_bytes()
    {
        return Err(err("frame/stage storage differs"));
    }
    let mut e = Emit {
        abi,
        frame,
        body: Assembler::new(),
        labels: BTreeMap::new(),
        calls: Vec::new(),
        markers: Vec::new(),
        block: frame.source().entry,
        op: None,
        ordinal: 0,
    };
    asm(e.body.prologue(frame.layout()))?;
    e.imm(0)?;
    for role in &f.zero_resources {
        asm(e.body.store(role.word(0)?, A))?;
    }
    if let TypedAbi::Owner { take: Some(p), .. } = frame.abi() {
        let role = frame.role(*p)?;
        asm(e.body.mov_reg(A, asm(Register::sysv_argument(0))?))?;
        e.positive()?;
        asm(e.body.store(role.word(0)?, A))?;
        asm(e.body.store(frame.incoming_snapshot(0)?, A))?;
    }
    if let TypedAbi::LoanTokens(formals) = frame.abi() {
        for (i, formal) in formals.iter().enumerate() {
            let role = frame.role(formal.local)?;
            asm(e.body.mov_reg(A, asm(Register::sysv_argument(i))?))?;
            e.positive()?;
            asm(e.body.store(role.word(0)?, A))?;
            asm(e.body.store(frame.incoming_snapshot(i)?, A))?;
        }
        if formals.len() == 2 {
            asm(e.body.load(A, frame.incoming_snapshot(0)?))?;
            asm(e.body.load(C, frame.incoming_snapshot(1)?))?;
            asm(e.body.cmp(A, C))?;
            e.require(Condition::Ne)?;
        }
        e.marker(&f.entry_markers, Phase::LoanStart)?;
    }
    e.marker(&f.entry_markers, Phase::Enter)?;
    for &id in &f.emission_order {
        e.labels.insert(id, asm(e.body.new_label())?);
    }
    e.jump(frame.source().entry)?;
    for &id in &f.emission_order {
        let b = f
            .blocks
            .get(id)
            .ok_or_else(|| err("scheduled block absent"))?;
        let original = frame
            .source()
            .blocks
            .get(id)
            .ok_or_else(|| err("original block absent"))?;
        let original_byte = frame
            .body()
            .blocks
            .get(id)
            .ok_or_else(|| err("original byte block absent"))?;
        if !b.emit
            || b.id != id
            || !std::ptr::eq(b.source_exit, &original.exit)
            || !std::ptr::eq(b.byte_exit, &original_byte.exit)
            || b.instructions.len() != original.ops.len()
            || b.instructions.len() != original_byte.instructions.len()
        {
            return Err(err("source schedule differs"));
        }
        e.block = id;
        asm(e.body.bind(e.labels[&id]))?;
        for i in &b.instructions {
            if !original
                .ops
                .get(i.ordinal)
                .is_some_and(|op| std::ptr::eq(i.source, op))
                || !original_byte
                    .instructions
                    .get(i.ordinal)
                    .is_some_and(|op| std::ptr::eq(i.byte, op))
            {
                return Err(err(
                    "original typed source/byte instruction identity differs",
                ));
            }
            e.local(i)?;
        }
        e.exit(b)?;
    }
    let expected: BTreeSet<_> = frame
        .markers()
        .iter()
        .filter(|m| f.emission_order.contains(&(m.block as usize)))
        .copied()
        .collect();
    let actual: BTreeSet<_> = e.markers.iter().map(|m| m.site).collect();
    if expected != actual || actual.len() != e.markers.len() {
        return Err(err("exact marker coverage differs"));
    }
    let bytes = asm(e.body.finish())?;
    Ok(TypedRelocatable {
        frame,
        bytes,
        calls: e.calls,
        markers: e.markers,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        prepare_composed_byte_graph, prepare_composed_mutation_graph,
        prepare_composed_mutation_machine_layout, prepare_composed_text_append_layout,
        prepare_composed_text_graph, prepare_composed_text_machine_layout,
        prepare_composed_typed_machine_layout, prepare_scoped_loan_byte_graph,
        prepare_scoped_loan_machine_layout, prepare_scoped_pair_machine_layout,
        verify_sequence_module,
    };
    use rable_mir::owned_sequence as ir;
    fn proof(s: &str) -> rable_logic::VerifiedSequenceModule {
        verify_sequence_module(&ir::lower_module(&rable_syntax::parse(s).unwrap()).unwrap())
            .unwrap()
    }
    fn check<'a, 'g>(abi: &'a TypedResourceAbi<'g>, id: usize) -> TypedRelocatable<'a, 'g> {
        let out = if matches!(
            abi.profile(),
            TypedProfile::Vector(_) | TypedProfile::Mutation(_)
        ) {
            assert!(emit_typed_text_loan_frame(abi, id).is_err());
            emit_typed_vector_frame(abi, id).unwrap()
        } else {
            assert!(emit_typed_vector_frame(abi, id).is_err());
            emit_typed_text_loan_frame(abi, id).unwrap()
        };
        assert!(std::ptr::eq(out.frame, abi.frame(id).unwrap()));
        let mut offsets = BTreeSet::new();
        for c in &out.calls {
            assert_eq!(c.function, id);
            assert!(offsets.insert(c.offset));
            assert_eq!(c.next, c.offset + 5);
            assert_eq!(&out.bytes[c.offset..c.next], &[0xe8, 0, 0, 0, 0]);
        }
        for m in &out.markers {
            assert_eq!(m.site.function as usize, id);
            assert!(offsets.insert(m.start));
            let mut expected = vec![0x48, 0x89, 0x85];
            expected.extend(out.frame.marker_slot().displacement().to_le_bytes());
            assert_eq!(&out.bytes[m.start..m.end], expected);
        }
        let mut epilogue = vec![0x48, 0x81, 0xc4];
        epilogue.extend(out.frame.layout().frame_bytes().to_le_bytes());
        epilogue.extend([0x48, 0x89, 0xec, 0x5d, 0xc3]);
        assert!(out.bytes.windows(epilogue.len()).any(|w| w == epilogue));
        out
    }
    #[test]
    fn vector_exact_source_frame_and_calls() {
        let p = proof(include_str!(
            "../../../../../examples/closed-typed-sequence/fresh-owner.rb"
        ));
        let graph = prepare_composed_byte_graph(&p).unwrap();
        let machine = prepare_composed_typed_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&machine)).unwrap();
        let mut take_count = 0;
        let mut primitive_count = 0;
        for f in abi.frames() {
            let out = check(&abi, f.id());
            for c in &out.calls {
                match c.target {
                    Target::OwnerCall { take: Some(_), .. } => take_count += 1,
                    Target::Runtime { .. } => primitive_count += 1,
                    _ => (),
                }
            }
        }
        assert!(take_count > 0 && primitive_count > 0);
        assert!(emit_typed_vector_frame(&abi, abi.frames().len()).is_err());
    }
    #[test]
    fn mutation_exact_old_and_new_banks_and_markers() {
        let p = proof(include_str!(
            "../../../../../examples/closed-typed-sequence/composed-mixed.rb"
        ));
        let graph = prepare_composed_mutation_graph(&p).unwrap();
        let machine = prepare_composed_mutation_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Mutation(&machine)).unwrap();
        let mut writes = 0;
        let mut tails = 0;
        for f in abi.frames() {
            let out = check(&abi, f.id());
            for c in &out.calls {
                if let Target::Runtime {
                    primitive,
                    ordinal,
                    lane,
                    ..
                } = c.target
                    && c.op.is_none()
                {
                    match primitive {
                        P::Write => {
                            assert!(ordinal >= 2 && lane.is_some());
                            writes += 1;
                        }
                        P::TruncateTail => {
                            assert!(ordinal >= 2 && lane.is_none());
                            tails += 1;
                        }
                        _ => (),
                    }
                }
            }
            let old = f.old_result().word(0).unwrap().displacement();
            let new = f.new_payload().word(0).unwrap().displacement();
            assert_ne!(old, new);
        }
        assert!(writes > 0 && tails > 0);
    }
    #[test]
    fn text_retag_and_append_exact_markers_and_calls() {
        let p = proof(include_str!(
            "../../../../../examples/closed-typed-sequence/text-status.rb"
        ));
        let graph = prepare_composed_text_graph(&p).unwrap();
        let machine = prepare_composed_text_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Text(&machine)).unwrap();
        let mut utf8 = 0;
        for f in abi.frames() {
            let out = check(&abi, f.id());
            for c in &out.calls {
                if matches!(
                    c.target,
                    Target::Runtime {
                        primitive: P::Utf8Valid,
                        ..
                    }
                ) {
                    let m = out
                        .markers
                        .iter()
                        .find(|m| {
                            m.site.block as usize == c.block && m.site.phase == Phase::Utf8Validate
                        })
                        .unwrap();
                    assert!(m.end <= c.offset);
                    for phase in [Phase::Utf8Ok, Phase::Utf8Err] {
                        let m = out
                            .markers
                            .iter()
                            .find(|m| m.site.block as usize == c.block && m.site.phase == phase)
                            .unwrap();
                        assert!(m.start >= c.next);
                    }
                    utf8 += 1;
                }
            }
        }
        assert!(utf8 > 0);
        let p = proof(include_str!("../../../tests/fixtures/o0_typed_append.rb"));
        let graph = prepare_composed_text_graph(&p).unwrap();
        let machine = prepare_composed_text_append_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::TextAppend(&machine)).unwrap();
        let mut count = 0;
        for f in abi.frames() {
            let out = check(&abi, f.id());
            for (n, c) in out.calls.iter().enumerate() {
                if let Target::Append {
                    dest,
                    source,
                    success,
                } = c.target
                {
                    assert!(n >= 2);
                    assert_ne!(dest, source);
                    assert!(
                        matches!(out.calls[n-2].target,Target::Runtime{primitive:P::Len,owner,ordinal:0,..} if owner==dest)
                    );
                    assert!(
                        matches!(out.calls[n-1].target,Target::Runtime{primitive:P::Len,owner,ordinal:1,..} if owner==source)
                    );
                    let marker = out
                        .markers
                        .iter()
                        .find(|m| {
                            m.site.block as usize == c.block
                                && m.site.op.map(usize::from) == c.op
                                && m.site.phase == Phase::Local
                        })
                        .unwrap();
                    let slot = f.role(success).unwrap().word(0).unwrap();
                    let mut store = vec![0x48, 0x89, 0x85];
                    store.extend(slot.displacement().to_le_bytes());
                    assert!(
                        out.bytes[c.next..marker.start]
                            .windows(store.len())
                            .any(|w| w == store)
                    );
                    count += 1;
                }
            }
        }
        assert!(count > 0);
    }
    fn check_loan(abi: &TypedResourceAbi<'_>, count: usize) {
        let mut calls = 0;
        let mut closes = 0;
        for f in abi.frames() {
            let out = check(abi, f.id());
            for c in &out.calls {
                if let Target::LoanCall { bindings, .. } = c.target {
                    assert_eq!(bindings.iter().flatten().count(), count);
                    if count == 2 {
                        assert_ne!(bindings[0].unwrap().lender, bindings[1].unwrap().lender);
                    }
                    let marker = |phase| {
                        out.markers
                            .iter()
                            .find(|m| {
                                m.site.block as usize == c.block
                                    && m.site.op.map(usize::from) == c.op
                                    && m.site.phase == phase
                            })
                            .unwrap()
                    };
                    assert!(marker(Phase::Call).end < c.offset);
                    assert!(c.next < marker(Phase::LoanEnd).start);
                    assert!(marker(Phase::LoanEnd).end < marker(Phase::Resume).start);
                    calls += 1;
                }
            }
            if matches!(f.abi(), TypedAbi::LoanTokens(_)) {
                let start = out
                    .markers
                    .iter()
                    .find(|m| m.site.phase == Phase::LoanStart)
                    .unwrap();
                let enter = out
                    .markers
                    .iter()
                    .find(|m| m.site.phase == Phase::Enter)
                    .unwrap();
                assert!(start.end < enter.start);
                for m in out.markers.iter().filter(|m| m.site.phase == Phase::Return) {
                    if count == 2 {
                        let mut load = vec![0x48, 0x8b, 0x95];
                        load.extend(f.stage(1).unwrap().displacement().to_le_bytes());
                        assert!(out.bytes[m.end..].windows(load.len()).any(|w| w == load));
                    }
                    closes += 1;
                }
            }
        }
        assert!(calls > 0 && closes > 0);
    }
    #[test]
    fn scoped_single_and_pair_exact_hidden_token_frame_fragments() {
        let p = proof(include_str!(
            "../../../../../examples/closed-typed-sequence/scoped-loan-status.rb"
        ));
        let graph = prepare_scoped_loan_byte_graph(&p).unwrap();
        let machine = prepare_scoped_loan_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Loan(&machine)).unwrap();
        check_loan(&abi, 1);
        let p = proof(include_str!("../../../tests/fixtures/o0_typed_pair.rb"));
        let graph = prepare_scoped_loan_byte_graph(&p).unwrap();
        let machine = prepare_scoped_pair_machine_layout(&graph).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Pair(&machine)).unwrap();
        check_loan(&abi, 2);
    }
}

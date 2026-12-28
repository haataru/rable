//! Whole exact selected Text, TextAppend, single/scoped pair O0 frame
//! catalogs. Independently rebind source/byte-plan identities, disjoint
//! packed roles and marker/relocation order to actual encoded instruction
//! ranges. No ELF serialization, linked-image gate, new runtime or public
//! route. The Vector-only gate remains separate.
use super::asm::typed_resource::{
    CallCapture, LoanBindingCapture, MarkerCapture, Target, TypedRelocatable,
    emit_typed_text_loan_frame,
};
use super::typed_resource_abi::{
    Marker, Phase, TypedAbi, TypedFrame, TypedPrimitive as P, TypedProfile, TypedResourceAbi,
};
use super::typed_resource_lower::{self as plan, Binding, CallReturn, Operation, Terminator};
use rable_mir::owned_sequence::{LoanMode, LocalKind, OwnerFlavor, OwnerOrigin};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private typed Text/loan O0 catalog: {s}")
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Kind {
    Text,
    TextAppend,
    SingleLoan,
    PairLoan,
}
impl Kind {
    fn of(abi: &TypedResourceAbi<'_>) -> R<Self> {
        Ok(match abi.profile() {
            TypedProfile::Text(_) => Self::Text,
            TypedProfile::TextAppend(_) => Self::TextAppend,
            TypedProfile::Loan(_) => Self::SingleLoan,
            TypedProfile::Pair(_) => Self::PairLoan,
            _ => return Err(err("selected profile outside Text/loan catalog")),
        })
    }
    fn loan_count(self) -> Option<usize> {
        match self {
            Self::SingleLoan => Some(1),
            Self::PairLoan => Some(2),
            _ => None,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum When {
    Always,
    GrowIfNeeded,
    WholeElementFits,
    AppendFits,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Operand {
    None,
    Zero,
    ReserveBytes(u64),
    PayloadLane {
        shape: usize,
        lane: usize,
    },
    ReadOffset(u64),
    /// Existing fixed append packet `[destination, source, 0, source_len]`.
    Append {
        dest: usize,
        source: usize,
        success: usize,
        max_bytes: u64,
    },
    Utf8 {
        source: usize,
        ok: usize,
        err: usize,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum RuntimeArg {
    Handle,
    Count,
    Byte,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum RuntimeResult {
    HandleOrError,
    CountOrError,
    ByteOrError,
    StatusOrError,
    Bool,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct RuntimeSignature {
    pub(super) name: &'static str,
    pub(super) args: &'static [RuntimeArg],
    pub(super) result: RuntimeResult,
}
/// Exact unchanged runtime transport signatures. Pair returns are described
/// separately by the selected source frame ABI, not a fabricated scalar or
/// ordinary Unit result in this catalog.
pub(super) fn runtime_signature(p: P) -> R<RuntimeSignature> {
    use RuntimeArg as A;
    use RuntimeResult as Rr;
    let (name, args, result): (&str, &[A], Rr) = match p {
        P::New => ("rable_buffer_new", &[A::Count], Rr::HandleOrError),
        P::Cap => ("rable_buffer_cap", &[A::Handle], Rr::CountOrError),
        P::Len => ("rable_buffer_len", &[A::Handle], Rr::CountOrError),
        P::Grow => (
            "rable_buffer_grow",
            &[A::Handle, A::Count],
            Rr::StatusOrError,
        ),
        P::Push => (
            "rable_buffer_push",
            &[A::Handle, A::Byte],
            Rr::StatusOrError,
        ),
        P::Read => ("rable_buffer_read", &[A::Handle, A::Count], Rr::ByteOrError),
        P::Release => ("rable_buffer_release", &[A::Handle], Rr::StatusOrError),
        P::Utf8Valid => (crate::buffer_link::UTF8_FUNCTION.0, &[A::Handle], Rr::Bool),
        P::Append => (
            crate::buffer_link::APPEND_FUNCTION.0,
            &[A::Handle, A::Handle, A::Count, A::Count],
            Rr::StatusOrError,
        ),
        _ => return Err(err("runtime import outside exact Text/loan profile")),
    };
    Ok(RuntimeSignature { name, args, result })
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Symbol {
    Runtime(P),
    Frame(usize),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Recipe {
    target: Target,
    symbol: Symbol,
    when: When,
    operand: Operand,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Relocation {
    pub(super) call: CallCapture,
    pub(super) symbol: Symbol,
    pub(super) when: When,
    pub(super) operand: Operand,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Expected {
    Marker(Marker),
    Call {
        block: usize,
        op: Option<usize>,
        recipe: Recipe,
    },
}
#[derive(Debug)]
pub(super) struct FrameEmission<'a, 'g> {
    frame: &'a TypedFrame<'g>,
    bytes: Vec<u8>,
    relocations: Vec<Relocation>,
    markers: Vec<MarkerCapture>,
}
impl<'a, 'g> FrameEmission<'a, 'g> {
    pub(super) fn frame(&self) -> &'a TypedFrame<'g> {
        self.frame
    }
    pub(super) fn id(&self) -> usize {
        self.frame.id()
    }
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    pub(super) fn relocations(&self) -> &[Relocation] {
        &self.relocations
    }
    pub(super) fn markers(&self) -> &[MarkerCapture] {
        &self.markers
    }
    /// Original source ABI, including exact owner flavor/shape/return origin
    /// or ordered one/two hidden lender-token result words.
    pub(super) fn signature(&self) -> &TypedAbi {
        self.frame.abi()
    }
}
#[derive(Debug)]
pub(super) struct Emission<'a, 'g> {
    abi: &'a TypedResourceAbi<'g>,
    kind: Kind,
    frames: Vec<FrameEmission<'a, 'g>>,
    runtime: Vec<(P, RuntimeSignature)>,
}
impl<'a, 'g> Emission<'a, 'g> {
    pub(super) fn abi(&self) -> &'a TypedResourceAbi<'g> {
        self.abi
    }
    pub(super) fn kind(&self) -> Kind {
        self.kind
    }
    pub(super) fn entry(&self) -> usize {
        self.abi.entry()
    }
    pub(super) fn frames(&self) -> &[FrameEmission<'a, 'g>] {
        &self.frames
    }
    /// Complete used imports in deterministic symbol-name order. Any later
    /// serializer must retain the exact profile-specific import catalog.
    pub(super) fn frame_name(&self, id: usize) -> R<String> {
        if !self.frames.iter().any(|f| f.id() == id) {
            return Err(err("unknown original frame symbol"));
        }
        Ok(if id == self.entry() {
            "rable_main".into()
        } else {
            format!("rable_resource_fn_{id}")
        })
    }
    pub(super) fn runtime(&self) -> &[(P, RuntimeSignature)] {
        &self.runtime
    }
}
fn role(frame: &TypedFrame<'_>, r: plan::Role) -> R<()> {
    if frame.role(r.local)? != r.machine
        || r.machine.source != r.source
        || r.source.kind.shape() != r.shape.id
    {
        return Err(err("original exact role identity differs"));
    }
    Ok(())
}
fn geometry(frame: &TypedFrame<'_>, source: &plan::Frame<'_>) -> R<()> {
    if source.id != frame.id()
        || !std::ptr::eq(source.original, frame.source())
        || !std::ptr::eq(source.byte, frame.body())
        || source.emission_order != frame.emission_order()
        || source.roles.len() != frame.roles().len()
        || source.stages.new_bytes as usize > frame.new_payload().capacity_bytes()
        || source.stages.old_bytes as usize > frame.old_result().capacity_bytes()
        || !frame.layout().frame_bytes().is_multiple_of(16)
    {
        return Err(err("source/physical frame identity or extent differs"));
    }
    let base = -(frame.layout().frame_bytes() as i32) + frame.slot_offset() as i32;
    let mut occupied = BTreeSet::new();
    let mut word = |disp: i32| -> R<()> {
        if disp >= 0
            || disp < -(frame.layout().frame_bytes() as i32)
            || disp % 8 != 0
            || !occupied.insert(disp)
        {
            return Err(err("packed/private word aliases or escapes frame"));
        }
        Ok(())
    };
    for (i, (r, m)) in source.roles.iter().zip(frame.roles()).enumerate() {
        role(frame, *r)?;
        if r.local != i || m.local != i || r.machine != *m {
            return Err(err("original role order differs"));
        }
        for n in 0..m.reserved as usize / 8 {
            let d = m.word(n)?.displacement();
            if d != base + m.offset as i32 + 8 * n as i32 {
                return Err(err("observer role geometry differs"));
            }
            word(d)?;
        }
        if matches!(r.source.kind, LocalKind::Value(_)) {
            if u64::from(m.width) != r.shape.stride {
                return Err(err("nominal packed width differs"));
            }
            for i in 0..m.width as usize {
                let b = m.byte(i)?;
                if b.slot.displacement() + i32::from(b.within_word)
                    != base + m.offset as i32 + i as i32
                {
                    return Err(err("active Copy byte address differs"));
                }
            }
        } else if m.width != 8 || m.byte(0).is_ok() {
            return Err(err("owner/holder not one opaque word"));
        }
    }
    let marker = frame.marker_slot().displacement();
    if marker != base + 8 * i32::from(frame.marker_observer_word()) {
        return Err(err("marker geometry differs"));
    }
    word(marker)?;
    for i in 0..4 {
        word(frame.stage(i)?.displacement())?;
    }
    for i in 4..6 {
        word(
            frame
                .layout()
                .slot(i)
                .map_err(|why| err(&why.to_string()))?
                .displacement(),
        )?;
    }
    for i in 0..2 {
        word(frame.scratch(i)?.displacement())?;
    }
    for bank in [frame.new_payload(), frame.old_result()] {
        let first = bank.word(0)?.displacement();
        for i in 0..bank.word_count() {
            let d = bank.word(i)?.displacement();
            if d != first + 8 * i as i32 {
                return Err(err("packed bank order differs"));
            }
            word(d)?;
        }
        for i in 0..bank.capacity_bytes() {
            let b = bank.byte(i)?;
            if b.slot.displacement() + i32::from(b.within_word) != first + i as i32 {
                return Err(err("packed bank byte differs"));
            }
        }
        if bank.byte(bank.capacity_bytes()).is_ok() {
            return Err(err("packed stage padding accessible"));
        }
    }
    if occupied.len() != frame.layout().slot_count() {
        return Err(err("activation word coverage differs"));
    }
    Ok(())
}
fn runtime_recipe(
    abi: &TypedResourceAbi<'_>,
    frame: &TypedFrame<'_>,
    p: P,
    owner: plan::Role,
    site: (Option<usize>, usize),
    when: When,
    operand: Operand,
) -> R<Recipe> {
    role(frame, owner)?;
    if owner.source.kind.storage_type().is_none() {
        return Err(err("runtime role not original resource"));
    }
    let sig = runtime_signature(p)?;
    if abi.profile().primitive(p)?.signature() != (sig.name, sig.args.len()) {
        return Err(err("runtime symbol/arity differs from original"));
    }
    Ok(Recipe {
        target: Target::Runtime {
            primitive: p,
            owner: owner.local,
            lane: site.0,
            ordinal: site.1,
        },
        symbol: Symbol::Runtime(p),
        when,
        operand,
    })
}
fn call_recipe(
    abi: &TypedResourceAbi<'_>,
    frame: &TypedFrame<'_>,
    kind: Kind,
    call: &plan::Call<'_>,
) -> R<Recipe> {
    let callee = abi
        .frame(call.callee)
        .ok_or_else(|| err("original callee absent"))?;
    if call.callee == abi.entry() {
        return Err(err("helper cannot call root"));
    }
    let target = match &call.returned {
        CallReturn::Owner {
            destination,
            origin,
            transferred_actual,
        } if kind.loan_count().is_none() => {
            role(frame, *destination)?;
            let TypedAbi::Owner { owner, take, .. } = callee.abi() else {
                return Err(err("original owner callee ABI differs"));
            };
            if destination.machine.owner_type()? != *owner {
                return Err(err("returned owner exact flavor/shape differs"));
            }
            let take = match (call.bindings.as_slice(), take, origin, transferred_actual) {
                ([], None, OwnerOrigin::Fresh, None) => None,
                (
                    [
                        Binding::Take {
                            position: 0,
                            actual,
                            formal,
                        },
                    ],
                    Some(id),
                    OwnerOrigin::TransferParam(param),
                    Some(t),
                ) if formal.local == *id
                    && *param == *id
                    && actual == t
                    && actual.local != destination.local =>
                {
                    role(frame, *actual)?;
                    role(callee, *formal)?;
                    if actual.machine.owner_type()? != *owner
                        || formal.machine.owner_type()? != *owner
                    {
                        return Err(err("Take exact flavor/shape differs"));
                    }
                    Some(actual.local)
                }
                _ => return Err(err("Take/Fresh exact source relation differs")),
            };
            Target::OwnerCall {
                callee: call.callee,
                take,
                dest: destination.local,
            }
        }
        CallReturn::UnitLoans(loans) if kind.loan_count().is_some() => {
            let count = kind.loan_count().ok_or_else(|| err("not loan kind"))?;
            let TypedAbi::LoanTokens(formals) = callee.abi() else {
                return Err(err("original loan callee ABI differs"));
            };
            if loans.len() != count || formals.len() != count || call.bindings.len() != count {
                return Err(err("original loan call arity differs"));
            }
            let mut captures = [None; 2];
            let mut lenders = BTreeSet::new();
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
                    _ => return Err(err("not scoped loan binding")),
                };
                role(frame, actual)?;
                role(callee, holder)?;
                if position != i
                    || loan.position != i
                    || loan.lender != actual
                    || loan.holder != holder
                    || loan.mode != mode
                    || formal.local != holder.local
                    || formal.shape != holder.shape.id
                    || formal.mode != mode
                    || holder.source.kind.loan() != Some((mode, formal.shape))
                    || actual.machine.owner_type()?.flavor != OwnerFlavor::Vector
                    || actual.shape.id != formal.shape
                    || mode == LoanMode::Exclusive && !actual.source.mutable
                    || !lenders.insert(actual.local)
                {
                    return Err(err("ordered exact lender/holder relation differs"));
                }
                captures[i] = Some(LoanBindingCapture {
                    lender: actual.local,
                    holder: holder.local,
                    shape: formal.shape,
                    mode,
                });
            }
            Target::LoanCall {
                callee: call.callee,
                bindings: captures,
            }
        }
        _ => return Err(err("call return outside selected original profile")),
    };
    Ok(Recipe {
        target,
        symbol: Symbol::Frame(call.callee),
        when: When::Always,
        operand: Operand::None,
    })
}
fn recipes(
    abi: &TypedResourceAbi<'_>,
    frame: &TypedFrame<'_>,
    kind: Kind,
    i: &plan::Instruction<'_>,
) -> R<Vec<Recipe>> {
    let mut out = Vec::new();
    let mut runtime = |p, owner, lane, when, operand| -> R<()> {
        out.push(runtime_recipe(
            abi,
            frame,
            p,
            owner,
            (lane, out.len()),
            when,
            operand,
        )?);
        Ok(())
    };
    match &i.operation {
        Operation::Copy { .. } | Operation::Project { .. } | Operation::Move { .. } => {}
        Operation::Empty { owner } => runtime(P::New, *owner, None, When::Always, Operand::Zero)?,
        Operation::Reserve {
            owner,
            requested_elements,
            requested_bytes,
            ..
        } => {
            if abi
                .shape(owner.role.shape.id)
                .ok_or_else(|| err("reserve shape absent"))?
                .reserve_bytes(*requested_elements)?
                != *requested_bytes
            {
                return Err(err("reserve exact extent differs"));
            }
            runtime(P::Cap, owner.role, None, When::Always, Operand::None)?;
            if *requested_bytes != 0 {
                runtime(
                    P::Grow,
                    owner.role,
                    None,
                    When::GrowIfNeeded,
                    Operand::ReserveBytes(*requested_bytes),
                )?;
            }
        }
        Operation::Push { owner, value, .. } => {
            if value.shape != owner.role.shape {
                return Err(err("push exact nominal shape differs"));
            }
            runtime(P::Cap, owner.role, None, When::Always, Operand::None)?;
            runtime(P::Len, owner.role, None, When::Always, Operand::None)?;
            for lane in 0..value.shape.stride as usize {
                runtime(
                    P::Push,
                    owner.role,
                    Some(lane),
                    When::WholeElementFits,
                    Operand::PayloadLane {
                        shape: value.shape.id,
                        lane,
                    },
                )?;
            }
        }
        Operation::Read {
            owner,
            element,
            bytes,
            dest,
        } => {
            let stride = owner.role.shape.stride;
            if dest.shape != owner.role.shape
                || element.checked_mul(stride) != Some(bytes.start)
                || bytes.start.checked_add(stride) != Some(bytes.end)
                || bytes.end > 64
                || bytes.end > dest.shape.layout_byte_capacity
            {
                return Err(err("read original nominal range differs"));
            }
            runtime(P::Len, owner.role, None, When::Always, Operand::None)?;
            for lane in 0..stride as usize {
                runtime(
                    P::Read,
                    owner.role,
                    Some(lane),
                    When::Always,
                    Operand::ReadOffset(bytes.start + lane as u64),
                )?;
            }
        }
        Operation::Length { owner, .. } => {
            runtime(P::Len, owner.role, None, When::Always, Operand::None)?
        }
        Operation::Drop { owner } => {
            runtime(P::Release, *owner, None, When::Always, Operand::None)?
        }
        Operation::TextAppend { dst, src, success } => {
            if kind != Kind::TextAppend
                || dst.storage != src.storage
                || dst.storage.flavor != OwnerFlavor::Utf8Text
                || dst.role.local == src.role.local
                || !dst.role.source.mutable
            {
                return Err(err("append original roles differ"));
            }
            role(frame, *success)?;
            runtime(P::Len, dst.role, None, When::Always, Operand::None)?;
            runtime(P::Len, src.role, None, When::Always, Operand::None)?;
            let p = P::Append;
            let sig = runtime_signature(p)?;
            if abi.profile().primitive(p)?.signature() != (sig.name, sig.args.len()) {
                return Err(err("append runtime signature differs"));
            }
            out.push(Recipe {
                target: Target::Append {
                    dest: dst.role.local,
                    source: src.role.local,
                    success: success.local,
                },
                symbol: Symbol::Runtime(p),
                when: When::AppendFits,
                operand: Operand::Append {
                    dest: dst.role.local,
                    source: src.role.local,
                    success: success.local,
                    max_bytes: 64,
                },
            });
        }
        Operation::Call(call) => out.push(call_recipe(abi, frame, kind, call)?),
    }
    Ok(out)
}
fn marker_of(markers: &[Marker], phase: Phase) -> R<Marker> {
    let mut it = markers.iter().filter(|m| m.phase == phase);
    let m = *it
        .next()
        .ok_or_else(|| err("missing exact source marker"))?;
    if it.next().is_some() {
        return Err(err("duplicate source marker"));
    }
    Ok(m)
}
fn push_marker(out: &mut Vec<Expected>, markers: &[Marker], phase: Phase) -> R<()> {
    out.push(Expected::Marker(marker_of(markers, phase)?));
    Ok(())
}
fn expected(
    abi: &TypedResourceAbi<'_>,
    frame: &TypedFrame<'_>,
    kind: Kind,
    f: &plan::Frame<'_>,
) -> R<Vec<Expected>> {
    let mut out = Vec::new();
    if matches!(frame.abi(), TypedAbi::LoanTokens(_)) {
        push_marker(&mut out, &f.entry_markers, Phase::LoanStart)?;
    }
    push_marker(&mut out, &f.entry_markers, Phase::Enter)?;
    for &block in &f.emission_order {
        let b = f
            .blocks
            .get(block)
            .ok_or_else(|| err("source block absent"))?;
        if b.id != block
            || !b.emit
            || !std::ptr::eq(b.source_exit, &f.original.blocks[block].exit)
            || !std::ptr::eq(b.byte_exit, &f.byte.blocks[block].exit)
        {
            return Err(err("original source block/exit differs"));
        }
        for i in &b.instructions {
            if i.ordinal >= b.instructions.len()
                || !std::ptr::eq(i.source, &f.original.blocks[block].ops[i.ordinal])
                || !std::ptr::eq(i.byte, &f.byte.blocks[block].instructions[i.ordinal])
            {
                return Err(err("original source instruction differs"));
            }
            let call = matches!(i.operation, Operation::Call(_));
            if call {
                push_marker(&mut out, &i.markers, Phase::Call)?;
            }
            for recipe in recipes(abi, frame, kind, i)? {
                out.push(Expected::Call {
                    block,
                    op: Some(i.ordinal),
                    recipe,
                });
            }
            if call {
                if kind.loan_count().is_some() {
                    push_marker(&mut out, &i.markers, Phase::LoanEnd)?;
                }
                push_marker(&mut out, &i.markers, Phase::Resume)?;
            } else if matches!(
                i.operation,
                Operation::Move {
                    reclassify: true,
                    ..
                }
            ) {
                if kind.loan_count().is_some() {
                    return Err(err("Text retag outside Text profile"));
                }
                push_marker(&mut out, &i.markers, Phase::IntoBytes)?;
            } else {
                push_marker(&mut out, &i.markers, Phase::Local)?;
            }
        }
        match &b.exit {
            Terminator::FromUtf8 {
                source,
                ok_dest,
                err_dest,
                ..
            } => {
                if kind.loan_count().is_some() {
                    return Err(err("UTF8 outside Text profile"));
                }
                role(frame, *source)?;
                role(frame, *ok_dest)?;
                role(frame, *err_dest)?;
                let raw = source.machine.owner_type()?;
                let text = ok_dest.machine.owner_type()?;
                if raw.flavor != OwnerFlavor::Vector
                    || text.flavor != OwnerFlavor::Utf8Text
                    || raw.shape != text.shape
                    || err_dest.machine.owner_type()? != raw
                {
                    return Err(err("UTF8 original flavor/shape differs"));
                }
                push_marker(&mut out, &b.exit_markers, Phase::Utf8Validate)?;
                out.push(Expected::Call {
                    block,
                    op: None,
                    recipe: runtime_recipe(
                        abi,
                        frame,
                        P::Utf8Valid,
                        *source,
                        (None, 0),
                        When::Always,
                        Operand::Utf8 {
                            source: source.local,
                            ok: ok_dest.local,
                            err: err_dest.local,
                        },
                    )?,
                });
                push_marker(&mut out, &b.exit_markers, Phase::Utf8Ok)?;
                push_marker(&mut out, &b.exit_markers, Phase::Utf8Err)?;
            }
            Terminator::Close(_) => push_marker(&mut out, &b.exit_markers, Phase::Return)?,
            Terminator::Jump(_) | Terminator::Branch { .. } if b.exit_markers.is_empty() => {}
            _ => return Err(err("exit outside exact selected Text/loan profile")),
        }
    }
    Ok(out)
}
fn validate_frame<'a, 'g>(
    abi: &'a TypedResourceAbi<'g>,
    kind: Kind,
    f: &plan::Frame<'_>,
    raw: TypedRelocatable<'a, 'g>,
) -> R<FrameEmission<'a, 'g>> {
    let frame = abi
        .frame(f.id)
        .ok_or_else(|| err("original frame absent"))?;
    geometry(frame, f)?;
    if !std::ptr::eq(raw.frame, frame) || raw.bytes.is_empty() {
        return Err(err("fragment frame/text mismatch"));
    }
    let expected = expected(abi, frame, kind, f)?;
    let mut markers = raw.markers.iter();
    let mut calls = raw.calls.iter();
    let mut previous_end = 0;
    let mut relocations = Vec::new();
    let mut seen = BTreeSet::new();
    for event in expected {
        match event {
            Expected::Marker(site) => {
                let m = *markers.next().ok_or_else(|| err("actual marker absent"))?;
                let start = m
                    .start
                    .checked_sub(10)
                    .ok_or_else(|| err("marker immediate absent"))?;
                let mut exact = vec![0x48, 0xb8];
                exact.extend(u64::from(site.value).to_le_bytes());
                exact.extend([0x48, 0x89, 0x85]);
                exact.extend(frame.marker_slot().displacement().to_le_bytes());
                if site != m.site
                    || !seen.insert(site)
                    || start < previous_end
                    || m.end != m.start + 7
                    || raw.bytes.get(start..m.end) != Some(exact.as_slice())
                {
                    return Err(err("actual marker phase/address/value/order differs"));
                }
                previous_end = m.end;
            }
            Expected::Call { block, op, recipe } => {
                let c = *calls
                    .next()
                    .ok_or_else(|| err("actual source call absent"))?;
                if c.function != f.id
                    || c.block != block
                    || c.op != op
                    || c.target != recipe.target
                    || c.offset < previous_end
                    || c.next != c.offset + 5
                    || raw.bytes.get(c.offset..c.next) != Some(&[0xe8, 0, 0, 0, 0])
                {
                    return Err(err("actual E8 source/marker chronology differs"));
                }
                previous_end = c.next;
                relocations.push(Relocation {
                    call: c,
                    symbol: recipe.symbol,
                    when: recipe.when,
                    operand: recipe.operand,
                });
            }
        }
    }
    let original: BTreeSet<_> = frame
        .markers()
        .iter()
        .filter(|m| f.emission_order.contains(&(m.block as usize)))
        .copied()
        .collect();
    if calls.next().is_some() || markers.next().is_some() || seen != original {
        return Err(err("unbound call or marker, or original coverage differs"));
    }
    Ok(FrameEmission {
        frame,
        bytes: raw.bytes,
        relocations,
        markers: raw.markers,
    })
}
/// Whole selected graph; retain exact proof and original-global frame IDs.
/// No fallback to Vector or another profile, no dormant emitted helpers.
pub(super) fn emit_typed_text_loan<'a, 'g>(abi: &'a TypedResourceAbi<'g>) -> R<Emission<'a, 'g>> {
    let kind = Kind::of(abi)?;
    let source = plan::plan_typed_resource(abi)?;
    if !std::ptr::eq(source.abi, abi)
        || !std::ptr::eq(source.source, abi.verified_module())
        || source.frames.len() != abi.frames().len()
    {
        return Err(err("original graph/frame inventory differs"));
    }
    let root = abi.entry();
    let mut frames = Vec::new();
    let mut imports = BTreeMap::new();
    let mut code = 0usize;
    let mut sites = 0usize;
    let mut closure = BTreeSet::new();
    let mut pending = vec![root];
    while let Some(id) = pending.pop() {
        if !closure.insert(id) {
            continue;
        }
        let b = source
            .frames
            .get(id)
            .ok_or_else(|| err("reachable frame absent"))?;
        for i in b
            .blocks
            .iter()
            .filter(|b| b.emit)
            .flat_map(|b| &b.instructions)
        {
            if let Operation::Call(c) = &i.operation {
                pending.push(c.callee);
            }
        }
    }
    if closure.len() != source.frames.len() {
        return Err(err("dormant source helper outside whole selected graph"));
    }
    for id in std::iter::once(root).chain((0..source.frames.len()).filter(|&id| id != root)) {
        let f = &source.frames[id];
        let raw = emit_typed_text_loan_frame(abi, id)?;
        let frame = validate_frame(abi, kind, f, raw)?;
        code = code
            .checked_add(frame.bytes().len())
            .filter(|&n| n <= super::MAX_TEXT)
            .ok_or_else(|| err("whole graph text bound"))?;
        sites = sites
            .checked_add(frame.relocations().len())
            .filter(|&n| n <= 4096)
            .ok_or_else(|| err("whole graph call count bound"))?;
        for r in frame.relocations() {
            if let Symbol::Runtime(p) = r.symbol {
                let s = runtime_signature(p)?;
                if let Some((old, _)) = imports.insert(s.name, (p, s))
                    && old != p
                {
                    return Err(err("runtime symbol alias"));
                }
            }
        }
        frames.push(frame);
    }
    Ok(Emission {
        abi,
        kind,
        frames,
        runtime: imports.into_values().collect(),
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        prepare_composed_byte_graph, prepare_composed_text_append_layout,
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
    fn common(abi: &TypedResourceAbi<'_>, kind: Kind) {
        let e = emit_typed_text_loan(abi).unwrap();
        assert_eq!(e.kind(), kind);
        assert!(std::ptr::eq(e.abi(), abi));
        assert_eq!(e.entry(), abi.entry());
        assert_eq!(e.frames().len(), abi.frames().len());
        assert_eq!(e.frames()[0].id(), e.entry());
        assert_eq!(e.frame_name(e.entry()).unwrap(), "rable_main");
        let mut names = BTreeSet::new();
        for (p, sig) in e.runtime() {
            assert_eq!(*sig, runtime_signature(*p).unwrap());
            assert!(names.insert(sig.name));
        }
        for f in e.frames() {
            assert!(std::ptr::eq(f.frame(), abi.frame(f.id()).unwrap()));
            assert_eq!(f.signature(), abi.frame(f.id()).unwrap().abi());
            assert!(!f.markers().is_empty());
            for r in f.relocations() {
                assert_eq!(&f.bytes()[r.call.offset..r.call.next], &[0xe8, 0, 0, 0, 0]);
                if let Symbol::Runtime(p) = r.symbol {
                    assert!(names.contains(runtime_signature(p).unwrap().name));
                }
            }
        }
        assert!(e.frame_name(abi.frames().len()).is_err());
    }
    #[test]
    fn exact_text_and_append_whole_catalogs() {
        let p = proof(include_str!(
            "../../../../examples/closed-typed-sequence/text-status.rb"
        ));
        let g = prepare_composed_text_graph(&p).unwrap();
        let m = prepare_composed_text_machine_layout(&g).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Text(&m)).unwrap();
        common(&abi, Kind::Text);
        let e = emit_typed_text_loan(&abi).unwrap();
        assert!(
            e.runtime()
                .iter()
                .any(|(p, s)| *p == P::Utf8Valid && s.result == RuntimeResult::Bool)
        );
        assert!(!e.runtime().iter().any(|(p, _)| *p == P::Append));
        let p = proof(include_str!("../../tests/fixtures/o0_typed_append.rb"));
        let g = prepare_composed_text_graph(&p).unwrap();
        let m = prepare_composed_text_append_layout(&g).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::TextAppend(&m)).unwrap();
        common(&abi, Kind::TextAppend);
        let e = emit_typed_text_loan(&abi).unwrap();
        assert!(
            e.runtime()
                .iter()
                .any(|(p, s)| *p == P::Append && s.args.len() == 4)
        );
        assert!(
            e.frames()
                .iter()
                .flat_map(|f| f.relocations())
                .any(
                    |r| matches!(r.operand, Operand::Append { max_bytes: 64, .. })
                        && r.when == When::AppendFits
                )
        );
        let f = plan::plan_typed_resource(&abi).unwrap();
        let id = abi.entry();
        let original = &f.frames[id];
        let mut raw = emit_typed_text_loan_frame(&abi, id).unwrap();
        let capture = raw
            .calls
            .iter_mut()
            .find(|c| matches!(c.target, Target::Append { .. }))
            .unwrap();
        if let Target::Append { dest, source, .. } = &mut capture.target {
            std::mem::swap(dest, source);
        }
        assert!(validate_frame(&abi, Kind::TextAppend, original, raw).is_err());
        let mut raw = emit_typed_text_loan_frame(&abi, id).unwrap();
        let m = raw.markers[0];
        raw.bytes[m.start - 8] ^= 1;
        assert!(validate_frame(&abi, Kind::TextAppend, original, raw).is_err());
    }
    #[test]
    fn exact_single_and_pair_loan_hidden_tokens_and_order() {
        let p = proof(include_str!(
            "../../../../examples/closed-typed-sequence/scoped-loan-status.rb"
        ));
        let g = prepare_scoped_loan_byte_graph(&p).unwrap();
        let m = prepare_scoped_loan_machine_layout(&g).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Loan(&m)).unwrap();
        common(&abi, Kind::SingleLoan);
        let p = proof(include_str!("../../tests/fixtures/o0_typed_pair.rb"));
        let g = prepare_scoped_loan_byte_graph(&p).unwrap();
        let m = prepare_scoped_pair_machine_layout(&g).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Pair(&m)).unwrap();
        common(&abi, Kind::PairLoan);
        let e = emit_typed_text_loan(&abi).unwrap();
        assert!(
            e.frames()
                .iter()
                .any(|f| matches!(f.signature(),TypedAbi::LoanTokens(p) if p.len()==2))
        );
        assert!(e.frames().iter().flat_map(|f|f.relocations()).any(|r|matches!(r.call.target,Target::LoanCall{bindings,..} if bindings.iter().flatten().count()==2)));
        let f = plan::plan_typed_resource(&abi).unwrap();
        let id = abi.entry();
        let mut raw = emit_typed_text_loan_frame(&abi, id).unwrap();
        let call = raw
            .calls
            .iter_mut()
            .find(|c| matches!(c.target, Target::LoanCall { .. }))
            .unwrap();
        if let Target::LoanCall { bindings, .. } = &mut call.target {
            bindings.swap(0, 1);
        }
        assert!(validate_frame(&abi, Kind::PairLoan, &f.frames[id], raw).is_err());
        let mut raw = emit_typed_text_loan_frame(&abi, id).unwrap();
        raw.markers.swap(0, 1);
        assert!(validate_frame(&abi, Kind::PairLoan, &f.frames[id], raw).is_err());
    }
    #[test]
    fn no_vector_or_mutation_runtime_fallback() {
        let p = proof(include_str!(
            "../../../../examples/closed-typed-sequence/fresh-owner.rb"
        ));
        let g = prepare_composed_byte_graph(&p).unwrap();
        let m = prepare_composed_typed_machine_layout(&g).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Vector(&m)).unwrap();
        assert!(emit_typed_text_loan(&abi).is_err());
        assert!(runtime_signature(P::Write).is_err());
        assert!(runtime_signature(P::TruncateTail).is_err());
    }
}

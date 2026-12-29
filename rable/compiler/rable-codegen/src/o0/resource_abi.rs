//! Source-only private O0 ABI for the already proven bounded Vec<u8> graph.
//! No new runtime or observer, no indirect addresses, no executable admission.
//! Existing observer role words are contiguous in increasing address order;
//! reverse their physical RBP slot order while retaining exact source IDs.
//! Its exact resource epilogue requires ADD RSP,frame_bytes before MOV/POP/RET.
#[cfg(test)]
use super::abi::ScalarWord;
use super::asm::{FrameLayout, StackSlot};
use rable_logic::{ClosedResourcePrimitive as P, PreparedBoundedResourceGraph};
use rable_mir::{resource_execution as ex, resource_program as rp};
use rable_semantics::{
    ResourceFixtureArgument, ResourceFixturePrimitive, ResourceFixtureRole, ResourceGraphResult,
    ResourceGraphReturnOrigin, ResourceGraphTarget,
};
use std::collections::{BTreeMap, BTreeSet};

const CAPACITY: u64 = 64;
const STAGE_WORDS: usize = 2;
const SCRATCH_WORDS: usize = 1;

fn err(reason: &str) -> String {
    format!("private resource O0 ABI: {reason}")
}

#[cfg(test)]
fn scalar(ty: rp::ScalarType) -> ScalarWord {
    match ty {
        rp::ScalarType::U8 => ScalarWord::U8,
        rp::ScalarType::U64 => ScalarWord::U64,
        rp::ScalarType::Bool => ScalarWord::Bool,
    }
}

/// Raw tokens observed from the exact runtime. This constructor validates
/// representation only; it confers no proof of allocation or token liveness.
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ObservedToken(u64);
#[cfg(test)]
impl ObservedToken {
    pub(super) fn observe(raw: u64) -> Result<Self, String> {
        if raw == 0 || raw > i64::MAX as u64 {
            return Err(err("token is not positive signed runtime handle"));
        }
        Ok(Self(raw))
    }
    pub(super) fn raw(self) -> u64 {
        self.0
    }
    pub(super) fn require_same(self, raw: u64) -> Result<(), String> {
        if Self::observe(raw)? != self {
            return Err(err("token identity changed"));
        }
        Ok(())
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum PrimitiveOutcome {
    Owner(ObservedToken),
    Capacity(u64),
    Length(u64),
    Byte(u8),
    Success(bool),
    Unit,
}

/// Existing compiler-owned runtime catalog. No library names supplied by a
/// caller, and no new ABI such as write, bulk, file, typed-tail or heap-map.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PrimitiveAbi {
    semantic: P,
}
impl PrimitiveAbi {
    pub(super) fn new(semantic: P) -> Self {
        Self { semantic }
    }
    pub(super) fn semantic(self) -> P {
        self.semantic
    }
    pub(super) fn signature(self) -> (&'static str, usize) {
        crate::buffer_link::FUNCTIONS[match self.semantic {
            P::NewEmpty => 0,
            P::Grow => 1,
            P::Push => 2,
            P::Read => 3,
            P::Len => 5,
            P::Capacity => 6,
            P::Release => 7,
        }]
    }
    pub(super) fn observer_target(self) -> ResourceFixturePrimitive {
        match self.semantic {
            P::NewEmpty => ResourceFixturePrimitive::New,
            P::Capacity => ResourceFixturePrimitive::Cap,
            P::Grow => ResourceFixturePrimitive::Grow,
            P::Push => ResourceFixturePrimitive::Push,
            P::Len => ResourceFixturePrimitive::Len,
            P::Read => ResourceFixturePrimitive::Read,
            P::Release => ResourceFixturePrimitive::Release,
        }
    }
    /// Validate only machine representation of the exact source operands.
    /// Bounds against initialized length and ownership/liveness must still
    /// be proved by the sealed graph and observed by the existing model.
    #[cfg(test)]
    pub(super) fn observe_args(self, args: &[u64]) -> Result<(), String> {
        if args.len() != self.signature().1 {
            return Err(err("primitive argument count differs"));
        }
        if self.semantic == P::NewEmpty {
            if args != [0] {
                return Err(err("creation must be empty, no positive allocation"));
            }
            return Ok(());
        }
        ObservedToken::observe(args[0])?;
        match self.semantic {
            P::Grow if !(1..=CAPACITY).contains(&args[1]) => {
                Err(err("growth request outside bounded positive capacity"))
            }
            P::Push if args[1] > 255 => Err(err("noncanonical byte argument")),
            P::Read if args[1] >= CAPACITY => Err(err("index outside bounded profile")),
            _ => Ok(()),
        }
    }
    /// Grow denial -7 and Push full -4 are the only recoverable primitive
    /// failures. Unexpected statuses trap, not silently convert to false
    /// or fabricate an owner; actual model still verifies changes.
    #[cfg(test)]
    pub(super) fn observe_result(self, raw: u64) -> Result<PrimitiveOutcome, String> {
        let outcome = match self.semantic {
            P::NewEmpty => PrimitiveOutcome::Owner(ObservedToken::observe(raw)?),
            P::Capacity if raw <= CAPACITY => PrimitiveOutcome::Capacity(raw),
            P::Len if raw <= CAPACITY => PrimitiveOutcome::Length(raw),
            P::Read if raw <= 255 => PrimitiveOutcome::Byte(raw as u8),
            P::Grow if raw == 0 => PrimitiveOutcome::Success(true),
            P::Grow if raw == (-7i64) as u64 => PrimitiveOutcome::Success(false),
            P::Push if raw == 0 => PrimitiveOutcome::Success(true),
            P::Push if raw == (-4i64) as u64 => PrimitiveOutcome::Success(false),
            P::Release if raw == 0 => PrimitiveOutcome::Unit,
            _ => return Err(err("unexpected runtime result, requires closed failure")),
        };
        Ok(outcome)
    }
}

fn slot_id(slot: ex::FrameSlot) -> usize {
    match slot {
        ex::FrameSlot::Scalar { slot, .. } => slot.index(),
        ex::FrameSlot::Owner { slot, .. } => slot.index(),
        ex::FrameSlot::Shared(slot) => slot.index(),
        ex::FrameSlot::Exclusive(slot) => slot.index(),
    }
}
fn role(slot: ex::FrameSlot) -> ResourceFixtureRole {
    match slot {
        ex::FrameSlot::Scalar {
            ty: rp::ScalarType::U8,
            ..
        } => ResourceFixtureRole::U8,
        ex::FrameSlot::Scalar {
            ty: rp::ScalarType::U64,
            ..
        } => ResourceFixtureRole::U64,
        ex::FrameSlot::Scalar {
            ty: rp::ScalarType::Bool,
            ..
        } => ResourceFixtureRole::Bool,
        ex::FrameSlot::Owner { .. } => ResourceFixtureRole::Owner,
        ex::FrameSlot::Shared(_) => ResourceFixtureRole::Shared,
        ex::FrameSlot::Exclusive(_) => ResourceFixtureRole::Exclusive,
    }
}
fn param_id(param: ex::Parameter) -> usize {
    match param {
        ex::Parameter::Scalar { slot, .. } => slot.index(),
        ex::Parameter::Take(slot) => slot.index(),
        ex::Parameter::Share(slot) => slot.index(),
        ex::Parameter::Mut(slot) => slot.index(),
    }
}
fn read_id(access: ex::ReadAccess) -> usize {
    match access {
        ex::ReadAccess::Owned(slot) => slot.index(),
        ex::ReadAccess::Shared(slot) => slot.index(),
        ex::ReadAccess::Exclusive(slot) => slot.index(),
    }
}
fn write_id(access: ex::WriteAccess) -> usize {
    match access {
        ex::WriteAccess::Owned(slot) => slot.index(),
        ex::WriteAccess::Exclusive(slot) => slot.index(),
    }
}
fn loan_id(loan: ex::LoanSlot) -> usize {
    match loan {
        ex::LoanSlot::Shared(slot) => slot.index(),
        ex::LoanSlot::Exclusive(slot) => slot.index(),
    }
}
fn scalar_argument(value: ex::ScalarOperand) -> ResourceFixtureArgument {
    match value {
        ex::ScalarOperand::Slot(s) => ResourceFixtureArgument::ScalarSlot(s.index() as u16),
        ex::ScalarOperand::U8(v) => ResourceFixtureArgument::ScalarLiteral(u64::from(v)),
        ex::ScalarOperand::U64(v) => ResourceFixtureArgument::ScalarLiteral(v),
        ex::ScalarOperand::Bool(v) => ResourceFixtureArgument::ScalarLiteral(u64::from(v)),
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct RoleSlot {
    pub(super) source: ex::FrameSlot,
    pub(super) slot: StackSlot,
}
impl RoleSlot {
    pub(super) fn observer_role(self) -> ResourceFixtureRole {
        role(self.source)
    }
    #[cfg(test)]
    pub(super) fn observe_scalar(self, raw: u64) -> Result<u64, String> {
        let ex::FrameSlot::Scalar { ty, .. } = self.source else {
            return Err(err("owner/loan word used as scalar"));
        };
        if !scalar(ty).canonical(raw) {
            return Err(err("noncanonical resource scalar word"));
        }
        Ok(raw)
    }
    #[cfg(test)]
    pub(super) fn observe_handle(self, raw: u64) -> Result<ObservedToken, String> {
        if matches!(self.source, ex::FrameSlot::Scalar { .. }) {
            return Err(err("scalar used as owner/loan"));
        }
        ObservedToken::observe(raw)
    }
    #[cfg(test)]
    pub(super) fn vacant(self, raw: u64) -> Result<(), String> {
        if matches!(self.source, ex::FrameSlot::Scalar { .. }) || raw != 0 {
            return Err(err("nonvacant owner/loan role"));
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Formal {
    pub(super) position: usize,
    pub(super) source: ex::Parameter,
    pub(super) received: RoleSlot,
    /// Exact saved ingress token for Take return-origin checks. This is a
    /// private identity witness, never an owning role or a callable address.
    pub(super) original_take: Option<StackSlot>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ClosePlan {
    pub(super) block: usize,
    pub(super) result: ex::ReturnValue,
    pub(super) returned: Option<usize>,
}

#[derive(Debug)]
pub(super) struct ResourceFrame<'g> {
    source: &'g ex::FramePlan,
    schedule: &'g [usize],
    id: usize,
    layout: FrameLayout,
    roles: Vec<RoleSlot>,
    formals: Vec<Formal>,
    closes: Vec<ClosePlan>,
    return_owner: Option<u16>,
    return_origin: Option<ResourceGraphReturnOrigin>,
    result: ResourceGraphResult,
    role_offset: u32,
}
impl<'g> ResourceFrame<'g> {
    fn new(id: usize, source: &'g ex::FramePlan, schedule: &'g [usize]) -> Result<Self, String> {
        if source.slots.is_empty()
            || source.slots.len() > 256
            || source.params.len() > 2
            || schedule.first() != Some(&source.entry)
        {
            return Err(err("frame outside existing observer bounds"));
        }
        let take_count = source
            .params
            .iter()
            .filter(|p| matches!(p, ex::Parameter::Take(_)))
            .count();
        let private_words = STAGE_WORDS + SCRATCH_WORDS + take_count;
        let count = private_words
            .checked_add(source.slots.len())
            .filter(|&n| n <= 256)
            .ok_or_else(|| err("combined O0 frame exceeds slot budget"))?;
        let layout =
            FrameLayout::new(count).map_err(|why| format!("O0 resource frame: {why:?}"))?;
        if layout.slot_count() != count
            || layout.frame_bytes() as usize != count.div_ceil(2) * 16
            || layout.frame_bytes() > 4096
            || layout.frame_bytes() == 0
        {
            return Err(err("observer frame extent mismatch"));
        }
        let role_offset = layout
            .frame_bytes()
            .checked_sub((count * 8) as u32)
            .ok_or_else(|| err("observer role base underflow"))?;
        let mut roles = Vec::new();
        for (i, &source_role) in source.slots.iter().enumerate() {
            if slot_id(source_role) != i {
                return Err(err("source role IDs not canonical"));
            }
            // Source local i maps to ascending address within the role bank.
            let slot = layout
                .slot(count - 1 - i)
                .map_err(|why| format!("O0 resource role: {why:?}"))?;
            let expected = -(layout.frame_bytes() as i32) + role_offset as i32 + (i * 8) as i32;
            if slot.displacement() != expected {
                return Err(err("observer role offset differs from assembler"));
            }
            roles.push(RoleSlot {
                source: source_role,
                slot,
            });
        }
        let mut formals = Vec::new();
        let mut taken = 0;
        for (position, &parameter) in source.params.iter().enumerate() {
            let received = *roles
                .get(param_id(parameter))
                .ok_or_else(|| err("formal role absent"))?;
            let expected = match parameter {
                ex::Parameter::Scalar {
                    ty: rp::ScalarType::U8,
                    ..
                } => ResourceFixtureRole::U8,
                ex::Parameter::Scalar {
                    ty: rp::ScalarType::U64,
                    ..
                } => ResourceFixtureRole::U64,
                ex::Parameter::Scalar {
                    ty: rp::ScalarType::Bool,
                    ..
                } => ResourceFixtureRole::Bool,
                ex::Parameter::Take(_) => ResourceFixtureRole::Owner,
                ex::Parameter::Share(_) => ResourceFixtureRole::Shared,
                ex::Parameter::Mut(_) => ResourceFixtureRole::Exclusive,
            };
            if received.observer_role() != expected {
                return Err(err("formal role kind differs"));
            }
            let original_take = if matches!(parameter, ex::Parameter::Take(_)) {
                let slot = layout
                    .slot(STAGE_WORDS + SCRATCH_WORDS + taken)
                    .map_err(|why| format!("O0 take witness: {why:?}"))?;
                taken += 1;
                Some(slot)
            } else {
                None
            };
            formals.push(Formal {
                position,
                source: parameter,
                received,
                original_take,
            });
        }
        let loan_formals: BTreeSet<_> = source
            .params
            .iter()
            .filter_map(|p| match p {
                ex::Parameter::Share(s) => Some(s.index()),
                ex::Parameter::Mut(s) => Some(s.index()),
                _ => None,
            })
            .collect();
        let mut closes = Vec::new();
        let mut return_owner = None;
        for &block in schedule {
            let item = source
                .blocks
                .get(block)
                .ok_or_else(|| err("scheduled block absent"))?;
            if let ex::Exit::Close(close) = &item.exit {
                let loan_set: BTreeSet<_> = close.loans.iter().copied().map(loan_id).collect();
                if loan_set != loan_formals || loan_set.len() != close.loans.len() {
                    return Err(err("closing loans differ from exact formal roles"));
                }
                let returned = match close.result {
                    ex::ReturnValue::Owner { owner, identity }
                        if source.result == rp::ResultMode::Owner
                            && source.return_identity == Some(identity) =>
                    {
                        if return_owner
                            .replace(owner.index() as u16)
                            .is_some_and(|p| p != owner.index() as u16)
                        {
                            return Err(err("observer requires one actual returned owner role"));
                        }
                        Some(owner.index())
                    }
                    ex::ReturnValue::Unit if source.result == rp::ResultMode::Unit => None,
                    ex::ReturnValue::Scalar(_)
                        if matches!(source.result, rp::ResultMode::Scalar(_)) =>
                    {
                        None
                    }
                    _ => return Err(err("close source result mismatch")),
                };
                closes.push(ClosePlan {
                    block,
                    result: close.result,
                    returned,
                });
            }
        }
        if closes.is_empty() || (source.result == rp::ResultMode::Owner) != return_owner.is_some() {
            return Err(err("missing exact close role"));
        }
        let result = match source.result {
            rp::ResultMode::Unit => ResourceGraphResult::Unit,
            rp::ResultMode::Scalar(rp::ScalarType::U8) => {
                ResourceGraphResult::Scalar(ResourceFixtureRole::U8)
            }
            rp::ResultMode::Scalar(rp::ScalarType::U64) => {
                ResourceGraphResult::Scalar(ResourceFixtureRole::U64)
            }
            rp::ResultMode::Scalar(rp::ScalarType::Bool) => {
                ResourceGraphResult::Scalar(ResourceFixtureRole::Bool)
            }
            rp::ResultMode::Owner => ResourceGraphResult::Owner,
        };
        let return_origin = match source.return_identity {
            Some(ex::ReturnIdentity::Fresh) => Some(ResourceGraphReturnOrigin::Fresh),
            Some(ex::ReturnIdentity::TransferParam(s)) => {
                Some(ResourceGraphReturnOrigin::TransferParam(s.index() as u16))
            }
            None => None,
        };
        Ok(Self {
            source,
            schedule,
            id,
            layout,
            roles,
            formals,
            closes,
            return_owner,
            return_origin,
            result,
            role_offset,
        })
    }
    pub(super) fn source(&self) -> &'g ex::FramePlan {
        self.source
    }
    pub(super) fn schedule(&self) -> &'g [usize] {
        self.schedule
    }
    pub(super) fn id(&self) -> usize {
        self.id
    }
    pub(super) fn layout(&self) -> FrameLayout {
        self.layout
    }
    pub(super) fn role_offset(&self) -> u32 {
        self.role_offset
    }
    pub(super) fn roles(&self) -> &[RoleSlot] {
        &self.roles
    }
    pub(super) fn role(&self, id: usize) -> Result<RoleSlot, String> {
        self.roles
            .get(id)
            .copied()
            .ok_or_else(|| err("role absent"))
    }
    pub(super) fn formals(&self) -> &[Formal] {
        &self.formals
    }
    pub(super) fn closes(&self) -> &[ClosePlan] {
        &self.closes
    }
    pub(super) fn return_owner(&self) -> Option<u16> {
        self.return_owner
    }
    pub(super) fn return_origin(&self) -> Option<ResourceGraphReturnOrigin> {
        self.return_origin
    }
    pub(super) fn result(&self) -> ResourceGraphResult {
        self.result
    }
    pub(super) fn stage(&self, position: usize) -> Result<StackSlot, String> {
        if position >= STAGE_WORDS {
            return Err(err("stage position outside private bank"));
        }
        self.layout
            .slot(position)
            .map_err(|why| format!("O0 resource stage: {why:?}"))
    }
    pub(super) fn scratch(&self) -> Result<StackSlot, String> {
        self.layout
            .slot(STAGE_WORDS)
            .map_err(|why| format!("O0 resource scratch: {why:?}"))
    }
    /// Existing role words must actually have all been cleared before the
    /// normal epilogue, including the returned owner's in-flight slot and
    /// all borrowed formal slots. Scalar words are not owning authorities.
    #[cfg(test)]
    pub(super) fn observe_close_vacancy(&self, physical_words: &[u64]) -> Result<(), String> {
        if physical_words.len() != self.roles.len() {
            return Err(err("close role count differs"));
        }
        for (&slot, &word) in self.roles.iter().zip(physical_words) {
            if !matches!(slot.source, ex::FrameSlot::Scalar { .. }) {
                slot.vacant(word)?;
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Phase {
    Always,
    /// Exactly after the actual Cap observation, and only if target > cap.
    GrowIfNeeded,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PrimitiveSite {
    pub(super) abi: PrimitiveAbi,
    pub(super) owner: usize,
    pub(super) operand: Option<ex::ScalarOperand>,
    pub(super) phase: Phase,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Binding {
    pub(super) source: ex::CallBinding,
    pub(super) argument: ResourceFixtureArgument,
    pub(super) position: usize,
    pub(super) staged: StackSlot,
    pub(super) formal: Formal,
}
#[cfg(test)]
impl Binding {
    /// Observe the caller role immediately before argument collection and
    /// after any required Take clear, then actual staged/register/ingress
    /// words. Caller destination updates occur only after the call returns.
    pub(super) fn observe(
        self,
        before: u64,
        at_call: u64,
        staged: u64,
        wire: u64,
        received: u64,
    ) -> Result<(), String> {
        if staged != wire || wire != received || staged != before {
            return Err(err("actual call transport word differs"));
        }
        match self.source {
            ex::CallBinding::Copy { .. } => {
                self.formal.received.observe_scalar(staged)?;
                if let ResourceFixtureArgument::ScalarLiteral(expected) = self.argument
                    && expected != staged
                {
                    return Err(err("actual literal differs"));
                }
                if at_call != before {
                    return Err(err("copied scalar caller source changed before call"));
                }
            }
            ex::CallBinding::Take { .. } => {
                let token = self.formal.received.observe_handle(staged)?;
                token.require_same(received)?;
                if at_call != 0 {
                    return Err(err("taken caller role not cleared"));
                }
            }
            ex::CallBinding::Share { .. } | ex::CallBinding::Mut { .. } => {
                let token = self.formal.received.observe_handle(staged)?;
                token.require_same(at_call)?;
                token.require_same(received)?;
            }
        }
        Ok(())
    }
}

#[derive(Debug)]
pub(super) struct UserSite<'g> {
    pub(super) source: &'g ex::Call,
    pub(super) bindings: Vec<Binding>,
    pub(super) destination: Option<RoleSlot>,
}
#[cfg(test)]
impl UserSite<'_> {
    pub(super) fn observe_result(
        &self,
        rax: u64,
        dest_before: Option<u64>,
        dest_after: Option<u64>,
        taken: &[(usize, u64)],
        other_observed_tokens: &[u64],
    ) -> Result<(), String> {
        match self.source.result {
            ex::CallResult::Unit => {
                if rax != 0 || dest_before.is_some() || dest_after.is_some() {
                    return Err(err("unit result not exact zero/no store"));
                }
            }
            ex::CallResult::Scalar(_) => {
                let role = self.destination.ok_or_else(|| err("missing scalar dest"))?;
                role.observe_scalar(rax)?;
                if dest_after != Some(rax) {
                    return Err(err("scalar return store differs"));
                }
            }
            ex::CallResult::Owner { identity, .. } => {
                let role = self.destination.ok_or_else(|| err("missing owner dest"))?;
                let before = dest_before.ok_or_else(|| err("missing pre-result owner vacancy"))?;
                role.vacant(before)?;
                let token = role.observe_handle(rax)?;
                token
                    .require_same(dest_after.ok_or_else(|| err("missing returned owner store"))?)?;
                match identity {
                    ex::CallIdentity::Transferred { actual, .. } => {
                        let mut matching = taken.iter().filter(|(id, _)| *id == actual.index());
                        let (_, old) = matching
                            .next()
                            .ok_or_else(|| err("missing exact taken token"))?;
                        if matching.next().is_some() {
                            return Err(err("duplicate taken token witness"));
                        }
                        token.require_same(*old)?;
                    }
                    ex::CallIdentity::Fresh => {
                        // This is a conservative distinctness check, not an
                        // allocation observation. The unchanged observer
                        // independently verifies actual activation freshness.
                        if taken.iter().any(|(_, v)| *v == rax)
                            || other_observed_tokens.contains(&rax)
                        {
                            return Err(err("fresh result aliases previously observed owner"));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

#[derive(Debug)]
pub(super) enum SiteKind<'g> {
    Primitive(PrimitiveSite),
    User(UserSite<'g>),
}
#[derive(Debug)]
pub(super) struct Site<'g> {
    pub(super) function: usize,
    pub(super) block: usize,
    pub(super) instruction: usize,
    pub(super) source: &'g ex::Instruction,
    pub(super) kind: SiteKind<'g>,
}
impl Site<'_> {
    pub(super) fn observer_target(&self) -> ResourceGraphTarget {
        match &self.kind {
            SiteKind::Primitive(p) => ResourceGraphTarget::Primitive(p.abi.observer_target()),
            SiteKind::User(u) => ResourceGraphTarget::Function(u.source.callee as u16),
        }
    }
}

/// No runtime call or relocation. The existing observer checks actual role
/// writes and transfer coverage at boundaries; this helper checks exact
/// locally observed words without inventing allocation authority.
#[derive(Clone, Copy, Debug)]
pub(super) struct MoveSite<'g> {
    pub(super) function: usize,
    pub(super) block: usize,
    pub(super) instruction: usize,
    pub(super) source: &'g ex::Instruction,
    pub(super) from: RoleSlot,
    pub(super) to: RoleSlot,
}
#[cfg(test)]
impl MoveSite<'_> {
    pub(super) fn observe(
        self,
        source_before: u64,
        source_after: u64,
        dest_before: u64,
        dest_after: u64,
    ) -> Result<(), String> {
        let token = self.from.observe_handle(source_before)?;
        self.from.vacant(source_after)?;
        self.to.vacant(dest_before)?;
        token.require_same(dest_after)
    }
}

fn user_site<'g>(
    call: &'g ex::Call,
    caller: &ResourceFrame<'g>,
    callee: &ResourceFrame<'g>,
) -> Result<UserSite<'g>, String> {
    if call.callee != callee.id || call.bindings.len() != callee.formals.len() {
        return Err(err("call exact callee identity or arity differs"));
    }
    let mut bindings = Vec::new();
    for (&binding, &formal) in call.bindings.iter().zip(&callee.formals) {
        let argument = match (binding, formal.source) {
            (
                ex::CallBinding::Copy { actual, formal: a },
                ex::Parameter::Scalar { slot: b, ty },
            ) if a == b => {
                if let ex::ScalarOperand::Slot(slot) = actual {
                    if !matches!(caller.role(slot.index())?.source,ex::FrameSlot::Scalar{ty:source,..} if source==ty)
                    {
                        return Err(err("copied caller scalar kind differs"));
                    }
                } else {
                    let actual_type = match actual {
                        ex::ScalarOperand::U8(_) => rp::ScalarType::U8,
                        ex::ScalarOperand::U64(_) => rp::ScalarType::U64,
                        ex::ScalarOperand::Bool(_) => rp::ScalarType::Bool,
                        ex::ScalarOperand::Slot(_) => unreachable!(),
                    };
                    if actual_type != ty {
                        return Err(err("literal formal kind differs"));
                    }
                }
                scalar_argument(actual)
            }
            (ex::CallBinding::Take { actual, formal: a }, ex::Parameter::Take(b)) if a == b => {
                if !matches!(
                    caller.role(actual.index())?.source,
                    ex::FrameSlot::Owner { .. }
                ) {
                    return Err(err("Take actual not owner"));
                }
                ResourceFixtureArgument::Take(actual.index() as u16)
            }
            (ex::CallBinding::Share { actual, formal: a }, ex::Parameter::Share(b)) if a == b => {
                if !matches!(
                    caller.role(actual.index())?.source,
                    ex::FrameSlot::Owner { .. }
                ) {
                    return Err(err("Share actual not owner"));
                }
                ResourceFixtureArgument::Share(actual.index() as u16)
            }
            (ex::CallBinding::Mut { actual, formal: a }, ex::Parameter::Mut(b)) if a == b => {
                if !matches!(
                    caller.role(actual.index())?.source,
                    ex::FrameSlot::Owner { mutable: true, .. }
                ) {
                    return Err(err("Mut actual not exclusive mutable owner"));
                }
                ResourceFixtureArgument::Mut(actual.index() as u16)
            }
            _ => return Err(err("actual/formal source roles differ")),
        };
        bindings.push(Binding {
            source: binding,
            argument,
            position: formal.position,
            staged: caller.stage(formal.position)?,
            formal,
        });
    }
    let destination = match (call.result, callee.source.result) {
        (ex::CallResult::Unit, rp::ResultMode::Unit) => None,
        (ex::CallResult::Scalar(dest), rp::ResultMode::Scalar(ty)) => {
            let role = caller.role(dest.index())?;
            if !matches!(role.source,ex::FrameSlot::Scalar{ty:t,..} if t==ty) {
                return Err(err("scalar destination kind differs"));
            }
            Some(role)
        }
        (ex::CallResult::Owner { dest, identity }, rp::ResultMode::Owner) => {
            let role = caller.role(dest.index())?;
            if !matches!(role.source, ex::FrameSlot::Owner { .. }) {
                return Err(err("owner result dest not owning role"));
            }
            match (identity, callee.source.return_identity) {
                (ex::CallIdentity::Fresh, Some(ex::ReturnIdentity::Fresh)) => (),
                (
                    ex::CallIdentity::Transferred { formal, actual },
                    Some(ex::ReturnIdentity::TransferParam(param)),
                ) if formal == param
                    && call
                        .bindings
                        .contains(&ex::CallBinding::Take { actual, formal }) => {}
                _ => return Err(err("call result origin differs from sealed callee")),
            }
            Some(role)
        }
        _ => return Err(err("call source result mode mismatch")),
    };
    Ok(UserSite {
        source: call,
        bindings,
        destination,
    })
}

#[derive(Debug)]
pub(super) struct ResourceAbi<'g, 'prepared, 'proof> {
    graph: &'g PreparedBoundedResourceGraph<'prepared, 'proof>,
    frames: BTreeMap<usize, ResourceFrame<'g>>,
    sites: Vec<Site<'g>>,
    transfers: Vec<MoveSite<'g>>,
    primitives: BTreeSet<P>,
}
impl<'g, 'prepared, 'proof> ResourceAbi<'g, 'prepared, 'proof> {
    pub(super) fn new(
        graph: &'g PreparedBoundedResourceGraph<'prepared, 'proof>,
    ) -> Result<Self, String> {
        let prepared = graph.prepared_plan();
        let plan = prepared.verified_plan().plan();
        if prepared.capacity_limit() != CAPACITY
            || prepared.owner_limit() != 4
            || graph.entry_bound().positive_reserve_sites > 3
            || graph.entry_bound().call_depth > 8
            || graph.reachable_functions().windows(2).any(|p| p[0] >= p[1])
        {
            return Err(err("sealed graph outside unchanged observer profile"));
        }
        let mut frames = BTreeMap::new();
        for &id in graph.reachable_functions() {
            let source = plan
                .frames()
                .get(id)
                .ok_or_else(|| err("sealed graph frame absent"))?;
            let schedule = prepared
                .frame_schedule(id)
                .ok_or_else(|| err("sealed graph schedule absent"))?;
            if graph.frame_bound(id).is_none() {
                return Err(err("missing sealed frame bound"));
            }
            frames.insert(id, ResourceFrame::new(id, source, schedule)?);
        }
        let root = frames
            .get(&graph.entry())
            .ok_or_else(|| err("missing exact root frame"))?;
        if root.result != ResourceGraphResult::Scalar(ResourceFixtureRole::U8)
            || !root.formals.is_empty()
        {
            return Err(err("entry outside unchanged observer"));
        }
        let mut sites = Vec::new();
        let mut transfers = Vec::new();
        let mut primitives = BTreeSet::new();
        for (&function, frame) in &frames {
            for &block in frame.schedule {
                for (instruction, source) in
                    frame.source.blocks[block].instructions.iter().enumerate()
                {
                    let mut primitive = |semantic, owner, operand, phase| -> Result<(), String> {
                        if !prepared.required_primitives().contains(&semantic) {
                            return Err(err("primitive not in sealed semantic need set"));
                        }
                        frame.role(owner)?;
                        primitives.insert(semantic);
                        sites.push(Site {
                            function,
                            block,
                            instruction,
                            source,
                            kind: SiteKind::Primitive(PrimitiveSite {
                                abi: PrimitiveAbi::new(semantic),
                                owner,
                                operand,
                                phase,
                            }),
                        });
                        Ok(())
                    };
                    match *source {
                        ex::Instruction::Create { dest } => primitive(
                            P::NewEmpty,
                            dest.index(),
                            Some(ex::ScalarOperand::U64(0)),
                            Phase::Always,
                        )?,
                        ex::Instruction::ReserveTo {
                            owner, capacity, ..
                        } => {
                            primitive(P::Capacity, write_id(owner), None, Phase::Always)?;
                            if capacity != ex::ScalarOperand::U64(0) {
                                primitive(
                                    P::Grow,
                                    write_id(owner),
                                    Some(capacity),
                                    Phase::GrowIfNeeded,
                                )?;
                            }
                        }
                        ex::Instruction::Push { owner, byte, .. } => {
                            primitive(P::Push, write_id(owner), Some(byte), Phase::Always)?
                        }
                        ex::Instruction::Len { owner, .. } => {
                            primitive(P::Len, read_id(owner), None, Phase::Always)?
                        }
                        ex::Instruction::At { owner, index, .. } => {
                            primitive(P::Read, read_id(owner), Some(index), Phase::Always)?
                        }
                        ex::Instruction::Retire { owner } => {
                            primitive(P::Release, owner.index(), None, Phase::Always)?
                        }
                        ex::Instruction::Call(ref call) => {
                            let callee = frames
                                .get(&call.callee)
                                .ok_or_else(|| err("call outside sealed closure"))?;
                            sites.push(Site {
                                function,
                                block,
                                instruction,
                                source,
                                kind: SiteKind::User(user_site(call, frame, callee)?),
                            });
                        }
                        ex::Instruction::Transfer {
                            source: from,
                            dest: to,
                        } => {
                            transfers.push(MoveSite {
                                function,
                                block,
                                instruction,
                                source,
                                from: frame.role(from.index())?,
                                to: frame.role(to.index())?,
                            });
                        }
                        ex::Instruction::Copy { .. }
                        | ex::Instruction::Binary { .. }
                        | ex::Instruction::Not { .. } => (),
                    }
                }
            }
        }
        if primitives.is_empty() {
            return Err(err("no resource storage primitive in closure"));
        }
        Ok(Self {
            graph,
            frames,
            sites,
            transfers,
            primitives,
        })
    }
    pub(super) fn graph(&self) -> &'g PreparedBoundedResourceGraph<'prepared, 'proof> {
        self.graph
    }
    pub(super) fn entry(&self) -> usize {
        self.graph.entry()
    }
    pub(super) fn frame(&self, id: usize) -> Option<&ResourceFrame<'g>> {
        self.frames.get(&id)
    }
    pub(super) fn sites(&self) -> &[Site<'g>] {
        &self.sites
    }
    pub(super) fn transfers(&self) -> &[MoveSite<'g>] {
        &self.transfers
    }
    pub(super) fn primitives(&self) -> &BTreeSet<P> {
        &self.primitives
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::{
        VerifiedResourceProgram, prepare_bounded_resource_graph, prepare_closed_resource_plan,
        verify_resource_program,
    };

    fn proof(source: &str) -> VerifiedResourceProgram {
        let parsed = rable_syntax::parse(source).unwrap();
        let program = rp::lower_source(&parsed).unwrap();
        verify_resource_program(&program).unwrap()
    }

    #[test]
    fn exact_existing_runtime_catalog_and_statuses() {
        let expected = [
            (
                P::NewEmpty,
                "rable_buffer_new",
                1,
                ResourceFixturePrimitive::New,
            ),
            (
                P::Capacity,
                "rable_buffer_cap",
                1,
                ResourceFixturePrimitive::Cap,
            ),
            (
                P::Grow,
                "rable_buffer_grow",
                2,
                ResourceFixturePrimitive::Grow,
            ),
            (
                P::Push,
                "rable_buffer_push",
                2,
                ResourceFixturePrimitive::Push,
            ),
            (P::Len, "rable_buffer_len", 1, ResourceFixturePrimitive::Len),
            (
                P::Read,
                "rable_buffer_read",
                2,
                ResourceFixturePrimitive::Read,
            ),
            (
                P::Release,
                "rable_buffer_release",
                1,
                ResourceFixturePrimitive::Release,
            ),
        ];
        for (semantic, name, arity, target) in expected {
            let abi = PrimitiveAbi::new(semantic);
            assert_eq!(abi.semantic(), semantic);
            assert_eq!(abi.signature(), (name, arity));
            assert_eq!(abi.observer_target(), target);
            assert!(abi.observe_args(&[]).is_err());
            let args = match semantic {
                P::NewEmpty => vec![0],
                P::Grow => vec![7, 64],
                P::Push => vec![7, 255],
                P::Read => vec![7, 63],
                _ => vec![7],
            };
            assert!(abi.observe_args(&args).is_ok());
            if semantic != P::NewEmpty {
                let mut bad = args.clone();
                bad[0] = 0;
                assert!(abi.observe_args(&bad).is_err());
                bad[0] = u64::MAX;
                assert!(abi.observe_args(&bad).is_err());
            }
        }
        let new = PrimitiveAbi::new(P::NewEmpty);
        let token = ObservedToken::observe(7).unwrap();
        assert_eq!(
            new.observe_result(7).unwrap(),
            PrimitiveOutcome::Owner(token)
        );
        assert_eq!(token.raw(), 7);
        assert!(new.observe_result(0).is_err());
        assert!(new.observe_result(u64::MAX).is_err());
        assert!(new.observe_args(&[1]).is_err());
        let grow = PrimitiveAbi::new(P::Grow);
        let push = PrimitiveAbi::new(P::Push);
        assert_eq!(
            grow.observe_result(0).unwrap(),
            PrimitiveOutcome::Success(true)
        );
        assert_eq!(
            grow.observe_result((-7i64) as u64).unwrap(),
            PrimitiveOutcome::Success(false)
        );
        assert!(grow.observe_result((-4i64) as u64).is_err());
        assert!(grow.observe_args(&[7, 0]).is_err());
        assert!(grow.observe_args(&[7, 65]).is_err());
        assert_eq!(
            push.observe_result((-4i64) as u64).unwrap(),
            PrimitiveOutcome::Success(false)
        );
        assert!(push.observe_result((-7i64) as u64).is_err());
        assert!(push.observe_args(&[7, 256]).is_err());
        assert_eq!(
            PrimitiveAbi::new(P::Capacity).observe_result(64).unwrap(),
            PrimitiveOutcome::Capacity(64)
        );
        assert_eq!(
            PrimitiveAbi::new(P::Len).observe_result(0).unwrap(),
            PrimitiveOutcome::Length(0)
        );
        assert_eq!(
            PrimitiveAbi::new(P::Read).observe_result(255).unwrap(),
            PrimitiveOutcome::Byte(255)
        );
        assert_eq!(
            PrimitiveAbi::new(P::Release).observe_result(0).unwrap(),
            PrimitiveOutcome::Unit
        );
        assert!(PrimitiveAbi::new(P::Capacity).observe_result(65).is_err());
        assert!(PrimitiveAbi::new(P::Read).observe_args(&[7, 64]).is_err());
        assert!(
            PrimitiveAbi::new(P::Release)
                .observe_result((-8i64) as u64)
                .is_err()
        );
    }

    #[test]
    fn complete_verified_graph_roles_sites_and_owner_transports() {
        let verified = proof(include_str!(
            "../../../../tests/spec/resource-record-builder/future-main.rb.txt"
        ));
        let prepared = prepare_closed_resource_plan(verified.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let abi = ResourceAbi::new(&graph).unwrap();
        assert!(std::ptr::eq(abi.graph(), &graph));
        assert_eq!(abi.entry(), graph.entry());
        assert_eq!(graph.reachable_functions().len(), 7);
        assert_eq!(abi.primitives().len(), 7);
        for &id in graph.reachable_functions() {
            let frame = abi.frame(id).unwrap();
            assert_eq!(frame.id(), id);
            assert!(std::ptr::eq(
                frame.source(),
                &prepared.verified_plan().plan().frames()[id]
            ));
            assert_eq!(frame.schedule(), prepared.frame_schedule(id).unwrap());
            assert!(frame.layout().frame_bytes().is_multiple_of(16));
            let base = -(frame.layout().frame_bytes() as i32) + frame.role_offset() as i32;
            for (i, &role) in frame.roles().iter().enumerate() {
                assert_eq!(role.slot.displacement(), base + (i * 8) as i32);
                assert_eq!(role, frame.role(i).unwrap());
                assert_ne!(role.slot, frame.stage(0).unwrap());
                assert_ne!(role.slot, frame.stage(1).unwrap());
                assert_ne!(role.slot, frame.scratch().unwrap());
                if matches!(role.source, ex::FrameSlot::Scalar { .. }) {
                    assert!(role.observe_handle(7).is_err());
                    assert!(role.observe_scalar(0).is_ok());
                } else {
                    assert!(role.observe_scalar(0).is_err());
                    assert!(role.observe_handle(7).is_ok());
                }
            }
            assert!(frame.stage(2).is_err());
            for formal in frame.formals() {
                assert_eq!(
                    formal.received,
                    frame.role(param_id(formal.source)).unwrap()
                );
                if let Some(slot) = formal.original_take {
                    assert!(matches!(formal.source, ex::Parameter::Take(_)));
                    assert!(!frame.roles().iter().any(|r| r.slot == slot));
                }
            }
            for close in frame.closes() {
                let ex::Exit::Close(original) = &frame.source().blocks[close.block].exit else {
                    panic!("not exact source close");
                };
                assert_eq!(close.result, original.result);
                assert_eq!(close.returned.map(|s| s as u16), frame.return_owner());
            }
            assert_eq!(
                frame.return_owner().is_some(),
                frame.return_origin().is_some()
            );
            assert!(
                frame
                    .observe_close_vacancy(&vec![0; frame.roles().len()])
                    .is_ok()
            );
            let mut dirty = vec![0; frame.roles().len()];
            if let Some(i) = frame
                .roles()
                .iter()
                .position(|r| !matches!(r.source, ex::FrameSlot::Scalar { .. }))
            {
                dirty[i] = 7;
                assert!(frame.observe_close_vacancy(&dirty).is_err());
            }
        }
        assert_eq!(
            abi.frame(abi.entry()).unwrap().result(),
            ResourceGraphResult::Scalar(ResourceFixtureRole::U8)
        );
        assert!(abi.frame(64).is_none());
        let mut takes = 0;
        let mut loans = 0;
        let mut fresh = 0;
        let mut transferred = 0;
        let mut grows = 0;
        for site in abi.sites() {
            let caller = abi.frame(site.function).unwrap();
            assert!(std::ptr::eq(
                site.source,
                &caller.source().blocks[site.block].instructions[site.instruction]
            ));
            match &site.kind {
                SiteKind::Primitive(p) => {
                    assert_eq!(
                        site.observer_target(),
                        ResourceGraphTarget::Primitive(p.abi.observer_target())
                    );
                    caller.role(p.owner).unwrap();
                    if p.phase == Phase::GrowIfNeeded {
                        assert_eq!(p.abi.semantic(), P::Grow);
                        assert!(p.operand.is_some());
                        grows += 1;
                    }
                }
                SiteKind::User(u) => {
                    assert_eq!(
                        site.observer_target(),
                        ResourceGraphTarget::Function(u.source.callee as u16)
                    );
                    let callee = abi.frame(u.source.callee).unwrap();
                    let mut taken = Vec::new();
                    for binding in &u.bindings {
                        assert_eq!(binding.staged, caller.stage(binding.position).unwrap());
                        assert_eq!(binding.formal, callee.formals()[binding.position]);
                        let raw = match binding.argument {
                            ResourceFixtureArgument::ScalarLiteral(v) => v,
                            ResourceFixtureArgument::ScalarSlot(_) => 0,
                            _ => 7,
                        };
                        let after = match binding.source {
                            ex::CallBinding::Take { actual, .. } => {
                                takes += 1;
                                taken.push((actual.index(), raw));
                                0
                            }
                            ex::CallBinding::Share { .. } | ex::CallBinding::Mut { .. } => {
                                loans += 1;
                                raw
                            }
                            _ => raw,
                        };
                        assert!(binding.observe(raw, after, raw, raw, raw).is_ok());
                        assert!(binding.observe(raw, after, raw, raw, raw ^ 1).is_err());
                        if matches!(binding.source, ex::CallBinding::Take { .. }) {
                            assert!(binding.observe(raw, raw, raw, raw, raw).is_err());
                        }
                    }
                    match u.source.result {
                        ex::CallResult::Owner {
                            identity: ex::CallIdentity::Fresh,
                            ..
                        } => {
                            fresh += 1;
                            assert!(u.observe_result(9, Some(0), Some(9), &taken, &[7]).is_ok());
                            assert!(u.observe_result(7, Some(0), Some(7), &taken, &[7]).is_err());
                            assert!(u.observe_result(9, Some(7), Some(9), &taken, &[]).is_err());
                        }
                        ex::CallResult::Owner {
                            identity: ex::CallIdentity::Transferred { .. },
                            ..
                        } => {
                            transferred += 1;
                            assert!(u.observe_result(7, Some(0), Some(7), &taken, &[9]).is_ok());
                            assert!(u.observe_result(8, Some(0), Some(8), &taken, &[9]).is_err());
                        }
                        ex::CallResult::Scalar(_) => {
                            assert!(u.observe_result(0, None, Some(0), &taken, &[]).is_ok())
                        }
                        ex::CallResult::Unit => {
                            assert!(u.observe_result(0, None, None, &taken, &[]).is_ok())
                        }
                    }
                }
            }
        }
        assert!(takes > 0 && loans > 0 && fresh > 0 && transferred > 0 && grows > 0);
    }

    #[test]
    fn actual_move_and_literal_zero_reserve_are_not_extra_growth() {
        let verified = proof(
            r#"
#[verified] fn main()->u8 effects [Alloc] ensures {result==42} {
    let v:Vec<u8>=vec_empty::<u8>();
    let mut renamed:Vec<u8>=v;
    let ready:bool=vec_try_reserve(&mut renamed,0);
    vec_drop(renamed);
    if ready { return 42; }
    return 99;
}
"#,
        );
        let prepared = prepare_closed_resource_plan(verified.execution_plan().unwrap()).unwrap();
        let graph = prepare_bounded_resource_graph(&prepared).unwrap();
        let abi = ResourceAbi::new(&graph).unwrap();
        assert_eq!(graph.entry_bound().positive_reserve_sites, 0);
        assert_eq!(
            abi.primitives(),
            &[P::NewEmpty, P::Capacity, P::Release].into_iter().collect()
        );
        let [m] = abi.transfers() else {
            panic!("one exact source transfer")
        };
        let frame = abi.frame(m.function).unwrap();
        assert!(std::ptr::eq(
            m.source,
            &frame.source().blocks[m.block].instructions[m.instruction]
        ));
        assert!(m.observe(11, 0, 0, 11).is_ok());
        assert!(m.observe(11, 11, 0, 11).is_err());
        assert!(m.observe(11, 0, 0, 12).is_err());
        assert!(m.observe(11, 0, 9, 11).is_err());
    }
}

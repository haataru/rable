//! Finite proof of the closed, acyclic, initialized owned-value sequence
//! profile. Every admissible abstract growth outcome is enumerated. This is
//! not general compositional contract proving, physical storage refinement,
//! or admission to a source, host or native execution route.
use ir::LocalDecl;
use rable_mir::owned_sequence::{
    self as ir, CheckedSequence, Diagnostic, Exit, LoanMode, LocalKind, Op, Operand, OwnerFlavor,
    OwnerType, SequenceProgram, ShapeId, Value,
};
use rable_mir::{BlockId, LocalId, Ty};
use std::collections::{BTreeMap, BTreeSet};

mod module;
pub use module::{
    CanonicalSequenceHistory, CanonicalTypedSequenceError, LoanBinding, LoanPlace,
    SequenceModuleArgument, SequenceModuleEvent, SequenceModuleObservation,
    SequenceModuleProofError, SequenceModuleResult, SequenceModuleSite, SequenceOwnerSnapshot,
    TextConversionKind, VerifiedCanonicalTypedSequence, VerifiedSequenceModule,
    verify_canonical_typed_sequence, verify_sequence_module,
};

const MAX_PATHS: usize = 8192;
const MAX_STEPS: usize = 65_536;
const MAX_PROOF_WORK: usize = 65_536;
const MAX_ALLOWED_RETURNS: usize = 256;
type Identity = u64;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SequenceSite {
    pub block: BlockId,
    /// None denotes a block exit.
    pub op: Option<usize>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OwnedSequenceProofError {
    Structural(Diagnostic),
    InvalidAllowedReturns,
    InvalidState(SequenceSite),
    /// Outside the modeled proof domain. Never an ordinary denial response.
    OutsideProfile {
        site: SequenceSite,
        requested: u64,
        maximum: u64,
    },
    OutOfBounds {
        site: SequenceSite,
        index: u64,
        initialized: u64,
    },
    UnexpectedReturn {
        site: SequenceSite,
        actual: Option<Value>,
    },
    LiveOwnerAtReturn(SequenceSite),
    NoNormalReturn,
    /// Inconclusive, not successful admission.
    ResourceLimit,
}
type Result<T> = std::result::Result<T, OwnedSequenceProofError>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SequenceGrowthOutcome {
    Available,
    Denied,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SequenceGrowthDecision {
    pub site: SequenceSite,
    pub outcome: SequenceGrowthOutcome,
}

/// Exact modeled ordinary outcome, including the actual consumed growth
/// decisions in order. A successful no-op reserve does not consume one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequenceNormalObservation {
    pub growth: Vec<SequenceGrowthDecision>,
    pub return_value: Option<Value>,
}

/// Immutable token for precisely this closed graph and allowed return set.
/// It licenses no other proof or execution interface.
#[derive(Debug)]
pub struct VerifiedOwnedSequence {
    program: SequenceProgram,
    checked: CheckedSequence,
    allowed_returns: Vec<Option<Value>>,
    observed_returns: Vec<Option<Value>>,
    observations: Vec<SequenceNormalObservation>,
    proof_work: usize,
}

impl VerifiedOwnedSequence {
    pub fn program(&self) -> &SequenceProgram {
        &self.program
    }
    pub fn bounds(&self) -> &CheckedSequence {
        &self.checked
    }
    pub fn allowed_returns(&self) -> &[Option<Value>] {
        &self.allowed_returns
    }
    pub fn observed_returns(&self) -> &[Option<Value>] {
        &self.observed_returns
    }
    pub fn observations(&self) -> &[SequenceNormalObservation] {
        &self.observations
    }
    pub fn normal_paths(&self) -> usize {
        self.observations.len()
    }
    pub fn proof_work(&self) -> usize {
        self.proof_work
    }
}

fn charge(work: &mut usize, amount: usize) -> Result<()> {
    *work = work
        .checked_sub(amount)
        .ok_or(OwnedSequenceProofError::ResourceLimit)?;
    Ok(())
}

fn value_work(value: &Value, work: &mut usize) -> Result<()> {
    // The provided allowed relation is untrusted until type validation.
    // Avoid recursion on a malformed excessively deep value tree.
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        charge(work, 1)?;
        if let Value::Record { name, .. } = value {
            charge(work, name.len())?;
        }
        match value {
            Value::Array(values) | Value::Record { fields: values, .. } => {
                if pending
                    .len()
                    .checked_add(values.len())
                    .is_none_or(|n| n > *work)
                {
                    return Err(OwnedSequenceProofError::ResourceLimit);
                }
                pending.extend(values);
            }
            _ => {}
        }
    }
    Ok(())
}

// The shape table has already passed complete bounded structural
// validation. Check each concrete value independently against its exact
// declared type without repeatedly walking unrelated layout metadata.
fn exact_value(ty: &Ty, value: &Value, work: &mut usize) -> Result<bool> {
    let mut pending = vec![(ty, value)];
    while let Some((ty, value)) = pending.pop() {
        charge(work, 1)?;
        match (ty, value) {
            (Ty::I8, Value::I8(_))
            | (Ty::I16, Value::I16(_))
            | (Ty::I32, Value::I32(_))
            | (Ty::I64, Value::I64(_))
            | (Ty::U8, Value::U8(_))
            | (Ty::U16, Value::U16(_))
            | (Ty::U32, Value::U32(_))
            | (Ty::U64, Value::U64(_))
            | (Ty::Bool, Value::Bool(_)) => {}
            (
                Ty::Record { name, fields },
                Value::Record {
                    name: actual,
                    fields: values,
                },
            ) => {
                charge(
                    work,
                    name.len()
                        .checked_add(actual.len())
                        .ok_or(OwnedSequenceProofError::ResourceLimit)?,
                )?;
                if name != actual || fields.len() != values.len() {
                    return Ok(false);
                }
                if pending
                    .len()
                    .checked_add(fields.len())
                    .is_none_or(|n| n > *work)
                {
                    return Err(OwnedSequenceProofError::ResourceLimit);
                }
                pending.extend(fields.iter().zip(values).map(|((_, ty), v)| (ty, v)));
            }
            (Ty::Array(elem, n), Value::Array(items)) => {
                if items.len() != *n {
                    return Ok(false);
                }
                if pending
                    .len()
                    .checked_add(items.len())
                    .is_none_or(|n| n > *work)
                {
                    return Err(OwnedSequenceProofError::ResourceLimit);
                }
                pending.extend(items.iter().map(|v| (elem.as_ref(), v)));
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

// Compare exact closed types independently of layout cost. In particular
// equal-width nominal records and zero-length arrays of different element
// types are not interchangeable. Charge actual metadata traversal.
fn exact_copy_type(left: &Ty, right: &Ty, work: &mut usize) -> Result<bool> {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        charge(work, 1)?;
        match (left, right) {
            (Ty::I8, Ty::I8)
            | (Ty::I16, Ty::I16)
            | (Ty::I32, Ty::I32)
            | (Ty::I64, Ty::I64)
            | (Ty::U8, Ty::U8)
            | (Ty::U16, Ty::U16)
            | (Ty::U32, Ty::U32)
            | (Ty::U64, Ty::U64)
            | (Ty::Bool, Ty::Bool) => {}
            (Ty::Array(a, n), Ty::Array(b, m)) if n == m => {
                pending.push((a.as_ref(), b.as_ref()));
            }
            (
                Ty::Record {
                    name: a,
                    fields: af,
                },
                Ty::Record {
                    name: b,
                    fields: bf,
                },
            ) => {
                charge(
                    work,
                    a.len()
                        .checked_add(b.len())
                        .ok_or(OwnedSequenceProofError::ResourceLimit)?,
                )?;
                if a != b || af.len() != bf.len() {
                    return Ok(false);
                }
                if pending
                    .len()
                    .checked_add(af.len())
                    .is_none_or(|n| n > *work)
                {
                    return Err(OwnedSequenceProofError::ResourceLimit);
                }
                for ((an, at), (bn, bt)) in af.iter().zip(bf) {
                    charge(
                        work,
                        an.len()
                            .checked_add(bn.len())
                            .ok_or(OwnedSequenceProofError::ResourceLimit)?,
                    )?;
                    if an != bn {
                        return Ok(false);
                    }
                    pending.push((at, bt));
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct TypedValue {
    shape: ShapeId,
    value: Value,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Slot {
    Value(TypedValue),
    Owner(Identity),
    /// Temporary scoped storage access, never a transferable owning slot.
    Borrowed {
        id: Identity,
        mode: LoanMode,
    },
    /// The caller retains logical owner identity, but the sole descriptor
    /// is held by the exact callee formal until checked normal return.
    SuspendedLoan {
        id: Identity,
        mode: LoanMode,
        holder: LoanPlace,
    },
    // A consumed binding is not an uninitialized destination.
    Spent,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Buffer {
    shape: ShapeId,
    flavor: OwnerFlavor,
    capacity: u64,
    prefix: Vec<Value>,
}

impl Buffer {
    fn owner_type(&self) -> OwnerType {
        OwnerType {
            shape: self.shape,
            flavor: self.flavor,
        }
    }
}

#[derive(Clone)]
struct State {
    slots: Vec<Option<Slot>>,
    live: BTreeMap<Identity, Buffer>,
    next_id: Identity,
    growth: Vec<SequenceGrowthDecision>,
}

struct Context<'a> {
    shapes: &'a [Ty],
    locals: &'a [LocalDecl],
    checked: &'a CheckedSequence,
    work: usize,
}

impl Context<'_> {
    fn ty(&self, shape: ShapeId, site: SequenceSite) -> Result<&Ty> {
        self.shapes
            .get(shape)
            .ok_or(OwnedSequenceProofError::InvalidState(site))
    }

    fn max_capacity(&self, shape: ShapeId, site: SequenceSite) -> Result<u64> {
        self.checked
            .shapes
            .get(shape)
            .map(|s| s.cap)
            .ok_or(OwnedSequenceProofError::InvalidState(site))
    }

    fn validate_value(&mut self, shape: ShapeId, value: &Value, site: SequenceSite) -> Result<()> {
        let ty = self
            .shapes
            .get(shape)
            .ok_or(OwnedSequenceProofError::InvalidState(site))?;
        if !exact_value(ty, value, &mut self.work)? {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        Ok(())
    }

    fn value(
        &mut self,
        state: &State,
        operand: &Operand,
        site: SequenceSite,
    ) -> Result<TypedValue> {
        let v = match operand {
            Operand::Local(local) => {
                let Some(Slot::Value(v)) = state.slots.get(*local).and_then(Option::as_ref) else {
                    return Err(OwnedSequenceProofError::InvalidState(site));
                };
                v
            }
            Operand::Literal { shape, value } => {
                self.validate_value(*shape, value, site)?;
                value_work(value, &mut self.work)?;
                return Ok(TypedValue {
                    shape: *shape,
                    value: value.clone(),
                });
            }
        };
        self.validate_value(v.shape, &v.value, site)?;
        value_work(&v.value, &mut self.work)?;
        Ok(v.clone())
    }

    fn u64(&mut self, state: &State, operand: &Operand, site: SequenceSite) -> Result<u64> {
        let v = self.value(state, operand, site)?;
        if self.ty(v.shape, site)? != &Ty::U64 {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        match v.value {
            Value::U64(n) => Ok(n),
            _ => Err(OwnedSequenceProofError::InvalidState(site)),
        }
    }

    fn boolean(&mut self, state: &State, operand: &Operand, site: SequenceSite) -> Result<bool> {
        let v = self.value(state, operand, site)?;
        if self.ty(v.shape, site)? != &Ty::Bool {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        match v.value {
            Value::Bool(n) => Ok(n),
            _ => Err(OwnedSequenceProofError::InvalidState(site)),
        }
    }

    fn owner_type(&self, local: LocalId, mutation: bool, site: SequenceSite) -> Result<OwnerType> {
        let Some(decl) = self.locals.get(local) else {
            return Err(OwnedSequenceProofError::InvalidState(site));
        };
        if mutation && !decl.mutable {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        match decl.kind {
            LocalKind::Owner(shape) => Ok(shape),
            _ => Err(OwnedSequenceProofError::InvalidState(site)),
        }
    }

    fn owner(
        &self,
        state: &State,
        local: LocalId,
        mutation: bool,
        site: SequenceSite,
    ) -> Result<Identity> {
        let owner = self.owner_type(local, mutation, site)?;
        let Some(Slot::Owner(id)) = state.slots.get(local).and_then(Option::as_ref) else {
            return Err(OwnedSequenceProofError::InvalidState(site));
        };
        if state.live.get(id).is_none_or(|b| b.owner_type() != owner) {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        Ok(*id)
    }

    /// Storage access is distinct from owner authority. The four allowed
    /// direct primitives use this lookup; creation/move/drop/take/return
    /// and conditional owner mutations keep the owner-only lookup.
    fn storage(
        &self,
        state: &State,
        local: LocalId,
        mutation: bool,
        site: SequenceSite,
    ) -> Result<Identity> {
        let decl = self
            .locals
            .get(local)
            .ok_or(OwnedSequenceProofError::InvalidState(site))?;
        let Some((mode, shape)) = decl.kind.loan() else {
            let id = self.owner(state, local, mutation, site)?;
            if state.live[&id].flavor != OwnerFlavor::Vector {
                return Err(OwnedSequenceProofError::InvalidState(site));
            }
            return Ok(id);
        };
        let Some(Slot::Borrowed { id, mode: actual }) =
            state.slots.get(local).and_then(Option::as_ref)
        else {
            return Err(OwnedSequenceProofError::InvalidState(site));
        };
        if decl.mutable
            || mode != *actual
            || (mutation && mode != LoanMode::Exclusive)
            || state
                .live
                .get(id)
                .is_none_or(|b| b.owner_type() != OwnerType::vector(shape))
        {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        Ok(*id)
    }

    fn write(
        &mut self,
        state: &mut State,
        local: LocalId,
        v: TypedValue,
        site: SequenceSite,
    ) -> Result<()> {
        let Some(decl) = self.locals.get(local) else {
            return Err(OwnedSequenceProofError::InvalidState(site));
        };
        if decl.kind != LocalKind::Value(v.shape) || (!decl.mutable && state.slots[local].is_some())
        {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        self.validate_value(v.shape, &v.value, site)?;
        state.slots[local] = Some(Slot::Value(v));
        Ok(())
    }

    fn scalar(
        &mut self,
        state: &mut State,
        local: LocalId,
        ty: Ty,
        value: Value,
        site: SequenceSite,
    ) -> Result<()> {
        let Some(LocalKind::Value(shape)) = self.locals.get(local).map(|l| l.kind) else {
            return Err(OwnedSequenceProofError::InvalidState(site));
        };
        if self.ty(shape, site)? != &ty {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        self.write(state, local, TypedValue { shape, value }, site)
    }

    // Re-establish the complete abstract state invariant at every modeled
    // transition. The structural checker and this dynamic check are
    // complementary: no metadata assertion creates authority.
    fn invariant(&mut self, state: &State, site: SequenceSite) -> Result<()> {
        if state.slots.len() != self.locals.len() || state.live.len() > self.checked.peak_owners {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        charge(&mut self.work, state.slots.len())?;
        let mut identities = BTreeSet::new();
        for (local, slot) in state.slots.iter().enumerate() {
            match slot {
                None => {}
                Some(Slot::Spent) => {
                    self.owner_type(local, false, site)?;
                }
                Some(Slot::Value(v)) => {
                    if self.locals[local].kind != LocalKind::Value(v.shape) {
                        return Err(OwnedSequenceProofError::InvalidState(site));
                    }
                    self.validate_value(v.shape, &v.value, site)?;
                }
                Some(Slot::Owner(id)) => {
                    let owner = self.owner_type(local, false, site)?;
                    if !identities.insert(*id)
                        || *id >= state.next_id
                        || state.live.get(id).is_none_or(|b| b.owner_type() != owner)
                    {
                        return Err(OwnedSequenceProofError::InvalidState(site));
                    }
                }
                Some(Slot::Borrowed { id, mode }) => {
                    let d = self.locals[local];
                    let Some((expected, shape)) = d.kind.loan() else {
                        return Err(OwnedSequenceProofError::InvalidState(site));
                    };
                    if d.mutable
                        || expected != *mode
                        || !identities.insert(*id)
                        || *id >= state.next_id
                        || state
                            .live
                            .get(id)
                            .is_none_or(|b| b.owner_type() != OwnerType::vector(shape))
                    {
                        return Err(OwnedSequenceProofError::InvalidState(site));
                    }
                }
                Some(Slot::SuspendedLoan { id, mode, .. }) => {
                    let owner = self.owner_type(local, *mode == LoanMode::Exclusive, site)?;
                    if owner.flavor != OwnerFlavor::Vector
                        || *id >= state.next_id
                        || state.live.contains_key(id)
                    {
                        return Err(OwnedSequenceProofError::InvalidState(site));
                    }
                    // Genuinely suspended identities have exactly one
                    // matching active holder in the module stack checker.
                }
            }
        }
        if identities.len() != state.live.len() {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        let mut peak_cells = 0usize;
        for b in state.live.values() {
            charge(&mut self.work, 1)?;
            if b.prefix.len() as u64 > b.capacity
                || b.capacity > self.max_capacity(b.shape, site)?
            {
                return Err(OwnedSequenceProofError::InvalidState(site));
            }
            let cost = self.checked.shapes[b.shape].cost;
            peak_cells = peak_cells
                .checked_add(
                    (b.capacity as usize)
                        .checked_mul(cost)
                        .ok_or(OwnedSequenceProofError::ResourceLimit)?,
                )
                .ok_or(OwnedSequenceProofError::ResourceLimit)?;
            for value in &b.prefix {
                self.validate_value(b.shape, value, site)?;
            }
            if b.flavor == OwnerFlavor::Utf8Text && !self.valid_text_prefix(b, site)? {
                return Err(OwnedSequenceProofError::InvalidState(site));
            }
        }
        if peak_cells > self.checked.peak_cells {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        Ok(())
    }

    fn charge_clone(&mut self, state: &State) -> Result<()> {
        charge(
            &mut self.work,
            state.slots.len() + state.live.len() + state.growth.len(),
        )?;
        for slot in state.slots.iter().flatten() {
            if let Slot::Value(v) = slot {
                value_work(&v.value, &mut self.work)?;
            }
        }
        for b in state.live.values() {
            for value in &b.prefix {
                value_work(value, &mut self.work)?;
            }
        }
        Ok(())
    }

    // A conditional old-value producer has a dedicated immutable slot.
    // Validate it even on None: malformed destinations are not absence.
    fn payload_owner(
        &self,
        state: &State,
        owner: LocalId,
        dest: LocalId,
        site: SequenceSite,
    ) -> Result<(Identity, ShapeId)> {
        let id = self.owner(state, owner, true, site)?;
        let owner = state.live[&id].owner_type();
        let shape = owner.shape;
        if owner.flavor != OwnerFlavor::Vector
            || self
                .locals
                .get(dest)
                .is_none_or(|decl| decl.mutable || decl.kind != LocalKind::Value(shape))
            || !state.slots.get(dest).is_some_and(Option::is_none)
        {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        Ok((id, shape))
    }

    /// Strict byte grammar on precisely the initialized U8 prefix. Unused
    /// capacity does not stand for bytes and is never read. Proof work is
    /// charged proportional to the inspected length.
    fn valid_text_prefix(&mut self, b: &Buffer, site: SequenceSite) -> Result<bool> {
        if self.ty(b.shape, site)? != &Ty::U8
            || b.prefix.len() as u64 > b.capacity
            || b.capacity > self.max_capacity(b.shape, site)?
        {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        charge(&mut self.work, b.prefix.len() + 1)?;
        let mut bytes = Vec::with_capacity(b.prefix.len());
        for value in &b.prefix {
            let Value::U8(byte) = value else {
                return Err(OwnedSequenceProofError::InvalidState(site));
            };
            bytes.push(*byte);
        }
        Ok(crate::byte_utf8::valid_utf8(&bytes))
    }

    fn checked_text_owner(
        &mut self,
        state: &State,
        local: LocalId,
        site: SequenceSite,
    ) -> Result<Identity> {
        let id = self.owner(state, local, false, site)?;
        let b = &state.live[&id];
        if b.flavor != OwnerFlavor::Utf8Text || !self.valid_text_prefix(b, site)? {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        Ok(id)
    }

    fn retag(
        &self,
        state: &mut State,
        id: Identity,
        source: LocalId,
        dest: LocalId,
        target: OwnerType,
        site: SequenceSite,
    ) -> Result<()> {
        if source == dest
            || self.owner_type(dest, false, site)? != target
            || !state.slots.get(dest).is_some_and(Option::is_none)
            || state.live.get(&id).is_none_or(|b| b.shape != target.shape)
        {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        // Sole descriptor unchanged: only binding and exact flavor change.
        state
            .live
            .get_mut(&id)
            .ok_or(OwnedSequenceProofError::InvalidState(site))?
            .flavor = target.flavor;
        state.slots[source] = Some(Slot::Spent);
        state.slots[dest] = Some(Slot::Owner(id));
        Ok(())
    }

    fn try_from_utf8(
        &mut self,
        state: &mut State,
        source: LocalId,
        ok_dest: LocalId,
        err_dest: LocalId,
        site: SequenceSite,
    ) -> Result<bool> {
        let id = self.owner(state, source, false, site)?;
        let buffer = &state.live[&id];
        let shape = buffer.shape;
        if buffer.flavor != OwnerFlavor::Vector
            || source == ok_dest
            || source == err_dest
            || ok_dest == err_dest
            || self.owner_type(ok_dest, false, site)? != OwnerType::text(shape)
            || self.owner_type(err_dest, false, site)? != OwnerType::vector(shape)
            || self.locals[ok_dest].mutable
            || self.locals[err_dest].mutable
            || !state.slots.get(ok_dest).is_some_and(Option::is_none)
            || !state.slots.get(err_dest).is_some_and(Option::is_none)
        {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        let valid = self.valid_text_prefix(buffer, site)?;
        let (dest, target) = if valid {
            (ok_dest, OwnerType::text(shape))
        } else {
            (err_dest, OwnerType::vector(shape))
        };
        self.retag(state, id, source, dest, target, site)?;
        self.invariant(state, site)?;
        Ok(valid)
    }

    fn try_pop(
        &mut self,
        state: &mut State,
        owner: LocalId,
        dest: LocalId,
        site: SequenceSite,
    ) -> Result<bool> {
        let (id, shape) = self.payload_owner(state, owner, dest, site)?;
        let b = &state.live[&id];
        let Some(old) = b.prefix.last() else {
            // No mutation, allocation response, or payload, even when
            // capacity is nonzero.
            self.invariant(state, site)?;
            return Ok(false);
        };
        value_work(old, &mut self.work)?;
        let value = state
            .live
            .get_mut(&id)
            .and_then(|b| b.prefix.pop())
            .ok_or(OwnedSequenceProofError::InvalidState(site))?;
        self.write(state, dest, TypedValue { shape, value }, site)?;
        self.invariant(state, site)?;
        Ok(true)
    }

    fn try_replace(
        &mut self,
        state: &mut State,
        owner: LocalId,
        index: &Operand,
        replacement: &Operand,
        dest: LocalId,
        site: SequenceSite,
    ) -> Result<bool> {
        let (id, shape) = self.payload_owner(state, owner, dest, site)?;
        // Both copy operands are materialized from the prestate, even on
        // None. The index is checked as U64 before conversion to usize.
        let i = self.u64(state, index, site)?;
        let new = self.value(state, replacement, site)?;
        if new.shape != shape {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        let b = &state.live[&id];
        if i >= b.prefix.len() as u64 {
            self.invariant(state, site)?;
            return Ok(false);
        }
        value_work(&b.prefix[i as usize], &mut self.work)?;
        let entry = state
            .live
            .get_mut(&id)
            .and_then(|b| b.prefix.get_mut(i as usize))
            .ok_or(OwnedSequenceProofError::InvalidState(site))?;
        let value = std::mem::replace(entry, new.value);
        self.write(state, dest, TypedValue { shape, value }, site)?;
        self.invariant(state, site)?;
        Ok(true)
    }

    /// Read and validate the entire initialized nominal source in its
    /// prestate, then copy exactly one declaration-order field. The
    /// source value and all owners remain unchanged.
    fn project(
        &mut self,
        state: &mut State,
        source: LocalId,
        field: usize,
        dest: LocalId,
        site: SequenceSite,
    ) -> Result<()> {
        let Some(Slot::Value(source_value)) = state.slots.get(source).and_then(Option::as_ref)
        else {
            return Err(OwnedSequenceProofError::InvalidState(site));
        };
        if self
            .locals
            .get(source)
            .is_none_or(|d| d.kind != LocalKind::Value(source_value.shape))
        {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        self.validate_value(source_value.shape, &source_value.value, site)?;
        let Some(LocalKind::Value(shape)) = self.locals.get(dest).map(|d| d.kind) else {
            return Err(OwnedSequenceProofError::InvalidState(site));
        };
        let Some(Ty::Record { fields, .. }) = self.shapes.get(source_value.shape) else {
            return Err(OwnedSequenceProofError::InvalidState(site));
        };
        let Value::Record { fields: values, .. } = &source_value.value else {
            return Err(OwnedSequenceProofError::InvalidState(site));
        };
        let (_, expected) = fields
            .get(field)
            .ok_or(OwnedSequenceProofError::InvalidState(site))?;
        let declared = self
            .shapes
            .get(shape)
            .ok_or(OwnedSequenceProofError::InvalidState(site))?;
        if !exact_copy_type(expected, declared, &mut self.work)? {
            return Err(OwnedSequenceProofError::InvalidState(site));
        }
        let selected = values
            .get(field)
            .ok_or(OwnedSequenceProofError::InvalidState(site))?;
        value_work(selected, &mut self.work)?;
        let value = selected.clone();
        self.write(state, dest, TypedValue { shape, value }, site)
    }

    fn apply(&mut self, state: &mut State, op: &Op, site: SequenceSite) -> Result<Option<State>> {
        match op {
            Op::Copy { dest, value } => {
                let v = self.value(state, value, site)?;
                self.write(state, *dest, v, site)?;
            }
            Op::Empty { owner } => {
                let owner_type = self.owner_type(*owner, false, site)?;
                let shape = owner_type.shape;
                if owner_type.flavor != OwnerFlavor::Vector || state.slots[*owner].is_some() {
                    return Err(OwnedSequenceProofError::InvalidState(site));
                }
                let id = state.next_id;
                state.next_id = id
                    .checked_add(1)
                    .ok_or(OwnedSequenceProofError::ResourceLimit)?;
                if state
                    .live
                    .insert(
                        id,
                        Buffer {
                            shape,
                            flavor: OwnerFlavor::Vector,
                            capacity: 0,
                            prefix: vec![],
                        },
                    )
                    .is_some()
                {
                    return Err(OwnedSequenceProofError::InvalidState(site));
                }
                state.slots[*owner] = Some(Slot::Owner(id));
            }
            Op::Move { source, dest } => {
                let id = self.owner(state, *source, false, site)?;
                if self.owner_type(*dest, false, site)? != state.live[&id].owner_type()
                    || state.slots[*dest].is_some()
                {
                    return Err(OwnedSequenceProofError::InvalidState(site));
                }
                // Transfer the sole binding, never clone a resource.
                state.slots[*source] = Some(Slot::Spent);
                state.slots[*dest] = Some(Slot::Owner(id));
            }
            Op::IntoBytes { source, dest } => {
                let id = self.checked_text_owner(state, *source, site)?;
                let target = OwnerType::vector(state.live[&id].shape);
                self.retag(state, id, *source, *dest, target, site)?;
            }
            Op::Project {
                source,
                field,
                dest,
            } => {
                self.project(state, *source, *field, *dest, site)?;
            }
            Op::Call { .. } => {
                return Err(OwnedSequenceProofError::InvalidState(site));
            }
            Op::Drop { owner } => {
                let id = self.owner(state, *owner, false, site)?;
                state.slots[*owner] = Some(Slot::Spent);
                state
                    .live
                    .remove(&id)
                    .ok_or(OwnedSequenceProofError::InvalidState(site))?;
            }
            Op::ReserveTo {
                owner,
                target,
                success,
            } => {
                let id = self.storage(state, *owner, true, site)?;
                let target = self.u64(state, target, site)?;
                let current = &state.live[&id];
                let maximum = self.max_capacity(current.shape, site)?;
                if target > maximum {
                    return Err(OwnedSequenceProofError::OutsideProfile {
                        site,
                        requested: target,
                        maximum,
                    });
                }
                if target <= current.capacity {
                    self.scalar(state, *success, Ty::Bool, Value::Bool(true), site)?;
                } else {
                    // Both legitimate growth outcomes share exactly this prior
                    // owner identity, type, initialized sequence and peer state.
                    self.charge_clone(state)?;
                    let mut denied = state.clone();
                    charge(&mut self.work, 2)?;
                    denied.growth.push(SequenceGrowthDecision {
                        site,
                        outcome: SequenceGrowthOutcome::Denied,
                    });
                    state.growth.push(SequenceGrowthDecision {
                        site,
                        outcome: SequenceGrowthOutcome::Available,
                    });
                    self.scalar(&mut denied, *success, Ty::Bool, Value::Bool(false), site)?;
                    state
                        .live
                        .get_mut(&id)
                        .ok_or(OwnedSequenceProofError::InvalidState(site))?
                        .capacity = target;
                    self.scalar(state, *success, Ty::Bool, Value::Bool(true), site)?;
                    self.invariant(&denied, site)?;
                    self.invariant(state, site)?;
                    return Ok(Some(denied));
                }
            }
            Op::Push {
                owner,
                value,
                success,
            } => {
                let id = self.storage(state, *owner, true, site)?;
                let v = self.value(state, value, site)?;
                let b = state
                    .live
                    .get_mut(&id)
                    .ok_or(OwnedSequenceProofError::InvalidState(site))?;
                if b.shape != v.shape {
                    return Err(OwnedSequenceProofError::InvalidState(site));
                }
                let room = (b.prefix.len() as u64) < b.capacity;
                if room {
                    b.prefix.push(v.value);
                }
                self.scalar(state, *success, Ty::Bool, Value::Bool(room), site)?;
            }
            Op::TextAppend { dst, src, success } => {
                let dst_id = self.checked_text_owner(state, *dst, site)?;
                let src_id = self.checked_text_owner(state, *src, site)?;
                self.owner_type(*dst, true, site)?;
                if dst_id == src_id
                    || dst == src
                    || state.live[&dst_id].shape != state.live[&src_id].shape
                {
                    return Err(OwnedSequenceProofError::InvalidState(site));
                }
                let current = &state.live[&dst_id];
                let source = &state.live[&src_id];
                let target = (current.prefix.len() as u64)
                    .checked_add(source.prefix.len() as u64)
                    .ok_or(OwnedSequenceProofError::ResourceLimit)?;
                let maximum = self.max_capacity(current.shape, site)?;
                if target > maximum {
                    self.scalar(state, *success, Ty::Bool, Value::Bool(false), site)?;
                } else {
                    let growth = target > current.capacity;
                    charge(&mut self.work, source.prefix.len())?;
                    let appended = source.prefix.clone();
                    let mut denied = if growth {
                        self.charge_clone(state)?;
                        let mut denied = state.clone();
                        charge(&mut self.work, 2)?;
                        denied.growth.push(SequenceGrowthDecision {
                            site,
                            outcome: SequenceGrowthOutcome::Denied,
                        });
                        state.growth.push(SequenceGrowthDecision {
                            site,
                            outcome: SequenceGrowthOutcome::Available,
                        });
                        self.scalar(&mut denied, *success, Ty::Bool, Value::Bool(false), site)?;
                        Some(denied)
                    } else {
                        None
                    };
                    let owner = state
                        .live
                        .get_mut(&dst_id)
                        .ok_or(OwnedSequenceProofError::InvalidState(site))?;
                    owner.capacity = owner.capacity.max(target);
                    owner.prefix.extend(appended);
                    self.scalar(state, *success, Ty::Bool, Value::Bool(true), site)?;
                    if !self.valid_text_prefix(&state.live[&dst_id], site)? {
                        return Err(OwnedSequenceProofError::InvalidState(site));
                    }
                    if let Some(denied) = denied.take() {
                        self.invariant(&denied, site)?;
                        self.invariant(state, site)?;
                        return Ok(Some(denied));
                    }
                }
            }
            Op::At { owner, index, dest } | Op::TextAt { owner, index, dest } => {
                let id = if matches!(op, Op::TextAt { .. }) {
                    self.checked_text_owner(state, *owner, site)?
                } else {
                    self.storage(state, *owner, false, site)?
                };
                let i = self.u64(state, index, site)?;
                let b = &state.live[&id];
                if i >= b.prefix.len() as u64 {
                    return Err(OwnedSequenceProofError::OutOfBounds {
                        site,
                        index: i,
                        initialized: b.prefix.len() as u64,
                    });
                }
                let value = &b.prefix[i as usize];
                value_work(value, &mut self.work)?;
                let v = TypedValue {
                    shape: b.shape,
                    value: value.clone(),
                };
                self.write(state, *dest, v, site)?;
            }
            Op::Len { owner, dest } | Op::TextLen { owner, dest } => {
                let id = if matches!(op, Op::TextLen { .. }) {
                    self.checked_text_owner(state, *owner, site)?
                } else {
                    self.storage(state, *owner, false, site)?
                };
                let len = state.live[&id].prefix.len() as u64;
                self.scalar(state, *dest, Ty::U64, Value::U64(len), site)?;
            }
        }
        self.invariant(state, site)?;
        Ok(None)
    }
}

fn return_matches(
    ctx: &mut Context<'_>,
    value: &Option<Value>,
    allowed: &[Option<Value>],
) -> Result<bool> {
    for candidate in allowed {
        charge(&mut ctx.work, 1)?;
        if let Some(value) = value {
            value_work(value, &mut ctx.work)?;
        }
        if let Some(candidate) = candidate {
            value_work(candidate, &mut ctx.work)?;
        }
        if candidate == value {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Exhaust all ordinary abstract reserve outcomes of the structurally
/// checked closed graph. Every normal path must retire all owners and
/// return one exact value in the explicit typed allowed relation.
pub fn verify_owned_sequence(
    program: &SequenceProgram,
    allowed_returns: &[Option<Value>],
) -> Result<VerifiedOwnedSequence> {
    let checked = ir::check(program).map_err(OwnedSequenceProofError::Structural)?;
    if allowed_returns.is_empty() || allowed_returns.len() > MAX_ALLOWED_RETURNS {
        return Err(OwnedSequenceProofError::InvalidAllowedReturns);
    }
    let mut ctx = Context {
        shapes: &program.shapes,
        locals: &program.locals,
        checked: &checked,
        work: MAX_PROOF_WORK,
    };
    for v in allowed_returns {
        charge(&mut ctx.work, 1)?;
        match (program.result, v) {
            (None, None) => {}
            (Some(shape), Some(value)) => {
                let Some(ty) = program.shapes.get(shape) else {
                    return Err(OwnedSequenceProofError::InvalidAllowedReturns);
                };
                if !exact_value(ty, value, &mut ctx.work)? {
                    return Err(OwnedSequenceProofError::InvalidAllowedReturns);
                }
                // The exact allowed relation is cloned into the token.
                value_work(value, &mut ctx.work)?;
            }
            _ => return Err(OwnedSequenceProofError::InvalidAllowedReturns),
        }
    }
    let state = State {
        slots: vec![None; program.locals.len()],
        live: BTreeMap::new(),
        next_id: 0,
        growth: vec![],
    };
    ctx.invariant(
        &state,
        SequenceSite {
            block: program.entry,
            op: None,
        },
    )?;
    // Each pending work item resumes the next instruction after a fork;
    // no already executed primitive or consumed response is repeated.
    let mut pending = vec![(program.entry, 0usize, state)];
    let mut paths = 1usize;
    let mut steps = 0usize;
    let mut observations = Vec::new();
    let mut observed_returns = Vec::new();
    while let Some((mut block, mut index, mut state)) = pending.pop() {
        loop {
            charge(&mut ctx.work, 1)?;
            steps += 1;
            if steps > MAX_STEPS {
                return Err(OwnedSequenceProofError::ResourceLimit);
            }
            let b = program
                .blocks
                .get(block)
                .ok_or(OwnedSequenceProofError::InvalidState(SequenceSite {
                    block,
                    op: None,
                }))?;
            if let Some(op) = b.ops.get(index) {
                let site = SequenceSite {
                    block,
                    op: Some(index),
                };
                if let Some(denied) = ctx.apply(&mut state, op, site)? {
                    paths += 1;
                    if paths > MAX_PATHS {
                        return Err(OwnedSequenceProofError::ResourceLimit);
                    }
                    pending.push((block, index + 1, denied));
                }
                index += 1;
                continue;
            }
            let site = SequenceSite { block, op: None };
            match &b.exit {
                Exit::Goto(next) => {
                    block = *next;
                    index = 0;
                }
                Exit::Branch {
                    condition,
                    then_block,
                    else_block,
                } => {
                    block = if ctx.boolean(&state, condition, site)? {
                        *then_block
                    } else {
                        *else_block
                    };
                    index = 0;
                }
                Exit::TryPop {
                    owner,
                    dest,
                    some_block,
                    none_block,
                } => {
                    block = if ctx.try_pop(&mut state, *owner, *dest, site)? {
                        *some_block
                    } else {
                        *none_block
                    };
                    index = 0;
                }
                Exit::TryReplace {
                    owner,
                    index: at,
                    value,
                    dest,
                    some_block,
                    none_block,
                } => {
                    block = if ctx.try_replace(&mut state, *owner, at, value, *dest, site)? {
                        *some_block
                    } else {
                        *none_block
                    };
                    index = 0;
                }
                Exit::TryFromUtf8 { .. } | Exit::ReturnOwner(_) => {
                    return Err(OwnedSequenceProofError::InvalidState(site));
                }
                Exit::Return(value) => {
                    ctx.invariant(&state, site)?;
                    if !state.live.is_empty() {
                        return Err(OwnedSequenceProofError::LiveOwnerAtReturn(site));
                    }
                    let result = match (program.result, value) {
                        (None, None) => None,
                        (Some(expected), Some(value)) => {
                            let actual = ctx.value(&state, value, site)?;
                            if actual.shape != expected {
                                return Err(OwnedSequenceProofError::InvalidState(site));
                            }
                            Some(actual.value)
                        }
                        _ => return Err(OwnedSequenceProofError::InvalidState(site)),
                    };
                    if !return_matches(&mut ctx, &result, allowed_returns)? {
                        return Err(OwnedSequenceProofError::UnexpectedReturn {
                            site,
                            actual: result,
                        });
                    }
                    if !return_matches(&mut ctx, &result, &observed_returns)? {
                        if let Some(v) = &result {
                            value_work(v, &mut ctx.work)?;
                        }
                        observed_returns.push(result.clone());
                    }
                    charge(&mut ctx.work, state.growth.len() + 1)?;
                    observations.push(SequenceNormalObservation {
                        growth: state.growth,
                        return_value: result,
                    });
                    break;
                }
            }
        }
    }
    if observations.is_empty() {
        return Err(OwnedSequenceProofError::NoNormalReturn);
    }
    // A normal outcome must account for each enumerated path exactly
    // once. No successful result is published after partial exploration.
    if observations.len() != paths {
        return Err(OwnedSequenceProofError::ResourceLimit);
    }
    let proof_work = MAX_PROOF_WORK - ctx.work;
    Ok(VerifiedOwnedSequence {
        program: program.clone(),
        checked,
        allowed_returns: allowed_returns.to_vec(),
        observed_returns,
        observations,
        proof_work,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir::Block;

    #[test]
    fn text_retag_validates_both_slots_and_rejects_malformed_text_before_raw_access() {
        let shapes = [Ty::U8, Ty::U16];
        let locals = [
            LocalDecl {
                kind: LocalKind::Owner(OwnerType::vector(0)),
                mutable: false,
            },
            LocalDecl {
                kind: LocalKind::Owner(OwnerType::text(0)),
                mutable: false,
            },
            LocalDecl {
                kind: LocalKind::Owner(OwnerType::vector(0)),
                mutable: false,
            },
            LocalDecl {
                kind: LocalKind::Owner(OwnerType::vector(1)),
                mutable: false,
            },
            LocalDecl {
                kind: LocalKind::Owner(OwnerType::vector(0)),
                mutable: false,
            },
        ];
        let checked = CheckedSequence {
            shapes: shapes.iter().map(|t| ir::shape(t).unwrap()).collect(),
            peak_owners: 2,
            peak_cells: 128,
            work: 0,
        };
        let mut ctx = Context {
            shapes: &shapes,
            locals: &locals,
            checked: &checked,
            work: MAX_PROOF_WORK,
        };
        let site = SequenceSite { block: 0, op: None };
        let peer = Buffer {
            shape: 1,
            flavor: OwnerFlavor::Vector,
            capacity: 1,
            prefix: vec![Value::U16(65535)],
        };
        for (prefix, valid) in [
            (
                vec![Value::U8(0xe2), Value::U8(0x82), Value::U8(0xac)],
                true,
            ),
            (vec![Value::U8(0xe2), Value::U8(0x82)], false),
        ] {
            let mut state = State {
                slots: vec![Some(Slot::Owner(0)), None, None, Some(Slot::Owner(1)), None],
                live: BTreeMap::from([
                    (
                        0,
                        Buffer {
                            shape: 0,
                            flavor: OwnerFlavor::Vector,
                            capacity: 4,
                            prefix: prefix.clone(),
                        },
                    ),
                    (1, peer.clone()),
                ]),
                next_id: 2,
                growth: vec![],
            };
            ctx.invariant(&state, site).unwrap();
            // Validate even the unchosen destination. A spent slot cannot be
            // revived as a conditional payload or a second descriptor.
            let bad = if valid { 2 } else { 1 };
            state.slots[bad] = Some(Slot::Spent);
            let saved = state.clone();
            assert!(ctx.try_from_utf8(&mut state, 0, 1, 2, site).is_err());
            assert_eq!(state.slots, saved.slots);
            assert_eq!(state.live, saved.live);
            state.slots[bad] = None;
            assert_eq!(ctx.try_from_utf8(&mut state, 0, 1, 2, site), Ok(valid));
            assert_eq!(state.next_id, 2);
            assert!(state.growth.is_empty());
            assert_eq!(state.live[&1], peer);
            assert_eq!(state.live[&0].capacity, 4);
            assert_eq!(state.live[&0].prefix, prefix);
            assert_eq!(state.slots[0], Some(Slot::Spent));
            assert_eq!(state.slots[if valid { 1 } else { 2 }], Some(Slot::Owner(0)));
            assert!(state.slots[bad].is_none());
            if valid {
                assert!(ctx.storage(&state, 1, false, site).is_err());
                let original = state.clone();
                assert_eq!(
                    state.live.get_mut(&0).unwrap().prefix.pop(),
                    Some(Value::U8(0xac))
                );
                assert!(ctx.invariant(&state, site).is_err());
                assert!(
                    ctx.apply(&mut state, &Op::IntoBytes { source: 1, dest: 4 }, site)
                        .is_err()
                );
                assert!(state.slots[4].is_none());
                let mut state = original;
                assert!(
                    ctx.apply(&mut state, &Op::IntoBytes { source: 1, dest: 4 }, site)
                        .unwrap()
                        .is_none()
                );
                assert_eq!(state.live[&0].owner_type(), OwnerType::vector(0));
                assert_eq!(state.live[&0].prefix, prefix);
                assert_eq!(state.live[&1], peer);
            }
        }
    }

    fn element(n: u8, flag: bool) -> Value {
        Value::Record {
            name: "Outer".into(),
            fields: vec![
                Value::Record {
                    name: "Inner".into(),
                    fields: vec![Value::U8(n), Value::Bool(flag)],
                },
                Value::Array(vec![Value::U8(n), Value::U8(0)]),
            ],
        }
    }

    fn literal(shape: ShapeId, value: Value) -> Operand {
        Operand::Literal { shape, value }
    }

    fn reserve(owner: LocalId, target: u64) -> Op {
        Op::ReserveTo {
            owner,
            target: literal(1, Value::U64(target)),
            success: 3,
        }
    }

    #[test]
    fn conditional_old_values_preserve_exact_peers_identity_capacity_and_empty_frames() {
        let x = element(1, true);
        let y = element(2, false);
        let z = element(3, true);
        let ty = Ty::Record {
            name: "Outer".into(),
            fields: vec![
                (
                    "inner".into(),
                    Ty::Record {
                        name: "Inner".into(),
                        fields: vec![("v".into(), Ty::U8), ("flag".into(), Ty::Bool)],
                    },
                ),
                ("bytes".into(), Ty::Array(Box::new(Ty::U8), 2)),
            ],
        };
        let p = SequenceProgram {
            shapes: vec![ty, Ty::U64, Ty::Bool],
            locals: vec![
                LocalDecl {
                    kind: LocalKind::Owner(OwnerType::vector(0)),
                    mutable: true,
                },
                LocalDecl {
                    kind: LocalKind::Owner(OwnerType::vector(0)),
                    mutable: true,
                },
                LocalDecl {
                    kind: LocalKind::Owner(OwnerType::vector(0)),
                    mutable: true,
                },
                LocalDecl {
                    kind: LocalKind::Value(2),
                    mutable: true,
                },
                LocalDecl {
                    kind: LocalKind::Value(0),
                    mutable: false,
                },
                LocalDecl {
                    kind: LocalKind::Value(0),
                    mutable: false,
                },
                LocalDecl {
                    kind: LocalKind::Value(0),
                    mutable: false,
                },
                LocalDecl {
                    kind: LocalKind::Value(0),
                    mutable: false,
                },
                LocalDecl {
                    kind: LocalKind::Value(0),
                    mutable: false,
                },
            ],
            entry: 0,
            result: None,
            blocks: vec![
                Block {
                    ops: vec![
                        Op::Empty { owner: 0 },
                        Op::Empty { owner: 1 },
                        Op::Empty { owner: 2 },
                        reserve(0, 3),
                        reserve(1, 1),
                    ],
                    exit: Exit::TryReplace {
                        owner: 0,
                        index: literal(1, Value::U64(0)),
                        value: literal(0, z.clone()),
                        dest: 4,
                        some_block: 1,
                        none_block: 2,
                    },
                },
                Block {
                    ops: vec![],
                    exit: Exit::TryPop {
                        owner: 0,
                        dest: 5,
                        some_block: 2,
                        none_block: 3,
                    },
                },
                Block {
                    ops: vec![],
                    exit: Exit::TryReplace {
                        owner: 0,
                        index: literal(1, Value::U64(u64::MAX)),
                        value: literal(0, y.clone()),
                        dest: 6,
                        some_block: 3,
                        none_block: 4,
                    },
                },
                Block {
                    ops: vec![],
                    exit: Exit::TryPop {
                        owner: 2,
                        dest: 7,
                        some_block: 4,
                        none_block: 5,
                    },
                },
                Block {
                    ops: vec![],
                    exit: Exit::TryPop {
                        owner: 0,
                        dest: 8,
                        some_block: 5,
                        none_block: 6,
                    },
                },
                Block {
                    ops: vec![],
                    exit: Exit::Goto(6),
                },
                Block {
                    ops: vec![
                        Op::Drop { owner: 0 },
                        Op::Drop { owner: 1 },
                        Op::Drop { owner: 2 },
                    ],
                    exit: Exit::Return(None),
                },
            ],
        };
        let checked = ir::check(&p).unwrap();
        let mut ctx = Context {
            shapes: &p.shapes,
            locals: &p.locals,
            checked: &checked,
            work: MAX_PROOF_WORK,
        };
        let mut state = State {
            slots: vec![None; p.locals.len()],
            live: BTreeMap::new(),
            next_id: 0,
            growth: vec![],
        };
        for (index, op) in p.blocks[0].ops.iter().enumerate() {
            ctx.apply(
                &mut state,
                op,
                SequenceSite {
                    block: 0,
                    op: Some(index),
                },
            )
            .unwrap();
        }
        let site = SequenceSite { block: 0, op: None };
        let before = state.clone();
        assert!(!ctx.try_pop(&mut state, 0, 4, site).unwrap());
        assert!(
            !ctx.try_replace(
                &mut state,
                0,
                &literal(1, Value::U64(0)),
                &literal(0, z.clone()),
                4,
                site
            )
            .unwrap()
        );
        assert_eq!(state.slots, before.slots);
        assert_eq!(state.live, before.live);
        assert_eq!(state.growth, before.growth);
        assert_eq!(state.next_id, before.next_id);
        // Select representative successful prefixes in the same abstract
        // typed model; then check each operation's exact local frame.
        for (owner, value) in [(0, x.clone()), (0, y.clone()), (1, z.clone())] {
            ctx.apply(
                &mut state,
                &Op::Push {
                    owner,
                    value: literal(0, value),
                    success: 3,
                },
                site,
            )
            .unwrap();
        }
        let before = state.clone();
        assert!(
            ctx.try_replace(
                &mut state,
                0,
                &literal(1, Value::U64(0)),
                &literal(0, z.clone()),
                4,
                site
            )
            .unwrap()
        );
        assert_eq!(state.live[&0].prefix, [z.clone(), y.clone()]);
        assert_eq!(state.live[&0].capacity, 3);
        assert_eq!(
            state.slots[4],
            Some(Slot::Value(TypedValue { shape: 0, value: x }))
        );
        assert_eq!(state.live[&1], before.live[&1]);
        assert_eq!(state.live[&2], before.live[&2]);
        assert!(ctx.try_pop(&mut state, 0, 5, site).unwrap());
        assert_eq!(state.live[&0].prefix.as_slice(), std::slice::from_ref(&z));
        assert_eq!(
            state.slots[5],
            Some(Slot::Value(TypedValue {
                shape: 0,
                value: y.clone()
            }))
        );
        let after = state.clone();
        assert!(
            !ctx.try_replace(
                &mut state,
                0,
                &literal(1, Value::U64(u64::MAX)),
                &literal(0, y),
                6,
                site
            )
            .unwrap()
        );
        assert!(!ctx.try_pop(&mut state, 2, 7, site).unwrap());
        assert_eq!(state.live, after.live);
        assert_eq!(state.slots, after.slots);
        assert!(ctx.try_pop(&mut state, 0, 8, site).unwrap());
        assert!(state.live[&0].prefix.is_empty());
        assert_eq!(state.live[&0].capacity, 3);
        assert_eq!(state.live[&1], before.live[&1]);
        assert_eq!(state.live[&2], before.live[&2]);
        assert_eq!(&state.slots[..4], &before.slots[..4]);
        assert_eq!(state.growth, before.growth);
        assert_eq!(state.next_id, before.next_id);
    }

    #[test]
    fn exact_identity_prefix_snapshot_and_peer_frames_on_each_transition() {
        let x = element(7, true);
        let y = element(255, false);
        let ty = Ty::Record {
            name: "Outer".into(),
            fields: vec![
                (
                    "inner".into(),
                    Ty::Record {
                        name: "Inner".into(),
                        fields: vec![("v".into(), Ty::U8), ("flag".into(), Ty::Bool)],
                    },
                ),
                ("bytes".into(), Ty::Array(Box::new(Ty::U8), 2)),
            ],
        };
        let push = |owner, value| Op::Push {
            owner,
            value: literal(0, value),
            success: 3,
        };
        let p = SequenceProgram {
            shapes: vec![ty, Ty::U64, Ty::Bool],
            locals: vec![
                LocalDecl {
                    kind: LocalKind::Owner(OwnerType::vector(0)),
                    mutable: true,
                },
                LocalDecl {
                    kind: LocalKind::Owner(OwnerType::vector(0)),
                    mutable: true,
                },
                LocalDecl {
                    kind: LocalKind::Owner(OwnerType::vector(0)),
                    mutable: true,
                },
                LocalDecl {
                    kind: LocalKind::Value(2),
                    mutable: true,
                },
                LocalDecl {
                    kind: LocalKind::Value(0),
                    mutable: false,
                },
                LocalDecl {
                    kind: LocalKind::Owner(OwnerType::vector(0)),
                    mutable: true,
                },
            ],
            entry: 0,
            result: Some(0),
            blocks: vec![Block {
                ops: vec![
                    Op::Empty { owner: 0 }, // 0
                    Op::Empty { owner: 1 }, // 1
                    reserve(0, 1),          // 2
                    reserve(1, 1),          // 3
                    push(0, x.clone()),     // 4
                    push(1, x.clone()),     // 5
                    Op::At {
                        owner: 0,
                        index: literal(1, Value::U64(0)),
                        dest: 4,
                    }, // 6
                    push(0, y.clone()),     // 7 full, unchanged
                    reserve(0, 0),          // 8 no-op, no response
                    Op::Move { source: 0, dest: 2 }, // 9 same identity
                    reserve(2, 2),          // 10 exact growth or denial frame
                    push(2, y.clone()),     // 11 exact append
                    Op::Drop { owner: 1 },  // 12
                    Op::Drop { owner: 2 },  // 13
                    Op::Empty { owner: 5 }, // 14 fresh generation
                    Op::Drop { owner: 5 },  // 15
                ],
                exit: Exit::Return(Some(Operand::Local(4))),
            }],
        };
        let checked = ir::check(&p).unwrap();
        let mut ctx = Context {
            shapes: &p.shapes,
            locals: &p.locals,
            checked: &checked,
            work: MAX_PROOF_WORK,
        };
        let mut state = State {
            slots: vec![None; p.locals.len()],
            live: BTreeMap::new(),
            next_id: 0,
            growth: vec![],
        };
        for (index, op) in p.blocks[0].ops.iter().enumerate() {
            let before = state.clone();
            let site = SequenceSite {
                block: 0,
                op: Some(index),
            };
            let denied = ctx.apply(&mut state, op, site).unwrap();
            if let Some(denied) = denied {
                assert_eq!(
                    denied.live, before.live,
                    "denial preserves every prior owner exactly"
                );
                assert_eq!(denied.next_id, before.next_id);
                assert_eq!(denied.growth.len(), before.growth.len() + 1);
                assert_eq!(
                    denied.slots[3],
                    Some(Slot::Value(TypedValue {
                        shape: 2,
                        value: Value::Bool(false)
                    }))
                );
                let id = match op {
                    Op::ReserveTo { owner, .. } => ctx.owner(&before, *owner, true, site).unwrap(),
                    _ => panic!("only growth forks"),
                };
                for (other, old) in &before.live {
                    let actual = &state.live[other];
                    if *other == id {
                        assert_eq!(actual.shape, old.shape);
                        assert_eq!(actual.prefix, old.prefix);
                    } else {
                        assert_eq!(actual, old);
                    }
                }
            } else {
                assert_eq!(state.growth, before.growth);
            }
            match index {
                1 => {
                    assert_eq!(state.next_id, 2);
                    assert_ne!(state.slots[0], state.slots[1]);
                }
                5 => {
                    assert_eq!(state.live[&0], state.live[&1]);
                    assert_ne!(state.slots[0], state.slots[1]);
                }
                7 | 8 => {
                    assert_eq!(state.live, before.live);
                }
                9 => {
                    assert_eq!(state.slots[0], Some(Slot::Spent));
                    assert_eq!(state.slots[2], before.slots[0]);
                    assert_eq!(state.live, before.live);
                }
                11 => {
                    assert_eq!(state.live[&0].prefix, [x.clone(), y.clone()]);
                    assert_eq!(state.live[&1].prefix.as_slice(), std::slice::from_ref(&x));
                    assert_eq!(
                        state.slots[4],
                        Some(Slot::Value(TypedValue {
                            shape: 0,
                            value: x.clone()
                        }))
                    );
                }
                14 => {
                    assert_eq!(state.slots[5], Some(Slot::Owner(2)));
                    assert_eq!(state.next_id, 3);
                }
                _ => {}
            }
        }
        assert!(state.live.is_empty());
    }
}

//! Standalone *mathematical* byte transactions for a prepared one-frame
//! sequence. This is not a graph evaluator, runtime, native admission, or
//! model of physical allocations. The ordinary typed reference is separate.
use crate::{NativeSequenceLayout, PreparedNativeSequence};
use rable_mir::LocalId;
use rable_mir::owned_sequence::{
    self as ir, LoanMode, LocalKind, OwnerFlavor, OwnerType, ShapeId, Value,
};
use rable_semantics::resource_reference::ReserveResponse;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequenceByteSnapshot {
    pub local: LocalId,
    pub identity: u64,
    pub shape: ShapeId,
    pub byte_capacity: u64,
    pub initialized: Vec<u8>,
}

/// Only the composed mathematical model uses this flavor-bearing snapshot.
/// The original Vector/native snapshot and its public ABI remain unchanged.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedByteOwnerSnapshot {
    pub local: LocalId,
    pub identity: u64,
    pub shape: ShapeId,
    pub flavor: OwnerFlavor,
    pub byte_capacity: u64,
    pub initialized: Vec<u8>,
}
impl TypedByteOwnerSnapshot {
    pub fn owner_type(&self) -> OwnerType {
        OwnerType {
            shape: self.shape,
            flavor: self.flavor,
        }
    }
    pub(crate) fn legacy_vector(self) -> SequenceByteSnapshot {
        // Only used by the sealed original vector-only preparation adapter.
        debug_assert_eq!(self.flavor, OwnerFlavor::Vector);
        SequenceByteSnapshot {
            local: self.local,
            identity: self.identity,
            shape: self.shape,
            byte_capacity: self.byte_capacity,
            initialized: self.initialized,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SequenceByteReserve {
    pub success: bool,
    pub consumed: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SequenceByteError {
    WrongRole,
    WrongType,
    Occupied,
    NotLive,
    OutsideProfile,
    Uninitialized,
    MissingResponse,
    Limit,
    Invariant,
}

type R<T> = Result<T, SequenceByteError>;

/// Exact internal owner slot in one source activation. The evaluator is
/// responsible for binding each activation to one immutable function; a
/// storage key is mathematical metadata, not an address or authority.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct ByteOwnerPlace {
    pub(crate) activation: usize,
    pub(crate) function: ir::FunctionId,
    pub(crate) local: LocalId,
}

impl ByteOwnerPlace {
    fn closed(local: LocalId) -> Self {
        Self {
            activation: 0,
            function: 0,
            local,
        }
    }
}

/// Only an internal immutable checked-layout consumer supplies this view.
/// The public adapter continues to require the original sealed one-frame
/// preparation; no caller gains a constructor over arbitrary graph/layouts.
pub(crate) trait ByteOwnerLayouts {
    fn module(&self) -> &ir::SequenceModule;
    fn layout(&self, shape: ShapeId) -> Option<&NativeSequenceLayout<'_>>;
    fn allows_text(&self) -> bool {
        false
    }
    fn allows_loans(&self) -> bool {
        false
    }
}

impl ByteOwnerLayouts for PreparedNativeSequence<'_> {
    fn module(&self) -> &ir::SequenceModule {
        self.verified_module().module()
    }
    fn layout(&self, shape: ShapeId) -> Option<&NativeSequenceLayout<'_>> {
        PreparedNativeSequence::layout(self, shape)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ByteLoanBinding {
    pub(crate) lender: ByteOwnerPlace,
    pub(crate) holder: ByteOwnerPlace,
    pub(crate) mode: LoanMode,
    pub(crate) before: TypedByteOwnerSnapshot,
}
/// The same mathematical byte transactions may be indexed by multiple
/// activation-local roles internally. One monotonically minted identity
/// namespace and live-owner budget cover the whole store. Snapshots cannot
/// be imported to create an owner; transfers move the actual cell once.
#[derive(Debug)]
pub(crate) struct ByteOwnerStorage<'a, L: ByteOwnerLayouts + ?Sized> {
    plan: &'a L,
    owners: BTreeMap<ByteOwnerPlace, TypedByteOwnerSnapshot>,
    /// Typed extension only: a previously initialized owner role is not a
    /// fresh destination even after its actual descriptor has moved/dropped.
    produced: BTreeSet<ByteOwnerPlace>,
    loans: BTreeMap<ByteOwnerPlace, ByteLoanBinding>,
    next: u64,
    remaining: usize,
}

impl<'a, L: ByteOwnerLayouts + ?Sized> ByteOwnerStorage<'a, L> {
    pub(crate) fn new(plan: &'a L) -> Self {
        Self {
            plan,
            owners: BTreeMap::new(),
            produced: BTreeSet::new(),
            loans: BTreeMap::new(),
            next: 0,
            remaining: ir::MAX_WORK,
        }
    }

    /// Complete live storage observation with fully qualified roles. It
    /// conveys no authority and cannot be reinserted into the store.
    pub(crate) fn snapshots(&self) -> Vec<(ByteOwnerPlace, TypedByteOwnerSnapshot)> {
        self.owners
            .iter()
            .map(|(&place, owner)| (place, owner.clone()))
            .collect()
    }

    /// Mathematical creation frontier, used to distinguish a newly minted
    /// callee result from a passed owner. No setter or snapshot import.
    pub(crate) fn identity_frontier(&self) -> u64 {
        self.next
    }

    pub(crate) fn snapshot(&self, place: ByteOwnerPlace) -> R<TypedByteOwnerSnapshot> {
        self.owner(place, false).cloned()
    }

    pub(crate) fn loan_bindings(&self) -> impl Iterator<Item = &ByteLoanBinding> {
        self.loans.values()
    }
    fn role(&self, local: ByteOwnerPlace, write: bool) -> R<OwnerType> {
        let declaration = self
            .plan
            .module()
            .functions
            .get(local.function)
            .and_then(|function| function.locals.get(local.local))
            .ok_or(SequenceByteError::WrongRole)?;
        match declaration.kind {
            LocalKind::Owner(owner) if !write || declaration.mutable => {
                if owner.flavor == OwnerFlavor::Utf8Text
                    && (!self.plan.allows_text()
                        || self.plan.module().shapes.get(owner.shape) != Some(&rable_mir::Ty::U8)
                        || self
                            .plan
                            .layout(owner.shape)
                            .is_none_or(|l| l.stride() != 1))
                {
                    return Err(SequenceByteError::WrongRole);
                }
                Ok(owner)
            }
            _ => Err(SequenceByteError::WrongRole),
        }
    }

    fn charge(&mut self, n: usize) -> R<()> {
        // Separate byte work budget; a small source graph alone does not
        // allow an unbounded sequence of transaction calls.
        self.remaining = self
            .remaining
            .checked_sub(n.max(1))
            .ok_or(SequenceByteError::Limit)?;
        Ok(())
    }

    fn owner(&self, local: ByteOwnerPlace, write: bool) -> R<&TypedByteOwnerSnapshot> {
        let role = if let Some(binding) = self.loans.get(&local) {
            if !self.plan.allows_loans()
                || (write && binding.mode != LoanMode::Exclusive)
                || self.owners.contains_key(&binding.lender)
                || self
                    .plan
                    .module()
                    .functions
                    .get(local.function)
                    .and_then(|f| f.locals.get(local.local))
                    .is_none_or(|d| {
                        d.kind.loan() != Some((binding.mode, binding.before.shape)) || d.mutable
                    })
            {
                return Err(SequenceByteError::WrongRole);
            }
            OwnerType::vector(binding.before.shape)
        } else {
            self.role(local, write)?
        };
        let owner = self.owners.get(&local).ok_or(SequenceByteError::NotLive)?;
        if owner.owner_type() != role
            || owner.local != local.local
            || self
                .loans
                .get(&local)
                .is_some_and(|b| b.before.identity != owner.identity)
            || (owner.flavor == OwnerFlavor::Utf8Text && !self.valid_text(owner)?)
        {
            return Err(SequenceByteError::Invariant);
        }
        Ok(owner)
    }

    fn vector(&self, local: ByteOwnerPlace, write: bool) -> R<&TypedByteOwnerSnapshot> {
        let owner = self.owner(local, write)?;
        if owner.flavor != OwnerFlavor::Vector {
            return Err(SequenceByteError::WrongRole);
        }
        Ok(owner)
    }
    fn text(&self, local: ByteOwnerPlace) -> R<&TypedByteOwnerSnapshot> {
        let owner = self.owner(local, false)?;
        if owner.flavor != OwnerFlavor::Utf8Text {
            return Err(SequenceByteError::WrongRole);
        }
        Ok(owner)
    }
    fn valid_text(&self, owner: &TypedByteOwnerSnapshot) -> R<bool> {
        let layout = self
            .plan
            .layout(owner.shape)
            .ok_or(SequenceByteError::Invariant)?;
        if !self.plan.allows_text()
            || layout.ty() != &rable_mir::Ty::U8
            || layout.stride() != 1
            || owner.initialized.len() as u64 > owner.byte_capacity
            || owner.byte_capacity > layout.byte_capacity()
        {
            return Err(SequenceByteError::Invariant);
        }
        // Independent of the typed proof's scalar grammar, and never examines
        // spare capacity or previously removed bytes.
        Ok(std::str::from_utf8(&owner.initialized).is_ok())
    }
    pub(crate) fn fresh(&self, local: ByteOwnerPlace) -> bool {
        !self.owners.contains_key(&local)
            && !self.loans.values().any(|b| b.lender == local)
            && (!(self.plan.allows_text() || self.plan.allows_loans())
                || !self.produced.contains(&local))
    }
    fn mark_produced(&mut self, local: ByteOwnerPlace) {
        if self.plan.allows_text() || self.plan.allows_loans() {
            self.produced.insert(local);
        }
    }
    pub(crate) fn create(&mut self, local: ByteOwnerPlace) -> R<()> {
        self.charge(1)?;
        let role = self.role(local, false)?;
        if role.flavor != OwnerFlavor::Vector {
            return Err(SequenceByteError::WrongRole);
        }
        let shape = role.shape;
        if !self.fresh(local) {
            return Err(SequenceByteError::Occupied);
        }
        if self.owners.len() >= ir::MAX_LIVE_OWNERS {
            return Err(SequenceByteError::Limit);
        }
        let identity = self.next;
        self.next = self.next.checked_add(1).ok_or(SequenceByteError::Limit)?;
        self.owners.insert(
            local,
            TypedByteOwnerSnapshot {
                local: local.local,
                identity,
                shape,
                flavor: OwnerFlavor::Vector,
                byte_capacity: 0,
                initialized: vec![],
            },
        );
        self.mark_produced(local);
        Ok(())
    }

    pub(crate) fn reserve_to(
        &mut self,
        local: ByteOwnerPlace,
        elements: u64,
        response: Option<ReserveResponse>,
    ) -> R<SequenceByteReserve> {
        let owner = self.vector(local, true)?;
        let layout = self
            .plan
            .layout(owner.shape)
            .ok_or(SequenceByteError::Invariant)?;
        let bytes = layout
            .byte_count(elements)
            .ok_or(SequenceByteError::OutsideProfile)?;
        let old_capacity = owner.byte_capacity;
        self.charge(1)?;
        if bytes <= old_capacity {
            return Ok(SequenceByteReserve {
                success: true,
                consumed: false,
            });
        }
        let response = response.ok_or(SequenceByteError::MissingResponse)?;
        let success = response == ReserveResponse::Available;
        if success {
            self.owners
                .get_mut(&local)
                .ok_or(SequenceByteError::Invariant)?
                .byte_capacity = bytes;
        }
        Ok(SequenceByteReserve {
            success,
            consumed: true,
        })
    }

    pub(crate) fn push(&mut self, local: ByteOwnerPlace, value: &Value) -> R<bool> {
        let owner = self.vector(local, true)?;
        let shape = owner.shape;
        let layout = self
            .plan
            .layout(owner.shape)
            .ok_or(SequenceByteError::Invariant)?;
        let bytes = layout
            .encode_copy_bytes(value)
            .ok_or(SequenceByteError::WrongType)?;
        self.push_packed(local, shape, &bytes)
    }

    // Internal mathematical byte operand, not a source address or a runtime
    // capability. The exact owner shape is checked again at the boundary.
    pub(crate) fn push_packed(
        &mut self,
        local: ByteOwnerPlace,
        shape: ShapeId,
        bytes: &[u8],
    ) -> R<bool> {
        let owner = self.vector(local, true)?;
        if owner.shape != shape {
            return Err(SequenceByteError::WrongType);
        }
        let layout = self
            .plan
            .layout(shape)
            .ok_or(SequenceByteError::Invariant)?;
        layout
            .decode_copy_bytes(bytes)
            .ok_or(SequenceByteError::WrongType)?;
        let old_len = owner.initialized.len() as u64;
        let end = old_len
            .checked_add(layout.stride())
            .ok_or(SequenceByteError::Limit)?;
        let capacity = owner.byte_capacity;
        self.charge(bytes.len())?;
        if end > capacity {
            return Ok(false);
        }
        // Whole stride was validated before the first byte. No model event
        // or other operation can observe an incomplete element. Every byte
        // append lies below the checked extent; there is no ordinary partial
        // false result, implicit reserve, or fabricated byte.
        let owner = self
            .owners
            .get_mut(&local)
            .ok_or(SequenceByteError::Invariant)?;
        for &byte in bytes {
            owner.initialized.push(byte);
        }
        Ok(true)
    }

    pub(crate) fn len(&self, local: ByteOwnerPlace) -> R<u64> {
        self.vector(local, false)?;
        self.owner_len(local)
    }
    fn owner_len(&self, local: ByteOwnerPlace) -> R<u64> {
        let owner = self.owner(local, false)?;
        let stride = self
            .plan
            .layout(owner.shape)
            .ok_or(SequenceByteError::Invariant)?
            .stride();
        let size = owner.initialized.len() as u64;
        if !size.is_multiple_of(stride) {
            return Err(SequenceByteError::Invariant);
        }
        Ok(size / stride)
    }

    pub(crate) fn read_copy(&mut self, local: ByteOwnerPlace, index: u64) -> R<Value> {
        let (shape, bytes) = self.read_packed(local, index)?;
        self.plan
            .layout(shape)
            .ok_or(SequenceByteError::Invariant)?
            .decode_copy_bytes(&bytes)
            .ok_or(SequenceByteError::Invariant)
    }

    pub(crate) fn read_packed(
        &mut self,
        local: ByteOwnerPlace,
        index: u64,
    ) -> R<(ShapeId, Vec<u8>)> {
        self.vector(local, false)?;
        self.owner_read_packed(local, index)
    }
    fn owner_read_packed(&mut self, local: ByteOwnerPlace, index: u64) -> R<(ShapeId, Vec<u8>)> {
        let owner = self.owner(local, false)?;
        let shape = owner.shape;
        let layout = self
            .plan
            .layout(owner.shape)
            .ok_or(SequenceByteError::Invariant)?;
        let range = layout
            .initialized_element_range(index, self.owner_len(local)?)
            .ok_or(SequenceByteError::Uninitialized)?;
        let bytes = owner
            .initialized
            .get(range.start as usize..range.end as usize)
            .ok_or(SequenceByteError::Invariant)?
            .to_vec();
        layout
            .decode_copy_bytes(&bytes)
            .ok_or(SequenceByteError::Invariant)?;
        let width = layout.stride() as usize;
        self.charge(width)?;
        Ok((shape, bytes))
    }

    /// Mathematical replacement of exactly one initialized element. Validate
    /// even the unused operand on None, and compare the logical index before
    /// scaling (u64::MAX is an ordinary out-of-range index, not overflow).
    /// All fallible checks and byte work charges precede the sole write.
    pub(crate) fn replace_packed(
        &mut self,
        local: ByteOwnerPlace,
        index: u64,
        shape: ShapeId,
        bytes: &[u8],
    ) -> R<Option<Vec<u8>>> {
        self.role(local, true)?;
        let owner = self.vector(local, true)?;
        if owner.shape != shape {
            return Err(SequenceByteError::WrongType);
        }
        let layout = self
            .plan
            .layout(shape)
            .ok_or(SequenceByteError::Invariant)?;
        layout
            .decode_copy_bytes(bytes)
            .ok_or(SequenceByteError::WrongType)?;
        let len = self.len(local)?;
        if owner.initialized.len() as u64 > owner.byte_capacity
            || owner.byte_capacity > layout.byte_capacity()
            || !owner.byte_capacity.is_multiple_of(layout.stride())
        {
            return Err(SequenceByteError::Invariant);
        }
        if index >= len {
            self.charge(bytes.len())?;
            return Ok(None);
        }
        let range = layout
            .initialized_element_range(index, len)
            .ok_or(SequenceByteError::Invariant)?;
        let range = range.start as usize..range.end as usize;
        let old = owner
            .initialized
            .get(range.clone())
            .ok_or(SequenceByteError::Invariant)?
            .to_vec();
        layout
            .decode_copy_bytes(&old)
            .ok_or(SequenceByteError::Invariant)?;
        self.charge(
            bytes
                .len()
                .checked_add(old.len())
                .ok_or(SequenceByteError::Limit)?,
        )?;
        let owner = self
            .owners
            .get_mut(&local)
            .ok_or(SequenceByteError::Invariant)?;
        let target = owner
            .initialized
            .get_mut(range)
            .ok_or(SequenceByteError::Invariant)?;
        if target.len() != bytes.len() {
            return Err(SequenceByteError::Invariant);
        }
        target.copy_from_slice(bytes);
        Ok(Some(old))
    }

    /// Mathematical removal of exactly the last initialized element. The
    /// backing identity/capacity is unchanged; spare storage is not exposed.
    /// No allocator response, hidden write, or partially published value.
    pub(crate) fn pop_packed(
        &mut self,
        local: ByteOwnerPlace,
        shape: ShapeId,
    ) -> R<Option<Vec<u8>>> {
        self.role(local, true)?;
        let owner = self.vector(local, true)?;
        if owner.shape != shape {
            return Err(SequenceByteError::WrongType);
        }
        let layout = self
            .plan
            .layout(shape)
            .ok_or(SequenceByteError::Invariant)?;
        let len = self.len(local)?;
        if owner.initialized.len() as u64 > owner.byte_capacity
            || owner.byte_capacity > layout.byte_capacity()
            || !owner.byte_capacity.is_multiple_of(layout.stride())
        {
            return Err(SequenceByteError::Invariant);
        }
        if len == 0 {
            self.charge(1)?;
            return Ok(None);
        }
        let range = layout
            .initialized_element_range(len.checked_sub(1).ok_or(SequenceByteError::Invariant)?, len)
            .ok_or(SequenceByteError::Invariant)?;
        let start = usize::try_from(range.start).map_err(|_| SequenceByteError::Limit)?;
        let end = usize::try_from(range.end).map_err(|_| SequenceByteError::Limit)?;
        if end != owner.initialized.len() {
            return Err(SequenceByteError::Invariant);
        }
        let old = owner
            .initialized
            .get(start..end)
            .ok_or(SequenceByteError::Invariant)?
            .to_vec();
        layout
            .decode_copy_bytes(&old)
            .ok_or(SequenceByteError::Invariant)?;
        self.charge(old.len())?;
        // All fallible extent/encoding/work checks precede this one logical
        // truncation. No record can be visible partially removed.
        self.owners
            .get_mut(&local)
            .ok_or(SequenceByteError::Invariant)?
            .initialized
            .truncate(start);
        Ok(Some(old))
    }

    pub(crate) fn text_len(&mut self, local: ByteOwnerPlace) -> R<u64> {
        let len = self.text(local)?.initialized.len();
        self.charge(len + 1)?;
        Ok(len as u64)
    }
    pub(crate) fn append_text(
        &mut self,
        dst: ByteOwnerPlace,
        src: ByteOwnerPlace,
        response: Option<ReserveResponse>,
    ) -> R<crate::ComposedTextAppend> {
        if dst == src || dst.activation != src.activation || dst.function != src.function {
            return Err(SequenceByteError::WrongRole);
        }
        let a = self.owner(dst, true)?;
        let b = self.owner(src, false)?;
        if a.flavor != OwnerFlavor::Utf8Text
            || b.flavor != OwnerFlavor::Utf8Text
            || a.identity == b.identity
        {
            return Err(SequenceByteError::WrongRole);
        }
        let cost = a
            .initialized
            .len()
            .checked_add(b.initialized.len())
            .ok_or(SequenceByteError::Limit)?;
        let layout = self
            .plan
            .layout(a.shape)
            .ok_or(SequenceByteError::Invariant)?;
        let result = crate::composed_text_append::append_checked_text(layout, a, b, response)?;
        self.charge(cost.checked_add(1).ok_or(SequenceByteError::Limit)?)?;
        if result.outcome == crate::TextAppendOutcome::Appended {
            *self
                .owners
                .get_mut(&dst)
                .ok_or(SequenceByteError::Invariant)? = result.destination.clone();
        }
        Ok(result)
    }
    pub(crate) fn text_read_packed(
        &mut self,
        local: ByteOwnerPlace,
        index: u64,
    ) -> R<(ShapeId, Vec<u8>)> {
        let len = self.text(local)?.initialized.len();
        self.charge(len + 1)?;
        self.owner_read_packed(local, index)
    }
    pub(crate) fn try_from_utf8(
        &mut self,
        source: ByteOwnerPlace,
        ok_dest: ByteOwnerPlace,
        err_dest: ByteOwnerPlace,
    ) -> R<bool> {
        let owner = self.vector(source, false)?;
        let shape = owner.shape;
        if source == ok_dest
            || source == err_dest
            || ok_dest == err_dest
            || source.activation != ok_dest.activation
            || source.activation != err_dest.activation
            || source.function != ok_dest.function
            || source.function != err_dest.function
            || self.role(ok_dest, false)? != OwnerType::text(shape)
            || self.role(err_dest, false)? != OwnerType::vector(shape)
        {
            return Err(SequenceByteError::WrongRole);
        }
        let declaration = |place: ByteOwnerPlace| {
            &self.plan.module().functions[place.function].locals[place.local]
        };
        if declaration(ok_dest).mutable || declaration(err_dest).mutable {
            return Err(SequenceByteError::WrongRole);
        }
        if !self.fresh(ok_dest) || !self.fresh(err_dest) {
            return Err(SequenceByteError::Occupied);
        }
        let valid = self.valid_text(owner)?;
        self.charge(owner.initialized.len() + 1)?;
        let (dest, flavor) = if valid {
            (ok_dest, OwnerFlavor::Utf8Text)
        } else {
            (err_dest, OwnerFlavor::Vector)
        };
        self.retag(source, dest, flavor)?;
        Ok(valid)
    }
    pub(crate) fn convert_into_bytes(
        &mut self,
        source: ByteOwnerPlace,
        dest: ByteOwnerPlace,
    ) -> R<()> {
        let owner = self.text(source)?;
        if source == dest
            || source.activation != dest.activation
            || source.function != dest.function
            || self.role(dest, false)? != OwnerType::vector(owner.shape)
        {
            return Err(SequenceByteError::WrongRole);
        }
        if !self.fresh(dest) {
            return Err(SequenceByteError::Occupied);
        }
        self.charge(owner.initialized.len() + 1)?;
        self.retag(source, dest, OwnerFlavor::Vector)
    }
    fn retag(
        &mut self,
        source: ByteOwnerPlace,
        dest: ByteOwnerPlace,
        flavor: OwnerFlavor,
    ) -> R<()> {
        // All role/extent/UTF8/work checks precede the sole cell relocation.
        let mut cell = self
            .owners
            .remove(&source)
            .ok_or(SequenceByteError::Invariant)?;
        cell.local = dest.local;
        cell.flavor = flavor;
        self.owners.insert(dest, cell);
        self.mark_produced(dest);
        Ok(())
    }

    pub(crate) fn transfer(&mut self, source: ByteOwnerPlace, dest: ByteOwnerPlace) -> R<()> {
        self.role(source, false)?;
        let source_owner = self.owner(source, false)?.owner_type();
        if source_owner != self.role(dest, false)? {
            return Err(SequenceByteError::WrongType);
        }
        if !self.fresh(dest) {
            return Err(SequenceByteError::Occupied);
        }
        self.charge(1)?;
        let mut owner = self
            .owners
            .remove(&source)
            .ok_or(SequenceByteError::Invariant)?;
        owner.local = dest.local;
        self.owners.insert(dest, owner);
        self.mark_produced(dest);
        Ok(())
    }

    pub(crate) fn retire(&mut self, local: ByteOwnerPlace) -> R<TypedByteOwnerSnapshot> {
        self.role(local, false)?;
        self.owner(local, false)?;
        self.charge(1)?;
        self.owners
            .remove(&local)
            .ok_or(SequenceByteError::Invariant)
    }

    /// Scoped profile only. Validate every actual/destination before moving
    /// any descriptor. Loans are holder-indexed and reserve the lender role;
    /// the before value is observation data and cannot mint a new cell.
    pub(crate) fn begin_packet(
        &mut self,
        moves: &[(ByteOwnerPlace, ByteOwnerPlace, Option<LoanMode>)],
    ) -> R<Vec<ByteLoanBinding>> {
        if !self.plan.allows_loans() {
            return Err(SequenceByteError::OutsideProfile);
        }
        let mut sources = BTreeSet::new();
        let mut destinations = BTreeSet::new();
        let mut new_loans = Vec::new();
        let mut cost = 1usize;
        for &(from, to, mode) in moves {
            let shape = self.role(from, mode == Some(LoanMode::Exclusive))?;
            let actual = self.owner(from, false)?;
            if shape.flavor != OwnerFlavor::Vector
                || actual.owner_type() != shape
                || from.activation >= to.activation
                || !sources.insert(from)
                || !destinations.insert(to)
                || !self.fresh(to)
            {
                return Err(SequenceByteError::WrongRole);
            }
            let decl = self
                .plan
                .module()
                .functions
                .get(to.function)
                .and_then(|f| f.locals.get(to.local))
                .ok_or(SequenceByteError::WrongRole)?;
            if decl.mutable {
                return Err(SequenceByteError::WrongRole);
            }
            if let Some(mode) = mode {
                if decl.kind.loan() != Some((mode, shape.shape)) {
                    return Err(SequenceByteError::WrongType);
                }
                new_loans.push(ByteLoanBinding {
                    lender: from,
                    holder: to,
                    mode,
                    before: actual.clone(),
                });
            } else if decl.kind.owner_type() != Some(shape) {
                return Err(SequenceByteError::WrongType);
            }
            cost = cost
                .checked_add(actual.initialized.len() + 1)
                .ok_or(SequenceByteError::Limit)?;
        }
        if !sources.is_disjoint(&destinations) {
            return Err(SequenceByteError::WrongRole);
        }
        self.charge(cost)?;
        for &(from, to, _) in moves {
            let mut cell = self
                .owners
                .remove(&from)
                .ok_or(SequenceByteError::Invariant)?;
            cell.local = to.local;
            self.owners.insert(to, cell);
            self.mark_produced(to);
        }
        for binding in &new_loans {
            self.loans.insert(binding.holder, binding.clone());
        }
        Ok(new_loans)
    }
    fn loan_relation(binding: &ByteLoanBinding, current: &TypedByteOwnerSnapshot) -> bool {
        let old = &binding.before;
        current.identity == old.identity
            && current.owner_type() == old.owner_type()
            && match binding.mode {
                LoanMode::Shared => {
                    current.byte_capacity == old.byte_capacity
                        && current.initialized == old.initialized
                }
                LoanMode::Exclusive => {
                    current.byte_capacity >= old.byte_capacity
                        && current.initialized.starts_with(&old.initialized)
                }
            }
    }
    /// Close all actual loan cells jointly and (if present) transfer the
    /// independently owned return packet. Every source/dest is validated and
    /// work charged before the first move. Reserved lender is the only
    /// exception to fresh destination; it must match this exact live ledger.
    pub(crate) fn end_packet(
        &mut self,
        activation: usize,
        bindings: &[ByteLoanBinding],
        returned: Option<(ByteOwnerPlace, ByteOwnerPlace)>,
    ) -> R<Vec<TypedByteOwnerSnapshot>> {
        if !self.plan.allows_loans() {
            return Err(SequenceByteError::OutsideProfile);
        }
        let mut sources = BTreeSet::new();
        let mut destinations = BTreeSet::new();
        let mut after = Vec::new();
        let mut cost = 1usize;
        for binding in bindings {
            if binding.holder.activation != activation
                || self.loans.get(&binding.holder) != Some(binding)
                || self.owners.contains_key(&binding.lender)
                || !sources.insert(binding.holder)
                || !destinations.insert(binding.lender)
                || self.role(binding.lender, binding.mode == LoanMode::Exclusive)?
                    != binding.before.owner_type()
            {
                return Err(SequenceByteError::WrongRole);
            }
            let owner = self.owner(binding.holder, false)?;
            if !Self::loan_relation(binding, owner) {
                return Err(SequenceByteError::Invariant);
            }
            cost = cost
                .checked_add(owner.initialized.len() + 1)
                .ok_or(SequenceByteError::Limit)?;
            let mut observed = owner.clone();
            observed.local = binding.lender.local;
            after.push(observed);
        }
        if let Some((from, to)) = returned {
            let role = self.role(from, false)?;
            let cell = self.owner(from, false)?;
            if from.activation != activation
                || to.activation >= activation
                || role != self.role(to, false)?
                || role != cell.owner_type()
                || !self.fresh(to)
                || !sources.insert(from)
                || !destinations.insert(to)
            {
                return Err(SequenceByteError::WrongRole);
            }
            cost = cost
                .checked_add(cell.initialized.len() + 1)
                .ok_or(SequenceByteError::Limit)?;
        }
        if !sources.is_disjoint(&destinations)
            || self
                .owners
                .keys()
                .filter(|p| p.activation == activation)
                .any(|p| !sources.contains(p))
            || self
                .loans
                .keys()
                .filter(|p| p.activation == activation)
                .count()
                != bindings.len()
        {
            return Err(SequenceByteError::Invariant);
        }
        self.charge(cost)?;
        for binding in bindings {
            let mut cell = self
                .owners
                .remove(&binding.holder)
                .ok_or(SequenceByteError::Invariant)?;
            cell.local = binding.lender.local;
            self.owners.insert(binding.lender, cell);
            self.loans.remove(&binding.holder);
        }
        if let Some((from, to)) = returned {
            let mut cell = self
                .owners
                .remove(&from)
                .ok_or(SequenceByteError::Invariant)?;
            cell.local = to.local;
            self.owners.insert(to, cell);
            self.mark_produced(to);
        }
        Ok(after)
    }

    /// Independent structural check on the whole active frame. Does not
    /// prove or evaluate arbitrary source operations.
    pub(crate) fn well_formed(&self) -> bool {
        let mut seen = std::collections::BTreeSet::new();
        self.owners.len() <= ir::MAX_LIVE_OWNERS
            && (self.loans.is_empty() || self.plan.allows_loans())
            && self.loans.iter().all(|(p, b)| {
                *p == b.holder
                    && !self.owners.contains_key(&b.lender)
                    && self
                        .plan
                        .module()
                        .functions
                        .get(p.function)
                        .and_then(|f| f.locals.get(p.local))
                        .is_some_and(|d| {
                            d.kind.loan() == Some((b.mode, b.before.shape)) && !d.mutable
                        })
                    && self.role(b.lender, b.mode == LoanMode::Exclusive)
                        == Ok(b.before.owner_type())
                    && self
                        .owners
                        .get(p)
                        .is_some_and(|o| Self::loan_relation(b, o))
            })
            && self.owners.iter().all(|(&local, owner)| {
                let Some(layout) = self.plan.layout(owner.shape) else {
                    return false;
                };
                owner.local == local.local
                    && self.owner(local, false).is_ok()
                    && (!(self.plan.allows_text() || self.plan.allows_loans())
                        || self.produced.contains(&local))
                    && (owner.flavor == OwnerFlavor::Vector || self.valid_text(owner) == Ok(true))
                    && owner.identity < self.next
                    && seen.insert(owner.identity)
                    && owner.byte_capacity <= layout.byte_capacity()
                    && owner.byte_capacity.is_multiple_of(layout.stride())
                    && owner.initialized.len() as u64 <= owner.byte_capacity
                    && (owner.initialized.len() as u64).is_multiple_of(layout.stride())
                    && owner
                        .initialized
                        .chunks_exact(layout.stride() as usize)
                        .all(|bytes| layout.decode_copy_bytes(bytes).is_some())
            })
    }
}

/// Original sealed one-frame transaction adapter. All public methods and
/// observations retain their existing semantics and local IDs. The shared
/// core is never exposed to source or executable admission.
#[derive(Debug)]
pub struct SequenceByteTransactions<'a> {
    storage: ByteOwnerStorage<'a, PreparedNativeSequence<'a>>,
}

impl<'a> SequenceByteTransactions<'a> {
    pub fn new(plan: &'a PreparedNativeSequence<'a>) -> Self {
        Self {
            storage: ByteOwnerStorage::new(plan),
        }
    }
    /// Full frame at a complete operation boundary; no observation of spare
    /// storage or partial element writes. Snapshot data conveys no authority.
    pub fn snapshots(&self) -> Vec<SequenceByteSnapshot> {
        self.storage
            .snapshots()
            .into_iter()
            .map(|(_, owner)| owner.legacy_vector())
            .collect()
    }
    pub fn create(&mut self, local: LocalId) -> R<()> {
        self.storage.create(ByteOwnerPlace::closed(local))
    }
    pub fn reserve_to(
        &mut self,
        local: LocalId,
        elements: u64,
        response: Option<ReserveResponse>,
    ) -> R<SequenceByteReserve> {
        self.storage
            .reserve_to(ByteOwnerPlace::closed(local), elements, response)
    }
    pub fn push(&mut self, local: LocalId, value: &Value) -> R<bool> {
        self.storage.push(ByteOwnerPlace::closed(local), value)
    }
    pub(crate) fn push_packed(&mut self, local: LocalId, shape: ShapeId, bytes: &[u8]) -> R<bool> {
        self.storage
            .push_packed(ByteOwnerPlace::closed(local), shape, bytes)
    }
    pub fn len(&self, local: LocalId) -> R<u64> {
        self.storage.len(ByteOwnerPlace::closed(local))
    }
    pub fn read_copy(&mut self, local: LocalId, index: u64) -> R<Value> {
        self.storage.read_copy(ByteOwnerPlace::closed(local), index)
    }
    pub(crate) fn read_packed(&mut self, local: LocalId, index: u64) -> R<(ShapeId, Vec<u8>)> {
        self.storage
            .read_packed(ByteOwnerPlace::closed(local), index)
    }
    pub(crate) fn replace_packed(
        &mut self,
        local: LocalId,
        index: u64,
        shape: ShapeId,
        bytes: &[u8],
    ) -> R<Option<Vec<u8>>> {
        self.storage
            .replace_packed(ByteOwnerPlace::closed(local), index, shape, bytes)
    }

    pub(crate) fn pop_packed(&mut self, local: LocalId, shape: ShapeId) -> R<Option<Vec<u8>>> {
        self.storage
            .pop_packed(ByteOwnerPlace::closed(local), shape)
    }

    pub fn transfer(&mut self, source: LocalId, dest: LocalId) -> R<()> {
        self.storage
            .transfer(ByteOwnerPlace::closed(source), ByteOwnerPlace::closed(dest))
    }
    pub fn retire(&mut self, local: LocalId) -> R<SequenceByteSnapshot> {
        self.storage
            .retire(ByteOwnerPlace::closed(local))
            .map(TypedByteOwnerSnapshot::legacy_vector)
    }
    /// Independent structural check on the whole active frame. Does not
    /// prove or evaluate arbitrary source operations.
    pub fn well_formed(&self) -> bool {
        self.storage.well_formed()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pop_storage_preflights_nominal_tail_extent_role_and_work() {
        let source = include_str!("../tests/fixtures/native_sequence_sample.rb")
            .replace("#[verified]", "struct Twin { tick:u64, reading:i16, active:bool, code:u8 }\n#[verified]")
            .replace("let mut samples:Vec<Sample>", "let twin:Twin=new Twin{tick:7,reading:-1,active:false,code:99};\nlet mut samples:Vec<Sample>");
        let module = ir::lower_module(&rable_syntax::parse(&source).unwrap()).unwrap();
        let proof = crate::verify_sequence_module(&module).unwrap();
        let plan = crate::prepare_native_sequence_layout(&proof).unwrap();
        let shape = module
            .shapes
            .iter()
            .position(|ty| matches!(ty,rable_mir::Ty::Record{name,..} if name=="Sample"))
            .unwrap();
        let twin = module
            .shapes
            .iter()
            .position(|ty| matches!(ty,rable_mir::Ty::Record{name,..} if name=="Twin"))
            .unwrap();
        assert_eq!(
            plan.layout(shape).unwrap().stride(),
            plan.layout(twin).unwrap().stride()
        );
        let loc = |mutable| {
            module.functions[0]
                .locals
                .iter()
                .position(|decl| {
                    decl.kind == LocalKind::Owner(ir::OwnerType::vector(shape))
                        && decl.mutable == mutable
                })
                .unwrap()
        };
        let place = ByteOwnerPlace::closed(loc(true));
        let immutable = ByteOwnerPlace::closed(loc(false));
        let mut storage = ByteOwnerStorage::new(&plan);
        assert_eq!(
            storage.pop_packed(place, shape),
            Err(SequenceByteError::NotLive)
        );
        storage.create(place).unwrap();
        storage.create(immutable).unwrap();
        let before = storage.snapshots();
        assert_eq!(
            storage.pop_packed(immutable, shape),
            Err(SequenceByteError::WrongRole)
        );
        assert_eq!(
            storage.pop_packed(place, twin),
            Err(SequenceByteError::WrongType)
        );
        assert_eq!(storage.pop_packed(place, shape), Ok(None));
        assert_eq!(storage.snapshots(), before);
        storage
            .reserve_to(place, 2, Some(ReserveResponse::Available))
            .unwrap();
        let empty = storage.snapshots();
        assert_eq!(storage.pop_packed(place, shape), Ok(None));
        assert_eq!(storage.snapshots(), empty);
        let first = [255, 255, 255, 255, 255, 255, 255, 255, 0, 128, 1, 42];
        let last = [7, 0, 0, 0, 0, 0, 0, 0, 255, 255, 0, 99];
        storage.push_packed(place, shape, &first).unwrap();
        storage.push_packed(place, shape, &last).unwrap();
        let full = storage.snapshots();
        // Inject malformed internal data only in this private unit test.
        storage.owners.get_mut(&place).unwrap().initialized[22] = 2;
        let malformed = storage.snapshots();
        assert_eq!(
            storage.pop_packed(place, shape),
            Err(SequenceByteError::Invariant)
        );
        assert_eq!(storage.snapshots(), malformed);
        storage.owners.get_mut(&place).unwrap().initialized[22] = 0;
        assert_eq!(storage.snapshots(), full);
        assert_eq!(
            storage.owners.get_mut(&place).unwrap().initialized.pop(),
            Some(99)
        );
        let short = storage.snapshots();
        assert_eq!(
            storage.pop_packed(place, shape),
            Err(SequenceByteError::Invariant)
        );
        assert_eq!(storage.snapshots(), short);
        storage.owners.get_mut(&place).unwrap().initialized.push(99);
        assert_eq!(storage.snapshots(), full);
        storage.owners.get_mut(&place).unwrap().byte_capacity = 12;
        let bad_cap = storage.snapshots();
        assert_eq!(
            storage.pop_packed(place, shape),
            Err(SequenceByteError::Invariant)
        );
        assert_eq!(storage.snapshots(), bad_cap);
        storage.owners.get_mut(&place).unwrap().byte_capacity = 24;
        storage.remaining = 0;
        assert_eq!(
            storage.pop_packed(place, shape),
            Err(SequenceByteError::Limit)
        );
        assert_eq!(storage.snapshots(), full);
        storage.remaining = 100;
        assert_eq!(storage.pop_packed(place, shape), Ok(Some(last.to_vec())));
        assert_eq!(storage.snapshot(place).unwrap().initialized, first);
        assert_eq!(storage.snapshot(place).unwrap().identity, 0);
        assert_eq!(storage.snapshot(place).unwrap().byte_capacity, 24);
        assert!(storage.well_formed());
    }

    #[test]
    fn replacement_storage_rejects_malformed_operands_before_even_none() {
        let source = include_str!("../tests/fixtures/native_sequence_sample.rb")
            .replace("#[verified]", "struct Twin { tick:u64, reading:i16, active:bool, code:u8 }\n#[verified]")
            .replace("let mut samples:Vec<Sample>", "let twin:Twin=new Twin{tick:7,reading:-1,active:false,code:99};\nlet mut samples:Vec<Sample>");
        let module = ir::lower_module(&rable_syntax::parse(&source).unwrap()).unwrap();
        let proof = crate::verify_sequence_module(&module).unwrap();
        let plan = crate::prepare_native_sequence_layout(&proof).unwrap();
        let (local, shape) = module.functions[0].locals.iter().enumerate().find_map(|(id,decl)| {
            match decl.kind {
                LocalKind::Owner(owner) if owner.flavor == ir::OwnerFlavor::Vector && decl.mutable && matches!(&module.shapes[owner.shape], rable_mir::Ty::Record{name,..} if name == "Sample") => Some((id,owner.shape)),
                _=>None,
            }
        }).unwrap();
        let wrong_shape = module
            .shapes
            .iter()
            .position(|ty| matches!(ty, rable_mir::Ty::Record{name,..} if name=="Twin"))
            .unwrap();
        assert_eq!(
            plan.layout(shape).unwrap().stride(),
            plan.layout(wrong_shape).unwrap().stride()
        );
        let place = ByteOwnerPlace::closed(local);
        let mut storage = ByteOwnerStorage::new(&plan);
        let valid = [7, 0, 0, 0, 0, 0, 0, 0, 255, 255, 0, 99];
        let mut malformed = valid;
        malformed[10] = 2;
        assert_eq!(
            storage.replace_packed(place, 0, shape, &valid),
            Err(SequenceByteError::NotLive)
        );
        storage.create(place).unwrap();
        storage
            .reserve_to(place, 2, Some(ReserveResponse::Available))
            .unwrap();
        for (supplied, bytes) in [
            (wrong_shape, valid.as_slice()),
            (shape, malformed.as_slice()),
            (shape, &valid[..11]),
        ] {
            let before = storage.snapshots();
            assert_eq!(
                storage.replace_packed(place, u64::MAX, supplied, bytes),
                Err(SequenceByteError::WrongType)
            );
            assert_eq!(storage.snapshots(), before);
        }
        let before = storage.snapshots();
        assert_eq!(
            storage.replace_packed(place, u64::MAX, shape, &valid),
            Ok(None)
        );
        assert_eq!(storage.snapshots(), before);
        storage.push_packed(place, shape, &valid).unwrap();
        let before = storage.snapshots();
        assert_eq!(
            storage.replace_packed(place, 0, shape, &malformed),
            Err(SequenceByteError::WrongType)
        );
        assert_eq!(storage.snapshots(), before);
        storage.remaining = 0;
        assert_eq!(
            storage.replace_packed(place, 0, shape, &valid),
            Err(SequenceByteError::Limit)
        );
        assert_eq!(storage.snapshots(), before);
        assert!(storage.well_formed());
    }

    #[test]
    fn text_retag_preflights_both_roles_initialized_extent_and_work() {
        let source = r#"#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==42 || result==43} {
            let mut raw:Vec<u8>=vec_empty::<u8>();let peer:Vec<u16>=vec_empty::<u16>();
            let ready:bool=vec_try_reserve(&mut raw,4);if ready{}else{vec_drop(raw);vec_drop(peer);return 20;}
            let a:bool=vec_try_push(&mut raw,194);let b:bool=vec_try_push(&mut raw,128);
            match string_try_from_utf8(raw){
             Result::<String,Vec<u8>>::Ok(t)=>{let again:Vec<u8>=string_into_bytes(t);vec_drop(again);vec_drop(peer);return 42;},
             Result::<String,Vec<u8>>::Err(v)=>{vec_drop(v);vec_drop(peer);return 43;},
            }
        }"#;
        let module = ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap();
        let proof = crate::verify_sequence_module(&module).unwrap();
        struct TextLayouts<'a> {
            module: &'a ir::SequenceModule,
            layouts: Vec<NativeSequenceLayout<'a>>,
        }
        impl ByteOwnerLayouts for TextLayouts<'_> {
            fn module(&self) -> &ir::SequenceModule {
                self.module
            }
            fn layout(&self, shape: ShapeId) -> Option<&NativeSequenceLayout<'_>> {
                self.layouts.get(shape)
            }
            fn allows_text(&self) -> bool {
                true
            }
        }
        let layouts = TextLayouts {
            module: proof.module(),
            layouts: proof
                .module()
                .shapes
                .iter()
                .zip(&proof.bounds().shapes)
                .enumerate()
                .map(|(i, (ty, info))| crate::native_sequence_layout::layout(i, ty, info).unwrap())
                .collect(),
        };
        let f = &module.functions[module.entry];
        let (source, ok_dest, err_dest, ok_block) = f
            .blocks
            .iter()
            .find_map(|b| {
                if let ir::Exit::TryFromUtf8 {
                    source,
                    ok_dest,
                    err_dest,
                    ok_block,
                    ..
                } = b.exit
                {
                    Some((source, ok_dest, err_dest, ok_block))
                } else {
                    None
                }
            })
            .unwrap();
        let dest = f.blocks[ok_block]
            .ops
            .iter()
            .find_map(|op| {
                if let ir::Op::IntoBytes { dest, .. } = op {
                    Some(*dest)
                } else {
                    None
                }
            })
            .unwrap();
        let peer = f
            .locals
            .iter()
            .position(|l| {
                l.kind
                    .owner_type()
                    .is_some_and(|o| module.shapes[o.shape] == rable_mir::Ty::U16)
            })
            .unwrap();
        let place = |local| ByteOwnerPlace {
            activation: 0,
            function: module.entry,
            local,
        };
        let (source, ok_dest, err_dest, dest, peer) = (
            place(source),
            place(ok_dest),
            place(err_dest),
            place(dest),
            place(peer),
        );
        for malformed in [true, false] {
            let mut storage = ByteOwnerStorage::new(&layouts);
            storage.create(source).unwrap();
            storage.create(peer).unwrap();
            storage
                .reserve_to(source, 4, Some(ReserveResponse::Available))
                .unwrap();
            storage.push(source, &Value::U8(194)).unwrap();
            storage.push(source, &Value::U8(128)).unwrap();
            let peer_snapshot = storage.snapshot(peer).unwrap();
            assert_eq!(storage.create(ok_dest), Err(SequenceByteError::WrongRole));
            // Spoil the even-unselected Err destination, then retire it.
            // A consumed role is still not a fresh result slot.
            if malformed {
                storage.create(err_dest).unwrap();
                storage.retire(err_dest).unwrap();
            }
            let before = storage.snapshots();
            let frontier = storage.identity_frontier();
            if malformed {
                assert_eq!(
                    storage.try_from_utf8(source, ok_dest, err_dest),
                    Err(SequenceByteError::Occupied)
                );
                assert_eq!(storage.snapshots(), before);
                assert_eq!(storage.identity_frontier(), frontier);
                continue;
            }
            storage.remaining = 0;
            assert_eq!(
                storage.try_from_utf8(source, ok_dest, err_dest),
                Err(SequenceByteError::Limit)
            );
            assert_eq!(storage.snapshots(), before);
            storage.remaining = 100;
            assert_eq!(storage.try_from_utf8(source, ok_dest, err_dest), Ok(true));
            let valid = storage.snapshot(ok_dest).unwrap();
            assert_eq!(valid.flavor, OwnerFlavor::Utf8Text);
            assert_eq!(valid.initialized, [194, 128]);
            assert_eq!(valid.byte_capacity, 4);
            assert_eq!(storage.identity_frontier(), frontier);
            assert_eq!(storage.snapshot(peer).unwrap(), peer_snapshot);
            assert!(storage.fresh(err_dest));
            let text_frame = storage.snapshots();
            assert_eq!(
                storage.pop_packed(ok_dest, valid.shape),
                Err(SequenceByteError::WrongRole)
            );
            assert_eq!(
                storage.replace_packed(ok_dest, 0, valid.shape, &[0]),
                Err(SequenceByteError::WrongRole)
            );
            assert_eq!(storage.snapshots(), text_frame);
            assert_eq!(storage.len(ok_dest), Err(SequenceByteError::WrongRole));
            assert_eq!(
                storage.read_packed(ok_dest, 0),
                Err(SequenceByteError::WrongRole)
            );
            assert_eq!(
                storage.text_read_packed(ok_dest, 2),
                Err(SequenceByteError::Uninitialized)
            );
            assert_eq!(
                storage.owners.get_mut(&ok_dest).unwrap().initialized.pop(),
                Some(128)
            );
            let forged = storage.snapshots();
            assert!(!storage.well_formed());
            assert!(storage.convert_into_bytes(ok_dest, dest).is_err());
            assert_eq!(storage.snapshots(), forged);
            storage
                .owners
                .get_mut(&ok_dest)
                .unwrap()
                .initialized
                .push(128);
            assert!(storage.well_formed());
            storage.convert_into_bytes(ok_dest, dest).unwrap();
            let restored = storage.snapshot(dest).unwrap();
            assert_eq!(restored.flavor, OwnerFlavor::Vector);
            assert_eq!(restored.identity, valid.identity);
            assert_eq!(restored.initialized, valid.initialized);
            assert_eq!(restored.byte_capacity, valid.byte_capacity);
            assert_eq!(storage.snapshot(peer).unwrap(), peer_snapshot);
        }
    }

    #[test]
    fn shared_storage_moves_same_identity_across_activation_local_positions() {
        let source = include_str!("../tests/fixtures/native_sequence_sample.rb");
        let ast = rable_syntax::parse(source).unwrap();
        let module = ir::lower_module(&ast).unwrap();
        let proof = crate::verify_sequence_module(&module).unwrap();
        let layout = crate::prepare_native_sequence_layout(&proof).unwrap();
        let local = module.functions[0]
            .locals
            .iter()
            .position(|local| {
                local.mutable
                    && crate::native_sequence_layout::vector_owner_shape(local.kind).is_some()
            })
            .unwrap();
        let place = |activation| ByteOwnerPlace {
            activation,
            function: 0,
            local,
        };
        let mut storage = ByteOwnerStorage::new(&layout);
        storage.create(place(0)).unwrap();
        storage.create(place(1)).unwrap();
        assert_eq!(
            storage
                .snapshots()
                .iter()
                .map(|(_, owner)| owner.identity)
                .collect::<Vec<_>>(),
            [0, 1]
        );
        storage
            .reserve_to(place(0), 1, Some(ReserveResponse::Available))
            .unwrap();
        let before = storage.snapshots();
        assert_eq!(
            storage.transfer(place(0), place(1)),
            Err(SequenceByteError::Occupied)
        );
        assert_eq!(storage.snapshots(), before);
        storage.transfer(place(0), place(2)).unwrap();
        let observed = storage.snapshots();
        assert_eq!(observed[0], before[1]);
        assert_eq!(observed[1], (place(2), before[0].1.clone()));
        assert_eq!(storage.len(place(0)), Err(SequenceByteError::NotLive));
        storage.create(place(3)).unwrap();
        storage.create(place(4)).unwrap();
        assert_eq!(storage.create(place(5)), Err(SequenceByteError::Limit));
        assert!(storage.well_formed());
        assert_eq!(storage.retire(place(2)).unwrap().identity, 0);
        storage.create(place(5)).unwrap();
        assert_eq!(storage.snapshots().last().unwrap().1.identity, 4);
        assert!(storage.well_formed());
    }
}

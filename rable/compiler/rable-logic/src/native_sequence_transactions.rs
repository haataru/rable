//! Standalone *mathematical* byte transactions for a prepared one-frame
//! sequence. This is not a graph evaluator, runtime, native admission, or
//! model of physical allocations. The ordinary typed reference is separate.
use crate::{NativeSequenceLayout, PreparedNativeSequence};
use rable_mir::LocalId;
use rable_mir::owned_sequence::{self as ir, LocalKind, ShapeId, Value};
use rable_semantics::resource_reference::ReserveResponse;
use std::collections::BTreeMap;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequenceByteSnapshot {
    pub local: LocalId,
    pub identity: u64,
    pub shape: ShapeId,
    pub byte_capacity: u64,
    pub initialized: Vec<u8>,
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
}

impl ByteOwnerLayouts for PreparedNativeSequence<'_> {
    fn module(&self) -> &ir::SequenceModule {
        self.verified_module().module()
    }
    fn layout(&self, shape: ShapeId) -> Option<&NativeSequenceLayout<'_>> {
        PreparedNativeSequence::layout(self, shape)
    }
}

/// The same mathematical byte transactions may be indexed by multiple
/// activation-local roles internally. One monotonically minted identity
/// namespace and live-owner budget cover the whole store. Snapshots cannot
/// be imported to create an owner; transfers move the actual cell once.
#[derive(Debug)]
pub(crate) struct ByteOwnerStorage<'a, L: ByteOwnerLayouts + ?Sized> {
    plan: &'a L,
    owners: BTreeMap<ByteOwnerPlace, SequenceByteSnapshot>,
    next: u64,
    remaining: usize,
}

impl<'a, L: ByteOwnerLayouts + ?Sized> ByteOwnerStorage<'a, L> {
    pub(crate) fn new(plan: &'a L) -> Self {
        Self {
            plan,
            owners: BTreeMap::new(),
            next: 0,
            remaining: ir::MAX_WORK,
        }
    }

    /// Complete live storage observation with fully qualified roles. It
    /// conveys no authority and cannot be reinserted into the store.
    pub(crate) fn snapshots(&self) -> Vec<(ByteOwnerPlace, SequenceByteSnapshot)> {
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

    pub(crate) fn snapshot(&self, place: ByteOwnerPlace) -> R<SequenceByteSnapshot> {
        self.owner(place, false).cloned()
    }

    fn role(&self, local: ByteOwnerPlace, write: bool) -> R<ShapeId> {
        let declaration = self
            .plan
            .module()
            .functions
            .get(local.function)
            .and_then(|function| function.locals.get(local.local))
            .ok_or(SequenceByteError::WrongRole)?;
        match declaration.kind {
            LocalKind::Owner(owner)
                if owner.flavor == ir::OwnerFlavor::Vector && (!write || declaration.mutable) =>
            {
                Ok(owner.shape)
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

    fn owner(&self, local: ByteOwnerPlace, write: bool) -> R<&SequenceByteSnapshot> {
        let shape = self.role(local, write)?;
        let owner = self.owners.get(&local).ok_or(SequenceByteError::NotLive)?;
        if owner.shape != shape || owner.local != local.local {
            return Err(SequenceByteError::Invariant);
        }
        Ok(owner)
    }

    pub(crate) fn create(&mut self, local: ByteOwnerPlace) -> R<()> {
        self.charge(1)?;
        let shape = self.role(local, false)?;
        if self.owners.contains_key(&local) {
            return Err(SequenceByteError::Occupied);
        }
        if self.owners.len() >= ir::MAX_LIVE_OWNERS {
            return Err(SequenceByteError::Limit);
        }
        let identity = self.next;
        self.next = self.next.checked_add(1).ok_or(SequenceByteError::Limit)?;
        self.owners.insert(
            local,
            SequenceByteSnapshot {
                local: local.local,
                identity,
                shape,
                byte_capacity: 0,
                initialized: vec![],
            },
        );
        Ok(())
    }

    pub(crate) fn reserve_to(
        &mut self,
        local: ByteOwnerPlace,
        elements: u64,
        response: Option<ReserveResponse>,
    ) -> R<SequenceByteReserve> {
        let owner = self.owner(local, true)?;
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
        let owner = self.owner(local, true)?;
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
        let owner = self.owner(local, true)?;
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
        let owner = self.owner(local, false)?;
        let shape = owner.shape;
        let layout = self
            .plan
            .layout(owner.shape)
            .ok_or(SequenceByteError::Invariant)?;
        let range = layout
            .initialized_element_range(index, self.len(local)?)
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
    fn replace_packed(
        &mut self,
        local: ByteOwnerPlace,
        index: u64,
        shape: ShapeId,
        bytes: &[u8],
    ) -> R<Option<Vec<u8>>> {
        let owner = self.owner(local, true)?;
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
    fn pop_packed(&mut self, local: ByteOwnerPlace, shape: ShapeId) -> R<Option<Vec<u8>>> {
        let owner = self.owner(local, true)?;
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

    pub(crate) fn transfer(&mut self, source: ByteOwnerPlace, dest: ByteOwnerPlace) -> R<()> {
        let source_shape = self.owner(source, false)?.shape;
        if source_shape != self.role(dest, false)? {
            return Err(SequenceByteError::WrongType);
        }
        if self.owners.contains_key(&dest) {
            return Err(SequenceByteError::Occupied);
        }
        self.charge(1)?;
        let mut owner = self
            .owners
            .remove(&source)
            .ok_or(SequenceByteError::Invariant)?;
        owner.local = dest.local;
        self.owners.insert(dest, owner);
        Ok(())
    }

    pub(crate) fn retire(&mut self, local: ByteOwnerPlace) -> R<SequenceByteSnapshot> {
        self.owner(local, false)?;
        self.charge(1)?;
        self.owners
            .remove(&local)
            .ok_or(SequenceByteError::Invariant)
    }

    /// Independent structural check on the whole active frame. Does not
    /// prove or evaluate arbitrary source operations.
    pub(crate) fn well_formed(&self) -> bool {
        let mut seen = std::collections::BTreeSet::new();
        self.owners.len() <= ir::MAX_LIVE_OWNERS
            && self.owners.iter().all(|(&local, owner)| {
                let Some(layout) = self.plan.layout(owner.shape) else {
                    return false;
                };
                owner.local == local.local
                    && self.role(local, false) == Ok(owner.shape)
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
            .map(|(_, owner)| owner)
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
        self.storage.retire(ByteOwnerPlace::closed(local))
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

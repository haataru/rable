//! Standalone *mathematical* byte transactions for a prepared one-frame
//! sequence. This is not a graph evaluator, runtime, native admission, or
//! model of physical allocations. The ordinary typed reference is separate.
use crate::PreparedNativeSequence;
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

/// No addresses or borrowed handles. Creation/move/retirement are only
/// mathematical state transitions in exact declared owner slots.
#[derive(Debug)]
pub struct SequenceByteTransactions<'a> {
    plan: &'a PreparedNativeSequence<'a>,
    owners: BTreeMap<LocalId, SequenceByteSnapshot>,
    next: u64,
    remaining: usize,
}

impl<'a> SequenceByteTransactions<'a> {
    pub fn new(plan: &'a PreparedNativeSequence<'a>) -> Self {
        Self {
            plan,
            owners: BTreeMap::new(),
            next: 0,
            remaining: ir::MAX_WORK,
        }
    }

    /// Full frame at a complete operation boundary; no observation of spare
    /// storage or partial element writes. Snapshot data conveys no authority.
    pub fn snapshots(&self) -> Vec<SequenceByteSnapshot> {
        self.owners.values().cloned().collect()
    }

    fn role(&self, local: LocalId, write: bool) -> R<ShapeId> {
        let declaration = self.plan.verified_module().module().functions[0]
            .locals
            .get(local)
            .ok_or(SequenceByteError::WrongRole)?;
        match declaration.kind {
            LocalKind::Owner(shape) if !write || declaration.mutable => Ok(shape),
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

    fn owner(&self, local: LocalId, write: bool) -> R<&SequenceByteSnapshot> {
        let shape = self.role(local, write)?;
        let owner = self.owners.get(&local).ok_or(SequenceByteError::NotLive)?;
        if owner.shape != shape || owner.local != local {
            return Err(SequenceByteError::Invariant);
        }
        Ok(owner)
    }

    pub fn create(&mut self, local: LocalId) -> R<()> {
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
                local,
                identity,
                shape,
                byte_capacity: 0,
                initialized: vec![],
            },
        );
        Ok(())
    }

    pub fn reserve_to(
        &mut self,
        local: LocalId,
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

    pub fn push(&mut self, local: LocalId, value: &Value) -> R<bool> {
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
    pub(crate) fn push_packed(&mut self, local: LocalId, shape: ShapeId, bytes: &[u8]) -> R<bool> {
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

    pub fn len(&self, local: LocalId) -> R<u64> {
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

    pub fn read_copy(&mut self, local: LocalId, index: u64) -> R<Value> {
        let (shape, bytes) = self.read_packed(local, index)?;
        self.plan
            .layout(shape)
            .ok_or(SequenceByteError::Invariant)?
            .decode_copy_bytes(&bytes)
            .ok_or(SequenceByteError::Invariant)
    }

    pub(crate) fn read_packed(&mut self, local: LocalId, index: u64) -> R<(ShapeId, Vec<u8>)> {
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

    pub fn transfer(&mut self, source: LocalId, dest: LocalId) -> R<()> {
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
        owner.local = dest;
        self.owners.insert(dest, owner);
        Ok(())
    }

    pub fn retire(&mut self, local: LocalId) -> R<SequenceByteSnapshot> {
        self.owner(local, false)?;
        self.charge(1)?;
        self.owners
            .remove(&local)
            .ok_or(SequenceByteError::Invariant)
    }

    /// Independent structural check on the whole active frame. Does not
    /// prove or evaluate arbitrary source operations.
    pub fn well_formed(&self) -> bool {
        let mut seen = std::collections::BTreeSet::new();
        self.owners.len() <= ir::MAX_LIVE_OWNERS
            && self.owners.iter().all(|(&local, owner)| {
                let Some(layout) = self.plan.layout(owner.shape) else {
                    return false;
                };
                owner.local == local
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

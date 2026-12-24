//! Host-side backing for owned allocations, text, and ordinary file capabilities.
//! Not yet linked into generated Rable executables.
#![forbid(unsafe_code)]

pub mod file;
pub mod text;

use std::alloc::Layout;

/// Per-buffer logical limits, not a budget for all allocations in the process.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    pub max_elements: usize,
    pub max_bytes: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BufferError {
    /// The array layout is not representable for this host.
    LayoutOverflow,
    /// The requested logical element count or payload bytes exceeded its quota.
    LimitExceeded,
    /// The allocator could not reserve the checked layout.
    AllocationFailed,
    /// Capacity cannot decrease through the growth operation.
    WouldShrink,
}

/// A movable, non-cloneable owner. Only the initialized prefix is borrowable.
/// Physical allocator slack, if any, does not increase the logical capacity.
///
/// ```compile_fail,E0382
/// use rable_runtime::{Limits, OwnedBuffer};
/// let b = OwnedBuffer::<u8>::try_with_capacity(1, Limits { max_elements: 1, max_bytes: 1 }).unwrap();
/// b.release();
/// b.release(); // ownership was consumed
/// ```
///
/// ```compile_fail,E0502
/// use rable_runtime::{Limits, OwnedBuffer};
/// let mut b = OwnedBuffer::try_with_capacity(1, Limits { max_elements: 2, max_bytes: 2 }).unwrap();
/// b.try_push(4u8).unwrap();
/// let view = b.initialized();
/// b.try_grow_to(2).unwrap();
/// assert_eq!(view, &[4]);
/// ```
#[derive(Debug)]
pub struct OwnedBuffer<T> {
    data: Vec<T>,
    capacity: usize,
    limits: Limits,
}

impl<T> OwnedBuffer<T> {
    pub fn try_with_capacity(capacity: usize, limits: Limits) -> Result<Self, BufferError> {
        let mut buffer = Self {
            data: Vec::new(),
            capacity: 0,
            limits,
        };
        buffer.try_grow_to(capacity)?;
        Ok(buffer)
    }

    pub fn capacity(&self) -> usize {
        self.capacity
    }

    pub fn initialized(&self) -> &[T] {
        &self.data
    }

    pub fn initialized_mut(&mut self) -> &mut [T] {
        &mut self.data
    }

    /// Does not grow implicitly. A full buffer returns ownership of the input.
    pub fn try_push(&mut self, value: T) -> Result<(), T> {
        if self.data.len() == self.capacity {
            return Err(value);
        }
        // Every successful grow reserves storage before publishing the capacity.
        self.data.push(value);
        Ok(())
    }

    /// Monotone logical growth. Failure preserves capacity and contents.
    pub fn try_grow_to(&mut self, target: usize) -> Result<(), BufferError> {
        self.grow_with(target, |data, additional| {
            data.try_reserve_exact(additional)
                .map_err(|_| BufferError::AllocationFailed)
        })
    }

    fn grow_with(
        &mut self,
        target: usize,
        reserve: impl FnOnce(&mut Vec<T>, usize) -> Result<(), BufferError>,
    ) -> Result<(), BufferError> {
        if target < self.capacity {
            return Err(BufferError::WouldShrink);
        }
        if target == self.capacity {
            return Ok(());
        }
        let layout = Layout::array::<T>(target).map_err(|_| BufferError::LayoutOverflow)?;
        if target > self.limits.max_elements || layout.size() > self.limits.max_bytes {
            return Err(BufferError::LimitExceeded);
        }
        if target > self.data.capacity() {
            // Vec's reservation is relative to *length*, not capacity.
            let additional = target - self.data.len();
            reserve(&mut self.data, additional)?;
        }
        self.capacity = target;
        Ok(())
    }

    /// Consumes the owner, dropping the initialized values and backing storage.
    /// Rust borrowing also forbids this operation while a slice remains in use.
    pub fn release(self) {
        drop(self);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{cell::Cell, rc::Rc};

    const UNLIMITED: Limits = Limits {
        max_elements: usize::MAX,
        max_bytes: usize::MAX,
    };

    #[test]
    fn zero_capacity_and_growth_preserve_initialized_prefix() {
        let mut b = OwnedBuffer::try_with_capacity(0, UNLIMITED).unwrap();
        assert_eq!(b.try_push(10_u64), Err(10));
        b.try_grow_to(4).unwrap();
        assert!(b.initialized().is_empty());
        b.try_push(11).unwrap();
        b.try_grow_to(9).unwrap();
        assert_eq!(b.initialized(), &[11]);
        b.initialized_mut()[0] += 1;
        for i in 1..9 {
            b.try_push(i).unwrap();
        }
        assert_eq!(b.try_push(9), Err(9));
        assert_eq!(b.initialized(), &[12, 1, 2, 3, 4, 5, 6, 7, 8]);
    }

    #[test]
    fn quotas_and_layout_ceiling_are_distinct() {
        let limits = Limits {
            max_elements: 4,
            max_bytes: 12,
        };
        assert_eq!(
            OwnedBuffer::<u32>::try_with_capacity(4, limits).unwrap_err(),
            BufferError::LimitExceeded
        );
        assert!(OwnedBuffer::<u32>::try_with_capacity(3, limits).is_ok());
        assert_eq!(
            OwnedBuffer::<u8>::try_with_capacity(5, limits).unwrap_err(),
            BufferError::LimitExceeded
        );
        assert_eq!(
            OwnedBuffer::<u64>::try_with_capacity(usize::MAX, UNLIMITED).unwrap_err(),
            BufferError::LayoutOverflow
        );
        assert_eq!(
            OwnedBuffer::<u8>::try_with_capacity(isize::MAX as usize + 1, UNLIMITED).unwrap_err(),
            BufferError::LayoutOverflow
        );
    }

    #[test]
    fn denied_reservation_does_not_publish_capacity_or_consume_data() {
        let mut b = OwnedBuffer::try_with_capacity(3, UNLIMITED).unwrap();
        b.try_push(17_u32).unwrap();
        let beyond_physical = b.data.capacity() + 1;
        assert_eq!(
            b.grow_with(beyond_physical, |_, additional| {
                assert_eq!(additional, beyond_physical - 1);
                Err(BufferError::AllocationFailed)
            }),
            Err(BufferError::AllocationFailed)
        );
        assert_eq!(b.capacity(), 3);
        assert_eq!(b.initialized(), &[17]);
        assert_eq!(b.try_grow_to(2), Err(BufferError::WouldShrink));
        b.grow_with(3, |_, _| panic!("equal capacity must not reserve"))
            .unwrap();
        assert_eq!(b.capacity(), 3);
        assert_eq!(b.initialized(), &[17]);
        b.try_grow_to(beyond_physical).unwrap();
        assert_eq!(b.capacity(), beyond_physical);
    }

    #[test]
    fn zero_sized_elements_consume_element_quota_but_no_bytes() {
        let limits = Limits {
            max_elements: 3,
            max_bytes: 0,
        };
        let mut b = OwnedBuffer::try_with_capacity(2, limits).unwrap();
        b.try_push(()).unwrap();
        b.try_push(()).unwrap();
        assert_eq!(b.try_push(()), Err(()));
        b.grow_with(3, |_, _| panic!("zero-sized storage needs no allocation"))
            .unwrap();
        b.try_push(()).unwrap();
        assert_eq!(b.try_grow_to(4), Err(BufferError::LimitExceeded));
        assert_eq!(b.initialized().len(), 3);
    }

    #[test]
    fn typed_storage_keeps_extended_alignment_across_growth() {
        #[repr(align(128))]
        #[derive(Debug)]
        struct Wide(u8);
        let mut b = OwnedBuffer::try_with_capacity(1, UNLIMITED).unwrap();
        b.try_push(Wide(11)).unwrap();
        for cap in [1, 7, 29] {
            b.try_grow_to(cap).unwrap();
            assert!(b.initialized().as_ptr().is_aligned());
            assert_eq!(b.initialized()[0].0, 11);
        }
    }

    #[test]
    fn move_growth_rejection_and_release_drop_only_owned_values() {
        #[derive(Debug)]
        struct Token(Rc<Cell<usize>>);
        impl Drop for Token {
            fn drop(&mut self) {
                self.0.set(self.0.get() + 1);
            }
        }
        let drops = Rc::new(Cell::new(0));
        let mut first = OwnedBuffer::try_with_capacity(1, UNLIMITED).unwrap();
        first.try_push(Token(drops.clone())).unwrap();
        let mut second = first;
        let returned = second.try_push(Token(drops.clone())).unwrap_err();
        second.try_grow_to(100).unwrap();
        assert_eq!(drops.get(), 0);
        second.release();
        assert_eq!(drops.get(), 1);
        drop(returned);
        assert_eq!(drops.get(), 2);
    }
}

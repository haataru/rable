//! Standalone compiler-private Linux x86-64 byte buffer runtime.
//!
//! Every entry requires exclusive access to this runtime (one thread,
//! no reentrant signal callbacks) and sole ownership of its mappings.
#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

#[cfg(not(all(
    target_os = "linux",
    target_arch = "x86_64",
    target_pointer_width = "64"
)))]
compile_error!("requires Linux x86-64 LP64");

// Separate private path-pair runtime; requires both existing readonly
// file and strict path predicate, excludes every other optional mode.
#[cfg(all(
    rable_buffer_path_pair,
    any(
        not(rable_buffer_file),
        not(rable_buffer_path_valid),
        rable_buffer_bulk,
        rable_buffer_utf8,
        rable_buffer_stream,
        rable_buffer_typed_tail,
        rable_buffer_heap_map,
    )
))]
compile_error!("path-pair runtime requires exclusive file and path-valid configuration");

// The experimental typed-tail ABI is intentionally a separate exact object,
// never combined with the previously supported bulk/stream/file/text modes.
#[cfg(all(
    rable_buffer_typed_tail,
    any(
        rable_buffer_bulk,
        rable_buffer_utf8,
        rable_buffer_stream,
        rable_buffer_file,
        rable_buffer_path_valid,
    )
))]
compile_error!("typed-tail runtime must be isolated from other optional buffer ABI profiles");

// Heap-map is a separate compiler-owned experiment, never a mixed buffer ABI.
#[cfg(all(
    rable_buffer_heap_map,
    any(
        rable_buffer_bulk,
        rable_buffer_utf8,
        rable_buffer_stream,
        rable_buffer_file,
        rable_buffer_path_valid,
        rable_buffer_typed_tail
    )
))]
compile_error!("heap-map runtime must be isolated from other optional buffer ABI profiles");

// Widening is selected only by the explicit isolated compiler tier object.
// Never infer a tier from a runtime reserve argument, combine markers, or
// alter the original 0/2/4/8 runtime's exported symbols.
#[cfg(any(
    all(rable_buffer_heap_map_slots16, not(rable_buffer_heap_map)),
    all(rable_buffer_heap_map_slots64, not(rable_buffer_heap_map)),
    all(rable_buffer_heap_map_slots256, not(rable_buffer_heap_map)),
    all(rable_buffer_heap_map_slots4096, not(rable_buffer_heap_map)),
    all(rable_buffer_heap_map_slots16, rable_buffer_heap_map_slots64),
    all(rable_buffer_heap_map_slots16, rable_buffer_heap_map_slots256),
    all(rable_buffer_heap_map_slots64, rable_buffer_heap_map_slots256),
    all(rable_buffer_heap_map_slots16, rable_buffer_heap_map_slots4096),
    all(rable_buffer_heap_map_slots64, rable_buffer_heap_map_slots4096),
    all(rable_buffer_heap_map_slots256, rable_buffer_heap_map_slots4096),
))]
compile_error!("heap-map wide tier requires one explicit exclusive map configuration");

// Set uses the existing map allocator/descriptor and only the narrow slot
// extent, but has a distinct membership-only operation catalog. It cannot
// be mixed with any wider map mode or compiled as ordinary byte buffers.
#[cfg(any(
    all(rable_buffer_heap_set, not(rable_buffer_heap_map)),
    all(
        rable_buffer_heap_set,
        any(
            rable_buffer_heap_map_slots16,
            rable_buffer_heap_map_slots64,
            rable_buffer_heap_map_slots256,
            rable_buffer_heap_map_slots4096
        )
    )
))]
compile_error!("heap-set runtime requires one exclusive narrow heap-map storage configuration");

#[cfg(rable_buffer_heap_set)]
#[unsafe(export_name = "rable_set_mode")]
pub static SET_RUNTIME_MODE: u64 = 1;

// Borrowed iteration is a separate narrow runtime experiment. It retains
// the existing map layout but adds its own sealed cursor control sidecar.
#[cfg(any(
    all(rable_buffer_heap_map_iterator, not(rable_buffer_heap_map)),
    all(
        rable_buffer_heap_map_iterator,
        any(
            rable_buffer_heap_set,
            rable_buffer_heap_map_slots16,
            rable_buffer_heap_map_slots64,
            rable_buffer_heap_map_slots256,
            rable_buffer_heap_map_slots4096
        )
    )
))]
compile_error!("heap-map iterator runtime requires an exclusive narrow Map configuration");

#[cfg(rable_buffer_heap_map_iterator)]
#[unsafe(export_name = "rable_map_iter_mode")]
pub static MAP_ITER_RUNTIME_MODE: u64 = 1;

#[cfg(rable_buffer_heap_map_slots16)]
#[unsafe(export_name = "rable_map_tier")]
pub static MAP_RUNTIME_TIER: u64 = 16;
#[cfg(rable_buffer_heap_map_slots64)]
#[unsafe(export_name = "rable_map_tier")]
pub static MAP_RUNTIME_TIER: u64 = 64;
#[cfg(rable_buffer_heap_map_slots256)]
#[unsafe(export_name = "rable_map_tier")]
pub static MAP_RUNTIME_TIER: u64 = 256;
#[cfg(rable_buffer_heap_map_slots4096)]
#[unsafe(export_name = "rable_map_tier")]
pub static MAP_RUNTIME_TIER: u64 = 4096;
use core::{arch::asm, ptr};

const LIMIT: i64 = -1;
const BAD_HANDLE: i64 = -2;
#[cfg(not(rable_buffer_heap_map))]
const SHRINK: i64 = -3;
#[cfg(not(rable_buffer_heap_map))]
const FULL: i64 = -4;
#[cfg(not(rable_buffer_heap_map))]
const UNINITIALIZED: i64 = -5;
#[cfg(not(rable_buffer_heap_map))]
const BYTE_RANGE: i64 = -6;
const ALLOCATION: i64 = -7;
const RELEASE: i64 = -8;

const CAPACITY_MAX: u64 = 1024 * 1024;
const LIVE_MAX: usize = 16;

#[cfg_attr(any(rable_buffer_heap_map, rable_buffer_path_pair), repr(C))]
struct Buffer {
    handle: u64,
    data: *mut u8,
    capacity: u64,
    len: u64,
}

impl Buffer {
    const EMPTY: Self = Self {
        handle: 0,
        data: ptr::null_mut(),
        capacity: 0,
        len: 0,
    };
}

#[cfg_attr(any(rable_buffer_heap_map, rable_buffer_path_pair), repr(C))]
struct State {
    buffers: [Buffer; LIVE_MAX],
    next_handle: u64,
}

#[cfg_attr(rable_buffer_heap_map, unsafe(export_name = "rable_map_state"))]
#[cfg_attr(
    rable_buffer_path_pair,
    unsafe(export_name = "rable_path_buffer_state")
)]
static mut STATE: State = State {
    buffers: [const { Buffer::EMPTY }; LIVE_MAX],
    next_handle: 1,
};

#[cfg(any(rable_buffer_heap_map, rable_buffer_path_pair))]
const _: () = {
    assert!(core::mem::size_of::<Buffer>() == 32);
    assert!(core::mem::align_of::<Buffer>() == 8);
    assert!(core::mem::offset_of!(Buffer, handle) == 0);
    assert!(core::mem::offset_of!(Buffer, data) == 8);
    assert!(core::mem::offset_of!(Buffer, capacity) == 16);
    assert!(core::mem::offset_of!(Buffer, len) == 24);
    assert!(core::mem::size_of::<State>() == 520);
    assert!(core::mem::offset_of!(State, buffers) == 0);
    assert!(core::mem::offset_of!(State, next_handle) == 512);
};

// Linux x86-64: mmap(NULL, size, PROT_READ|PROT_WRITE,
// MAP_PRIVATE|MAP_ANONYMOUS, -1, 0). The kernel chooses the address.
#[cfg_attr(rable_buffer_heap_map, inline(always))]
fn map_bytes(size: u64) -> i64 {
    let result: i64;
    // SAFETY: exactly the scalar Linux mmap syscall ABI. No user pointer.
    unsafe {
        asm!("syscall",
            inlateout("rax") 9_i64 => result,
            in("rdi") 0_u64,
            in("rsi") size,
            in("rdx") 3_u64,
            in("r10") 0x22_u64,
            in("r8") u64::MAX,
            in("r9") 0_u64,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack),
        );
    }
    result
}

/// Release one entire runtime-owned mapping.
/// The caller must exclusively own the mapping and its exact original size.
#[cfg_attr(rable_buffer_heap_map, inline(always))]
unsafe fn unmap_bytes(address: *mut u8, size: u64) -> i64 {
    let result: i64;
    // SAFETY: the caller establishes address ownership and size.
    unsafe {
        asm!("syscall",
            inlateout("rax") 11_i64 => result,
            in("rdi") address,
            in("rsi") size,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack),
        );
    }
    result
}

// The returned non-null pointer is a fresh writable mapping of at least size.
#[cfg_attr(rable_buffer_heap_map, inline(always))]
fn allocate(size: u64) -> *mut u8 {
    if size == 0 {
        return ptr::null_mut();
    }
    let result = map_bytes(size);
    if result == 0 {
        // SAFETY: address zero was returned by our mmap call; release it
        // rather than use it as an address in the Rust representation.
        let _ = unsafe { unmap_bytes(ptr::null_mut(), size) };
    }
    if result <= 0 {
        return ptr::null_mut();
    }
    ptr::with_exposed_provenance_mut(result as usize)
}

// SAFETY requirement: no concurrent or reentrant entry. Never return a
// reference to a caller; all accesses to STATE pass through this function.
#[cfg_attr(rable_buffer_heap_map, inline(always))]
unsafe fn with_state<R>(f: impl FnOnce(&mut State) -> R) -> R {
    // SAFETY: no other entry can access STATE during this call.
    f(unsafe { &mut *(&raw mut STATE) })
}

impl State {
    #[cfg(not(rable_buffer_heap_map_iterator))]
    #[cfg_attr(rable_buffer_heap_map, inline(always))]
    fn find(&mut self, handle: u64) -> Option<&mut Buffer> {
        if handle == 0 {
            return None;
        }
        self.buffers.iter_mut().find(|b| b.handle == handle)
    }

    #[cfg_attr(rable_buffer_heap_map, inline(always))]
    fn new_buffer(&mut self, capacity: u64) -> i64 {
        if capacity > CAPACITY_MAX || self.next_handle > i64::MAX as u64 {
            return LIMIT;
        }
        let Some(slot) = self.buffers.iter_mut().find(|b| b.handle == 0) else {
            return LIMIT;
        };
        let data = allocate(capacity);
        if capacity != 0 && data.is_null() {
            return ALLOCATION;
        }
        #[cfg(not(rable_buffer_heap_map))]
        {
            *slot = Buffer {
                handle: self.next_handle,
                data,
                capacity,
                len: 0,
            };
        }
        #[cfg(rable_buffer_heap_map)]
        // SAFETY: this is the exact vacant descriptor in the exclusively
        // held static State. Volatile scalar stores retain observer geometry.
        unsafe {
            ptr::addr_of_mut!(slot.handle).write_volatile(self.next_handle);
            ptr::addr_of_mut!(slot.data).write_volatile(data);
            ptr::addr_of_mut!(slot.capacity).write_volatile(capacity);
            ptr::addr_of_mut!(slot.len).write_volatile(0);
        }
        // Bounded above by i64::MAX before increment; no token reuse.
        #[cfg(not(rable_buffer_heap_map))]
        {
            self.next_handle = self.next_handle.wrapping_add(1);
        }
        #[cfg(rable_buffer_heap_map)]
        // SAFETY: the exclusively held counter never wraps on the admitted
        // positive handle range. Retain its exact scalar descriptor write.
        unsafe {
            ptr::addr_of_mut!(self.next_handle).write_volatile(self.next_handle.wrapping_add(1));
        }
        slot.handle as i64
    }
}

impl Buffer {
    #[cfg(not(rable_buffer_heap_map))]
    fn grow(&mut self, capacity: u64) -> i64 {
        if capacity > CAPACITY_MAX {
            return LIMIT;
        }
        if capacity < self.capacity {
            return SHRINK;
        }
        if capacity == self.capacity {
            return 0;
        }
        let data = allocate(capacity);
        if data.is_null() {
            return ALLOCATION;
        }

        for i in 0..self.len as usize {
            // SAFETY: i is within both mappings, which are distinct;
            // this reads only the initialized prefix. Use explicit volatile
            // byte transfers to keep this freestanding object self-contained
            // (no hidden libc memcpy call).
            unsafe { data.add(i).write_volatile(self.data.add(i).read_volatile()) };
        }
        // SAFETY: old mapping has exactly the saved capacity and sole owner.
        if self.capacity != 0 && unsafe { unmap_bytes(self.data, self.capacity) } != 0 {
            // SAFETY: the replacement mapping has no other owner.
            let _ = unsafe { unmap_bytes(data, capacity) };
            return RELEASE;
        }
        self.data = data;
        self.capacity = capacity;
        0
    }

    #[cfg(not(rable_buffer_heap_map))]
    fn push(&mut self, byte: u64) -> i64 {
        if byte > 255 {
            return BYTE_RANGE;
        }
        if self.len >= self.capacity {
            return FULL;
        }
        // SAFETY: the next slot lies within the mapping and is exclusively
        // owned. The write precedes publishing its initializedness.
        unsafe { self.data.add(self.len as usize).write(byte as u8) };
        self.len = self.len.wrapping_add(1); // <= capacity <= CAPACITY_MAX
        0
    }

    #[cfg(not(rable_buffer_heap_map))]
    fn read(&self, index: u64) -> i64 {
        if index >= self.len {
            return UNINITIALIZED;
        }
        // SAFETY: the requested slot is inside the initialized prefix.
        unsafe { self.data.add(index as usize).read() as i64 }
    }

    #[cfg(not(rable_buffer_heap_map))]
    fn write(&mut self, index: u64, byte: u64) -> i64 {
        if byte > 255 {
            return BYTE_RANGE;
        }
        if index >= self.len {
            return UNINITIALIZED;
        }
        // SAFETY: the requested slot is inside the initialized prefix.
        unsafe { self.data.add(index as usize).write(byte as u8) };
        0
    }

    #[cfg_attr(rable_buffer_heap_map, inline(always))]
    fn release(&mut self) -> i64 {
        // SAFETY: only this buffer owns its private mapping.
        if self.capacity != 0 && unsafe { unmap_bytes(self.data, self.capacity) } != 0 {
            return RELEASE;
        }
        #[cfg(not(rable_buffer_heap_map))]
        {
            *self = Self::EMPTY;
        }
        #[cfg(rable_buffer_heap_map)]
        // SAFETY: the exclusively owned mapping was already released.
        unsafe {
            ptr::addr_of_mut!(self.handle).write_volatile(0);
            ptr::addr_of_mut!(self.data).write_volatile(ptr::null_mut());
            ptr::addr_of_mut!(self.capacity).write_volatile(0);
            ptr::addr_of_mut!(self.len).write_volatile(0);
        }
        0
    }
}

/// # Safety
/// Caller must serialize all runtime entries and preserve runtime mappings.
#[cfg(not(rable_buffer_heap_map))]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rable_buffer_new(capacity: u64) -> i64 {
    unsafe { with_state(|s| s.new_buffer(capacity)) }
}

// All token-taking entry points share exactly the same lookup and liveness test.
#[cfg(not(rable_buffer_heap_map))]
macro_rules! entry {
    ($name:ident($($arg:ident),*) => $body:expr) => {
        /// # Safety
        /// Caller must serialize all runtime entries and preserve runtime mappings.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(handle: u64, $($arg: u64),*) -> i64 {
            unsafe { with_state(|s| s.find(handle).map_or(BAD_HANDLE, $body)) }
        }
    };
}

#[cfg(not(rable_buffer_heap_map))]
entry!(rable_buffer_grow(capacity) => |b| b.grow(capacity));
#[cfg(not(rable_buffer_heap_map))]
entry!(rable_buffer_push(byte) => |b| b.push(byte));
#[cfg(not(rable_buffer_heap_map))]
entry!(rable_buffer_read(index) => |b| b.read(index));
#[cfg(not(rable_buffer_heap_map))]
entry!(rable_buffer_write(index, byte) => |b| b.write(index, byte));
#[cfg(not(rable_buffer_heap_map))]
entry!(rable_buffer_len() => |b| b.len as i64);
#[cfg(not(rable_buffer_heap_map))]
entry!(rable_buffer_cap() => |b| b.capacity as i64);
#[cfg(not(rable_buffer_heap_map))]
entry!(rable_buffer_release() => |b| b.release());

// Experimental compiler-private typed tail transaction. The old eight
// exports are unchanged unless this one exact configuration is requested.
// The runtime knows bytes, not nominal element types: the sealed typed
// machine plan must establish the exact stride and retain the old Copy value
// before invoking this operation. None is decided by that caller, not here.
#[cfg(rable_buffer_typed_tail)]
const TYPED_TAIL_MAX: u64 = 64;

#[cfg(rable_buffer_typed_tail)]
impl Buffer {
    fn truncate_tail(&mut self, expected_len: u64, count: u64) -> i64 {
        // Bounded positive whole extent, stale length, and malformed
        // descriptor checks all precede any pointer operation or write.
        if self.capacity > TYPED_TAIL_MAX
            || expected_len > TYPED_TAIL_MAX
            || count == 0
            || count > TYPED_TAIL_MAX
        {
            return LIMIT;
        }
        if self.len != expected_len || self.len > self.capacity {
            return UNINITIALIZED;
        }
        let Some(next) = expected_len.checked_sub(count) else {
            return UNINITIALIZED;
        };
        // A nonempty valid initialized prefix has an actual private
        // mapping. No address is received from the caller or returned.
        if self.handle == 0 || self.data.is_null() {
            return BAD_HANDLE;
        }
        // SAFETY: next <= i < expected_len == len <= capacity <= 64,
        // count is positive and this live descriptor exclusively owns its
        // exact mapping. Explicit volatile stores avoid a hidden memset
        // import, including when a removed byte is already zero. The
        // earlier prefix and previously inactive suffix are untouched.
        for i in next..expected_len {
            unsafe { self.data.add(i as usize).write_volatile(0) };
        }
        // Publish the shorter initialized prefix once, after all tail
        // clears. Token, mapping, capacity and every peer are unchanged.
        self.len = next;
        0
    }
}

#[cfg(rable_buffer_typed_tail)]
entry!(rable_buffer_truncate_tail(expected_len, count) => |b| b.truncate_tail(expected_len, count));

// Pure internal operation tests on stack-owned arrays only: these exercise
// the actual truncation implementation without mmap, unmap, any kernel
// allocation reply or an external caller-supplied pointer API.
#[cfg(all(test, rable_buffer_typed_tail))]
mod typed_tail_tests {
    use super::*;

    fn bytes() -> [u8; 64] {
        core::array::from_fn(|i| if i % 7 == 0 { 0 } else { (i * 37 + 11) as u8 })
    }

    #[test]
    fn typed_tail_exhaustive_bounded_extent_preserves_prefix_and_inactive_bytes() {
        for capacity in 0..=64u64 {
            for len in 0..=capacity {
                for count in 0..=len + 1 {
                    let mut data = bytes();
                    let mut expected = data;
                    let pointer = if capacity == 0 {
                        ptr::null_mut()
                    } else {
                        data.as_mut_ptr()
                    };
                    let mut owner = Buffer {
                        handle: 7,
                        data: pointer,
                        capacity,
                        len,
                    };
                    let (status, next) = if count == 0 || count > 64 {
                        (LIMIT, len)
                    } else if count > len {
                        (UNINITIALIZED, len)
                    } else {
                        let next = len - count;
                        expected[next as usize..len as usize].fill(0);
                        (0, next)
                    };
                    assert_eq!(owner.truncate_tail(len, count), status);
                    assert_eq!(owner.len, next);
                    assert_eq!(owner.capacity, capacity);
                    assert_eq!(owner.handle, 7);
                    assert_eq!(owner.data, pointer);
                    assert_eq!(data, expected);
                }
            }
        }
    }

    #[test]
    fn typed_tail_stale_limit_and_corrupt_descriptor_reject_without_writes() {
        for (capacity, len, expected_len, count, status) in [
            (64, 8, 7, 1, UNINITIALIZED),
            (64, 8, 9, 1, UNINITIALIZED),
            (64, 8, 0, 1, UNINITIALIZED),
            (64, 8, u64::MAX, 1, LIMIT),
            (64, 8, 8, 0, LIMIT),
            (64, 8, 8, u64::MAX, LIMIT),
            (64, 8, 8, 9, UNINITIALIZED),
            (65, 8, 8, 1, LIMIT),
            (u64::MAX, 8, 8, 1, LIMIT),
            (5, 8, 8, 1, UNINITIALIZED),
        ] {
            let mut data = bytes();
            let before = data;
            let pointer = data.as_mut_ptr();
            let mut owner = Buffer {
                handle: 7,
                data: pointer,
                capacity,
                len,
            };
            assert_eq!(owner.truncate_tail(expected_len, count), status);
            assert_eq!(
                (owner.handle, owner.data, owner.capacity, owner.len),
                (7, pointer, capacity, len)
            );
            assert_eq!(data, before);
        }
        let mut malformed = Buffer {
            handle: 7,
            data: ptr::null_mut(),
            capacity: 4,
            len: 4,
        };
        assert_eq!(malformed.truncate_tail(4, 1), BAD_HANDLE);
        assert_eq!((malformed.capacity, malformed.len), (4, 4));
        let mut data = bytes();
        let before = data;
        let mut vacant = Buffer {
            handle: 0,
            data: data.as_mut_ptr(),
            capacity: 4,
            len: 4,
        };
        assert_eq!(vacant.truncate_tail(4, 1), BAD_HANDLE);
        assert_eq!(vacant.len, 4);
        assert_eq!(data, before);
    }

    #[test]
    fn typed_tail_exact_token_and_peer_survive_repeated_truncate_and_reuse() {
        let mut data = bytes();
        let mut peer = bytes();
        peer[0] = 255;
        let original = data;
        let peer_before = peer;
        let mut state = State {
            buffers: [const { Buffer::EMPTY }; LIVE_MAX],
            next_handle: 43,
        };
        let data_pointer = data.as_mut_ptr();
        let peer_pointer = peer.as_mut_ptr();
        state.buffers[0] = Buffer {
            handle: 41,
            data: data_pointer,
            capacity: 12,
            len: 9,
        };
        state.buffers[1] = Buffer {
            handle: 42,
            data: peer_pointer,
            capacity: 4,
            len: 4,
        };
        let truncate = |state: &mut State, token, len, count| {
            state
                .find(token)
                .map_or(BAD_HANDLE, |b| b.truncate_tail(len, count))
        };
        assert_eq!(truncate(&mut state, 0, 9, 3), BAD_HANDLE);
        assert_eq!(truncate(&mut state, u64::MAX, 9, 3), BAD_HANDLE);
        assert_eq!(truncate(&mut state, 41, 9, 3), 0);
        assert_eq!(&data[..6], &original[..6]);
        assert_eq!(&data[6..9], &[0; 3]);
        assert_eq!(&data[9..], &original[9..]);
        assert_eq!(state.find(41).unwrap().len, 6);
        assert_eq!(truncate(&mut state, 41, 9, 3), UNINITIALIZED);
        assert_eq!(state.find(41).unwrap().push(255), 0);
        assert_eq!(state.find(41).unwrap().read(6), 255);
        assert_eq!(truncate(&mut state, 41, 7, 7), 0);
        let live = state.find(41).unwrap();
        assert_eq!((live.handle, live.len, live.capacity), (41, 0, 12));
        assert_eq!(live.read(0), UNINITIALIZED);
        assert_eq!(live.data, data_pointer);
        assert_eq!(&data[..9], &[0; 9]);
        assert_eq!(&data[9..], &original[9..]);
        assert_eq!(truncate(&mut state, 41, 0, 1), UNINITIALIZED);
        assert_eq!(state.find(41).unwrap().push(17), 0);
        assert_eq!(state.find(41).unwrap().read(0), 17);
        let other = state.find(42).unwrap();
        assert_eq!((other.handle, other.len, other.capacity), (42, 4, 4));
        assert_eq!(other.data, peer_pointer);
        assert_eq!(peer, peer_before);
        assert_eq!(state.next_handle, 43);
        // Only local, test-owned descriptors and stack storage. Mark the
        // token absent without calling release/unmap on a stack pointer.
        state.buffers[0] = Buffer::EMPTY;
        assert_eq!(truncate(&mut state, 41, 1, 1), BAD_HANDLE);
        // SAFETY: these two serialized lookups use the untouched empty
        // standalone STATE, never create a mapping, and cannot mutate it.
        unsafe {
            assert_eq!(rable_buffer_truncate_tail(0, 0, 1), BAD_HANDLE);
            assert_eq!(rable_buffer_truncate_tail(u64::MAX, 0, 1), BAD_HANDLE);
        }
    }
}

// Experimental bulk ABI is deliberately excluded from the compiler's
// currently admitted eight-export object. Opt-in native tests exercise it.
#[cfg(rable_buffer_bulk)]
const ALIAS: i64 = -9;

#[cfg(rable_buffer_bulk)]
impl Buffer {
    fn reserve_additional(&mut self, additional: u64) -> i64 {
        let Some(required) = self.len.checked_add(additional) else {
            return LIMIT;
        };
        if required <= self.capacity {
            return 0;
        }
        self.grow(required)
    }
}

#[cfg(rable_buffer_bulk)]
impl State {
    fn append_from(&mut self, dst: u64, src: u64, start: u64, count: u64) -> i64 {
        // Validate both tokens before checking aliasing or range.
        if self.find(dst).is_none() {
            return BAD_HANDLE;
        }
        let Some(source) = self.find(src) else {
            return BAD_HANDLE;
        };
        if dst == src {
            return ALIAS;
        }
        if start > source.len || count > source.len - start {
            return UNINITIALIZED;
        }
        let pointer = source.data;

        let Some(target) = self.find(dst) else {
            return BAD_HANDLE;
        };
        let Some(end) = target.len.checked_add(count) else {
            return LIMIT;
        };
        // Any fallible allocation/release is finished before copying from
        // the source. Allocation failure cannot publish a partial append.
        let result = target.reserve_additional(count);
        if result != 0 {
            return result;
        }

        for i in 0..count as usize {
            // SAFETY: the source token is distinct, live and unchanged by
            // target growth. start+i lies in the source initialized prefix;
            // target.len+i is in its reserved, previously uninitialized
            // suffix. Zero count executes no pointer operations. Both
            // mappings are private and non-overlapping by construction.
            // Volatile transfers keep the object free of libc dependencies.
            unsafe {
                target
                    .data
                    .add(target.len as usize + i)
                    .write_volatile(pointer.add(start as usize + i).read_volatile());
            }
        }
        target.len = end;
        0
    }
}

#[cfg(rable_buffer_bulk)]
entry!(rable_buffer_reserve_additional(additional) => |b| b.reserve_additional(additional));

/// # Safety
/// Caller must serialize all runtime entries and preserve runtime mappings.
#[cfg(rable_buffer_bulk)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rable_buffer_append_from(
    dst: u64,
    src: u64,
    start: u64,
    count: u64,
) -> i64 {
    unsafe { with_state(|s| s.append_from(dst, src, start, count)) }
}

// Explicitly opt-in, separate from the admitted eight-export object and
// from the experimental bulk operation profile.
#[cfg(any(rable_buffer_utf8, rable_buffer_path_valid))]
fn valid_utf8(mut bytes: &[u8]) -> bool {
    while let Some((&lead, tail)) = bytes.split_first() {
        // Canonical Unicode scalar encoding. In addition to continuation
        // syntax, restrict the second byte at the four scalar boundaries.
        let (count, first_low, first_high) = match lead {
            0x00..=0x7f => {
                bytes = tail;
                continue;
            }
            0xc2..=0xdf => (1, 0x80, 0xbf),
            0xe0 => (2, 0xa0, 0xbf),
            0xe1..=0xec | 0xee..=0xef => (2, 0x80, 0xbf),
            0xed => (2, 0x80, 0x9f),
            0xf0 => (3, 0x90, 0xbf),
            0xf1..=0xf3 => (3, 0x80, 0xbf),
            0xf4 => (3, 0x80, 0x8f),
            _ => return false,
        };
        let Some((continuations, rest)) = tail.split_at_checked(count) else {
            return false;
        };
        let Some((&first, remaining)) = continuations.split_first() else {
            return false;
        };
        if !(first_low..=first_high).contains(&first)
            || !remaining.iter().all(|b| (0x80..=0xbf).contains(b))
        {
            return false;
        }
        bytes = rest;
    }
    true
}

#[cfg(rable_buffer_utf8)]
impl Buffer {
    fn utf8_valid(&self) -> i64 {
        // A live empty buffer is valid, including capacity zero where
        // there is no non-null pointer suitable for constructing a slice.
        if self.len == 0 {
            return 1;
        }
        // SAFETY: this live buffer owns a private mapping, len <= capacity
        // <= CAPACITY_MAX, all prefix bytes initialized, no concurrent or
        // reentrant accesses. Spare capacity is outside the returned slice.
        let bytes = unsafe { core::slice::from_raw_parts(self.data, self.len as usize) };
        i64::from(valid_utf8(bytes))
    }
}

/// # Safety
/// Caller must serialize all runtime entries and preserve runtime mappings.
/// This ABI returns -1 for any invalid token, including zero, rather than
/// conflating that error with invalid UTF-8 bytes.
#[cfg(rable_buffer_utf8)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rable_buffer_utf8_valid(handle: u64) -> i64 {
    unsafe { with_state(|s| s.find(handle).map_or(-1, |b| b.utf8_valid())) }
}

#[cfg(any(rable_buffer_file, rable_buffer_path_valid))]
const PATH_MAX: u64 = 4095;

// A pure application pathname predicate, independently selected from the
// raw file-open ABI. Linux raw pathnames need not contain valid UTF-8.
#[cfg(rable_buffer_path_valid)]
impl Buffer {
    fn path_valid(&self) -> i64 {
        if self.len == 0 || self.len > PATH_MAX {
            return 0;
        }
        // SAFETY: this live buffer owns a private mapping and all bytes in
        // 0..len are initialized; entries are serialized. No slack inspected.
        let bytes = unsafe { core::slice::from_raw_parts(self.data, self.len as usize) };
        // Spell out the scan: slice::contains may call core's out-of-line
        // memchr, which is not part of this standalone object.
        for &byte in bytes {
            if byte == 0 {
                return 0;
            }
        }
        i64::from(valid_utf8(bytes))
    }
}

/// Application predicate: nonempty <=4095-byte NUL-free strict UTF-8 prefix.
/// No path resolution or authorization is performed; no owner is modified.
///
/// # Safety
/// Caller must serialize all runtime entries and preserve runtime mappings.
/// Invalid tokens (including zero) return -1 rather than false.
#[cfg(rable_buffer_path_valid)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rable_file_path_valid(handle: u64) -> i64 {
    unsafe { with_state(|s| s.find(handle).map_or(-1, |b| b.path_valid())) }
}

// The separate stream opt-in performs bounded ordinary Linux I/O on the
// runtime's private storage. No source-level native admission exists yet.
#[cfg(any(rable_buffer_stream, rable_buffer_file))]
const IO_ERROR: i64 = -10;
#[cfg(any(rable_buffer_stream, rable_buffer_file))]
const IO_PROTOCOL: i64 = -11;

#[cfg(rable_buffer_stream)]
unsafe fn stdin_read(data: *mut u8, count: u64) -> i64 {
    let result: i64;
    // SAFETY: caller provides a private writable spare range of count bytes.
    // The syscall is fixed read(0, data, count); memory clobber retained.
    unsafe {
        asm!("syscall",
            inlateout("rax") 0_i64 => result,
            in("rdi") 0_u64,
            in("rsi") data,
            in("rdx") count,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack),
        );
    }
    result
}

#[cfg(rable_buffer_stream)]
unsafe fn stdout_write(data: *const u8, count: u64) -> i64 {
    let result: i64;
    // SAFETY: caller provides a private initialized range of count bytes.
    // The syscall is fixed write(1, data, count); memory clobber retained.
    unsafe {
        asm!("syscall",
            inlateout("rax") 1_i64 => result,
            in("rdi") 1_u64,
            in("rsi") data,
            in("rdx") count,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack),
        );
    }
    result
}

#[cfg(any(rable_buffer_stream, rable_buffer_file))]
fn transfer_result(result: i64, requested: u64) -> i64 {
    if result < 0 {
        IO_ERROR
    } else if result as u64 > requested {
        // Linux's count contract is trusted; a contradictory return is
        // not an ordinary I/O error that an admitted source may handle.
        IO_PROTOCOL
    } else {
        result
    }
}

#[cfg(rable_buffer_stream)]
impl Buffer {
    fn read_stdin(&mut self, requested: u64) -> i64 {
        // Difference is nonnegative by the live buffer invariant.
        if requested > self.capacity - self.len {
            return FULL;
        }
        if requested == 0 {
            return 0;
        }
        // SAFETY: requested > 0 proves nonempty mapping. The range starts
        // exactly at len and ends no later than capacity; existing prefix
        // cannot be touched by this kernel operation.
        let result = unsafe { stdin_read(self.data.add(self.len as usize), requested) };
        let actual = transfer_result(result, requested);
        if actual > 0 {
            // Publish initializedness only for the positive byte count
            // returned by Linux; len + actual <= capacity <= CAPACITY_MAX.
            self.len = self.len.wrapping_add(actual as u64);
        }
        actual
    }

    fn write_stdout(&self, start: u64, requested: u64) -> i64 {
        if start > self.len || requested > self.len - start {
            return UNINITIALIZED;
        }
        if requested == 0 {
            return 0;
        }
        // SAFETY: start + requested lies in the initialized prefix,
        // requested > 0 guarantees a non-null mapping. The fixed syscall
        // reads that range; no owner or buffer metadata is mutated.
        let result = unsafe { stdout_write(self.data.add(start as usize), requested) };
        transfer_result(result, requested)
    }
}

#[cfg(rable_buffer_stream)]
entry!(rable_buffer_read_stdin(requested) => |b| b.read_stdin(requested));

#[cfg(rable_buffer_stream)]
entry!(rable_buffer_write_stdout(start, requested) => |b| b.write_stdout(start, requested));

// The file option is independent of buffer bulk/UTF-8/stdio options.
// This is a private Linux host boundary, not a source-level file API.
#[cfg(rable_buffer_file)]
mod file_capability {
    use super::*;
    use core::{mem::MaybeUninit, ptr::addr_of};

    const FILE_BIT: u64 = 1 << 63;
    const FILE_MAX: usize = 16;
    #[cfg(rable_buffer_path_pair)]
    const READER_LIMIT: u64 = 1 << 62;
    #[cfg(not(rable_buffer_path_pair))]
    const READER_LIMIT: u64 = FILE_BIT;
    const OPEN_HOST_ERROR: u64 = 1;
    const OPEN_BAD_BUFFER: u64 = 2;
    const OPEN_BAD_PATH: u64 = 3;
    const OPEN_LIMIT: u64 = 4;
    const BAD_READ_BUFFER: i64 = -12;
    // Linux x86-64 kernel errors are negative errno values in -4095..=-1.
    // EBADF contradicts our exclusive ownership of a live readable file
    // descriptor. It is an invariant failure, not an ordinary host outcome.
    fn file_read_result(result: i64, requested: u64) -> i64 {
        if result == -9 || result < -4095 {
            IO_PROTOCOL
        } else {
            transfer_result(result, requested)
        }
    }

    fn file_close_result(result: i64) -> i64 {
        match result {
            0 => 0,
            -4095..=-1 if result != -9 => IO_ERROR,
            _ => IO_PROTOCOL,
        }
    }

    #[cfg(test)]
    #[test]
    fn file_kernel_reply_classification_is_exact() {
        for errno in -4095..=-1 {
            let expected = if errno == -9 { IO_PROTOCOL } else { IO_ERROR };
            assert_eq!(file_read_result(errno, 1), expected);
            assert_eq!(file_close_result(errno), expected);
        }
        for invalid in [i64::MIN, -4096, 2, i64::MAX] {
            assert_eq!(file_read_result(invalid, 1), IO_PROTOCOL);
            assert_eq!(file_close_result(invalid), IO_PROTOCOL);
        }
        assert_eq!(file_read_result(0, 0), 0);
        assert_eq!(file_read_result(0, 1), 0);
        assert_eq!(file_read_result(1, 1), 1);
        assert_eq!(file_read_result(1, 0), IO_PROTOCOL);
        assert_eq!(file_close_result(0), 0);
        assert_eq!(file_close_result(1), IO_PROTOCOL);
    }

    // Linux x86-64 openat flags. No create, truncate, write, or arbitrary
    // mode from a source program.
    const AT_FDCWD: i64 = -100;
    const O_CLOEXEC: u64 = 0o2_000_000;
    const O_DIRECTORY: u64 = 0o200_000;
    const O_NOFOLLOW: u64 = 0o400_000;
    const O_PATH: u64 = 0o10_000_000;
    const O_NONBLOCK: u64 = 0o4_000;
    const O_NOCTTY: u64 = 0o400;

    // Linux close releases a valid descriptor even on ordinary error.
    // Never retry: the descriptor number may already be reusable.
    fn close_raw(fd: i64) -> i64 {
        let result: i64;
        // SAFETY: fd is exclusively owned by an internal OwnedFd.
        unsafe {
            asm!("syscall",
                inlateout("rax") 3_i64 => result,
                in("rdi") fd,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack),
            );
        }
        result
    }

    struct OwnedFd(i64);

    impl OwnedFd {
        // SAFETY requirement: path points to a live, NUL-terminated
        // initialized path; dir is AT_FDCWD or a live pinned directory.
        unsafe fn open(dir: i64, path: *const u8, flags: u64) -> Option<Self> {
            let result: i64;
            // SAFETY: fixed Linux openat ABI and fixed internally selected
            // flags. Path and its lifetime are established by caller.
            unsafe {
                asm!("syscall",
                    inlateout("rax") 257_i64 => result,
                    in("rdi") dir,
                    in("rsi") path,
                    in("rdx") flags,
                    in("r10") 0_u64,
                    lateout("rcx") _,
                    lateout("r11") _,
                    options(nostack),
                );
            }
            (result >= 0).then(|| Self(result))
        }

        fn close(self) -> i64 {
            let fd = self.0;
            core::mem::forget(self); // consume ownership; no second close
            close_raw(fd)
        }
    }

    impl Drop for OwnedFd {
        fn drop(&mut self) {
            let _ = close_raw(self.0);
        }
    }

    // Only the fields used from the Linux x86-64 UAPI statx layout.
    #[repr(C)]
    struct Statx {
        mask: u32,
        blksize: u32,
        attributes: u64,
        nlink: u32,
        uid: u32,
        gid: u32,
        mode: u16,
        spare: u16,
        ino: u64,
        other_before_dev: [u8; 96],
        dev_major: u32,
        dev_minor: u32,
        rest: [u8; 112],
    }

    const _: () = {
        assert!(core::mem::size_of::<Statx>() == 256);
        assert!(core::mem::offset_of!(Statx, mode) == 28);
        assert!(core::mem::offset_of!(Statx, ino) == 32);
        assert!(core::mem::offset_of!(Statx, dev_major) == 136);
    };

    #[derive(PartialEq, Eq)]
    struct Identity {
        ino: u64,
        major: u32,
        minor: u32,
    }

    fn regular(fd: &OwnedFd) -> Option<Identity> {
        let mut info = MaybeUninit::<Statx>::uninit();
        let result: i64;
        const STATX_TYPE_INO: u64 = 0x101;
        // SAFETY: fixed statx ABI; AT_EMPTY_PATH resolves the pinned fd,
        // not a mutable pathname. Output is a live 256-byte UAPI buffer.
        unsafe {
            asm!("syscall",
                inlateout("rax") 332_i64 => result,
                in("rdi") fd.0,
                in("rsi") c"".as_ptr(),
                in("rdx") 0x1100_u64, // AT_EMPTY_PATH | AT_SYMLINK_NOFOLLOW
                in("r10") STATX_TYPE_INO,
                in("r8") info.as_mut_ptr(),
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack),
            );
        }
        if result != 0 {
            return None;
        }
        let info = info.as_ptr();
        // SAFETY: successful statx initializes its returned fields. Check
        // the requested type/inode mask before relying on those fields;
        // device identity fields are returned by statx independently.
        unsafe {
            if u64::from(addr_of!((*info).mask).read()) & STATX_TYPE_INO != STATX_TYPE_INO
                || addr_of!((*info).mode).read() & 0xf000 != 0x8000
            {
                return None;
            }
            Some(Identity {
                ino: addr_of!((*info).ino).read(),
                major: addr_of!((*info).dev_major).read(),
                minor: addr_of!((*info).dev_minor).read(),
            })
        }
    }

    fn filesystem(fd: &OwnedFd) -> Option<u64> {
        // Linux x86-64 statfs is 120 bytes, aligned 8, starts with f_type
        // (__kernel_long_t). Rounded storage also covers the entire struct.
        let mut info = MaybeUninit::<[u64; 16]>::uninit();
        let result: i64;
        // SAFETY: fixed Linux fstatfs ABI, entire private output is writable.
        unsafe {
            asm!("syscall",
                inlateout("rax") 138_i64 => result,
                in("rdi") fd.0,
                in("rsi") info.as_mut_ptr(),
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack),
            );
        }
        if result != 0 {
            return None;
        }
        // SAFETY: the successful call writes the f_type field.
        Some(unsafe { info.as_ptr().cast::<u64>().read() })
    }

    fn supported_filesystem(fd: &OwnedFd) -> bool {
        matches!(
            filesystem(fd),
            // ext2/3/4, tmpfs, XFS, Btrfs, overlayfs
            Some(0xef53 | 0x0102_1994 | 0x5846_5342 | 0x9123_683e | 0x794c_7630)
        )
    }

    // Internal path is initialized, capped and NUL-terminated by the caller.
    unsafe fn open_regular(path: *const u8) -> Option<OwnedFd> {
        // SAFETY: caller provides the path. O_PATH does not activate the
        // target's read-open operation. NOFOLLOW pins final symlinks themselves,
        // which fail the regular-type check below.
        let probe = unsafe { OwnedFd::open(AT_FDCWD, path, O_PATH | O_NOFOLLOW | O_CLOEXEC) }?;
        let identity = regular(&probe)?;
        if !supported_filesystem(&probe) {
            return None;
        }

        // Reopen the pinned object instead of resolving the caller's path
        // a second time. Require actual procfs for the internal fd directory.
        // SAFETY: fixed internal path and O_PATH directory-only flags.
        let directory = unsafe {
            OwnedFd::open(
                AT_FDCWD,
                c"/proc/self/fd".as_ptr().cast(),
                O_PATH | O_DIRECTORY | O_CLOEXEC,
            )
        }?;
        if filesystem(&directory) != Some(0x9fa0) {
            return None;
        }

        // Generate only the decimal name of our own still-live probe FD.
        // No source value is ever used as a descriptor number or path here.
        let mut digits = [0u8; 21]; // max u64 decimal digits + terminal zero
        let mut value = probe.0 as u64;
        let mut offset = 20;
        for digit in digits[..20].iter_mut().rev() {
            *digit = b'0' + (value % 10) as u8;
            offset -= 1;
            value /= 10;
            if value == 0 {
                break;
            }
        }
        // SAFETY: offset is within the initialized digits array, which is
        // NUL-terminated; directory and probe remain alive through this call.
        // The only access mode is O_RDONLY; NONBLOCK and NOCTTY do not
        // introduce write access or activate a controlling terminal.
        let readable = unsafe {
            OwnedFd::open(
                directory.0,
                digits.as_ptr().add(offset),
                O_CLOEXEC | O_NONBLOCK | O_NOCTTY,
            )
        }?;
        if regular(&readable)? != identity || !supported_filesystem(&readable) {
            return None;
        }
        let directory_result = directory.close();
        let probe_result = probe.close();
        if directory_result != 0 || probe_result != 0 {
            return None;
        }
        Some(readable)
    }

    struct FileSlot {
        token: u64,
        fd: Option<OwnedFd>,
    }

    impl FileSlot {
        const EMPTY: Self = Self { token: 0, fd: None };
    }

    struct FileTable {
        slots: [FileSlot; FILE_MAX],
        next: u64,
    }

    static mut FILES: FileTable = FileTable {
        slots: [const { FileSlot::EMPTY }; FILE_MAX],
        next: 1,
    };

    unsafe fn with_files<R>(f: impl FnOnce(&mut FileTable) -> R) -> R {
        // SAFETY: same serialized, non-reentrant entry requirement as buffer
        // state. This is a distinct static allocation, not an alias.
        f(unsafe { &mut *(&raw mut FILES) })
    }

    impl FileTable {
        #[cfg_attr(rable_buffer_heap_map, inline(always))]
        fn find(&mut self, token: u64) -> Option<&mut FileSlot> {
            if token & FILE_BIT == 0 {
                return None;
            }
            self.slots.iter_mut().find(|s| s.token == token)
        }

        fn open(&mut self, source: &Buffer) -> u64 {
            #[cfg(rable_buffer_path_pair)]
            if path_pair_writer::live_writer() {
                return OPEN_LIMIT;
            }

            if source.len == 0 || source.len > PATH_MAX {
                return OPEN_BAD_PATH;
            }
            let mut path = MaybeUninit::<[u8; PATH_MAX as usize + 1]>::uninit();
            let ptr = path.as_mut_ptr().cast::<u8>();
            for i in 0..source.len as usize {
                // SAFETY: i is inside the initialized prefix of a live
                // source. Check NUL before constructing the native path.
                let byte = unsafe { source.data.add(i).read() };
                if byte == 0 {
                    return OPEN_BAD_PATH;
                }
                // SAFETY: i < len <= PATH_MAX, and stack path is exclusive.
                unsafe { ptr.add(i).write_volatile(byte) };
            }
            // SAFETY: len <= PATH_MAX leaves exactly room for the terminator.
            unsafe { ptr.add(source.len as usize).write_volatile(0) };
            if self.next >= READER_LIMIT {
                return OPEN_LIMIT;
            }
            let Some(slot) = self.slots.iter_mut().find(|s| s.token == 0) else {
                return OPEN_LIMIT;
            };
            // SAFETY: the copied initialized path prefix plus terminator
            // remains live and private until open_regular returns.
            let Some(fd) = (unsafe { open_regular(ptr) }) else {
                return OPEN_HOST_ERROR;
            };
            let token = FILE_BIT | self.next;
            *slot = FileSlot {
                token,
                fd: Some(fd),
            };
            self.next = self.next.wrapping_add(1); // <= FILE_BIT, never reused
            token
        }

        fn close(&mut self, token: u64) -> i64 {
            let Some(slot) = self.find(token) else {
                return BAD_HANDLE;
            };
            let Some(fd) = slot.fd.take() else {
                return IO_PROTOCOL;
            };
            // Publish the consumed state even when Linux reports an
            // ordinary close error. Never retry a released descriptor.
            slot.token = 0;
            file_close_result(fd.close())
        }
    }

    impl Buffer {
        fn read_file(&mut self, fd: &OwnedFd, requested: u64) -> i64 {
            if requested > self.capacity - self.len {
                return FULL;
            }
            if requested == 0 {
                return 0;
            }
            let result: i64;
            // SAFETY: positive count fits the reserved spare suffix of
            // this exclusive live mapping; fd is live, read-only and
            // regular. Kernel writes at most requested bytes.
            unsafe {
                asm!("syscall",
                    inlateout("rax") 0_i64 => result,
                    in("rdi") fd.0,
                    in("rsi") self.data.add(self.len as usize),
                    in("rdx") requested,
                    lateout("rcx") _,
                    lateout("r11") _,
                    options(nostack),
                );
            }
            let actual = file_read_result(result, requested);
            if actual > 0 {
                self.len = self.len.wrapping_add(actual as u64); // <= capacity
            }
            actual
        }
    }

    /// # Safety
    /// Serialize every native runtime entry; preserve private mappings,
    /// descriptor ownership, and trusted Linux procfs environment.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn rable_file_open_readonly(path_buffer: u64) -> u64 {
        // SAFETY: caller provides the shared runtime entry invariants.
        unsafe {
            with_state(|state| {
                let Some(path) = state.find(path_buffer) else {
                    return OPEN_BAD_BUFFER;
                };
                with_files(|files| files.open(path))
            })
        }
    }

    /// # Safety
    /// Same runtime entry and ownership invariants as open.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn rable_file_read_into(file: u64, buffer: u64, requested: u64) -> i64 {
        // SAFETY: caller provides the shared runtime entry invariants.
        unsafe {
            with_files(|files| {
                let Some(slot) = files.find(file) else {
                    return BAD_HANDLE;
                };
                let Some(fd) = &slot.fd else {
                    return IO_PROTOCOL;
                };
                with_state(|state| {
                    let Some(target) = state.find(buffer) else {
                        return BAD_READ_BUFFER;
                    };
                    target.read_file(fd, requested)
                })
            })
        }
    }

    /// # Safety
    /// Same runtime entry and ownership invariants as open.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn rable_file_close(file: u64) -> i64 {
        // SAFETY: caller provides the shared runtime entry invariants.
        unsafe { with_files(|files| files.close(file)) }
    }
    // Separate opt-in writer. It cannot be used as a read capability and
    // never accepts a source-supplied descriptor or pointer.
    #[cfg(rable_buffer_path_pair)]
    mod path_pair_writer {
        use super::*;

        const MAX_PAIR_PATH: u64 = 32;
        const MAX_IMAGE: u64 = 312;
        const WRITER_BIT: u64 = 1 << 62;
        const WRITER_TAG: u64 = FILE_BIT | WRITER_BIT;
        const OPEN_EXISTS: u64 = 5;
        const OPEN_CREATED_REJECTED: u64 = 6;
        const OPEN_CREATED_CLOSE_ERROR: u64 = 7;
        const OPEN_PROTOCOL: u64 = 8;

        fn bounded_path(buffer: &Buffer) -> bool {
            buffer.len <= MAX_PAIR_PATH && buffer.path_valid() != 0
        }

        // The serialized runtime validates two complete initialized owners,
        // with no mutation or host operation. The driver/observer must retain
        // these exact prefixes and enforce the check before acquisition.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_path_pair_validate(input: u64, output: u64) -> i64 {
            unsafe {
                with_state(|state| {
                    let Some(a) = state.find(input) else {
                        return BAD_HANDLE;
                    };
                    if !bounded_path(a) {
                        return 128;
                    }
                    let mut first = [0u8; MAX_PAIR_PATH as usize];
                    let len = a.len;
                    for i in 0..len as usize {
                        // SAFETY: the live validated prefix is initialized.
                        first
                            .as_mut_ptr()
                            .add(i)
                            .write_volatile(a.data.add(i).read());
                    }
                    let Some(b) = state.find(output) else {
                        return BAD_HANDLE;
                    };
                    if !bounded_path(b) {
                        return 129;
                    }
                    if b.len != len {
                        return 0;
                    }
                    for i in 0..len as usize {
                        if b.data.add(i).read() != first.as_ptr().add(i).read_volatile() {
                            return 0;
                        }
                    }
                    130
                })
            }
        }

        // Only this function can acquire a writer descriptor. A new
        // directory entry is exclusive and no existing destination is
        // opened/truncated; caller chooses the parent namespace.
        unsafe fn create_raw(path: *const u8) -> i64 {
            const O_WRONLY: u64 = 1;
            const O_CREAT: u64 = 0o100;
            const O_EXCL: u64 = 0o200;
            const MODE: u64 = 0o600;
            let result: i64;
            // SAFETY: the compiler-private path is validated, initialized,
            // terminated and remains live through this fixed syscall.
            unsafe {
                asm!("syscall",
                    inlateout("rax") 257_i64 => result,
                    in("rdi") AT_FDCWD,
                    in("rsi") path,
                    in("rdx") O_WRONLY|O_CREAT|O_EXCL|O_NOFOLLOW|O_CLOEXEC|O_NOCTTY,
                    in("r10") MODE,
                    lateout("rcx") _,lateout("r11") _,options(nostack),
                );
            }
            result
        }

        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        struct WriteProgress {
            source: u64,
            len: u64,
            offset: u64,
            terminal: bool,
        }
        impl WriteProgress {
            const NEW: Self = Self {
                source: 0,
                len: 0,
                offset: 0,
                terminal: false,
            };
            fn request(
                &mut self,
                source: u64,
                len: u64,
                start: u64,
                requested: u64,
            ) -> Result<(), i64> {
                if self.terminal {
                    return Err(IO_PROTOCOL);
                }
                if source == 0
                    || len == 0
                    || len > MAX_IMAGE
                    || start != self.offset
                    || start >= len
                    || requested == 0
                    || requested > len - start
                    || requested > 8 - start % 8
                {
                    return Err(FULL);
                }
                if self.source != 0 && (self.source != source || self.len != len) {
                    return Err(IO_PROTOCOL);
                }
                self.source = source;
                self.len = len;
                Ok(())
            }
            fn complete(&mut self, raw: i64, requested: u64) -> i64 {
                // A zero-size reply to nonempty write is terminal, not EOF
                // or a retry. EBADF and malformed replies are protocol.
                let actual = file_read_result(raw, requested);
                if actual > 0 {
                    self.offset = self.offset.wrapping_add(actual as u64);
                } else {
                    self.terminal = true;
                }
                actual
            }
        }

        struct Writer {
            token: u64,
            fd: OwnedFd,
            progress: WriteProgress,
        }
        struct WriterTable {
            next: u64,
            live: Option<Writer>,
        }
        static mut WRITER: WriterTable = WriterTable {
            next: 1,
            live: None,
        };
        unsafe fn with_writer<R>(f: impl FnOnce(&mut WriterTable) -> R) -> R {
            // SAFETY: same serialized runtime entry as FILES and STATE.
            f(unsafe { &mut *(&raw mut WRITER) })
        }
        pub(super) fn live_writer() -> bool {
            // Called by existing reader-open only in this opt-in mode,
            // without a live borrow of WRITER.
            unsafe { with_writer(|table| table.live.is_some()) }
        }

        impl WriterTable {
            fn open(&mut self, path_buffer: &Buffer) -> u64 {
                if !bounded_path(path_buffer) {
                    return OPEN_BAD_PATH;
                }
                if self.live.is_some() || self.next >= WRITER_BIT {
                    return OPEN_LIMIT;
                }
                let len = path_buffer.len as usize;
                let mut terminated = MaybeUninit::<[u8; MAX_PAIR_PATH as usize + 1]>::uninit();
                let path = terminated.as_mut_ptr().cast::<u8>();
                for i in 0..len {
                    // SAFETY: source initialized, destination private.
                    unsafe {
                        path.add(i).write_volatile(path_buffer.data.add(i).read());
                    }
                }
                // SAFETY: room for terminator and initialized prefix.
                unsafe {
                    path.add(len).write_volatile(0);
                }
                let result = unsafe { create_raw(path) };
                let fd = match result {
                    -17 => return OPEN_EXISTS,  // EEXIST
                    -9 => return OPEN_PROTOCOL, // AT_FDCWD, owned ABI: EBADF is inconsistent
                    -4095..=-1 => return OPEN_HOST_ERROR,
                    0..=2147483647 => OwnedFd(result),
                    _ => return OPEN_PROTOCOL,
                };
                // On an ordinary post-create policy refusal, retire the
                // new descriptor but do not delete the new empty entry.
                if regular(&fd).is_none() || !supported_filesystem(&fd) {
                    return match file_close_result(fd.close()) {
                        0 => OPEN_CREATED_REJECTED,
                        IO_ERROR => OPEN_CREATED_CLOSE_ERROR,
                        _ => OPEN_PROTOCOL,
                    };
                }
                let token = WRITER_TAG | self.next;
                self.next = self.next.wrapping_add(1); // <= WRITER_BIT
                self.live = Some(Writer {
                    token,
                    fd,
                    progress: WriteProgress::NEW,
                });
                token
            }
        }

        /// No source-supplied flags, mode, pointers or descriptors.
        /// Requires completed reader acquisition/retirement in this mode.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_file_create_new(path: u64) -> u64 {
            unsafe {
                if with_files(|files| files.slots.iter().any(|slot| slot.token != 0)) {
                    return OPEN_LIMIT;
                }
                with_state(|state| {
                    let Some(path) = state.find(path) else {
                        return OPEN_BAD_BUFFER;
                    };
                    with_writer(|writers| writers.open(path))
                })
            }
        }

        /// The stable initialized image owner must be retained immutable by
        /// the sealed driver. This runtime checks identity, len, offset and
        /// chunk residual, but cannot prove caller immutability itself.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_file_write_from(
            writer: u64,
            source: u64,
            start: u64,
            requested: u64,
        ) -> i64 {
            unsafe {
                with_writer(|writers| {
                    let Some(live) = writers.live.as_mut().filter(|w| w.token == writer) else {
                        return BAD_HANDLE;
                    };
                    with_state(|state| {
                        let Some(buffer) = state.find(source) else {
                            return BAD_READ_BUFFER;
                        };
                        if let Err(error) =
                            live.progress.request(source, buffer.len, start, requested)
                        {
                            return error;
                        }
                        let raw: i64;
                        // SAFETY: exclusive writer descriptor and stable source
                        // owner; positive range inside initialized bytes, at most
                        // one chunk residual. No kernel write into source memory.
                        asm!("syscall",inlateout("rax") 1_i64=>raw,
                        in("rdi") live.fd.0,
                        in("rsi") buffer.data.add(start as usize),
                        in("rdx") requested,
                        lateout("rcx") _,lateout("r11") _,options(nostack));
                        live.progress.complete(raw, requested)
                    })
                })
            }
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_file_writer_close(writer: u64) -> i64 {
            unsafe {
                with_writer(|writers| {
                    if !writers.live.as_ref().is_some_and(|w| w.token == writer) {
                        return BAD_HANDLE;
                    }
                    let Some(live) = writers.live.take() else {
                        return IO_PROTOCOL;
                    };
                    file_close_result(live.fd.close())
                })
            }
        }

        #[cfg(test)]
        #[test]
        fn writer_progress_only_exact_positive_residuals_and_terminal() {
            for response in [-4096, -9, -5, 0, 1, 2, 8, 9] {
                let mut s = WriteProgress::NEW;
                assert_eq!(s.request(17, 312, 0, 8), Ok(()));
                let actual = s.complete(response, 8);
                if (1..=8).contains(&response) {
                    assert_eq!(actual, response);
                    assert_eq!(s.offset, response as u64);
                    assert_eq!(s.request(17, 312, s.offset, 8 - s.offset % 8), Ok(()));
                    assert_eq!(s.request(18, 312, s.offset, 1), Err(IO_PROTOCOL));
                } else {
                    assert_eq!(s.offset, 0);
                    assert!(s.terminal);
                    assert_eq!(s.request(17, 312, 0, 1), Err(IO_PROTOCOL));
                }
            }
            let mut s = WriteProgress::NEW;
            assert_eq!(s.request(1, 312, 0, 9), Err(FULL));
            assert_eq!(s.request(1, 312, 0, 0), Err(FULL));
            assert_eq!(s.request(1, 313, 0, 1), Err(FULL));
            assert_eq!(s.request(1, 312, 1, 1), Err(FULL));
            assert_eq!(s.source, 0);
        }
    }
}

// Private allocator-backed u64/u64 map ABI. This mode uses the existing
// mapping allocator and numeric Buffer handles; it does not allocate inline
// table storage or authorize ordinary byte-buffer operations on map handles.
#[cfg(rable_buffer_heap_map)]
mod heap_map {
    use super::*;
    const STRIDE: u64 = 24;
    const TAG: u64 = 0;
    const KEY: u64 = 8;
    const VALUE: u64 = 16;
    const INVALID: u64 = LIMIT as u64;
    const ALREADY: u64 = 0;
    const GROWN: u64 = 1;
    const DENIED: u64 = 2;

    #[repr(C)]
    pub struct Reply {
        status: u64,
        value: u64,
    }
    impl Reply {
        #[inline(always)]
        fn new(status: u64, value: u64) -> Self {
            Self { status, value }
        }
    }

    #[inline(always)]
    fn valid_capacity(n: u64) -> bool {
        #[cfg(not(any(
            rable_buffer_heap_map_slots16,
            rable_buffer_heap_map_slots64,
            rable_buffer_heap_map_slots256,
            rable_buffer_heap_map_slots4096
        )))]
        {
            matches!(n, 0 | 2 | 4 | 8)
        }
        #[cfg(rable_buffer_heap_map_slots16)]
        {
            matches!(n, 0 | 2 | 4 | 8 | 16)
        }
        #[cfg(rable_buffer_heap_map_slots64)]
        {
            matches!(n, 0 | 2 | 4 | 8 | 16 | 32 | 64)
        }
        #[cfg(rable_buffer_heap_map_slots256)]
        {
            matches!(n, 0 | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256)
        }
        #[cfg(rable_buffer_heap_map_slots4096)]
        {
            matches!(
                n,
                0 | 2 | 4 | 8 | 16 | 32 | 64 | 128 | 256 | 512 | 1024 | 2048 | 4096
            )
        }
    }
    #[inline(always)]
    fn table_slots(b: &Buffer) -> Option<u64> {
        // Only map entry points can reach this private mode's verified
        // caller. The complete mapped extent is initialized; len is bytes,
        // not occupancy count.
        if b.capacity != b.len
            || (b.capacity == 0) != b.data.is_null()
            || (!b.data.is_null() && (b.data as usize) & 7 != 0)
        {
            return None;
        }
        match b.capacity {
            0 => Some(0),
            48 => Some(2),
            96 => Some(4),
            192 => Some(8),
            #[cfg(any(
                rable_buffer_heap_map_slots16,
                rable_buffer_heap_map_slots64,
                rable_buffer_heap_map_slots256,
                rable_buffer_heap_map_slots4096
            ))]
            384 => Some(16),
            #[cfg(any(
                rable_buffer_heap_map_slots64,
                rable_buffer_heap_map_slots256,
                rable_buffer_heap_map_slots4096
            ))]
            768 => Some(32),
            #[cfg(any(
                rable_buffer_heap_map_slots64,
                rable_buffer_heap_map_slots256,
                rable_buffer_heap_map_slots4096
            ))]
            1536 => Some(64),
            #[cfg(any(rable_buffer_heap_map_slots256, rable_buffer_heap_map_slots4096))]
            3072 => Some(128),
            #[cfg(any(rable_buffer_heap_map_slots256, rable_buffer_heap_map_slots4096))]
            6144 => Some(256),
            #[cfg(rable_buffer_heap_map_slots4096)]
            12288 => Some(512),
            #[cfg(rable_buffer_heap_map_slots4096)]
            24576 => Some(1024),
            #[cfg(rable_buffer_heap_map_slots4096)]
            49152 => Some(2048),
            #[cfg(rable_buffer_heap_map_slots4096)]
            98304 => Some(4096),
            _ => None,
        }
    }

    // Safety: every call site establishes an allocator-backed region of
    // n*24 bytes (n<=4096 only in the explicit private tier, <=8 by default), slot<n,
    // lane in {0,8,16}, and initialized reads.
    #[inline(always)]
    unsafe fn read_lane(base: *mut u8, slot: u64, lane: u64) -> u64 {
        unsafe {
            base.add((slot * STRIDE + lane) as usize)
                .cast::<u64>()
                .read_volatile()
        }
    }
    #[inline(always)]
    unsafe fn write_lane(base: *mut u8, slot: u64, lane: u64, value: u64) {
        unsafe {
            base.add((slot * STRIDE + lane) as usize)
                .cast::<u64>()
                .write_volatile(value);
        }
    }

    // Full existing-key scan, even after an empty slot or a matching key.
    // A deleted slot may retain stale key/value bits but never contributes
    // membership. Reject a duplicate/noncanonical tag in the private ABI.
    #[inline(always)]
    unsafe fn position(base: *mut u8, n: u64, key: u64) -> Result<Option<u64>, u64> {
        let mut found = None;
        for i in 0..n {
            match unsafe { read_lane(base, i, TAG) } {
                0 => {}
                1 => {
                    if unsafe { read_lane(base, i, KEY) } == key {
                        if found.is_some() {
                            return Err(INVALID);
                        }
                        found = Some(i);
                    }
                }
                _ => return Err(INVALID),
            }
        }
        Ok(found)
    }

    #[inline(always)]
    unsafe fn vacancy(base: *mut u8, n: u64, key: u64) -> Result<Option<u64>, u64> {
        if n == 0 {
            return Ok(None);
        }
        // Exact key mod n in this power-of-two admitted subset.
        let mask = n - 1;
        let home = key & mask;
        for i in 0..n {
            let at = (home + i) & mask;
            match unsafe { read_lane(base, at, TAG) } {
                0 => return Ok(Some(at)),
                1 => {}
                _ => return Err(INVALID),
            }
        }
        Ok(None)
    }
    #[inline(always)]
    unsafe fn install(base: *mut u8, slot: u64, key: u64, value: u64) {
        // Publish occupancy only after both payload lanes have been written.
        unsafe {
            write_lane(base, slot, KEY, key);
            write_lane(base, slot, VALUE, value);
            write_lane(base, slot, TAG, 1);
        }
    }

    #[inline(always)]
    fn reserve(b: &mut Buffer, target: u64) -> u64 {
        let Some(old) = table_slots(b) else {
            return INVALID;
        };
        if !valid_capacity(target) {
            return INVALID;
        }
        if target <= old {
            return ALREADY;
        }
        let size = target * STRIDE;
        // Same existing allocator as byte buffers. Old mapping is live and
        // unchanged until the new table has been initialized and rehashed.
        let next = allocate(size);
        if next.is_null() {
            return DENIED;
        }
        for i in 0..target {
            // SAFETY: next has target slots; initialize every lane before reads.
            unsafe {
                write_lane(next, i, TAG, 0);
                write_lane(next, i, KEY, 0);
                write_lane(next, i, VALUE, 0);
            }
        }
        for i in 0..old {
            // SAFETY: the old descriptor has old fully initialized slots.
            match unsafe { read_lane(b.data, i, TAG) } {
                0 => {}
                1 => {
                    let key = unsafe { read_lane(b.data, i, KEY) };
                    let value = unsafe { read_lane(b.data, i, VALUE) };
                    #[cfg(rable_buffer_heap_set)]
                    if value != 0 {
                        let _ = unsafe { unmap_bytes(next, size) };
                        return INVALID;
                    }
                    // The newly initialized table has strictly more slots.
                    // On any inconsistent ABI path release only the new map.
                    let Ok(Some(dst)) = (unsafe { vacancy(next, target, key) }) else {
                        let _ = unsafe { unmap_bytes(next, size) };
                        return INVALID;
                    };
                    unsafe {
                        install(next, dst, key, value);
                    }
                }
                _ => {
                    let _ = unsafe { unmap_bytes(next, size) };
                    return INVALID;
                }
            }
        }
        if b.capacity != 0 && unsafe { unmap_bytes(b.data, b.capacity) } != 0 {
            let _ = unsafe { unmap_bytes(next, size) };
            return RELEASE as u64;
        }
        // Stable owner token, exact new storage and initialized byte extent.
        unsafe {
            ptr::addr_of_mut!(b.data).write_volatile(next);
            ptr::addr_of_mut!(b.capacity).write_volatile(size);
            ptr::addr_of_mut!(b.len).write_volatile(size);
        }
        GROWN
    }

    #[cfg(not(rable_buffer_heap_set))]
    #[inline(always)]
    fn put(b: &mut Buffer, key: u64, value: u64) -> Reply {
        let Some(n) = table_slots(b) else {
            return Reply::new(INVALID, 0);
        };
        let Ok(found) = (unsafe { position(b.data, n, key) }) else {
            return Reply::new(INVALID, 0);
        };
        if let Some(slot) = found {
            let old = unsafe { read_lane(b.data, slot, VALUE) };
            unsafe {
                write_lane(b.data, slot, VALUE, value);
            }
            return Reply::new(1, old);
        }
        let Ok(free) = (unsafe { vacancy(b.data, n, key) }) else {
            return Reply::new(INVALID, 0);
        };
        let Some(slot) = free else {
            return Reply::new(2, 0);
        };
        unsafe {
            install(b.data, slot, key, value);
        }
        Reply::new(0, 0)
    }

    #[cfg(rable_buffer_heap_set)]
    #[inline(always)]
    fn set_insert(b: &mut Buffer, key: u64) -> Reply {
        let Some(n) = table_slots(b) else {
            return Reply::new(INVALID, 0);
        };
        let Ok(found) = (unsafe { position(b.data, n, key) }) else {
            return Reply::new(INVALID, 0);
        };
        if let Some(slot) = found {
            // A duplicate is observationally a read-only membership result,
            // not a map replacement (even a same-value replacement).
            if unsafe { read_lane(b.data, slot, VALUE) } != 0 {
                return Reply::new(INVALID, 0);
            }
            return Reply::new(1, 0);
        }
        let Ok(free) = (unsafe { vacancy(b.data, n, key) }) else {
            return Reply::new(INVALID, 0);
        };
        let Some(slot) = free else {
            return Reply::new(2, 0);
        };
        unsafe {
            install(b.data, slot, key, 0);
        }
        Reply::new(0, 0)
    }

    #[inline(always)]
    fn get_or_remove(b: &mut Buffer, key: u64, remove: bool) -> Reply {
        let Some(n) = table_slots(b) else {
            return Reply::new(INVALID, 0);
        };
        let Ok(found) = (unsafe { position(b.data, n, key) }) else {
            return Reply::new(INVALID, 0);
        };
        let Some(slot) = found else {
            return Reply::new(0, 0);
        };
        let value = unsafe { read_lane(b.data, slot, VALUE) };
        #[cfg(rable_buffer_heap_set)]
        if value != 0 {
            return Reply::new(INVALID, 0);
        }
        if remove {
            // Delete only occupancy; the now-inactive initialized lanes may
            // remain stale. Lookup scans past holes and compares live keys.
            unsafe {
                write_lane(b.data, slot, TAG, 0);
            }
        }
        Reply::new(1, value)
    }

    // All entries require the same exclusive runtime serialization as the
    // existing buffer primitive family. Pair returns are SysV RAX/RDX.
    #[cfg(not(rable_buffer_heap_map_iterator))]
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn rable_map_create() -> i64 {
        unsafe { with_state(|s| s.new_buffer(0)) }
    }
    #[cfg(not(rable_buffer_heap_map_iterator))]
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn rable_map_try_reserve(token: u64, target: u64) -> u64 {
        unsafe { with_state(|s| s.find(token).map_or(INVALID, |b| reserve(b, target))) }
    }
    #[cfg(not(any(rable_buffer_heap_set, rable_buffer_heap_map_iterator)))]
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn rable_map_put(token: u64, key: u64, value: u64) -> Reply {
        unsafe {
            with_state(|s| {
                s.find(token)
                    .map_or(Reply::new(INVALID, 0), |b| put(b, key, value))
            })
        }
    }
    #[cfg(rable_buffer_heap_set)]
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn rable_set_insert(token: u64, key: u64) -> Reply {
        unsafe {
            with_state(|s| {
                s.find(token)
                    .map_or(Reply::new(INVALID, 0), |b| set_insert(b, key))
            })
        }
    }
    #[cfg(not(rable_buffer_heap_map_iterator))]
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn rable_map_get(token: u64, key: u64) -> Reply {
        unsafe {
            with_state(|s| {
                s.find(token)
                    .map_or(Reply::new(INVALID, 0), |b| get_or_remove(b, key, false))
            })
        }
    }
    #[cfg(not(rable_buffer_heap_map_iterator))]
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn rable_map_remove(token: u64, key: u64) -> Reply {
        unsafe {
            with_state(|s| {
                s.find(token)
                    .map_or(Reply::new(INVALID, 0), |b| get_or_remove(b, key, true))
            })
        }
    }
    #[cfg(not(rable_buffer_heap_map_iterator))]
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn rable_map_drop(token: u64) -> i64 {
        unsafe {
            with_state(|s| {
                s.find(token).map_or(BAD_HANDLE, |b| {
                    if table_slots(b).is_none() {
                        return LIMIT;
                    }
                    b.release()
                })
            })
        }
    }

    // The iterator-only control sidecar deliberately does not alter Buffer
    // or State. Descriptor revisions follow the exact live owner identity;
    // a released descriptor must be neutral before it can be reused.
    #[cfg(rable_buffer_heap_map_iterator)]
    mod iterator {
        use super::*;

        #[repr(C)]
        struct Cursor {
            token: u64,
            owner: u64,
            base: *mut u8,
            capacity_bytes: u64,
            revision: u64,
            position: u64,
        }
        impl Cursor {
            const EMPTY: Self = Self {
                token: 0,
                owner: 0,
                base: ptr::null_mut(),
                capacity_bytes: 0,
                revision: 0,
                position: 0,
            };
            #[inline(always)]
            fn idle(&self) -> bool {
                self.token == 0
                    && self.owner == 0
                    && self.base.is_null()
                    && self.capacity_bytes == 0
                    && self.revision == 0
                    && self.position == 0
            }
            #[inline(always)]
            fn clear(&mut self) {
                // SAFETY: single-threaded exclusive cursor control; scalar
                // stores make every retirement field observable.
                unsafe {
                    ptr::addr_of_mut!(self.token).write_volatile(0);
                    ptr::addr_of_mut!(self.owner).write_volatile(0);
                    ptr::addr_of_mut!(self.base).write_volatile(ptr::null_mut());
                    ptr::addr_of_mut!(self.capacity_bytes).write_volatile(0);
                    ptr::addr_of_mut!(self.revision).write_volatile(0);
                    ptr::addr_of_mut!(self.position).write_volatile(0);
                }
            }
        }
        #[repr(C)]
        struct IterState {
            revisions: [u64; LIVE_MAX],
            next_cursor: u64,
            active: Cursor,
        }
        #[unsafe(export_name = "rable_map_iter_state")]
        static mut ITER_STATE: IterState = IterState {
            revisions: [0; LIVE_MAX],
            next_cursor: 1,
            active: Cursor::EMPTY,
        };
        const _: () = {
            assert!(core::mem::size_of::<Cursor>() == 48);
            assert!(core::mem::align_of::<Cursor>() == 8);
            assert!(core::mem::offset_of!(Cursor, token) == 0);
            assert!(core::mem::offset_of!(Cursor, owner) == 8);
            assert!(core::mem::offset_of!(Cursor, base) == 16);
            assert!(core::mem::offset_of!(Cursor, capacity_bytes) == 24);
            assert!(core::mem::offset_of!(Cursor, revision) == 32);
            assert!(core::mem::offset_of!(Cursor, position) == 40);
            assert!(core::mem::size_of::<IterState>() == 184);
            assert!(core::mem::align_of::<IterState>() == 8);
            assert!(core::mem::offset_of!(IterState, revisions) == 0);
            assert!(core::mem::offset_of!(IterState, next_cursor) == 128);
            assert!(core::mem::offset_of!(IterState, active) == 136);
        };

        #[inline(always)]
        unsafe fn controls<R>(f: impl FnOnce(&mut State, &mut IterState) -> R) -> R {
            // SAFETY: this ABI is isolated, single-threaded, not reentrant.
            // The two static states are separate and only accessed here.
            unsafe { with_state(|s| f(s, &mut *(&raw mut ITER_STATE))) }
        }
        #[inline(always)]
        fn owner_index(s: &State, owner: u64) -> Option<usize> {
            if owner == 0 {
                return None;
            }
            s.buffers.iter().position(|b| b.handle == owner)
        }
        #[inline(always)]
        fn free_owner<'a>(
            s: &'a mut State,
            it: &'a mut IterState,
            owner: u64,
        ) -> Option<(&'a mut Buffer, &'a mut u64)> {
            if !controls_valid(s, it) || (it.active.token != 0 && it.active.owner == owner) {
                return None;
            }
            let i = owner_index(s, owner)?;
            Some((s.buffers.get_mut(i)?, it.revisions.get_mut(i)?))
        }
        #[inline(always)]
        fn bump(rev: &mut u64) {
            // The caller checked the revision before performing a mutation.
            unsafe { ptr::addr_of_mut!(*rev).write_volatile(rev.wrapping_add(1)) };
        }

        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_map_create() -> i64 {
            unsafe {
                controls(|s, it| {
                    if !controls_valid(s, it) {
                        return LIMIT;
                    }
                    let Some(i) = s.buffers.iter().position(|b| b.handle == 0) else {
                        return LIMIT;
                    };
                    // A vacant descriptor has no revision or active cursor.
                    if it.revisions.get(i) != Some(&0) {
                        return LIMIT;
                    }
                    s.new_buffer(0)
                })
            }
        }
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_map_try_reserve(owner: u64, target: u64) -> u64 {
            unsafe {
                controls(|s, it| {
                    let Some((b, rev)) = free_owner(s, it, owner) else {
                        return INVALID;
                    };
                    if *rev == u64::MAX {
                        return INVALID;
                    }
                    let status = reserve(b, target);
                    if status == GROWN {
                        bump(rev);
                    }
                    status
                })
            }
        }
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_map_put(owner: u64, key: u64, value: u64) -> Reply {
            unsafe {
                controls(|s, it| {
                    let Some((b, rev)) = free_owner(s, it, owner) else {
                        return Reply::new(INVALID, 0);
                    };
                    if *rev == u64::MAX {
                        return Reply::new(INVALID, 0);
                    }
                    let reply = put(b, key, value);
                    if matches!(reply.status, 0 | 1) {
                        bump(rev);
                    }
                    reply
                })
            }
        }
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_map_get(owner: u64, key: u64) -> Reply {
            unsafe {
                controls(|s, it| {
                    let Some((b, _)) = free_owner(s, it, owner) else {
                        return Reply::new(INVALID, 0);
                    };
                    get_or_remove(b, key, false)
                })
            }
        }
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_map_remove(owner: u64, key: u64) -> Reply {
            unsafe {
                controls(|s, it| {
                    let Some((b, rev)) = free_owner(s, it, owner) else {
                        return Reply::new(INVALID, 0);
                    };
                    if *rev == u64::MAX {
                        return Reply::new(INVALID, 0);
                    }
                    let reply = get_or_remove(b, key, true);
                    if reply.status == 1 {
                        bump(rev);
                    }
                    reply
                })
            }
        }
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_map_drop(owner: u64) -> i64 {
            unsafe {
                controls(|s, it| {
                    let Some((b, rev)) = free_owner(s, it, owner) else {
                        return BAD_HANDLE;
                    };
                    if table_slots(b).is_none() {
                        return LIMIT;
                    }
                    let status = b.release();
                    if status == 0 {
                        ptr::addr_of_mut!(*rev).write_volatile(0);
                    }
                    status
                })
            }
        }
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_map_iter_begin(owner: u64) -> u64 {
            unsafe {
                controls(|s, it| {
                    if !it.active.idle() || it.next_cursor == 0 || it.next_cursor > i64::MAX as u64
                    {
                        return INVALID;
                    }
                    let Some(i) = owner_index(s, owner) else {
                        return INVALID;
                    };
                    let Some(b) = s.buffers.get(i) else {
                        return INVALID;
                    };
                    if table_slots(b).is_none() {
                        return INVALID;
                    }
                    let Some(&revision) = it.revisions.get(i) else {
                        return INVALID;
                    };
                    let token = it.next_cursor;
                    let cursor = &mut it.active;
                    ptr::addr_of_mut!(cursor.owner).write_volatile(owner);
                    ptr::addr_of_mut!(cursor.base).write_volatile(b.data);
                    ptr::addr_of_mut!(cursor.capacity_bytes).write_volatile(b.capacity);
                    ptr::addr_of_mut!(cursor.revision).write_volatile(revision);
                    ptr::addr_of_mut!(cursor.position).write_volatile(0);
                    ptr::addr_of_mut!(cursor.token).write_volatile(token);
                    ptr::addr_of_mut!(it.next_cursor).write_volatile(token.wrapping_add(1));
                    token
                })
            }
        }
        #[inline(always)]
        fn cursor_slots(s: &State, it: &IterState, cursor: u64) -> Option<u64> {
            let c = &it.active;
            if cursor == 0 || c.token != cursor || c.owner == 0 {
                return None;
            }
            let i = owner_index(s, c.owner)?;
            let b = s.buffers.get(i)?;
            let n = table_slots(b)?;
            if b.data != c.base
                || b.capacity != c.capacity_bytes
                || it.revisions.get(i).copied()? != c.revision
                || c.position > n
            {
                return None;
            }
            Some(n)
        }
        #[inline(always)]
        fn controls_valid(s: &State, it: &IterState) -> bool {
            if it.active.token == 0 {
                it.active.idle()
            } else {
                cursor_slots(s, it, it.active.token).is_some()
            }
        }
        // The closed emitter supplies the exact reserved 16-byte result
        // window in its own verified frame (not a source-level pointer).
        // The independent decoder must bind this actual argument and both
        // scalar stores to that declared window. Null, unaligned, overflowing
        // and stale cursor calls reject before any output or table access.
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_map_iter_next(cursor: u64, out: *mut u64) -> u64 {
            let address = out as usize;
            if out.is_null() || address & 7 != 0 || address.checked_add(16).is_none() {
                return INVALID;
            }
            unsafe {
                controls(|s, it| {
                    let Some(n) = cursor_slots(s, it, cursor) else {
                        return INVALID;
                    };
                    let c = &mut it.active;
                    for i in c.position..n {
                        match read_lane(c.base, i, TAG) {
                            0 => {}
                            1 => {
                                let key = read_lane(c.base, i, KEY);
                                let value = read_lane(c.base, i, VALUE);
                                ptr::addr_of_mut!(c.position).write_volatile(i + 1);
                                out.write_volatile(key);
                                out.add(1).write_volatile(value);
                                return 1;
                            }
                            _ => return INVALID,
                        }
                    }
                    // EOF is stable. An exhausted cursor never scans slots
                    // again; every Next still initializes both canonical cells.
                    if c.position != n {
                        ptr::addr_of_mut!(c.position).write_volatile(n);
                    }
                    out.write_volatile(0);
                    out.add(1).write_volatile(0);
                    0
                })
            }
        }
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn rable_map_iter_end(cursor: u64) -> u64 {
            unsafe {
                controls(|s, it| {
                    if cursor_slots(s, it, cursor).is_none() {
                        return INVALID;
                    }
                    it.active.clear();
                    0
                })
            }
        }
    }
}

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

use core::{arch::asm, ptr};

const LIMIT: i64 = -1;
const BAD_HANDLE: i64 = -2;
const SHRINK: i64 = -3;
const FULL: i64 = -4;
const UNINITIALIZED: i64 = -5;
const BYTE_RANGE: i64 = -6;
const ALLOCATION: i64 = -7;
const RELEASE: i64 = -8;

const CAPACITY_MAX: u64 = 1024 * 1024;
const LIVE_MAX: usize = 16;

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

struct State {
    buffers: [Buffer; LIVE_MAX],
    next_handle: u64,
}

static mut STATE: State = State {
    buffers: [const { Buffer::EMPTY }; LIVE_MAX],
    next_handle: 1,
};

// Linux x86-64: mmap(NULL, size, PROT_READ|PROT_WRITE,
// MAP_PRIVATE|MAP_ANONYMOUS, -1, 0). The kernel chooses the address.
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
unsafe fn with_state<R>(f: impl FnOnce(&mut State) -> R) -> R {
    // SAFETY: no other entry can access STATE during this call.
    f(unsafe { &mut *(&raw mut STATE) })
}

impl State {
    fn find(&mut self, handle: u64) -> Option<&mut Buffer> {
        if handle == 0 {
            return None;
        }
        self.buffers.iter_mut().find(|b| b.handle == handle)
    }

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
        *slot = Buffer {
            handle: self.next_handle,
            data,
            capacity,
            len: 0,
        };
        // Bounded above by i64::MAX before increment; no token reuse.
        self.next_handle = self.next_handle.wrapping_add(1);
        slot.handle as i64
    }
}

impl Buffer {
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

    fn read(&self, index: u64) -> i64 {
        if index >= self.len {
            return UNINITIALIZED;
        }
        // SAFETY: the requested slot is inside the initialized prefix.
        unsafe { self.data.add(index as usize).read() as i64 }
    }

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

    fn release(&mut self) -> i64 {
        // SAFETY: only this buffer owns its private mapping.
        if self.capacity != 0 && unsafe { unmap_bytes(self.data, self.capacity) } != 0 {
            return RELEASE;
        }
        *self = Self::EMPTY;
        0
    }
}

/// # Safety
/// Caller must serialize all runtime entries and preserve runtime mappings.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rable_buffer_new(capacity: u64) -> i64 {
    unsafe { with_state(|s| s.new_buffer(capacity)) }
}

// All token-taking entry points share exactly the same lookup and liveness test.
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

entry!(rable_buffer_grow(capacity) => |b| b.grow(capacity));
entry!(rable_buffer_push(byte) => |b| b.push(byte));
entry!(rable_buffer_read(index) => |b| b.read(index));
entry!(rable_buffer_write(index, byte) => |b| b.write(index, byte));
entry!(rable_buffer_len() => |b| b.len as i64);
entry!(rable_buffer_cap() => |b| b.capacity as i64);
entry!(rable_buffer_release() => |b| b.release());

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
#[cfg(rable_buffer_utf8)]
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

// The separate stream opt-in performs bounded ordinary Linux I/O on the
// runtime's private storage. No source-level native admission exists yet.
#[cfg(rable_buffer_stream)]
const IO_ERROR: i64 = -10;
#[cfg(rable_buffer_stream)]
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

#[cfg(rable_buffer_stream)]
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

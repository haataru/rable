//! Private Linux x86-64 one-byte stdin/stdout operations.
#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]

#[cfg(not(all(
    target_os = "linux",
    target_arch = "x86_64",
    target_pointer_width = "64"
)))]
compile_error!("requires Linux x86-64 LP64");

use core::arch::asm;

/// Reads exactly one byte at most from stdin.
/// Returns the byte in 0..255, 256 for EOF or 257 for any error.
#[unsafe(no_mangle)]
pub extern "C" fn rable_io_read_byte() -> u64 {
    let mut byte = 0u8;
    let result: i64;
    // SAFETY: Linux read(0, &mut byte, 1) can only initialize this live
    // stack byte, which is not borrowed by any other Rust code during the
    // syscall. A memory clobber is retained (no nomem/readonly option).
    unsafe {
        asm!("syscall",
            inlateout("rax") 0_i64 => result,
            in("rdi") 0_u64,
            in("rsi") &mut byte as *mut u8,
            in("rdx") 1_u64,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack),
        );
    }
    match result {
        1 => u64::from(byte),
        0 => 256,
        _ => 257,
    }
}

/// Writes exactly one byte at most to stdout.
/// Returns zero on complete write, -1 otherwise.
#[unsafe(no_mangle)]
pub extern "C" fn rable_io_write_byte(value: u64) -> i64 {
    if value > 255 {
        return -1;
    }
    let byte = value as u8;
    let result: i64;
    // SAFETY: Linux write(1, &byte, 1) reads at most this live initialized
    // stack byte. No input pointer or descriptor is accepted.
    unsafe {
        asm!("syscall",
            inlateout("rax") 1_i64 => result,
            in("rdi") 1_u64,
            in("rsi") &byte as *const u8,
            in("rdx") 1_u64,
            lateout("rcx") _,
            lateout("r11") _,
            options(nostack),
        );
    }
    if result == 1 { 0 } else { -1 }
}

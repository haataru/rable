//! Freestanding native test harness (not linked by any compiler output).
#![no_std]

unsafe extern "C" {
    fn rable_io_read_byte() -> u64;
    fn rable_io_write_byte(value: u64) -> i64;
}

#[unsafe(no_mangle)]
pub extern "C" fn test_buffer() -> i32 {
    // SAFETY: these compiler-private calls have scalar-only arguments;
    // the test runs as a standalone single-thread process.
    unsafe {
        let read = rable_io_read_byte();
        match read {
            0..=255 => {
                if rable_io_write_byte(read) == 0 {
                    0
                } else {
                    23
                }
            }
            256 => 21,
            257 => 22,
            _ => 24,
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn test_invalid_byte() -> i32 {
    // SAFETY: the invalid scalar is required to be rejected before I/O.
    if unsafe { rable_io_write_byte(256) } == -1 && unsafe { rable_io_write_byte(u64::MAX) } == -1 {
        0
    } else {
        25
    }
}

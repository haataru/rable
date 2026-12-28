//! Fixed compiler-private transport driver, not a public source/runtime ABI.
//! It is not linked or run until independently admitted as a complete image.
#![no_std]
#![deny(unsafe_op_in_unsafe_fn)]
#[cfg(not(all(
    target_os = "linux",
    target_arch = "x86_64",
    target_pointer_width = "64"
)))]
compile_error!("requires Linux x86-64 LP64");
use core::mem::MaybeUninit;

const ALLOCATION: u64 = 142;
const PROTOCOL: u64 = 143;
const READER_TAG: u64 = 1 << 63;
const WRITER_TAG: u64 = 3 << 62;
const TAG_MASK: u64 = 3 << 62;
const IO_ERROR: i64 = -10;

unsafe extern "C" {
    fn rable_buffer_new(cap: u64) -> i64;
    fn rable_buffer_push(handle: u64, byte: u64) -> i64;
    fn rable_buffer_read(handle: u64, index: u64) -> i64;
    fn rable_buffer_len(handle: u64) -> i64;
    fn rable_buffer_release(handle: u64) -> i64;
    fn rable_file_path_valid(handle: u64) -> i64;
    fn rable_path_pair_validate(input: u64, output: u64) -> i64;
    fn rable_file_open_readonly(path: u64) -> u64;
    fn rable_file_read_into(file: u64, buffer: u64, requested: u64) -> i64;
    fn rable_file_close(file: u64) -> i64;
    fn rable_file_create_new(path: u64) -> u64;
    fn rable_file_write_from(writer: u64, source: u64, start: u64, requested: u64) -> i64;
    fn rable_file_writer_close(writer: u64) -> i64;
    // Exact private ordinary Rable ABI: hidden result pointer then flattened
    // arguments. These names must be bound to the exact proved helpers by
    // the private linker; no arbitrary user callback or function pointer.
    fn rable_mini_path_prepare(
        out: *mut u64,
        s0: u64,
        s1: u64,
        s2: u64,
        s3: u64,
        s4: u64,
        s5: u64,
        s6: u64,
        s7: u64,
        used: u64,
    ) -> u64;
    fn rable_mini_path_word_at(
        out: *mut u64,
        c0: u64,
        c1: u64,
        c2: u64,
        c3: u64,
        used: u64,
        total: u64,
        source_error: u64,
        target_error: u64,
        index: u64,
    ) -> u64;
}

struct Owners {
    input_path: u64,
    output_path: u64,
    main: u64,
    probe: u64,
    image: u64,
    reader: u64,
    writer: u64,
}
impl Owners {
    const EMPTY: Self = Self {
        input_path: 0,
        output_path: 0,
        main: 0,
        probe: 0,
        image: 0,
        reader: 0,
        writer: 0,
    };
}

// All handles come only from the fixed serialized runtime. No retry on
// denial, protocol error, close failure or release error.
unsafe fn allocate(slot: &mut u64, cap: u64) -> Result<(), u64> {
    let handle = unsafe { rable_buffer_new(cap) };
    if handle > 0 {
        *slot = handle as u64;
        Ok(())
    } else if handle == -7 {
        Err(ALLOCATION)
    } else {
        Err(PROTOCOL)
    }
}
unsafe fn release(slot: &mut u64) -> Result<(), u64> {
    if *slot == 0 {
        return Ok(());
    }
    let handle = *slot;
    *slot = 0;
    if unsafe { rable_buffer_release(handle) } == 0 {
        Ok(())
    } else {
        Err(PROTOCOL)
    }
}
unsafe fn close_reader(slot: &mut u64, status: u64) -> u64 {
    if *slot == 0 {
        return status;
    }
    let handle = *slot;
    *slot = 0;
    match unsafe { rable_file_close(handle) } {
        0 => status,
        IO_ERROR if status != PROTOCOL => 134,
        _ => PROTOCOL,
    }
}
unsafe fn close_writer(slot: &mut u64, status: u64) -> u64 {
    if *slot == 0 {
        return status;
    }
    let handle = *slot;
    *slot = 0;
    match unsafe { rable_file_writer_close(handle) } {
        0 => status,
        IO_ERROR if status != PROTOCOL => 139,
        _ => PROTOCOL,
    }
}
unsafe fn cleanup(owners: &mut Owners, mut status: u64) -> u64 {
    // At most one descriptor can be live; drain it before owned buffers.
    status = unsafe { close_writer(&mut owners.writer, status) };
    status = unsafe { close_reader(&mut owners.reader, status) };
    for slot in [
        &mut owners.image,
        &mut owners.probe,
        &mut owners.main,
        &mut owners.output_path,
        &mut owners.input_path,
    ] {
        if unsafe { release(slot) }.is_err() {
            status = PROTOCOL;
        }
    }
    status
}

unsafe fn push_path(slot: &mut u64, path: *const u8, len: u64, invalid: u64) -> Result<(), u64> {
    if !(1..=32).contains(&len) {
        return Err(invalid);
    }
    unsafe {
        allocate(slot, 32)?;
    }
    for i in 0..len {
        // SAFETY: this is the exact initialized private capture frame.
        let byte = unsafe { path.add(i as usize).read() };
        if unsafe { rable_buffer_push(*slot, u64::from(byte)) } != 0 {
            return Err(PROTOCOL);
        }
    }
    match unsafe { rable_file_path_valid(*slot) } {
        1 => Ok(()),
        0 => Err(invalid),
        _ => Err(PROTOCOL),
    }
}

// Initialize only bounded compiler-private stack storage, using volatile
// stores to avoid an implicit host libc dependency. Emitted helpers must
// independently prove/observe every overwritten result word.
unsafe fn clear_words(ptr: *mut u64, len: usize) {
    for i in 0..len {
        unsafe {
            ptr.add(i).write_volatile(0);
        }
    }
}

unsafe fn run(owners: &mut Owners, frame: *const u8, arity: u64) -> Result<(), u64> {
    if arity == 141 {
        return Err(141);
    }
    if arity != 0 {
        return Err(PROTOCOL);
    }
    // Handoff pointer must come exactly from the fixed kernel startup
    // snapshot (80 bytes, aligned). Never accepts a user/source pointer.
    let input_len = unsafe { frame.add(64).cast::<u64>().read() };
    unsafe {
        push_path(&mut owners.input_path, frame, input_len, 128)?;
    }
    let output_len = unsafe { frame.add(72).cast::<u64>().read() };
    unsafe {
        push_path(&mut owners.output_path, frame.add(32), output_len, 129)?;
    }
    match unsafe { rable_path_pair_validate(owners.input_path, owners.output_path) } {
        0 => {}
        128 => return Err(128),
        129 => return Err(129),
        130 => return Err(130),
        _ => return Err(PROTOCOL),
    }
    unsafe {
        allocate(&mut owners.main, 64)?;
        allocate(&mut owners.probe, 1)?;
    }
    let file = unsafe { rable_file_open_readonly(owners.input_path) };
    if file & TAG_MASK != READER_TAG {
        return Err(if file == 1 { 131 } else { PROTOCOL });
    }
    owners.reader = file;
    let mut used = 0u64;
    let read_status = loop {
        let probe = used == 64;
        let requested = if probe { 1 } else { (64 - used).min(16) };
        let target = if probe { owners.probe } else { owners.main };
        let count = unsafe { rable_file_read_into(owners.reader, target, requested) };
        if count == 0 {
            break 0;
        }
        if count == IO_ERROR {
            break 132;
        }
        if count < 0 || count as u64 > requested {
            break PROTOCOL;
        }
        if probe {
            break 133;
        }
        used = used.wrapping_add(count as u64);
    };
    let closed = unsafe { close_reader(&mut owners.reader, read_status) };
    if closed != 0 {
        return Err(closed);
    }
    if unsafe { rable_buffer_len(owners.main) } != used as i64 {
        return Err(PROTOCOL);
    }
    // Private packed input. Each acknowledged byte is retrieved from the
    // initialized runtime owner exactly once and appended little-endian.
    let mut source = MaybeUninit::<[u64; 8]>::uninit();
    let source = source.as_mut_ptr().cast::<u64>();
    unsafe {
        clear_words(source, 8);
    }
    for i in 0..used {
        let byte = unsafe { rable_buffer_read(owners.main, i) };
        if !(0..=255).contains(&byte) {
            return Err(PROTOCOL);
        }
        let dst = unsafe { source.add((i / 8) as usize) };
        let lane = unsafe { dst.read_volatile() } | ((byte as u64) << ((i % 8) * 8));
        unsafe {
            dst.write_volatile(lane);
        }
    }
    // No readable file or source storage survives into pure computation.
    unsafe {
        release(&mut owners.probe)?;
        release(&mut owners.main)?;
        release(&mut owners.input_path)?;
    }
    let mut prepared = MaybeUninit::<[u64; 8]>::uninit();
    let prepared = prepared.as_mut_ptr().cast::<u64>();
    unsafe {
        clear_words(prepared, 8);
    }
    let sentinel = unsafe {
        rable_mini_path_prepare(
            prepared,
            source.add(0).read_volatile(),
            source.add(1).read_volatile(),
            source.add(2).read_volatile(),
            source.add(3).read_volatile(),
            source.add(4).read_volatile(),
            source.add(5).read_volatile(),
            source.add(6).read_volatile(),
            source.add(7).read_volatile(),
            used,
        )
    };
    if sentinel != 0 {
        return Err(PROTOCOL);
    }
    let c0 = unsafe { prepared.add(0).read_volatile() };
    let c1 = unsafe { prepared.add(1).read_volatile() };
    let c2 = unsafe { prepared.add(2).read_volatile() };
    let c3 = unsafe { prepared.add(3).read_volatile() };
    let code_used = unsafe { prepared.add(4).read_volatile() };
    let total = unsafe { prepared.add(5).read_volatile() };
    let source_error = unsafe { prepared.add(6).read_volatile() };
    let target_error = unsafe { prepared.add(7).read_volatile() };
    if source_error != 0 || target_error != 0 {
        if total != 0 || code_used != 0 || (c0 | c1 | c2 | c3) != 0 {
            return Err(PROTOCOL);
        }
        if (1..=7).contains(&source_error) && target_error == 0 {
            return Err(source_error);
        }
        if source_error == 0 && (1..=5).contains(&target_error) {
            return Err(64 + target_error);
        }
        return Err(PROTOCOL);
    }
    if !(4..=32).contains(&code_used) || code_used % 2 != 0 || total != 184 + 4 * code_used {
        return Err(PROTOCOL);
    }
    let mut snapshot = MaybeUninit::<[u64; 39]>::uninit();
    let snapshot = snapshot.as_mut_ptr().cast::<u64>();
    unsafe {
        clear_words(snapshot, 39);
    }
    let mut word = MaybeUninit::<[u64; 4]>::uninit();
    let word = word.as_mut_ptr().cast::<u64>();
    // Same exact prepared words for all indices, even inactive. No writer
    // is acquired until every result has completed and been checked.
    for index in 0..39u64 {
        unsafe {
            clear_words(word, 4);
        }
        let sentinel = unsafe {
            rable_mini_path_word_at(
                word,
                c0,
                c1,
                c2,
                c3,
                code_used,
                total,
                source_error,
                target_error,
                index,
            )
        };
        if sentinel != 0 {
            return Err(PROTOCOL);
        }
        let bits = unsafe { word.read_volatile() };
        let size = unsafe { word.add(1).read_volatile() };
        let src_err = unsafe { word.add(2).read_volatile() };
        let tgt_err = unsafe { word.add(3).read_volatile() };
        if size != total || src_err != 0 || tgt_err != 0 || (index >= total / 8 && bits != 0) {
            return Err(PROTOCOL);
        }
        unsafe {
            snapshot.add(index as usize).write_volatile(bits);
        }
    }
    unsafe {
        allocate(&mut owners.image, 312)?;
    }
    for i in 0..total {
        let bits = unsafe { snapshot.add((i / 8) as usize).read_volatile() };
        let byte = (bits >> ((i % 8) * 8)) & 255;
        if unsafe { rable_buffer_push(owners.image, byte) } != 0 {
            return Err(PROTOCOL);
        }
    }
    if unsafe { rable_buffer_len(owners.image) } != total as i64 {
        return Err(PROTOCOL);
    }
    let writer = unsafe { rable_file_create_new(owners.output_path) };
    if writer & TAG_MASK != WRITER_TAG {
        return Err(match writer {
            1 => 136,
            5 => 135,
            6 => 140,
            7 => 139,
            _ => PROTOCOL,
        });
    }
    owners.writer = writer;
    unsafe {
        release(&mut owners.output_path)?;
    }
    let mut written = 0u64;
    let write_status = loop {
        if written == total {
            break 0;
        }
        let requested = 8 - written % 8;
        let count =
            unsafe { rable_file_write_from(owners.writer, owners.image, written, requested) };
        if count == 0 {
            break 137;
        }
        if count == IO_ERROR {
            break 138;
        }
        if count < 0 || count as u64 > requested {
            break PROTOCOL;
        }
        written = written.wrapping_add(count as u64);
    };
    let status = unsafe { close_writer(&mut owners.writer, write_status) };
    if status != 0 {
        return Err(status);
    }
    Ok(())
}

/// # Safety
/// Only the exact compiler-owned startup may call this entry with its live
/// initialized capture frame and status. Runtime and ordinary helper
/// imports must match the independently admitted object/ABI/observer.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn rable_path_pair_handoff(frame: *const u8, arity: u64) -> u64 {
    let mut owners = Owners::EMPTY;
    let status = unsafe { run(&mut owners, frame, arity) }.err().unwrap_or(0);
    unsafe { cleanup(&mut owners, status) }
}

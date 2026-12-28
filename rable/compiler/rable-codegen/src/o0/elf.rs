//! Deterministic private x86-64 O0 ELF packaging.
//!
//! This is an image-layout component, not source admission or an instruction
//! verifier. It never writes a file or grants executable permission. The
//! admitted lowering must separately authenticate instruction boundaries,
//! control-flow targets, checked arithmetic, and effects before any launch.

const ELF_HEADER: usize = 64;
const PHDR_BYTES: usize = 56;
const PHDR_COUNT: usize = 2;
const BASE: u64 = 0x0040_0000;
const PAGE: u64 = 4096;
const STACK_ALIGNMENT: u64 = 16;
// Match the enclosing first-subset artifact's 1 MiB raw text and fixed
// 17-byte startup. The enclosing module binds the real entry boundary.
const MAX_CODE: usize = 1024 * 1024 + 17;
const PT_LOAD: u32 = 1;
const PT_GNU_STACK: u32 = 0x6474_e551;
const R_X: u32 = 5;
const R_W: u32 = 6;
const IDENT: [u8; 16] = [0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];

// Header and two program headers, rounded exactly to 16. The first
// subset has no data sections, relocation records, dynamic loader, or
// section header table. Relative text displacements are resolved before
// packaging, so the emitter is independent of the image base.
const TEXT_OFFSET: usize = ELF_HEADER + PHDR_BYTES * PHDR_COUNT;

fn bounds(code: &[u8], entry_offset: usize) -> Result<(usize, u64), String> {
    if code.is_empty() || code.len() > MAX_CODE || entry_offset >= code.len() {
        return Err("O0 ELF code extent or entry offset outside private bound".into());
    }
    let extent = TEXT_OFFSET
        .checked_add(code.len())
        .ok_or("O0 ELF length overflow")?;
    let address = BASE
        .checked_add(TEXT_OFFSET as u64)
        .and_then(|n| n.checked_add(entry_offset as u64))
        .ok_or("O0 ELF entry overflow")?;
    Ok((extent, address))
}

/// Encode an ET_EXEC with one exact file-backed RX segment and a distinct
/// non-executable RW stack declaration. All reserved bytes are zero. No
/// external tool, object backend, filesystem operation or executable handle.
pub(super) fn encode(code: &[u8], entry_offset: usize) -> Result<Vec<u8>, String> {
    let (extent, entry) = bounds(code, entry_offset)?;
    let mut image = vec![0u8; TEXT_OFFSET];
    fn set(dst: &mut [u8], offset: usize, bytes: &[u8]) {
        dst[offset..offset + bytes.len()].copy_from_slice(bytes);
    }
    set(&mut image, 0, &IDENT);
    set(&mut image, 16, &2u16.to_le_bytes()); // ET_EXEC
    set(&mut image, 18, &62u16.to_le_bytes()); // EM_X86_64
    set(&mut image, 20, &1u32.to_le_bytes()); // EV_CURRENT
    set(&mut image, 24, &entry.to_le_bytes());
    set(&mut image, 32, &(ELF_HEADER as u64).to_le_bytes());
    set(&mut image, 52, &(ELF_HEADER as u16).to_le_bytes());
    set(&mut image, 54, &(PHDR_BYTES as u16).to_le_bytes());
    set(&mut image, 56, &(PHDR_COUNT as u16).to_le_bytes());
    // PT_LOAD: exact extent only; no extra uninitialized page contents,
    // writable segments, or zero-fill aliases are declared.
    let load = ELF_HEADER;
    set(&mut image, load, &PT_LOAD.to_le_bytes());
    set(&mut image, load + 4, &R_X.to_le_bytes());
    set(&mut image, load + 16, &BASE.to_le_bytes());
    set(&mut image, load + 24, &BASE.to_le_bytes());
    set(&mut image, load + 32, &(extent as u64).to_le_bytes());
    set(&mut image, load + 40, &(extent as u64).to_le_bytes());
    set(&mut image, load + 48, &PAGE.to_le_bytes());
    // GNU_STACK: flags are RW, not executable, with every other field
    // zero except the declared 16-byte alignment.
    let stack = ELF_HEADER + PHDR_BYTES;
    set(&mut image, stack, &PT_GNU_STACK.to_le_bytes());
    set(&mut image, stack + 4, &R_W.to_le_bytes());
    set(&mut image, stack + 48, &STACK_ALIGNMENT.to_le_bytes());
    image.extend_from_slice(code);
    validate(&image, code, entry_offset)?;
    Ok(image)
}

/// Independent read-back check of the actual image fields and exact emitter
/// payload, not a reconstruction via `encode`. This validates only the
/// closed image layout; it does not claim that arbitrary code is safe.
pub(super) fn validate(image: &[u8], code: &[u8], entry_offset: usize) -> Result<(), String> {
    let (extent, entry) = bounds(code, entry_offset)?;
    if image.len() != extent || image.get(TEXT_OFFSET..) != Some(code) {
        return Err("O0 ELF extent or exact text payload differs".into());
    }
    fn u16_at(bytes: &[u8], offset: usize) -> u16 {
        u16::from_le_bytes(
            bytes[offset..offset + 2]
                .try_into()
                .expect("checked header extent"),
        )
    }
    fn u32_at(bytes: &[u8], offset: usize) -> u32 {
        u32::from_le_bytes(
            bytes[offset..offset + 4]
                .try_into()
                .expect("checked header extent"),
        )
    }
    fn u64_at(bytes: &[u8], offset: usize) -> u64 {
        u64::from_le_bytes(
            bytes[offset..offset + 8]
                .try_into()
                .expect("checked header extent"),
        )
    }
    if image[..16] != IDENT
        || u16_at(image, 16) != 2
        || u16_at(image, 18) != 62
        || u32_at(image, 20) != 1
        || u64_at(image, 24) != entry
        || u64_at(image, 32) != 64
        || u64_at(image, 40) != 0 // no section headers
        || u32_at(image, 48) != 0
        || u16_at(image, 52) != 64
        || u16_at(image, 54) != 56
        || u16_at(image, 56) != 2
        || u16_at(image, 58) != 0
        || u16_at(image, 60) != 0
        || u16_at(image, 62) != 0
    {
        return Err("O0 ELF exact header/entry/section metadata differs".into());
    }
    let load = &image[64..120];
    if u32_at(load, 0) != 1
        || u32_at(load, 4) != 5
        || u64_at(load, 8) != 0
        || u64_at(load, 16) != 0x0040_0000
        || u64_at(load, 24) != 0x0040_0000
        || u64_at(load, 32) != extent as u64
        || u64_at(load, 40) != extent as u64
        || u64_at(load, 48) != 4096
    {
        return Err("O0 ELF exact RX load extent, direction or permissions differ".into());
    }
    let stack = &image[120..176];
    if u32_at(stack, 0) != 0x6474_e551
        || u32_at(stack, 4) != 6
        || (8..48).step_by(8).any(|at| u64_at(stack, at) != 0)
        || u64_at(stack, 48) != 16
    {
        return Err("O0 ELF exact non-executable stack declaration differs".into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn o0_elf_exact_deterministic_layout_and_payload() {
        // Data bytes only, not launched or declared safe machine code.
        let code = [0x90, 0x48, 0x89, 0xc0, 0x0f, 0x0b];
        let a = encode(&code, 1).unwrap();
        let b = encode(&code, 1).unwrap();
        assert_eq!(a, b);
        assert_eq!(a.len(), 182);
        assert_eq!(&a[..7], b"\x7fELF\x02\x01\x01");
        assert_eq!(&a[24..32], &0x4000b1u64.to_le_bytes());
        assert_eq!(&a[176..], &code);
        assert_eq!(&a[68..72], &5u32.to_le_bytes());
        assert_eq!(&a[124..128], &6u32.to_le_bytes());
        assert_eq!(&a[96..104], &182u64.to_le_bytes());
        assert_eq!(&a[104..112], &182u64.to_le_bytes());
        validate(&a, &code, 1).unwrap();
        assert_ne!(a, encode(&code, 0).unwrap());
        assert!(validate(&a, &code, 0).is_err());
    }

    #[test]
    fn o0_elf_rejects_all_single_byte_header_and_payload_tampering() {
        let code = [1, 8, 3, 0, 4];
        let good = encode(&code, 2).unwrap();
        for at in 0..good.len() {
            let mut bad = good.clone();
            bad[at] ^= 1;
            assert!(validate(&bad, &code, 2).is_err(), "byte {at}");
        }
        for len in 0..good.len() {
            assert!(validate(&good[..len], &code, 2).is_err());
        }
        let mut bad = good;
        bad.push(0);
        assert!(validate(&bad, &code, 2).is_err());
    }

    #[test]
    fn o0_elf_bounds_fail_closed_before_encoding() {
        assert!(encode(&[], 0).is_err());
        assert!(encode(&[1], 1).is_err());
        assert!(encode(&[1], usize::MAX).is_err());
        let max = vec![0x90; MAX_CODE];
        let accepted = encode(&max, MAX_CODE - 1).unwrap();
        validate(&accepted, &max, MAX_CODE - 1).unwrap();
        let too_large = vec![0x90; MAX_CODE + 1];
        assert!(encode(&too_large, 0).is_err());
        assert!(validate(&accepted, &too_large, 0).is_err());
    }
}

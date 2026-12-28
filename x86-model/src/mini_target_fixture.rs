//! Independent concrete decoder for the original tiny compiler's narrow
//! output grammar. No generic scalar admission is widened or host run.
use super::{Cpu, ElfObservation, Flags, Image, Instruction, K, M, R, Reg, STACK_TOP, err};
use std::collections::BTreeMap;

const HEADER: usize = 176;
const ENTRY: u64 = 0x4000b0;
const FIRST_CELL: usize = 184;
const MAX_CELLS: usize = 16;
const FRAME: u64 = STACK_TOP - 32;
const MIN_SP: u64 = FRAME - 8 * MAX_CELLS as u64;

fn canonical_header(extent: usize) -> [u8; HEADER] {
    let mut h = [0; HEADER];
    fn set(dst: &mut [u8], at: usize, bytes: &[u8]) {
        dst[at..at + bytes.len()].copy_from_slice(bytes);
    }
    set(&mut h, 0, b"\x7fELF\x02\x01\x01");
    set(&mut h, 16, &2u16.to_le_bytes());
    set(&mut h, 18, &62u16.to_le_bytes());
    set(&mut h, 20, &1u32.to_le_bytes());
    set(&mut h, 24, &ENTRY.to_le_bytes());
    set(&mut h, 32, &64u64.to_le_bytes());
    set(&mut h, 52, &64u16.to_le_bytes());
    set(&mut h, 54, &56u16.to_le_bytes());
    set(&mut h, 56, &2u16.to_le_bytes());
    set(&mut h, 64, &1u32.to_le_bytes());
    set(&mut h, 68, &5u32.to_le_bytes());
    set(&mut h, 80, &0x400000u64.to_le_bytes());
    set(&mut h, 88, &0x400000u64.to_le_bytes());
    set(&mut h, 96, &(extent as u64).to_le_bytes());
    set(&mut h, 104, &(extent as u64).to_le_bytes());
    set(&mut h, 112, &4096u64.to_le_bytes());
    set(&mut h, 120, &0x6474e551u32.to_le_bytes());
    set(&mut h, 124, &6u32.to_le_bytes());
    set(&mut h, 168, &16u64.to_le_bytes());
    h
}

/// The byte grammar is checked independently of the compiler/source oracle.
/// Track only initialized local slots and operand depth, never expected
/// output arithmetic. The CPU below decodes all actual instructions.
fn cell_depths(bytes: &[u8]) -> Result<Vec<usize>, String> {
    if !(FIRST_CELL + 8..=FIRST_CELL + 8 * MAX_CELLS).contains(&bytes.len())
        || !(bytes.len() - FIRST_CELL).is_multiple_of(8)
        || bytes[..HEADER] != canonical_header(bytes.len())
        || bytes[HEADER..FIRST_CELL] != [0x48, 0x83, 0xec, 0x20, 0x48, 0x89, 0xe5, 0x90]
    {
        return err("tiny target exact ELF layout/prologue differs");
    }
    let mut initialized = [false; 4];
    let mut depth = 0usize;
    let mut depths = vec![];
    let (cells, tail) = bytes[FIRST_CELL..].as_chunks::<8>();
    if !tail.is_empty() {
        return err("tiny target instruction cell remainder differs");
    }
    let count = cells.len();
    for (index, cell) in cells.iter().enumerate() {
        let last = index + 1 == count;
        let slot = |offset: u8| -> Result<usize, String> {
            if offset > 24 || !offset.is_multiple_of(8) {
                return err("tiny target local offset differs");
            }
            Ok((offset / 8) as usize)
        };
        match cell {
            [0x68, _, 0, 0, 0, 0x90, 0x90, 0x90] if !last => {
                depth += 1;
            }
            [0xff, 0x75, at, 0x90, 0x90, 0x90, 0x90, 0x90] if !last => {
                if !initialized[slot(*at)?] {
                    return err("tiny target uninitialized local read");
                }
                depth += 1;
            }
            [0x59, 0x58, 0x48, 0x01 | 0x29, 0xc8, 0x50, 0x90, 0x90]
            | [0x59, 0x58, 0x48, 0x0f, 0xaf, 0xc1, 0x50, 0x90]
                if !last && depth >= 2 =>
            {
                depth -= 1;
            }
            [0x58, 0x48, 0x89, 0x45, at, 0x90, 0x90, 0x90] if !last && depth >= 1 => {
                let slot = slot(*at)?;
                if initialized[slot] {
                    return err("tiny target local assignment repeated");
                }
                initialized[slot] = true;
                depth -= 1;
            }
            [0x5f, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05] if last && depth == 1 => {
                depth = 0;
            }
            _ => return err("tiny target instruction cell/operand stack differs"),
        }
        if depth > MAX_CELLS {
            return err("tiny target operand stack bound exceeded");
        }
        depths.push(depth);
    }
    if depth != 0 {
        return err("tiny target does not terminate with one returned operand");
    }
    Ok(depths)
}

// Only the private exact-target loop uses this stack operation. The original
// generic Cpu::step push admission remains unchanged. Both immediate forms
// decode with architectural sign extension; the current emitted byte-cell
// grammar uses only imm32 with an unsigned-byte payload.
fn push_scalar(cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
    if i.mnemonic() != M::Push || i.op_count() != 1 {
        return err("tiny target expected one push operand");
    }
    let value = match i.op0_kind() {
        K::Immediate8to64 => i.immediate8to64() as u64,
        K::Immediate32to64 => i.immediate32to64() as u64,
        K::Memory => {
            if i.memory_base() != R::RBP
                || i.memory_index() != R::None
                || i.memory_size().size() != 8
            {
                return err("tiny target push memory operand differs");
            }
            let addr = cpu.addr(i)?;
            if !(FRAME..=FRAME + 24).contains(&addr) || !(addr - FRAME).is_multiple_of(8) {
                return err("tiny target push outside local frame");
            }
            cpu.mem(addr, 8)?
        }
        _ => return err("tiny target push form differs"),
    };
    let sp = cpu.reg(R::RSP)?;
    if !(MIN_SP + 8..=FRAME).contains(&sp) || !(FRAME - sp).is_multiple_of(8) {
        return err("tiny target push outside operand stack");
    }
    cpu.push(value)?;
    cpu.ip = i.next_ip();
    Ok(())
}

fn cpu_for(image: Image<'_>) -> Result<Cpu<'_>, String> {
    let mut cpu = Cpu {
        r: [Reg::default(); 16],
        stack: BTreeMap::new(),
        file_fold_window: None,
        mini_stack: None,
        fixture_result: None,
        repeated_state_slot: None,
        resource_frames: Vec::new(),
        memory: None,
        stdio: None,
        stream: None,
        bulk: None,
        file: None,
        xmm: [None; 16],
        flags: Flags::default(),
        ip: image.entry,
        image,
    };
    cpu.setreg(R::RSP, STACK_TOP)?;
    Ok(cpu)
}

/// Private bounded tiny-compiler output decoder. A result is concrete
/// model-only evidence. This does not admit a host executable, extend the
/// default scalar decoder, or accept an externally supplied instruction plan.
#[doc(hidden)]
pub fn model_closed_mini_target_elf(bytes: &[u8], fuel: u64) -> Result<ElfObservation, String> {
    let depths = cell_depths(bytes)?;
    if fuel > 1024 {
        return err("tiny target budget exceeded (inconclusive)");
    }
    let mut cpu = cpu_for(Image::new(bytes, None)?)?;
    if cpu.ip != ENTRY {
        return err("tiny target entry differs");
    }
    let mut steps = 0u64;
    let boundaries = std::iter::once((ENTRY + 8, 0usize)).chain(
        depths
            .iter()
            .enumerate()
            .map(|(i, depth)| (ENTRY + 16 + 8 * i as u64, *depth)),
    );
    for (end, depth) in boundaries {
        while cpu.ip < end {
            if steps >= fuel {
                return err("tiny target instruction budget exhausted (inconclusive)");
            }
            let i = cpu.image.instr(cpu.ip)?;
            if i.next_ip() <= cpu.ip || i.next_ip() > end {
                return err("tiny target instruction crosses exact cell boundary");
            }
            steps += 1;
            let exit = if i.mnemonic() == M::Push
                && matches!(
                    i.op0_kind(),
                    K::Immediate8to64 | K::Immediate32to64 | K::Memory
                ) {
                push_scalar(&mut cpu, &i)?;
                None
            } else {
                cpu.step(&i)?
            };
            let sp = cpu.reg(R::RSP)?;
            if !(MIN_SP..=STACK_TOP).contains(&sp) || !sp.is_multiple_of(8) {
                return err("tiny target escaped bounded stack");
            }
            if let Some(full) = exit {
                if cpu.ip != end
                    || end != 0x400000 + bytes.len() as u64
                    || depth != 0
                    || sp != FRAME
                    || cpu.reg(R::RBP)? != FRAME
                {
                    return err("tiny target exit before exact final cell/stack retirement");
                }
                return Ok(ElfObservation {
                    exit: full as u8,
                    exit_arg: full,
                    instructions: steps,
                });
            }
        }
        if cpu.ip != end
            || cpu.reg(R::RSP)? != FRAME - 8 * depth as u64
            || cpu.reg(R::RBP)? != FRAME
        {
            return err("tiny target actual cell boundary/stack differs");
        }
    }
    err("tiny target did not execute its exact terminating syscall")
}

#[cfg(test)]
mod tests {
    use super::*;
    const RETURN: [u8; 8] = [0x5f, 0xb8, 0x3c, 0, 0, 0, 0x0f, 0x05];
    fn push(n: u8) -> [u8; 8] {
        [0x68, n, 0, 0, 0, 0x90, 0x90, 0x90]
    }
    fn image(cells: &[[u8; 8]]) -> Vec<u8> {
        let mut bytes = canonical_header(FIRST_CELL + 8 * cells.len()).to_vec();
        bytes.extend([0x48, 0x83, 0xec, 0x20, 0x48, 0x89, 0xe5, 0x90]);
        for cell in cells {
            bytes.extend_from_slice(cell);
        }
        bytes
    }
    #[test]
    fn exact_tiny_target_actual_instructions_and_full_exit() {
        let mul = [0x59, 0x58, 0x48, 0x0f, 0xaf, 0xc1, 0x50, 0x90];
        let sub = [0x59, 0x58, 0x48, 0x29, 0xc8, 0x50, 0x90, 0x90];
        let bind = [0x58, 0x48, 0x89, 0x45, 0, 0x90, 0x90, 0x90];
        let load = [0xff, 0x75, 0, 0x90, 0x90, 0x90, 0x90, 0x90];
        for (cells, full) in [
            (vec![push(42), RETURN], 42),
            (vec![push(6), push(7), mul, RETURN], 42),
            (vec![push(7), bind, load, push(6), mul, RETURN], 42),
            (vec![push(0), push(1), sub, RETURN], u64::MAX),
        ] {
            let bytes = image(&cells);
            let got = model_closed_mini_target_elf(&bytes, 1024).unwrap();
            assert_eq!((got.exit_arg, got.exit), (full, full as u8));
            assert!(super::super::model_linux_elf(&bytes, 1024).is_err());
            assert!(model_closed_mini_target_elf(&bytes, 1).is_err());
        }
    }
    #[test]
    fn exact_tiny_target_rejects_bad_layout_stack_and_syscall() {
        let base = image(&[push(42), RETURN]);
        for at in [0, 68, 96, HEADER, FIRST_CELL + 2, base.len() - 3] {
            let mut changed = base.clone();
            changed[at] ^= 1;
            assert!(model_closed_mini_target_elf(&changed, 1024).is_err());
        }
        for cells in [
            vec![RETURN],
            vec![push(1), push(2), RETURN],
            vec![[0xff, 0x75, 0, 0x90, 0x90, 0x90, 0x90, 0x90], RETURN],
        ] {
            assert!(model_closed_mini_target_elf(&image(&cells), 1024).is_err());
        }
    }
    #[test]
    fn private_push_sign_extension_and_stack_floor() {
        use iced_x86::{Decoder, DecoderOptions};
        let bytes = image(&[push(42), RETURN]);
        let mut cpu = cpu_for(Image::new(&bytes, None).unwrap()).unwrap();
        for encoding in [&[0x6a, 0xff][..], &[0x68, 0xff, 0xff, 0xff, 0xff][..]] {
            let i = Decoder::with_ip(64, encoding, cpu.ip, DecoderOptions::NONE).decode();
            cpu.setreg(R::RSP, FRAME).unwrap();
            push_scalar(&mut cpu, &i).unwrap();
            assert_eq!(cpu.reg(R::RSP).unwrap(), FRAME - 8);
            assert_eq!(cpu.pop().unwrap(), u64::MAX);
            cpu.setreg(R::RSP, MIN_SP).unwrap();
            assert!(push_scalar(&mut cpu, &i).is_err());
        }
    }
}

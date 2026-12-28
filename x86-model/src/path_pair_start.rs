//! Private decoded Linux startup snapshot. No production argv support,
//! runtime path dereferencing, filesystem operations, or host execution.
use super::{
    Cpu, Flags, Image, K, M, R, Reg, STACK_TOP, closed_stream_fixture::fixed_fixture_symbols, err,
};
use std::collections::BTreeMap;

const INITIAL_SP: u64 = STACK_TOP - 512;
const INPUT: u64 = INITIAL_SP + 128;
const OUTPUT: u64 = INITIAL_SP + 192;
const FRAME: u64 = INITIAL_SP - 80;
const MAX_PATH: usize = 32;
const MAX_FUEL: u64 = 4096;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathPairClassification {
    WrongArity,
    InvalidInput,
    InvalidOutput,
    SamePath,
    Distinct,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathPairStartObservation {
    pub argc_ok: bool,
    pub input: [u8; MAX_PATH],
    pub output: [u8; MAX_PATH],
    /// 33 means at least 33 non-NUL bytes; bytes beyond 32 are never copied.
    pub input_len: u64,
    pub output_len: u64,
    /// Independent snapshot classification only, NOT decoded UTF8 validation.
    pub reference_classification: PathPairClassification,
    pub instructions: u64,
    pub input_examined: usize,
    pub output_examined: usize,
}

fn put(stack: &mut BTreeMap<u64, u8>, addr: u64, data: &[u8]) {
    for (i, &byte) in data.iter().enumerate() {
        stack.insert(addr + i as u64, byte);
    }
}
fn arg(stack: &mut BTreeMap<u64, u8>, addr: u64, bytes: &[u8]) -> Result<usize, String> {
    if bytes.contains(&0) {
        return err("modeled argv arguments cannot contain NUL");
    }
    let take = bytes.len().min(MAX_PATH + 1);
    put(stack, addr, &bytes[..take]);
    if take <= MAX_PATH {
        stack.insert(addr + take as u64, 0);
        Ok(take + 1)
    } else {
        Ok(take)
    }
}
fn expected(bytes: &[u8]) -> ([u8; MAX_PATH], u64) {
    let mut dst = [0; MAX_PATH];
    let take = bytes.len().min(MAX_PATH);
    dst[..take].copy_from_slice(&bytes[..take]);
    (dst, bytes.len().min(MAX_PATH + 1) as u64)
}
fn classification(input: &[u8], output: &[u8]) -> PathPairClassification {
    let valid = |bytes: &[u8]| {
        !bytes.is_empty() && bytes.len() <= MAX_PATH && std::str::from_utf8(bytes).is_ok()
    };
    if !valid(input) {
        PathPairClassification::InvalidInput
    } else if !valid(output) {
        PathPairClassification::InvalidOutput
    } else if input == output {
        PathPairClassification::SamePath
    } else {
        PathPairClassification::Distinct
    }
}

/// Only a fixed startup/copy/handoff fixture is observed. Linux kernel's
/// argc/argv pointer-array premise is represented by a fresh synthetic
/// initialized stack, not by reading caller or host memory. No environment,
/// argv0 contents, auxvec, files, mappings or syscalls are provided.
/// Stops on the exact direct handoff call before executing its body.
#[doc(hidden)]
pub fn model_closed_path_pair_start(
    bytes: &[u8],
    fuel: u64,
    argc: u64,
    input: &[u8],
    output: &[u8],
) -> Result<PathPairStartObservation, String> {
    capture_path_pair_start(bytes, fuel, argc, input, output, None)
        .map(|(_, observation)| observation)
}

/// Private continuation uses the same actually decoded CPU at the handoff;
/// the old capture-only wrapper supplies no writable model memory.
pub(super) fn capture_path_pair_start<'a>(
    bytes: &'a [u8],
    fuel: u64,
    argc: u64,
    input: &[u8],
    output: &[u8],
    mut memory: Option<super::byte_memory::Memory>,
) -> Result<(Cpu<'a>, PathPairStartObservation), String> {
    if bytes.len() > 1024 * 1024 || fuel > MAX_FUEL || input.len() > 4096 || output.len() > 4096 {
        return err("path pair startup model budget exceeded");
    }
    let [start, scan, handoff] = fixed_fixture_symbols(
        bytes,
        [
            (b"_start\0" as &[u8], 0x12),
            (b"rable_path_pair_scan\0", 2),
            (b"rable_path_pair_handoff\0", 0x12),
        ],
    )?;
    let image = Image::new(bytes, memory.as_mut())?;
    if image.entry != start.0 {
        return err("startup ELF entry differs from fixed symbol");
    }
    image.instr(handoff.0)?;
    let mut stack = BTreeMap::new();
    put(&mut stack, INITIAL_SP, &argc.to_le_bytes());
    let mut reads = vec![(INITIAL_SP, 8)];
    let (a_exam, b_exam) = if argc == 3 {
        put(&mut stack, INITIAL_SP + 16, &INPUT.to_le_bytes());
        put(&mut stack, INITIAL_SP + 24, &OUTPUT.to_le_bytes());
        put(&mut stack, INITIAL_SP + 32, &0u64.to_le_bytes());
        let a = arg(&mut stack, INPUT, input)?;
        let b = arg(&mut stack, OUTPUT, output)?;
        reads.extend([(INITIAL_SP + 32, 8), (INITIAL_SP + 16, 8)]);
        reads.extend((0..a).map(|i| (INPUT + i as u64, 1)));
        reads.push((INITIAL_SP + 24, 8));
        reads.extend((0..b).map(|i| (OUTPUT + i as u64, 1)));
        (a, b)
    } else {
        (0, 0)
    };
    let original = stack.clone();
    let mut cpu = Cpu {
        image,
        r: [Reg::default(); 16],
        stack,
        file_fold_window: None,
        mini_stack: None,
        fixture_result: None,
        repeated_state_slot: None,
        resource_frames: vec![],
        memory,
        stdio: None,
        stream: None,
        bulk: None,
        file: None,
        xmm: [None; 16],
        flags: Flags::default(),
        ip: start.0,
    };
    cpu.setreg(R::RSP, INITIAL_SP)?;
    // As in the existing scalar model, initialize one representative
    // preserved-register process state only for the opt-in continuation.
    if cpu.memory.is_some() {
        for reg in [R::RBP, R::RBX, R::R12, R::R13, R::R14, R::R15] {
            cpu.setreg(reg, 0)?;
        }
    }
    let mut next_read = 0;
    let mut scan_return = None;
    let mut scanned = 0;
    let within = |ip, range: (u64, u64)| ip >= range.0 && ip < range.1;
    for steps in 0..fuel {
        let in_start = within(cpu.ip, start);
        let in_scan = within(cpu.ip, scan);
        if (!in_start && !in_scan) || in_scan != scan_return.is_some() {
            return err("startup departed exact capture code");
        }
        let i = cpu.image.instr(cpu.ip)?;
        if !matches!(
            i.mnemonic(),
            M::Mov
                | M::Movzx
                | M::Lea
                | M::Xor
                | M::Sub
                | M::Cmp
                | M::Test
                | M::Add
                | M::Je
                | M::Jne
                | M::Jmp
                | M::Call
                | M::Ret
        ) {
            return err("unsupported startup instruction");
        }
        for k in 0..i.op_count() {
            if i.op_kind(k) != K::Memory || i.mnemonic() == M::Lea {
                continue;
            }
            let addr = cpu.addr(&i)?;
            let width = Cpu::width(&i, k)?;
            if i.mnemonic() == M::Mov && k == 0 {
                if addr < FRAME
                    || addr
                        .checked_add(width as u64)
                        .is_none_or(|end| end > INITIAL_SP)
                {
                    return err("startup wrote outside capture frame");
                }
            } else if matches!(i.mnemonic(), M::Mov | M::Movzx | M::Cmp) {
                if reads.get(next_read) != Some(&(addr, width)) {
                    return err("unexpected startup argument read");
                }
                next_read += 1;
            } else {
                return err("unexpected startup memory operand");
            }
        }
        if i.mnemonic() == M::Call {
            let target = Cpu::target(&i)?;
            if !in_start || cpu.reg(R::RSP)? != FRAME || scan_return.is_some() {
                return err("startup call outside exact call frame");
            }
            if target == handoff.0 {
                if scanned != (if argc == 3 { 2 } else { 0 })
                    || next_read != reads.len()
                    || cpu.reg(R::RDI)? != FRAME
                    || cpu.reg(R::RSI)? != if argc == 3 { 0 } else { 141 }
                {
                    return err("startup handoff identity/arguments differ");
                }
                let (a, alen) = if argc == 3 {
                    expected(input)
                } else {
                    ([0; MAX_PATH], 0)
                };
                let (b, blen) = if argc == 3 {
                    expected(output)
                } else {
                    ([0; MAX_PATH], 0)
                };
                for (offset, byte) in a.iter().chain(&b).enumerate() {
                    if cpu.mem(FRAME + offset as u64, 1)? != u64::from(*byte) {
                        return err("startup snapshot bytes differ");
                    }
                }
                if cpu.mem(FRAME + 64, 8)? != alen
                    || cpu.mem(FRAME + 72, 8)? != blen
                    || original
                        .iter()
                        .any(|(addr, byte)| cpu.stack.get(addr) != Some(byte))
                {
                    return err("startup snapshot length or original argument mutated");
                }
                if cpu.step(&i)?.is_some()
                    || cpu.ip != handoff.0
                    || cpu.reg(R::RSP)? != FRAME - 8
                    || cpu.mem(FRAME - 8, 8)? != i.next_ip()
                {
                    return err("startup handoff did not enter exact decoded call");
                }
                return Ok((
                    cpu,
                    PathPairStartObservation {
                        argc_ok: argc == 3,
                        input: a,
                        output: b,
                        input_len: alen,
                        output_len: blen,
                        reference_classification: if argc == 3 {
                            classification(input, output)
                        } else {
                            PathPairClassification::WrongArity
                        },
                        instructions: steps + 1,
                        input_examined: a_exam,
                        output_examined: b_exam,
                    },
                ));
            }
            if target != scan.0 || argc != 3 || scanned >= 2 {
                return err("unexpected startup direct call");
            }
            let (src, dst) = if scanned == 0 {
                (INPUT, FRAME)
            } else {
                (OUTPUT, FRAME + 32)
            };
            if cpu.reg(R::RSI)? != src || cpu.reg(R::RDX)? != dst {
                return err("startup scan received unexpected provenance");
            }
            scan_return = Some(i.next_ip());
            scanned += 1;
        }
        if i.mnemonic() == M::Ret {
            let Some(return_to) = scan_return.take() else {
                return err("unexpected startup return");
            };
            if !in_scan || cpu.reg(R::RSP)? != FRAME - 8 || cpu.mem(FRAME - 8, 8)? != return_to {
                return err("startup scan return differs");
            }
        }
        if cpu.step(&i)?.is_some() {
            return err("startup syscall not permitted");
        }
    }
    err("startup instruction budget exhausted (inconclusive)")
}

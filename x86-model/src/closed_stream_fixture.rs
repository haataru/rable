//! Decoded observation of one compiler-owned closed aggregate fixture.
//! No caller-selected symbol, address, schema, line sequence, memory map,
//! instruction extension, real I/O or native execution is involved.
use super::{CallWatch, Cpu, ElfObservation, Instruction, M, R, err, model_observed, word};

const STATE_WORDS: usize = 8;
const RESULT_WORDS: usize = STATE_WORDS + 5;
const STEPS: usize = 3;
const EXIT: u64 = 42;
const FIXTURE_LINES: [&[u8]; STEPS] = [b"", b"A", b"0123456789ABCDEF"];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamFixtureStepObservation {
    /// All eight actual by-value incoming state words.
    pub state: [u64; STATE_WORDS],
    /// Actual lo, hi, physical used, kind words.
    pub input: [u64; 4],
    /// All eight next-state words, three report words, status and stop.
    pub result: [u64; RESULT_WORDS],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosedStreamFixtureObservation {
    pub elf: ElfObservation,
    pub initial: [u64; STATE_WORDS],
    pub steps: [StreamFixtureStepObservation; STEPS],
    pub init_entry: u64,
    pub step_entry: u64,
}

fn fixture_input(index: usize) -> [u64; 4] {
    let input = FIXTURE_LINES[index];
    let mut bytes = [0; 16];
    bytes[..input.len()].copy_from_slice(input);
    let lo = u64::from_le_bytes(bytes[..8].try_into().expect("eight-byte half"));
    let hi = u64::from_le_bytes(bytes[8..].try_into().expect("eight-byte half"));
    [lo, hi, input.len() as u64, 0] // all three inputs are completed LF lines
}

// Schema is exactly the fixture declared by its private compiler test:
// count:u8,signed:i8,small:i16,medium:i32,wide:i64,mark:u16,top:u64,flag:bool.
fn canonical_state(words: &[u64; STATE_WORDS]) -> bool {
    words[0] <= u64::from(u8::MAX)
        && words[1] == (words[1] as i8 as i64 as u64)
        && words[2] == (words[2] as i16 as i64 as u64)
        && words[3] == (words[3] as i32 as i64 as u64)
        && words[5] <= u64::from(u16::MAX)
        && words[7] <= 1
}

/// Private bitmap covers only the exact 64- or 104-byte result slot during
/// a pending fixture helper call. The normal modeled stack write happens
/// first; this records the actual bytes written, even if a slot is reused
/// and some new values coincide with its old contents.
pub(super) struct ResultSlot {
    addr: u64,
    words: usize,
    written: u128,
}

impl ResultSlot {
    fn new(addr: u64, words: usize, caller_floor: u64) -> Result<Self, String> {
        if !matches!(words, STATE_WORDS | RESULT_WORDS)
            || !addr.is_multiple_of(8)
            || addr < caller_floor
        {
            return err("fixture result slot is not in the caller's bounded aligned stack area");
        }
        // No stack extension or mapping. Validate each existing scalar cell.
        for i in 0..words {
            let a = addr
                .checked_add((i * 8) as u64)
                .ok_or("fixture result slot overflow")?;
            Cpu::stack_range(a, 8)?;
        }
        Ok(Self {
            addr,
            words,
            written: 0,
        })
    }

    pub(super) fn note_write(&mut self, addr: u64, width: usize) {
        for i in 0..width {
            if let Some(offset) = (addr + i as u64).checked_sub(self.addr)
                && offset < (self.words * 8) as u64
            {
                self.written |= 1u128 << offset;
            }
        }
    }

    fn complete<const N: usize>(&self, cpu: &Cpu<'_>) -> Result<[u64; N], String> {
        if self.words != N || self.written != (1u128 << (self.words * 8)) - 1 {
            return err("fixture aggregate result did not freshly write every cell");
        }
        let mut words = [0; N];
        for (i, w) in words.iter_mut().enumerate() {
            *w = stack_word(cpu, self.addr + (i * 8) as u64)?;
        }
        Ok(words)
    }
}

// Internal fixed scalar-cell observation from the existing decoded stack.
// This never reads a readonly image, mapped memory or a host pointer.
fn stack_word(cpu: &Cpu<'_>, addr: u64) -> Result<u64, String> {
    Cpu::stack_range(addr, 8)?;
    let mut bytes = [0; 8];
    for (i, byte) in bytes.iter_mut().enumerate() {
        *byte = *cpu
            .stack
            .get(&(addr + i as u64))
            .ok_or("fixture stack word is unspecified")?;
    }
    Ok(u64::from_le_bytes(bytes))
}

struct Pending {
    return_ip: u64,
    entry_sp: u64,
    arguments: Option<([u64; STATE_WORDS], [u64; 4])>,
}

pub(super) struct FixtureWatch {
    pub(super) init_entry: u64,
    pub(super) step_entry: u64,
    pending: Option<Pending>,
    initial: Option<[u64; STATE_WORDS]>,
    steps: Vec<StreamFixtureStepObservation>,
}

impl FixtureWatch {
    fn new(init_entry: u64, step_entry: u64) -> Self {
        Self {
            init_entry,
            step_entry,
            pending: None,
            initial: None,
            steps: Vec::new(),
        }
    }

    fn begin(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if i.mnemonic() != M::Call || self.pending.is_some() || cpu.fixture_result.is_some() {
            return err("fixture entry must be a separate direct call");
        }
        let entry_sp = cpu.reg(R::RSP)?;
        let result_ptr = cpu.reg(R::RDI)?;
        let floor = entry_sp
            .checked_add(8)
            .ok_or("fixture return stack overflow")?;
        let arguments;
        let result;
        if cpu.ip == self.init_entry {
            if self.initial.is_some() || !self.steps.is_empty() {
                return err("fixture initializer must be called exactly once first");
            }
            arguments = None;
            result = ResultSlot::new(result_ptr, STATE_WORDS, floor)?;
        } else {
            let initial = self
                .initial
                .ok_or("fixture step called before initializer returned")?;
            if self.steps.len() >= STEPS {
                return err("fixture called too many steps");
            }
            // SysV: hidden result pointer occupies RDI. The first five data
            // words occupy the remaining argument registers, the exact seven
            // words spill above the caller's return address. No supplied
            // register index or arbitrary stack offset is accepted.
            let mut input_words = [0; STATE_WORDS + 4];
            for (dst, reg) in input_words
                .iter_mut()
                .zip([R::RSI, R::RDX, R::RCX, R::R8, R::R9])
            {
                *dst = cpu.reg(reg)?;
            }
            for (i, dst) in input_words[5..].iter_mut().enumerate() {
                *dst = stack_word(
                    cpu,
                    floor
                        .checked_add((i * 8) as u64)
                        .ok_or("fixture argument stack overflow")?,
                )?;
            }
            let after_args = floor
                .checked_add(((input_words.len() - 5) * 8) as u64)
                .ok_or("fixture argument stack overflow")?;
            result = ResultSlot::new(result_ptr, RESULT_WORDS, after_args)?;
            let state: [u64; STATE_WORDS] = input_words[..STATE_WORDS]
                .try_into()
                .expect("fixed state lanes");
            let input: [u64; 4] = input_words[STATE_WORDS..]
                .try_into()
                .expect("fixed line arguments");
            let expected_state: [u64; STATE_WORDS] = self.steps.last().map_or(initial, |step| {
                step.result[..STATE_WORDS]
                    .try_into()
                    .expect("fixed result state lanes")
            });
            if !canonical_state(&state)
                || state != expected_state
                || input != fixture_input(self.steps.len())
            {
                return err("fixture state continuity or exact completed line arguments differ");
            }
            arguments = Some((state, input));
        }
        cpu.fixture_result = Some(result);
        self.pending = Some(Pending {
            return_ip: i.next_ip(),
            entry_sp,
            arguments,
        });
        Ok(())
    }

    pub(super) fn entered(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if let Some(pending) = &self.pending
            && cpu.ip == pending.return_ip
        {
            if i.mnemonic() != M::Ret
                || cpu.reg(R::RSP)? != pending.entry_sp + 8
                || cpu.reg(R::RAX)? != 0
            {
                return err("fixture helper did not return its aggregate to the direct caller");
            }
            let slot = cpu
                .fixture_result
                .take()
                .ok_or("missing fixture result slot")?;
            if let Some((state, input)) = pending.arguments {
                let result = slot.complete::<RESULT_WORDS>(cpu)?;
                if !canonical_state(
                    result[..STATE_WORDS]
                        .try_into()
                        .expect("fixed result state lanes"),
                ) || result[STATE_WORDS + 2] > 16
                    || result[STATE_WORDS + 3] > 255
                    || result[STATE_WORDS + 4] > 1
                {
                    return err(
                        "fixture result contains noncanonical state, extent, status or stop",
                    );
                }
                self.steps.push(StreamFixtureStepObservation {
                    state,
                    input,
                    result,
                });
            } else {
                let initial = slot.complete::<STATE_WORDS>(cpu)?;
                if !canonical_state(&initial) {
                    return err("fixture initializer returned noncanonical state");
                }
                self.initial = Some(initial);
            }
            self.pending = None;
        }
        if cpu.ip == self.init_entry || cpu.ip == self.step_entry {
            self.begin(cpu, i)?;
        }
        Ok(())
    }
}

// Resolve only the two compiler-owned local function definitions. These
// exact private symbols are obtained from the linked image, never from an
// external name/index/address argument. This is intentionally separate from
// the existing global scalar helper parser and leaves its behavior intact.
fn fixture_entries(bytes: &[u8]) -> Result<(u64, u64), String> {
    const NAMES: [&[u8]; 2] = [b"rable_fn_0\0", b"rable_fn_1\0"];
    if bytes.get(..7) != Some(b"\x7fELF\x02\x01\x01") {
        return err("fixture symbols require little-endian ELF64");
    }
    let off = usize::try_from(word(bytes, 40, 8)?).map_err(|_| "invalid fixture section offset")?;
    let count = word(bytes, 60, 2)? as usize;
    if word(bytes, 58, 2)? != 64 || count == 0 || count > 1024 {
        return err("unsupported fixture section table");
    }
    let table = bytes
        .get(
            off..off
                .checked_add(count * 64)
                .ok_or("fixture section table overflow")?,
        )
        .ok_or("truncated fixture section table")?;
    let section = |index: usize| -> Result<&[u8], String> {
        if index >= count {
            return err("invalid fixture section index");
        }
        Ok(&table[index * 64..(index + 1) * 64])
    };
    let section_data = |header: &[u8]| -> Result<&[u8], String> {
        let start = usize::try_from(word(header, 24, 8)?)
            .map_err(|_| "invalid fixture section data offset")?;
        let size = usize::try_from(word(header, 32, 8)?)
            .map_err(|_| "invalid fixture section data size")?;
        bytes
            .get(
                start
                    ..start
                        .checked_add(size)
                        .ok_or("fixture section data overflow")?,
            )
            .ok_or_else(|| "truncated fixture section data".to_string())
    };
    let mut symbol_table = None;
    for header in table.as_chunks::<64>().0 {
        if word(header, 4, 4)? == 2 && symbol_table.replace(header).is_some() {
            return err("ambiguous fixture ELF symbol tables");
        }
    }
    let symbols = symbol_table.ok_or("missing fixture ELF symbol table")?;
    if word(symbols, 56, 8)? != 24 {
        return err("unsupported fixture symbol size");
    }
    let strings = section(word(symbols, 40, 4)? as usize)?;
    if word(strings, 4, 4)? != 3 {
        return err("invalid fixture string table");
    }
    let strings = section_data(strings)?;
    let symbols = section_data(symbols)?;
    if !symbols.len().is_multiple_of(24) || symbols.len() / 24 > 65_536 {
        return err("fixture symbol budget exceeded");
    }
    let mut results = [None, None];
    for symbol in symbols.as_chunks::<24>().0 {
        let name = word(symbol, 0, 4)? as usize;
        if name >= strings.len() {
            return err("invalid fixture symbol name");
        }
        let Some(index) = NAMES
            .iter()
            .position(|&n| strings.get(name..).is_some_and(|s| s.starts_with(n)))
        else {
            continue;
        };
        let text = section(word(symbol, 6, 2)? as usize)?;
        let start = word(symbol, 8, 8)?;
        let size = word(symbol, 16, 8)?;
        let text_start = word(text, 16, 8)?;
        let text_end = text_start
            .checked_add(word(text, 32, 8)?)
            .ok_or("fixture text extent overflow")?;
        let end = start
            .checked_add(size)
            .ok_or("fixture symbol extent overflow")?;
        // STB_LOCAL/STT_FUNC, default visibility, actual executable section.
        if symbol[4] != 0x02
            || symbol[5] != 0
            || word(text, 4, 4)? != 1
            || word(text, 8, 8)? & 4 == 0
            || start == 0
            || size == 0
            || start < text_start
            || end > text_end
            || results[index].replace((start, end)).is_some()
        {
            return err("invalid or ambiguous fixed fixture function definition");
        }
    }
    let [Some((init, init_end)), Some((step, step_end))] = results else {
        return err("missing fixed fixture function definition");
    };
    if init < step_end && step < init_end {
        return err("overlapping fixture function definitions");
    }
    Ok((init, step))
}

/// Independently decode just the fixed private closed stream ABI fixture. The
/// three by-value line inputs are built into the observation, not supplied by
/// an external caller. All observed words still have to be compared with the
/// independent pure source reference by the compiler's private test. This is
/// one finite observation, not a proof or executable admission API.
pub fn model_closed_stream_fixture_elf(
    bytes: &[u8],
    fuel: u64,
) -> Result<ClosedStreamFixtureObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("closed stream fixture budget exceeded (inconclusive)");
    }
    let (init_entry, step_entry) = fixture_entries(bytes)?;
    let mut watch = FixtureWatch::new(init_entry, step_entry);
    let (elf, _, _, _, _) = model_observed(
        bytes,
        fuel,
        None,
        None,
        None,
        None,
        None,
        Some(CallWatch::ClosedStreamFixture(&mut watch)),
    )?;
    if watch.pending.is_some() || elf.exit_arg != EXIT {
        return err("closed stream fixture did not finish its calls and expected exit");
    }
    let initial = watch
        .initial
        .ok_or("missing completed fixture initializer")?;
    let steps = watch
        .steps
        .try_into()
        .map_err(|_| "missing completed fixture steps".to_string())?;
    Ok(ClosedStreamFixtureObservation {
        elf,
        initial,
        steps,
        init_entry,
        step_entry,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Decoder, DecoderOptions, Flags, Image, Reg, STACK_TOP};
    use std::collections::BTreeMap;

    const CALLER: u64 = 0x100;
    const INIT: u64 = 0x200;
    const STEP: u64 = 0x300;
    const SP: u64 = STACK_TOP - 256;
    const SLOT: u64 = STACK_TOP - 112;
    const STATE: [u64; STATE_WORDS] = [
        0,
        (-128i64) as u64,
        (-32768i64) as u64,
        (-2147483648i64) as u64,
        i64::MIN as u64,
        65535,
        u64::MAX,
        1,
    ];

    // Private pure decoded state fixture. No binary is generated or run
    // outside the existing model; the result cells are supplied explicitly.
    fn fixture_cpu() -> Cpu<'static> {
        let mut cpu = Cpu {
            image: Image {
                entry: CALLER,
                byte_profile: false,
                code: vec![],
                readonly: vec![],
            },
            r: [Reg::default(); 16],
            stack: BTreeMap::new(),
            fixture_result: None,
            memory: None,
            stdio: None,
            stream: None,
            bulk: None,
            file: None,
            xmm: [None; 16],
            flags: Flags::default(),
            ip: CALLER,
        };
        cpu.setreg(R::RSP, SP).unwrap();
        cpu.setreg(R::RDI, SLOT).unwrap();
        cpu
    }

    fn call(cpu: &mut Cpu<'_>, watch: &mut FixtureWatch, target: u64) -> Result<(), String> {
        let ip = cpu.ip;
        let rel = i32::try_from(target as i64 - (ip + 5) as i64).unwrap();
        let mut code = [0xe8, 0, 0, 0, 0];
        code[1..].copy_from_slice(&rel.to_le_bytes());
        let i = Decoder::with_ip(64, &code, ip, DecoderOptions::NONE).decode();
        assert_eq!(cpu.step(&i)?, None);
        watch.entered(cpu, &i)
    }

    fn ret(cpu: &mut Cpu<'_>, watch: &mut FixtureWatch) -> Result<(), String> {
        cpu.setreg(R::RAX, 0)?;
        let i = Decoder::with_ip(64, &[0xc3], cpu.ip, DecoderOptions::NONE).decode();
        assert_eq!(cpu.step(&i)?, None);
        watch.entered(cpu, &i)
    }

    fn store(cpu: &mut Cpu<'_>, words: &[u64]) {
        for (i, &word) in words.iter().enumerate() {
            cpu.setmem(SLOT + (i * 8) as u64, 8, word).unwrap();
        }
    }

    fn init(cpu: &mut Cpu<'_>, watch: &mut FixtureWatch) {
        call(cpu, watch, INIT).unwrap();
        store(cpu, &STATE);
        ret(cpu, watch).unwrap();
    }

    fn args(cpu: &mut Cpu<'_>, state: [u64; STATE_WORDS], input: [u64; 4]) {
        let mut all = [0; STATE_WORDS + 4];
        all[..STATE_WORDS].copy_from_slice(&state);
        all[STATE_WORDS..].copy_from_slice(&input);
        cpu.setreg(R::RDI, SLOT).unwrap();
        for (&value, reg) in all.iter().zip([R::RSI, R::RDX, R::RCX, R::R8, R::R9]) {
            cpu.setreg(reg, value).unwrap();
        }
        for (i, &value) in all[5..].iter().enumerate() {
            cpu.setmem(SP + (i * 8) as u64, 8, value).unwrap();
        }
    }

    fn result(next: [u64; STATE_WORDS], input: [u64; 4]) -> [u64; RESULT_WORDS] {
        let mut result = [0; RESULT_WORDS];
        result[..STATE_WORDS].copy_from_slice(&next);
        result[STATE_WORDS..].copy_from_slice(&[input[0], input[1], input[2], 255, 0]);
        result
    }

    #[test]
    fn exact_init_and_three_completed_calls_read_every_fresh_result_word() {
        let mut cpu = fixture_cpu();
        let mut watch = FixtureWatch::new(INIT, STEP);
        init(&mut cpu, &mut watch);
        assert_eq!(watch.initial, Some(STATE));
        let mut state = STATE;
        for index in 0..STEPS {
            let input = fixture_input(index);
            args(&mut cpu, state, input);
            call(&mut cpu, &mut watch, STEP).unwrap();
            let mut next = state;
            next[0] += 1;
            next[7] ^= 1;
            let output = result(next, input);
            store(&mut cpu, &output);
            ret(&mut cpu, &mut watch).unwrap();
            assert_eq!(
                watch.steps[index],
                StreamFixtureStepObservation {
                    state,
                    input,
                    result: output
                }
            );
            state = next;
        }
        assert!(watch.pending.is_none() && cpu.fixture_result.is_none());
        args(&mut cpu, state, fixture_input(0));
        assert!(call(&mut cpu, &mut watch, STEP).is_err());
    }

    #[test]
    fn stale_slot_and_noncaller_slot_are_rejected() {
        let mut cpu = fixture_cpu();
        let mut watch = FixtureWatch::new(INIT, STEP);
        store(&mut cpu, &STATE); // all bytes initialized, but before call
        call(&mut cpu, &mut watch, INIT).unwrap();
        store(&mut cpu, &STATE[..STATE_WORDS - 1]); // one omitted cell, despite stale bytes
        assert!(ret(&mut cpu, &mut watch).is_err());
        for pointer in [SP - 8, SP + 1, STACK_TOP - 8] {
            let mut cpu = fixture_cpu();
            let mut watch = FixtureWatch::new(INIT, STEP);
            cpu.setreg(R::RDI, pointer).unwrap();
            assert!(call(&mut cpu, &mut watch, INIT).is_err());
        }
        let mut cpu = fixture_cpu();
        let mut watch = FixtureWatch::new(INIT, STEP);
        init(&mut cpu, &mut watch);
        args(&mut cpu, STATE, fixture_input(0));
        cpu.setreg(R::RDI, SP + 8).unwrap(); // overlaps spilled argument words
        assert!(call(&mut cpu, &mut watch, STEP).is_err());
    }

    #[test]
    fn wrong_order_state_input_or_canonical_result_is_rejected() {
        let mut cpu = fixture_cpu();
        let mut watch = FixtureWatch::new(INIT, STEP);
        args(&mut cpu, STATE, fixture_input(0));
        assert!(call(&mut cpu, &mut watch, STEP).is_err());
        for bad_index in 0..STATE_WORDS + 4 {
            let mut cpu = fixture_cpu();
            let mut watch = FixtureWatch::new(INIT, STEP);
            init(&mut cpu, &mut watch);
            let mut state = STATE;
            let mut input = fixture_input(0);
            if bad_index < STATE_WORDS {
                state[bad_index] ^= 1;
            } else {
                input[bad_index - STATE_WORDS] ^= 1;
            }
            args(&mut cpu, state, input);
            assert!(call(&mut cpu, &mut watch, STEP).is_err());
        }
        for (index, value) in [
            (0, 256),
            (1, 128),
            (2, 32768),
            (3, 2147483648),
            (5, 65536),
            (7, 2),
            (10, 17),
            (11, 256),
            (12, 2),
        ] {
            let mut cpu = fixture_cpu();
            let mut watch = FixtureWatch::new(INIT, STEP);
            init(&mut cpu, &mut watch);
            args(&mut cpu, STATE, fixture_input(0));
            call(&mut cpu, &mut watch, STEP).unwrap();
            let mut out = result(STATE, fixture_input(0));
            out[index] = value;
            store(&mut cpu, &out);
            assert!(ret(&mut cpu, &mut watch).is_err());
        }
    }
}

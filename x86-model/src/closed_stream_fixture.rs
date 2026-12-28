//! Decoded observation of one compiler-owned closed aggregate fixture.
//! No caller-selected symbol, address, schema, line sequence, memory map,
//! instruction extension, real I/O or native execution is involved.
use super::{CallWatch, Cpu, ElfObservation, Instruction, K, M, R, err, model_observed, word};

const STATE_WORDS: usize = 8;
const RESULT_WORDS: usize = STATE_WORDS + 5;
const STEPS: usize = 3;
const EXIT: u64 = 42;
const FIXTURE_LINES: [&[u8]; STEPS] = [b"", b"A", b"0123456789ABCDEF"];

const OUTGOING_BYTES: u64 = 64;
const SAVED_REGS: [R; 4] = [R::RBX, R::R12, R::R14, R::R15];
const SAVED_BYTES: u64 = 32;
const CALLS: usize = STEPS + 1;

/// Relative compiler metadata for this exact private fixture: no machine
/// addresses, arbitrary locations or externally selected symbols. The
/// observer verifies the actual supported frame and call identities before
/// any result-slot observation. The private compiler test also binds these
/// offsets to the same compiled object used to link the candidate image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClosedStreamFixtureFrame {
    pub frame_size: u32,
    pub scratch_offsets: [u32; CALLS],
    pub scratch_sizes: [u32; CALLS],
    pub call_sites: [u32; CALLS],
}

impl ClosedStreamFixtureFrame {
    fn validate(self, main_size: u64) -> Result<(), String> {
        let frame = u64::from(self.frame_size);
        if !(SAVED_BYTES..=4096).contains(&frame)
            || !frame.is_multiple_of(16)
            || self.scratch_sizes != [64, 104, 104, 104]
        {
            return err("unsupported closed fixture frame metadata");
        }
        let storage = frame - SAVED_BYTES;
        let mut previous_end = 0;
        let mut previous_call_end = 0;
        for ((offset, size), call) in self
            .scratch_offsets
            .into_iter()
            .zip(self.scratch_sizes)
            .zip(self.call_sites)
        {
            let start = u64::from(offset);
            let end = start + u64::from(size);
            let call = u64::from(call);
            if !start.is_multiple_of(8)
                || start < previous_end
                || end > storage
                || call < previous_call_end
                || call + 5 > main_size
            {
                return err("closed fixture frame slots/call sites overlap or exceed their extent");
            }
            previous_end = end;
            previous_call_end = call + 5;
        }
        Ok(())
    }

    fn allocation(self) -> u64 {
        u64::from(self.frame_size) + OUTGOING_BYTES
    }
}

#[derive(Clone, Copy)]
struct MainFrame {
    entry_sp: u64,
    return_ip: u64,
    saved_rbp: u64,
    saved: [u64; 4],
    rbp: u64,
    base: u64,
    prologue: usize,
    next_ip: u64,
    closing: usize,
    returned: bool,
}

pub(super) fn regs(i: &Instruction, mnemonic: M, dst: R, src: R) -> bool {
    i.mnemonic() == mnemonic
        && i.op_count() == 2
        && i.op0_kind() == K::Register
        && i.op1_kind() == K::Register
        && i.op0_register() == dst
        && i.op1_register() == src
}

pub(super) fn reg_one(i: &Instruction, mnemonic: M, reg: R) -> bool {
    i.mnemonic() == mnemonic
        && i.op_count() == 1
        && i.op0_kind() == K::Register
        && i.op0_register() == reg
}

pub(super) fn stack_adjust(i: &Instruction, mnemonic: M, allocation: u64) -> bool {
    i.mnemonic() == mnemonic
        && i.op_count() == 2
        && i.op0_kind() == K::Register
        && i.op0_register() == R::RSP
        && match i.op1_kind() {
            K::Immediate8to64 => i.immediate8to64() as u64 == allocation,
            K::Immediate32to64 => i.immediate32to64() as u64 == allocation,
            _ => false,
        }
}

pub(super) fn save_register(i: &Instruction, register: R, offset: u64) -> bool {
    i.mnemonic() == M::Mov
        && i.op_count() == 2
        && i.op0_kind() == K::Memory
        && i.op1_kind() == K::Register
        && i.op1_register() == register
        && i.memory_base() == R::RSP
        && i.memory_index() == R::None
        && i.memory_displacement64() == offset
        && i.memory_size().size() == 8
}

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

    // Only the separate repeated fixture uses a variable 1..13 word
    // compiler-bound result/committed-state slot, never a public pointer.
    pub(super) fn new_repeated(addr: u64, words: usize, caller_floor: u64) -> Result<Self, String> {
        if !(1..=13).contains(&words) || !addr.is_multiple_of(8) || addr < caller_floor {
            return err("invalid repeated fixture slot");
        }
        for i in 0..words {
            Cpu::stack_range(
                addr.checked_add((i * 8) as u64)
                    .ok_or("fixture slot overflow")?,
                8,
            )?;
        }
        Ok(Self {
            addr,
            words,
            written: 0,
        })
    }
    pub(super) fn dirty(&self) -> bool {
        self.written != 0
    }
    pub(super) fn fresh(&self) -> bool {
        self.written == (1u128 << (self.words * 8)) - 1
    }
    pub(super) fn reset(&mut self) {
        self.written = 0;
    }
    pub(super) fn snapshot(&self, cpu: &Cpu<'_>) -> Result<Vec<u64>, String> {
        (0..self.words)
            .map(|i| stack_word(cpu, self.addr + (i * 8) as u64))
            .collect()
    }
    pub(super) fn fresh_words(&self, cpu: &Cpu<'_>) -> Result<Vec<u64>, String> {
        if !self.fresh() {
            return err("repeated fixture slot did not freshly write every cell");
        }
        self.snapshot(cpu)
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
pub(super) fn stack_word(cpu: &Cpu<'_>, addr: u64) -> Result<u64, String> {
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
    pub(super) main_entry: u64,
    main_end: u64,
    descriptor: ClosedStreamFixtureFrame,
    frame: Option<MainFrame>,
    pending: Option<Pending>,
    initial: Option<[u64; STATE_WORDS]>,
    steps: Vec<StreamFixtureStepObservation>,
}

impl FixtureWatch {
    fn new(
        init_entry: u64,
        step_entry: u64,
        main_entry: u64,
        main_end: u64,
        descriptor: ClosedStreamFixtureFrame,
    ) -> Result<Self, String> {
        descriptor.validate(
            main_end
                .checked_sub(main_entry)
                .ok_or("invalid fixture main extent")?,
        )?;
        Ok(Self {
            init_entry,
            step_entry,
            main_entry,
            main_end,
            descriptor,
            frame: None,
            pending: None,
            initial: None,
            steps: Vec::new(),
        })
    }

    fn main_enter(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if self.frame.is_some()
            || i.mnemonic() != M::Call
            || i.ip() != cpu.image.entry
            || i.op0_kind() != K::NearBranch64
            || i.near_branch64() != self.main_entry
        {
            return err("fixture main must be called directly from the process entry exactly once");
        }
        let entry_sp = cpu.reg(R::RSP)?;
        if entry_sp.checked_add(8) != Some(super::STACK_TOP)
            || stack_word(cpu, entry_sp)? != i.next_ip()
        {
            return err("fixture main entry return slot differs from actual direct call");
        }
        let rbp = entry_sp
            .checked_sub(8)
            .ok_or("fixture frame pointer underflow")?;
        let base = rbp
            .checked_sub(self.descriptor.allocation())
            .ok_or("fixture frame allocation underflow")?;
        Cpu::stack_range(base, 8)?;
        let saved = [
            cpu.reg(SAVED_REGS[0])?,
            cpu.reg(SAVED_REGS[1])?,
            cpu.reg(SAVED_REGS[2])?,
            cpu.reg(SAVED_REGS[3])?,
        ];
        self.frame = Some(MainFrame {
            entry_sp,
            return_ip: i.next_ip(),
            saved_rbp: cpu.reg(R::RBP)?,
            saved,
            rbp,
            base,
            prologue: 0,
            next_ip: self.main_entry,
            closing: 0,
            returned: false,
        });
        Ok(())
    }

    fn in_main(&self, ip: u64) -> bool {
        (self.main_entry..self.main_end).contains(&ip)
    }

    pub(super) fn before(&self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if !self.in_main(i.ip()) {
            return Ok(());
        }
        let f = self
            .frame
            .as_ref()
            .ok_or("fixture main instruction without direct entry")?;
        if f.returned || self.pending.is_some() {
            return err("fixture main executed outside its active caller frame");
        }
        if f.prologue < 7 {
            let expected = match f.prologue {
                0 => reg_one(i, M::Push, R::RBP),
                1 => regs(i, M::Mov, R::RBP, R::RSP),
                2 => stack_adjust(i, M::Sub, self.descriptor.allocation()),
                n => save_register(
                    i,
                    SAVED_REGS[n - 3],
                    self.descriptor.allocation() - SAVED_BYTES + ((n - 3) * 8) as u64,
                ),
            };
            if !expected || i.ip() != f.next_ip {
                return err("unsupported actual fixture main prologue");
            }
            return Ok(());
        }
        if f.closing != 0 {
            let expected = match f.closing {
                1 => regs(i, M::Mov, R::RSP, R::RBP),
                2 => reg_one(i, M::Pop, R::RBP),
                3 => i.mnemonic() == M::Ret && i.op_count() == 0 && i.next_ip() == self.main_end,
                _ => false,
            };
            if !expected || i.ip() != f.next_ip {
                return err("unsupported actual fixture main epilogue");
            }
            return Ok(());
        }
        if cpu.reg(R::RSP)? != f.base || cpu.reg(R::RBP)? != f.rbp {
            return err("actual fixture main frame changed before a body instruction");
        }
        if i.mnemonic() == M::Call {
            let index = usize::from(self.initial.is_some()) + self.steps.len();
            let call = self
                .descriptor
                .call_sites
                .get(index)
                .ok_or("unexpected extra fixture main call")?;
            let target = if index == 0 {
                self.init_entry
            } else {
                self.step_entry
            };
            if i.ip() != self.main_entry + u64::from(*call)
                || i.next_ip() != i.ip() + 5
                || i.op0_kind() != K::NearBranch64
                || i.near_branch64() != target
            {
                return err("fixture main call does not match compiler-bound call identity");
            }
        } else if i.mnemonic() == M::Add
            && i.op0_kind() == K::Register
            && i.op0_register() == R::RSP
        {
            if self.steps.len() != STEPS || !stack_adjust(i, M::Add, self.descriptor.allocation()) {
                return err("unsupported fixture frame deallocation or premature epilogue");
            }
        } else if i.mnemonic() == M::Ret {
            return err("fixture main returned without its supported epilogue");
        }
        Ok(())
    }

    fn main_after(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let f = self
            .frame
            .as_mut()
            .ok_or("missing active fixture main frame")?;
        if f.prologue < 7 {
            let valid = match f.prologue {
                0 => cpu.reg(R::RSP)? == f.rbp && stack_word(cpu, f.rbp)? == f.saved_rbp,
                1 => cpu.reg(R::RBP)? == f.rbp && cpu.reg(R::RSP)? == f.rbp,
                2 => cpu.reg(R::RSP)? == f.base && cpu.reg(R::RBP)? == f.rbp,
                n => {
                    cpu.reg(R::RSP)? == f.base
                        && cpu.reg(R::RBP)? == f.rbp
                        && stack_word(
                            cpu,
                            f.base + self.descriptor.allocation() - SAVED_BYTES
                                + ((n - 3) * 8) as u64,
                        )? == f.saved[n - 3]
                }
            };
            if !valid || cpu.ip != i.next_ip() {
                return err("actual fixture main prologue frame/register state differs");
            }
            f.prologue += 1;
            f.next_ip = i.next_ip();
            return Ok(());
        }
        if f.closing == 0 && stack_adjust(i, M::Add, self.descriptor.allocation()) {
            if cpu.reg(R::RSP)? != f.rbp || cpu.reg(R::RBP)? != f.rbp {
                return err("fixture frame deallocation differs");
            }
            f.closing = 1;
            f.next_ip = i.next_ip();
            return Ok(());
        }
        if f.closing != 0 {
            let valid = match f.closing {
                1 => {
                    cpu.reg(R::RSP)? == f.rbp && cpu.reg(R::RBP)? == f.rbp && cpu.ip == i.next_ip()
                }
                2 => {
                    cpu.reg(R::RSP)? == f.entry_sp
                        && cpu.reg(R::RBP)? == f.saved_rbp
                        && cpu.ip == i.next_ip()
                }
                3 => {
                    cpu.reg(R::RSP)? == f.entry_sp + 8
                        && cpu.reg(R::RBP)? == f.saved_rbp
                        && cpu.ip == f.return_ip
                        && cpu.reg(R::RAX)? == EXIT
                        && SAVED_REGS
                            .into_iter()
                            .zip(f.saved)
                            .all(|(reg, w)| cpu.reg(reg).is_ok_and(|v| v == w))
                }
                _ => false,
            };
            if !valid {
                return err("actual fixture main restoration/return differs");
            }
            if f.closing == 3 {
                f.returned = true;
            } else {
                f.closing += 1;
                f.next_ip = i.next_ip();
            }
        }
        Ok(())
    }

    fn begin(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if i.mnemonic() != M::Call || self.pending.is_some() || cpu.fixture_result.is_some() {
            return err("fixture entry must be a separate direct call");
        }
        let entry_sp = cpu.reg(R::RSP)?;
        let result_ptr = cpu.reg(R::RDI)?;
        let frame = self
            .frame
            .as_ref()
            .ok_or("fixture call without observed main frame")?;
        let index = usize::from(self.initial.is_some()) + self.steps.len();
        let offset = self
            .descriptor
            .scratch_offsets
            .get(index)
            .ok_or("missing fixed fixture result slot")?;
        let site = self.descriptor.call_sites[index];
        let expected = frame
            .base
            .checked_add(OUTGOING_BYTES + u64::from(*offset))
            .ok_or("fixture result offset overflow")?;
        if frame.prologue != 7
            || frame.closing != 0
            || frame.returned
            || cpu.reg(R::RBP)? != frame.rbp
            || entry_sp.checked_add(8) != Some(frame.base)
            || i.ip() != self.main_entry + u64::from(site)
            || i.next_ip() != i.ip() + 5
            || result_ptr != expected
        {
            return err("actual fixture caller frame or exact compiler result slot differs");
        }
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
        if cpu.ip == self.main_entry {
            self.main_enter(cpu, i)?;
        }
        if self.in_main(i.ip()) {
            self.main_after(cpu, i)?;
        }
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

// Resolve only the compiler-owned main and two local function definitions. These
// exact private symbols are obtained from the linked image, never from an
// external name/index/address argument. This is intentionally separate from
// the existing global scalar helper parser and leaves its behavior intact.
fn fixture_entries(bytes: &[u8]) -> Result<(u64, u64, u64, u64), String> {
    let [(init, _), (step, _), (main, end)] = fixed_fixture_symbols(
        bytes,
        [
            (b"rable_fn_0\0" as &[u8], 0x02),
            (b"rable_fn_1\0", 0x02),
            (b"rable_main\0", 0x12),
        ],
    )?;
    Ok((init, step, main, end))
}

// Internal common metadata parser; callers in this module and the repeated
// fixture pass only their fixed compiler-owned symbol lists.
pub(super) fn fixed_fixture_symbols<const N: usize>(
    bytes: &[u8],
    names: [(&[u8], u8); N],
) -> Result<[(u64, u64); N], String> {
    bounded_fixture_symbols(bytes, &names)?
        .try_into()
        .map_err(|_| "fixed fixture symbol extent differs".into())
}

// The mini compiler has a source-derived numeric closure of variable size;
// fixed observers still pass their exact original static symbol arrays.
pub(super) fn bounded_fixture_symbols(
    bytes: &[u8],
    names: &[(&[u8], u8)],
) -> Result<Vec<(u64, u64)>, String> {
    if names.is_empty() || names.len() > 256 {
        return err("fixture symbol catalog exceeds bound");
    }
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
    let mut results = vec![None; names.len()];
    for symbol in symbols.as_chunks::<24>().0 {
        let name = word(symbol, 0, 4)? as usize;
        if name >= strings.len() {
            return err("invalid fixture symbol name");
        }
        let Some(index) = names
            .iter()
            .position(|&(n, _)| strings.get(name..).is_some_and(|s| s.starts_with(n)))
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
        // Global STT_FUNC for rable_main, local STT_FUNC for the two helpers;
        // default visibility and actual executable section.
        if symbol[4] != names[index].1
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
    let mut ranges = vec![(0, 0); names.len()];
    for (out, entry) in ranges.iter_mut().zip(results) {
        *out = entry.ok_or("missing fixed fixture function definition")?;
    }
    for (i, &(lo, hi)) in ranges.iter().enumerate() {
        if ranges[..i].iter().any(|&(a, b)| lo < b && a < hi) {
            return err("overlapping fixture function definitions");
        }
    }
    Ok(ranges)
}

/// Independently decode just the fixed private closed stream ABI fixture. The
/// three by-value line inputs are built into the observation, not supplied by
/// an external caller. All observed words still have to be compared with the
/// independent pure source reference by the compiler's private test. This is
/// one finite observation, not a proof or executable admission API.
pub fn model_closed_stream_fixture_elf(
    bytes: &[u8],
    fuel: u64,
    frame: ClosedStreamFixtureFrame,
) -> Result<ClosedStreamFixtureObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("closed stream fixture budget exceeded (inconclusive)");
    }
    let (init_entry, step_entry, main_entry, main_end) = fixture_entries(bytes)?;
    let mut watch = FixtureWatch::new(init_entry, step_entry, main_entry, main_end, frame)?;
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
    if watch.pending.is_some() || !watch.frame.is_some_and(|f| f.returned) || elf.exit_arg != EXIT {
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
    const MAIN: u64 = 0x500;
    const MAIN_END: u64 = MAIN + 0x61b;
    const FRAME: ClosedStreamFixtureFrame = ClosedStreamFixtureFrame {
        frame_size: 784,
        scratch_offsets: [376, 440, 544, 648],
        scratch_sizes: [64, 104, 104, 104],
        call_sites: [0x33, 0x149, 0x302, 0x4c7],
    };
    const RBP: u64 = STACK_TOP - 16;
    const SP: u64 = RBP - 848;
    fn slot(index: usize) -> u64 {
        SP + OUTGOING_BYTES + u64::from(FRAME.scratch_offsets[index])
    }
    fn test_watch() -> FixtureWatch {
        FixtureWatch::new(INIT, STEP, MAIN, MAIN_END, FRAME).unwrap()
    }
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
            ip: CALLER,
        };
        cpu.setreg(R::RSP, STACK_TOP).unwrap();
        cpu.setreg(R::RBP, 0).unwrap();
        for reg in SAVED_REGS {
            cpu.setreg(reg, 0).unwrap();
        }
        cpu
    }

    fn decoded(cpu: &mut Cpu<'_>, watch: &mut FixtureWatch, code: &[u8]) -> Result<(), String> {
        let i = Decoder::with_ip(64, code, cpu.ip, DecoderOptions::NONE).decode();
        watch.before(cpu, &i)?;
        assert_eq!(cpu.step(&i)?, None);
        watch.entered(cpu, &i)
    }

    fn prologue(cpu: &mut Cpu<'_>, watch: &mut FixtureWatch) {
        call(cpu, watch, MAIN).unwrap();
        for code in [
            &[0x55][..],
            &[0x48, 0x89, 0xe5],
            &[0x48, 0x81, 0xec, 0x50, 0x03, 0, 0],
            &[0x48, 0x89, 0x9c, 0x24, 0x30, 0x03, 0, 0],
            &[0x4c, 0x89, 0xa4, 0x24, 0x38, 0x03, 0, 0],
            &[0x4c, 0x89, 0xb4, 0x24, 0x40, 0x03, 0, 0],
            &[0x4c, 0x89, 0xbc, 0x24, 0x48, 0x03, 0, 0],
        ] {
            decoded(cpu, watch, code).unwrap();
        }
        assert_eq!(cpu.reg(R::RSP).unwrap(), SP);
        assert_eq!(cpu.reg(R::RBP).unwrap(), RBP);
    }
    fn site(cpu: &mut Cpu<'_>, index: usize) {
        cpu.ip = MAIN + u64::from(FRAME.call_sites[index]);
        cpu.setreg(R::RDI, slot(index)).unwrap();
    }

    fn call(cpu: &mut Cpu<'_>, watch: &mut FixtureWatch, target: u64) -> Result<(), String> {
        let ip = cpu.ip;
        let rel = i32::try_from(target as i64 - (ip + 5) as i64).unwrap();
        let mut code = [0xe8, 0, 0, 0, 0];
        code[1..].copy_from_slice(&rel.to_le_bytes());
        decoded(cpu, watch, &code)
    }

    fn ret(cpu: &mut Cpu<'_>, watch: &mut FixtureWatch) -> Result<(), String> {
        cpu.setreg(R::RAX, 0)?;
        decoded(cpu, watch, &[0xc3])
    }

    fn store(cpu: &mut Cpu<'_>, index: usize, words: &[u64]) {
        for (i, &word) in words.iter().enumerate() {
            cpu.setmem(slot(index) + (i * 8) as u64, 8, word).unwrap();
        }
    }

    fn init(cpu: &mut Cpu<'_>, watch: &mut FixtureWatch) {
        prologue(cpu, watch);
        site(cpu, 0);
        call(cpu, watch, INIT).unwrap();
        store(cpu, 0, &STATE);
        ret(cpu, watch).unwrap();
    }

    fn args(cpu: &mut Cpu<'_>, index: usize, state: [u64; STATE_WORDS], input: [u64; 4]) {
        let mut all = [0; STATE_WORDS + 4];
        all[..STATE_WORDS].copy_from_slice(&state);
        all[STATE_WORDS..].copy_from_slice(&input);
        site(cpu, index);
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
        let mut watch = test_watch();
        init(&mut cpu, &mut watch);
        assert_eq!(watch.initial, Some(STATE));
        let mut state = STATE;
        for index in 0..STEPS {
            let input = fixture_input(index);
            args(&mut cpu, index + 1, state, input);
            call(&mut cpu, &mut watch, STEP).unwrap();
            let mut next = state;
            next[0] += 1;
            next[7] ^= 1;
            let output = result(next, input);
            store(&mut cpu, index + 1, &output);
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
        // Observe the actual supported restoration sequence and main return.
        cpu.ip = MAIN_END - 12;
        cpu.setreg(R::RAX, EXIT).unwrap();
        for code in [
            &[0x48, 0x81, 0xc4, 0x50, 0x03, 0, 0][..],
            &[0x48, 0x89, 0xec],
            &[0x5d],
            &[0xc3],
        ] {
            decoded(&mut cpu, &mut watch, code).unwrap();
        }
        assert!(watch.frame.unwrap().returned);
    }

    #[test]
    fn stale_slot_and_noncaller_slot_are_rejected() {
        let mut cpu = fixture_cpu();
        let mut watch = test_watch();
        prologue(&mut cpu, &mut watch);
        site(&mut cpu, 0);
        store(&mut cpu, 0, &STATE); // all bytes initialized, but before call
        call(&mut cpu, &mut watch, INIT).unwrap();
        store(&mut cpu, 0, &STATE[..STATE_WORDS - 1]); // one omitted cell, despite stale bytes
        assert!(ret(&mut cpu, &mut watch).is_err());
        for pointer in [SP - 8, SP + 1, STACK_TOP - 8, slot(1), slot(0) + 8] {
            let mut cpu = fixture_cpu();
            let mut watch = test_watch();
            prologue(&mut cpu, &mut watch);
            site(&mut cpu, 0);
            cpu.setreg(R::RDI, pointer).unwrap();
            assert!(call(&mut cpu, &mut watch, INIT).is_err());
        }
        let mut cpu = fixture_cpu();
        let mut watch = test_watch();
        init(&mut cpu, &mut watch);
        args(&mut cpu, 1, STATE, fixture_input(0));
        cpu.setreg(R::RDI, SP + 8).unwrap(); // overlaps spilled argument words
        assert!(call(&mut cpu, &mut watch, STEP).is_err());
    }

    #[test]
    fn wrong_order_state_input_or_canonical_result_is_rejected() {
        let mut cpu = fixture_cpu();
        let mut watch = test_watch();
        prologue(&mut cpu, &mut watch);
        args(&mut cpu, 1, STATE, fixture_input(0));
        assert!(call(&mut cpu, &mut watch, STEP).is_err());
        for bad_index in 0..STATE_WORDS + 4 {
            let mut cpu = fixture_cpu();
            let mut watch = test_watch();
            init(&mut cpu, &mut watch);
            let mut state = STATE;
            let mut input = fixture_input(0);
            if bad_index < STATE_WORDS {
                state[bad_index] ^= 1;
            } else {
                input[bad_index - STATE_WORDS] ^= 1;
            }
            args(&mut cpu, 1, state, input);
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
            let mut watch = test_watch();
            init(&mut cpu, &mut watch);
            args(&mut cpu, 1, STATE, fixture_input(0));
            call(&mut cpu, &mut watch, STEP).unwrap();
            let mut out = result(STATE, fixture_input(0));
            out[index] = value;
            store(&mut cpu, 1, &out);
            assert!(ret(&mut cpu, &mut watch).is_err());
        }
    }

    #[test]
    fn descriptor_and_actual_frame_or_call_site_mismatch_fail_closed() {
        for bad in [
            ClosedStreamFixtureFrame {
                frame_size: 16,
                ..FRAME
            },
            ClosedStreamFixtureFrame {
                scratch_offsets: [376, 400, 544, 648],
                ..FRAME
            },
            ClosedStreamFixtureFrame {
                scratch_offsets: [376, 440, 544, 656],
                ..FRAME
            },
            ClosedStreamFixtureFrame {
                scratch_sizes: [64, 104, 104, 96],
                ..FRAME
            },
            ClosedStreamFixtureFrame {
                call_sites: [0x33, 0x33, 0x302, 0x4c7],
                ..FRAME
            },
        ] {
            assert!(FixtureWatch::new(INIT, STEP, MAIN, MAIN_END, bad).is_err());
        }
        let mut cpu = fixture_cpu();
        let mut watch = test_watch();
        call(&mut cpu, &mut watch, MAIN).unwrap();
        assert!(decoded(&mut cpu, &mut watch, &[0x53]).is_err()); // wrong saved frame register
        let mut cpu = fixture_cpu();
        let mut watch = test_watch();
        prologue(&mut cpu, &mut watch);
        site(&mut cpu, 0);
        cpu.setreg(R::RSP, SP + 8).unwrap();
        assert!(call(&mut cpu, &mut watch, INIT).is_err());
        let mut cpu = fixture_cpu();
        let mut watch = test_watch();
        prologue(&mut cpu, &mut watch);
        site(&mut cpu, 0);
        cpu.ip += 1;
        assert!(call(&mut cpu, &mut watch, INIT).is_err());
        let mut cpu = fixture_cpu();
        let mut watch = test_watch();
        prologue(&mut cpu, &mut watch);
        site(&mut cpu, 0);
        cpu.setreg(R::RBP, RBP + 8).unwrap();
        assert!(call(&mut cpu, &mut watch, INIT).is_err());
    }
}

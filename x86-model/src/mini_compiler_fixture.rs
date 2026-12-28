//! Fixed ordinary mini compiler model. Input is initial modeled SysV
//! transport, not real input/output. No new instructions or syscalls.
use super::*;
use closed_stream_fixture::{ResultSlot, bounded_fixture_symbols, stack_word};
use std::collections::BTreeSet;
const CALLS: usize = 39;
const ARG_REGS: [R; 6] = [R::RDI, R::RSI, R::RDX, R::RCX, R::R8, R::R9];
const SAVED: [R; 6] = [R::RBP, R::RBX, R::R12, R::R13, R::R14, R::R15];
const MAX_DEPTH: usize = 64;

/// Relative positions and reachable numeric ordinary MIR identities captured
/// from the exact proof-owned driver object. No arbitrary symbol names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MiniCompilerPlan {
    pub prepare_function: u16,
    pub word_function: u16,
    pub prepare_site: u32,
    pub word_site: u32,
    pub ordinary_functions: Vec<u16>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MiniCompilerObservation {
    pub elf: ElfObservation,
    pub input: [u64; 9],
    pub prepared: [u64; 8],
    pub words: Vec<[u64; 4]>,
}

fn args<const N: usize>(cpu: &Cpu<'_>) -> Result<[u64; N], String> {
    let sp = cpu.reg(R::RSP)?;
    let mut out = [0; N];
    for (i, v) in out.iter_mut().enumerate() {
        *v = if let Some(&reg) = ARG_REGS.get(i) {
            cpu.reg(reg)?
        } else {
            stack_word(
                cpu,
                sp.checked_add(8 + ((i - 6) * 8) as u64)
                    .ok_or("mini ABI argument overflow")?,
            )?
        };
    }
    Ok(out)
}
fn saved(cpu: &Cpu<'_>) -> Result<[u64; 6], String> {
    let mut out = [0; 6];
    for (v, r) in out.iter_mut().zip(SAVED) {
        *v = cpu.reg(r)?;
    }
    Ok(out)
}
fn direct(i: &Instruction, target: u64) -> bool {
    i.mnemonic() == M::Call
        && i.op0_kind() == K::NearBranch64
        && i.len() == 5
        && i.near_branch64() == target
}

// Only the mini observer arms this stack policy. Ordinary decoding remains
// unchanged. A helper may access its bounded private scratch stack and its
// actual four incoming stack arguments; the only authority into the outer
// caller's local frame is the observed hidden output pointer. Nested
// ordinary calls use their helper-local scratch (including nested sret),
// never additional driver-frame or external pointer authority.
#[derive(Clone)]
struct HelperWindow {
    caller_sp: u64,
    args_end: u64,
    output: u64,
    output_end: u64,
    written: u128,
}
pub(super) struct StackGuard {
    driver_sp: u64,
    input_end: u64,
    prepared: Option<(u64, u64)>,
    helper: Option<HelperWindow>,
    code_seen: BTreeSet<u64>,
    literal_seen: BTreeSet<u64>,
    literal_window: Option<(u64, usize)>,
}
fn inside(addr: u64, end: u64, lo: u64, hi: u64) -> bool {
    addr >= lo && end <= hi
}
fn overlaps(addr: u64, end: u64, lo: u64, hi: u64) -> bool {
    addr < hi && lo < end
}
fn bitmap(addr: u64, end: u64, lo: u64) -> u128 {
    let off = (addr - lo) as usize;
    let extent = (end - addr) as usize;
    ((1u128 << extent) - 1) << off
}
impl StackGuard {
    fn new(driver_sp: u64, initial_sp: u64) -> Result<Self, String> {
        let input_end = initial_sp
            .checked_add(24)
            .ok_or("mini input stack extent")?;
        if driver_sp.checked_add(8) != Some(initial_sp) || input_end > STACK_TOP {
            return err("mini input stack geometry differs");
        }
        Ok(Self {
            driver_sp,
            input_end,
            prepared: None,
            helper: None,
            code_seen: BTreeSet::new(),
            literal_seen: BTreeSet::new(),
            literal_window: None,
        })
    }
    // Compiler-produced inline constants may live in the immutable text
    // extent. Admit only the current decoded RIP-relative memory operand,
    // wholly inside the actual source-bound function and disjoint from
    // every decoded instruction. A later branch into a literal rejects.
    fn begin_step(
        &mut self,
        inst: (u64, u64),
        function: (u64, u64),
        literal: Option<(u64, usize)>,
    ) -> Result<(), String> {
        self.literal_window = None;
        if inst.0 >= inst.1
            || !inside(inst.0, inst.1, function.0, function.1)
            || (inst.0..inst.1).any(|a| self.literal_seen.contains(&a))
        {
            return err("mini execution overlaps literal or function extent");
        }
        self.code_seen.extend(inst.0..inst.1);
        if self.code_seen.len() > 262144 {
            return err("mini executed-byte catalog bound");
        }
        if let Some((addr, width)) = literal {
            let end = addr
                .checked_add(width as u64)
                .ok_or("mini literal extent")?;
            if !matches!(width, 1 | 2 | 4 | 8)
                || !inside(addr, end, function.0, function.1)
                || (addr..end).any(|a| self.code_seen.contains(&a))
            {
                return err(&format!(
                    "mini inline literal not separate within exact function: {addr:#x}/{width}"
                ));
            }
            self.literal_seen.extend(addr..end);
            if self.literal_seen.len() > 16384 {
                return err("mini literal-byte catalog bound");
            }
            self.literal_window = Some((addr, width));
        }
        Ok(())
    }
    pub(super) fn literal_access(&self, addr: u64, width: usize) -> Result<(), String> {
        if self.literal_window != Some((addr, width)) {
            return err(&format!(
                "mini executable data read not exact current literal: {addr:#x}/{width}"
            ));
        }
        Ok(())
    }
    fn enter_helper(&mut self, caller_sp: u64, output: u64, n: usize) -> Result<(), String> {
        let args_end = caller_sp.checked_add(32).ok_or("mini argument extent")?;
        let output_end = output
            .checked_add((8 * n) as u64)
            .ok_or("mini output extent")?;
        if self.helper.is_some()
            || !matches!(n, 4 | 8)
            || caller_sp < STACK_LOW + 8
            || caller_sp > self.driver_sp
            || args_end > output
            || output_end > self.driver_sp
            || !output.is_multiple_of(8)
            || self
                .prepared
                .is_some_and(|(lo, hi)| overlaps(output, output_end, lo, hi))
        {
            return err("mini actual hidden output window differs");
        }
        self.helper = Some(HelperWindow {
            caller_sp,
            args_end,
            output,
            output_end,
            written: 0,
        });
        Ok(())
    }
    fn leave_helper(&mut self, prepare: bool) -> Result<(), String> {
        let h = self
            .helper
            .take()
            .ok_or("mini hidden output window missing")?;
        let mask = bitmap(h.output, h.output_end, h.output);
        if h.written != mask {
            return err("mini full actual output bytes not freshly initialized");
        }
        if prepare && self.prepared.replace((h.output, h.output_end)).is_some() {
            return err("mini repeated prepared window");
        }
        Ok(())
    }
    pub(super) fn access(&self, addr: u64, len: usize, write: bool) -> Result<(), String> {
        let end = addr
            .checked_add(len as u64)
            .ok_or("mini stack access overflow")?;
        if addr < STACK_LOW || end > STACK_TOP {
            return err("mini access outside bounded stack");
        }
        if write
            && self
                .prepared
                .is_some_and(|(lo, hi)| overlaps(addr, end, lo, hi))
        {
            return err("mini attempt to write retained prepared state");
        }
        if let Some(h) = &self.helper {
            if inside(addr, end, STACK_LOW, h.caller_sp)
                || !write && inside(addr, end, h.caller_sp, h.args_end)
            {
                return Ok(());
            }
            if inside(addr, end, h.output, h.output_end) {
                if write || h.written & bitmap(addr, end, h.output) == bitmap(addr, end, h.output) {
                    return Ok(());
                }
                return err("mini read of stale uninitialized result window");
            }
            return err("mini helper access outside actual ABI scratch/input/output");
        }
        if end <= self.driver_sp || !write && end <= self.input_end {
            return Ok(());
        }
        err("mini driver write to process return/input stack")
    }
    pub(super) fn note_write(&mut self, addr: u64, len: usize) {
        if let Some(h) = &mut self.helper
            && addr
                .checked_add(len as u64)
                .is_some_and(|end| inside(addr, end, h.output, h.output_end))
        {
            h.written |= bitmap(addr, addr + len as u64, h.output);
        }
    }
}

fn prepared_valid(p: &[u64; 8], used: u64) -> bool {
    if p[6] > 7 || p[7] > 5 || (p[6] != 0 && p[7] != 0) || (p[6] == 6) != (used > 64) {
        return false;
    }
    if p[6] != 0 || p[7] != 0 {
        return p[..6].iter().all(|&x| x == 0);
    }
    (4..=32).contains(&p[4]) && p[4].is_multiple_of(2) && p[5] == 184 + p[4] * 4
}
fn word_valid(p: &[u64; 8], w: &[u64; 4], index: usize) -> bool {
    if p[6] != 0 || p[7] != 0 {
        return *w == [0, 0, p[6], p[7]];
    }
    w[1..] == [p[5], 0, 0] && (index < (p[5] / 8) as usize || w[0] == 0)
}

#[derive(Clone)]
struct Frame {
    id: u16,
    range: (u64, u64),
    entry_sp: u64,
    return_ip: u64,
    saved: [u64; 6],
}
struct Pending {
    frames: Vec<Frame>,
    prepare: bool,
    addr: u64,
}
fn verify_return(cpu: &Cpu<'_>, i: &Instruction, frame: &Frame) -> Result<(), String> {
    if i.op_count() != 0
        || cpu.reg(R::RSP)? != frame.entry_sp
        || stack_word(cpu, frame.entry_sp)? != frame.return_ip
        || saved(cpu)? != frame.saved
    {
        return err("mini ordinary exact return/callee-saved frame differs");
    }
    Ok(())
}
fn enter(
    cpu: &mut Cpu<'_>,
    id: u16,
    range: (u64, u64),
    entry_sp: u64,
    ret: u64,
    registers: [u64; 6],
) -> Result<Frame, String> {
    if cpu.ip != range.0
        || cpu.reg(R::RSP)? != entry_sp
        || stack_word(cpu, entry_sp)? != ret
        || saved(cpu)? != registers
    {
        return err("mini observed actual direct call entry differs");
    }
    // A previous invocation cannot initialize the new frame's locals.
    // The just-pushed return word and actual outgoing arguments stay intact.
    cpu.stack
        .retain(|&addr, _| !(STACK_LOW..entry_sp).contains(&addr));
    Ok(Frame {
        id,
        range,
        entry_sp,
        return_ip: ret,
        saved: registers,
    })
}
type MiniCatalog = (BTreeMap<u16, (u64, u64)>, (u64, u64));
fn catalog(bytes: &[u8], plan: &MiniCompilerPlan) -> Result<MiniCatalog, String> {
    if plan.ordinary_functions.is_empty()
        || plan.ordinary_functions.len() > 255
        || plan.prepare_function == plan.word_function
        || plan.prepare_site == plan.word_site
        || !plan.ordinary_functions.contains(&plan.prepare_function)
        || !plan.ordinary_functions.contains(&plan.word_function)
    {
        return err("mini distinct function/site catalog differs");
    }
    let ids = plan
        .ordinary_functions
        .iter()
        .copied()
        .collect::<BTreeSet<_>>();
    if ids.len() != plan.ordinary_functions.len() || ids.iter().any(|&id| id >= 256) {
        return err("mini exact ordinary closure ids differ");
    }
    let names: Vec<_> = ids.iter().map(|id| format!("rable_fn_{id}\0")).collect();
    let mut refs: Vec<_> = names.iter().map(|s| (s.as_bytes(), 0x02)).collect();
    refs.push((b"rable_main\0", 0x12));
    let ranges = bounded_fixture_symbols(bytes, &refs)?;
    let driver = *ranges.last().ok_or("mini driver absent")?;
    Ok((ids.into_iter().zip(ranges).collect(), driver))
}

/// Decode the retained image, checking exact source-derived call sites,
/// actual SysV arguments, bounded scratch and fresh result-slot writes.
/// This is finite observation, not a general external aggregate ABI.
#[doc(hidden)]
pub fn model_closed_mini_compiler_elf(
    bytes: &[u8],
    fuel: u64,
    plan: MiniCompilerPlan,
    source: [u64; 8],
    used: u64,
) -> Result<MiniCompilerObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel == 0 || fuel > 5_000_000 {
        return err("mini compiler observation profile bound");
    }
    let (locals, driver) = catalog(bytes, &plan)?;
    let prepare = locals[&plan.prepare_function];
    let word = locals[&plan.word_function];
    let image = Image::new(bytes, None)?;
    let prepare_site = driver
        .0
        .checked_add(u64::from(plan.prepare_site))
        .ok_or("mini prepare site overflow")?;
    let word_site = driver
        .0
        .checked_add(u64::from(plan.word_site))
        .ok_or("mini word site overflow")?;
    for (site, target) in [(prepare_site, prepare.0), (word_site, word.0)] {
        let inst = image.instr(site)?;
        if site.checked_add(5).is_none_or(|end| end > driver.1) || !direct(&inst, target) {
            return err("mini exact linked call site mismatch");
        }
    }
    let start = image.instr(image.entry)?;
    if !direct(&start, driver.0)
        || locals
            .values()
            .chain(std::iter::once(&driver))
            .any(|&(lo, hi)| (lo..hi).contains(&image.entry))
    {
        return err("mini model entry does not call exact ordinary driver");
    }
    let entry_return = start.next_ip();
    let transfer = image.instr(entry_return)?;
    let number = image.instr(transfer.next_ip())?;
    let syscall = image.instr(number.next_ip())?;
    if transfer.mnemonic() != M::Mov
        || transfer.op0_kind() != K::Register
        || transfer.op1_kind() != K::Register
        || transfer.op0_register() != R::RDI
        || transfer.op1_register() != R::RAX
        || number.mnemonic() != M::Mov
        || number.op0_register() != R::EAX
        || number.op1_kind() != K::Immediate32
        || number.immediate32() != 60
        || syscall.mnemonic() != M::Syscall
    {
        return err("mini fixed exit stub differs");
    }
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
    let initial_sp = STACK_TOP - 32;
    let driver_sp = initial_sp - 8;
    cpu.setreg(R::RSP, initial_sp)?;
    for reg in SAVED {
        cpu.setreg(reg, 0)?;
    }
    let mut input = [0; 9];
    input[..8].copy_from_slice(&source);
    input[8] = used;
    for (i, &v) in input.iter().enumerate() {
        if let Some(&reg) = ARG_REGS.get(i) {
            cpu.setreg(reg, v)?;
        } else {
            cpu.setmem(initial_sp + ((i - 6) * 8) as u64, 8, v)?;
        }
    }
    let mut prepared: Option<[u64; 8]> = None;
    let mut prepared_addr = None;
    let mut output_addr = None;
    let mut words = Vec::new();
    let mut pending: Option<Pending> = None;
    let mut driver_entered = false;
    let mut driver_returned = false;
    let mut returned_digest = None;
    let mut stub_step = 0usize;
    for steps in 0..fuel {
        let i = cpu.image.instr(cpu.ip)?;
        if !driver_entered && cpu.ip == driver.0 {
            if cpu.reg(R::RSP)? != driver_sp
                || args::<9>(&cpu)? != input
                || stack_word(&cpu, driver_sp)? != entry_return
                || saved(&cpu)? != [0; 6]
            {
                return err("mini driver argument or call identity mismatch");
            }
            cpu.mini_stack = Some(StackGuard::new(driver_sp, initial_sp)?);
            driver_entered = true;
        }
        if !driver_entered {
            if cpu.ip != cpu.image.entry {
                return err("mini startup escaped direct entry");
            }
            cpu.step(&i)
                .map_err(|why| format!("{why} at {:#x} ({:?})", i.ip(), i.mnemonic()))?;
            continue;
        }
        if driver_returned {
            let expected = [transfer.ip(), number.ip(), syscall.ip()]
                .get(stub_step)
                .copied()
                .ok_or("mini exit stub overrun")?;
            if i.ip() != expected {
                return err("mini exact exit stub order differs");
            }
            let exit = cpu
                .step(&i)
                .map_err(|why| format!("{why} at {:#x} ({:?})", i.ip(), i.mnemonic()))?;
            stub_step += 1;
            if let Some(exit_arg) = exit {
                let p = prepared.ok_or("mini missing prepare")?;
                if stub_step != 3 || Some(exit_arg) != returned_digest || words.len() != CALLS {
                    return err("mini actual full exit argument differs");
                }
                return Ok(MiniCompilerObservation {
                    elf: ElfObservation {
                        exit: exit_arg as u8,
                        exit_arg,
                        instructions: steps + 1,
                    },
                    input,
                    prepared: p,
                    words,
                });
            }
            continue;
        }
        let function = if let Some(active) = pending.as_ref() {
            active
                .frames
                .last()
                .ok_or("mini active ordinary frame missing")?
                .range
        } else {
            driver
        };
        let literal = if i.is_ip_rel_memory_operand() && i.mnemonic() != M::Lea {
            let addr = i.ip_rel_memory_address();
            let width = i.memory_size().size();
            let end = addr
                .checked_add(width as u64)
                .ok_or("mini literal operand extent")?;
            cpu.image
                .code
                .iter()
                .any(|segment| {
                    overlaps(
                        addr,
                        end,
                        segment.addr,
                        segment.addr.saturating_add(segment.data.len() as u64),
                    )
                })
                .then_some((addr, width))
        } else {
            None
        };
        cpu.mini_stack
            .as_mut()
            .ok_or("mini literal guard missing")?
            .begin_step((i.ip(), i.next_ip()), function, literal)?;
        if let Some(active) = pending.as_mut() {
            let f = active
                .frames
                .last()
                .ok_or("mini missing helper activation")?;
            let sp = cpu.reg(R::RSP)?;
            if !(f.range.0..f.range.1).contains(&i.ip())
                || sp > f.entry_sp
                || sp < STACK_LOW
                || i.mnemonic() == M::Syscall
                || (i.mnemonic() == M::Jmp && i.op0_kind() != K::NearBranch64)
                || i.memory_size().size() > 8
            {
                return err(&format!(
                    "mini helper escaped exact ordinary closure/stack at {:#x} {:?}, memory width {}",
                    i.ip(),
                    i.mnemonic(),
                    i.memory_size().size()
                ));
            }
            if i.mnemonic() == M::Call {
                let (&id, &range) = locals
                    .iter()
                    .find(|(_, r)| direct(&i, r.0))
                    .ok_or("mini uncatalogued nested ordinary call")?;
                if id == plan.prepare_function
                    || id == plan.word_function
                    || active.frames.len() >= MAX_DEPTH
                    || active.frames.iter().any(|f| f.id == id)
                {
                    return err("mini repeated/recursive prepare or word helper");
                }
                let registers = saved(&cpu)?;
                let expected_sp = sp.checked_sub(8).ok_or("mini nested call SP underflow")?;
                if cpu
                    .step(&i)
                    .map_err(|why| format!("{why} at {:#x} ({:?})", i.ip(), i.mnemonic()))?
                    .is_some()
                {
                    return err("mini nested call exited");
                }
                active.frames.push(enter(
                    &mut cpu,
                    id,
                    range,
                    expected_sp,
                    i.next_ip(),
                    registers,
                )?);
            } else if i.mnemonic() == M::Ret {
                let f = active.frames.pop().ok_or("mini missing return frame")?;
                verify_return(&cpu, &i, &f)?;
                if cpu
                    .step(&i)
                    .map_err(|why| format!("{why} at {:#x} ({:?})", i.ip(), i.mnemonic()))?
                    .is_some()
                    || cpu.ip != f.return_ip
                    || cpu.reg(R::RSP)? != f.entry_sp + 8
                    || saved(&cpu)? != f.saved
                {
                    return err("mini actual helper restore differs");
                }
                if active.frames.is_empty() {
                    if cpu.reg(R::RAX)? != 0 {
                        return err("mini aggregate helper return status differs");
                    }
                    let slot = cpu
                        .fixture_result
                        .take()
                        .ok_or("mini fresh result observer absent")?;
                    let result = slot.fresh_words(&cpu)?;
                    cpu.mini_stack
                        .as_mut()
                        .ok_or("mini stack guard absent")?
                        .leave_helper(active.prepare)?;
                    if active.prepare {
                        let p: [u64; 8] =
                            result.try_into().map_err(|_| "mini prepare result shape")?;
                        if !prepared_valid(&p, used) {
                            return err("mini prepared value/diagnostic differs");
                        }
                        prepared_addr = Some(active.addr);
                        prepared = Some(p);
                    } else {
                        let w: [u64; 4] =
                            result.try_into().map_err(|_| "mini word result shape")?;
                        if !word_valid(
                            &prepared.ok_or("mini word before prepare")?,
                            &w,
                            words.len(),
                        ) {
                            return err("mini output/error/inactive word differs");
                        }
                        words.push(w);
                    }
                    pending = None;
                }
            } else if cpu
                .step(&i)
                .map_err(|why| format!("{why} at {:#x} ({:?})", i.ip(), i.mnemonic()))?
                .is_some()
            {
                return err("mini helper exited process");
            }
            continue;
        }
        // Only the two exact original driver call sites may transition to
        // ordinary helpers. Other direct or indirect calls are rejected.
        if !(driver.0..driver.1).contains(&i.ip())
            || cpu.reg(R::RSP)? > driver_sp
            || i.mnemonic() == M::Syscall
            || (i.mnemonic() == M::Jmp && i.op0_kind() != K::NearBranch64)
            || i.memory_size().size() > 8
        {
            return err(&format!(
                "mini driver escaped exact closed frame at {:#x} {:?}, memory width {}",
                i.ip(),
                i.mnemonic(),
                i.memory_size().size()
            ));
        }
        if i.mnemonic() == M::Call {
            let is_prepare = if i.ip() == prepare_site {
                true
            } else if i.ip() == word_site {
                false
            } else {
                return err("mini uncatalogued driver call");
            };
            let target = if is_prepare { prepare } else { word };
            let id = if is_prepare {
                plan.prepare_function
            } else {
                plan.word_function
            };
            if !direct(&i, target.0) {
                return err("mini actual direct helper target differs");
            }
            let registers = saved(&cpu)?;
            let caller_sp = cpu.reg(R::RSP)?;
            let entry_sp = caller_sp.checked_sub(8).ok_or("mini helper SP underflow")?;
            if cpu
                .step(&i)
                .map_err(|why| format!("{why} at {:#x} ({:?})", i.ip(), i.mnemonic()))?
                .is_some()
            {
                return err("mini helper call exited");
            }
            let incoming = args::<10>(&cpu)?;
            let addr = incoming[0];
            let n = if is_prepare { 8 } else { 4 };
            let floor = caller_sp
                .checked_add(32)
                .ok_or("mini caller arguments extent")?;
            if addr < floor
                || addr
                    .checked_add((n * 8) as u64)
                    .is_none_or(|end| end > driver_sp)
                || !addr.is_multiple_of(8)
            {
                return err("mini hidden pointer outside exact caller frame");
            }
            if is_prepare {
                if prepared.is_some() || !words.is_empty() || incoming[1..] != input {
                    return err("mini prepare must run once on exact runtime input");
                }
            } else {
                let p = prepared.ok_or("mini word before prepare")?;
                if words.len() >= CALLS || incoming[1..9] != p || incoming[9] != words.len() as u64
                {
                    return err("mini word prepared args/index differ");
                }
                if output_addr.is_some_and(|v| v != addr) {
                    return err("mini reused exact word output window differs");
                }
                output_addr = Some(addr);
                let old = prepared_addr.ok_or("mini retained prepare slot missing")?;
                for (j, &v) in p.iter().enumerate() {
                    if stack_word(&cpu, old + 8 * j as u64)? != v {
                        return err("mini prepared slot changed");
                    }
                }
            }
            let frame = enter(&mut cpu, id, target, entry_sp, i.next_ip(), registers)?;
            cpu.mini_stack
                .as_mut()
                .ok_or("mini guard absent")?
                .enter_helper(caller_sp, addr, n)?;
            cpu.fixture_result = Some(ResultSlot::new_repeated(addr, n, floor)?);
            pending = Some(Pending {
                frames: vec![frame],
                prepare: is_prepare,
                addr,
            });
        } else if i.mnemonic() == M::Ret {
            let p = prepared.ok_or("mini driver return without prepare")?;
            let old = prepared_addr.ok_or("mini retained prepare slot absent")?;
            for (j, &v) in p.iter().enumerate() {
                if stack_word(&cpu, old + 8 * j as u64)? != v {
                    return err("mini retained prepared changed before exit");
                }
            }
            let expected = words.iter().fold(0u64, |acc, w: &[u64; 4]| acc ^ w[0]);
            if i.op_count() != 0
                || cpu.reg(R::RSP)? != driver_sp
                || stack_word(&cpu, driver_sp)? != entry_return
                || saved(&cpu)? != [0; 6]
                || words.len() != CALLS
                || cpu.reg(R::RAX)? != expected
                || cpu.fixture_result.is_some()
            {
                return err("mini driver full digest/return frame differs");
            }
            if cpu
                .step(&i)
                .map_err(|why| format!("{why} at {:#x} ({:?})", i.ip(), i.mnemonic()))?
                .is_some()
                || cpu.ip != entry_return
                || cpu.reg(R::RSP)? != initial_sp
                || saved(&cpu)? != [0; 6]
            {
                return err("mini driver actual return differs");
            }
            cpu.mini_stack = None;
            driver_returned = true;
            returned_digest = Some(expected);
        } else if cpu
            .step(&i)
            .map_err(|why| format!("{why} at {:#x} ({:?})", i.ip(), i.mnemonic()))?
            .is_some()
        {
            return err("mini driver exited before exact digest return");
        }
    }
    err("mini compiler x86 fuel exhausted (inconclusive)")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_inline_literal_must_be_disjoint_and_current() {
        let initial = STACK_TOP - 32;
        let mut g = StackGuard::new(initial - 8, initial).unwrap();
        let f = (0x1000, 0x1100);
        g.begin_step((0x1000, 0x1007), f, Some((0x1080, 8)))
            .unwrap();
        assert!(g.literal_access(0x1080, 8).is_ok());
        assert!(g.literal_access(0x1081, 1).is_err());
        assert!(g.begin_step((0x1080, 0x1081), f, None).is_err());
        g.begin_step((0x1007, 0x1008), f, None).unwrap();
        assert!(g.literal_access(0x1080, 8).is_err());
        assert!(
            g.begin_step((0x1008, 0x1009), f, Some((0x1000, 8)))
                .is_err()
        );
        assert!(
            g.begin_step((0x1009, 0x100a), f, Some((0x10fc, 8)))
                .is_err()
        );
    }
    #[test]
    fn exact_fresh_caller_window_and_read_only_retained_preparation() {
        let initial = STACK_TOP - 32;
        let driver = initial - 8;
        let mut g = StackGuard::new(driver, initial).unwrap();
        assert!(g.access(initial + 16, 8, false).is_ok());
        assert!(g.access(initial + 16, 8, true).is_err());
        let sp = driver - 256;
        let out = sp + 64;
        assert!(g.enter_helper(sp, sp + 24, 8).is_err());
        g.enter_helper(sp, out, 8).unwrap();
        assert!(g.access(sp, 8, false).is_ok());
        assert!(g.access(sp, 8, true).is_err());
        assert!(g.access(sp - 16, 8, true).is_ok());
        assert!(g.access(out, 8, false).is_err());
        assert!(g.access(out + 64, 8, false).is_err());
        assert!(g.access(out + 64, 8, true).is_err());
        assert!(g.access(0x400000, 8, false).is_err());
        for i in 0..8 {
            assert!(g.access(out + 8 * i, 8, true).is_ok());
            g.note_write(out + 8 * i, 8);
        }
        assert!(g.access(out, 8, false).is_ok());
        g.leave_helper(true).unwrap();
        assert!(g.access(out, 8, false).is_ok());
        assert!(g.access(out, 8, true).is_err()); // same-value store prohibited
        assert!(g.enter_helper(sp, out + 32, 4).is_err());
        let output = out + 64;
        g.enter_helper(sp, output, 4).unwrap();
        assert!(g.access(out, 8, false).is_err()); // flattened args, no retained pointer
        assert!(g.access(output, 8, false).is_err());
        assert!(g.leave_helper(false).is_err()); // prior bytes never fresh
        g.enter_helper(sp, output, 4).unwrap();
        for i in 0..4 {
            g.note_write(output + 8 * i, 8);
        }
        g.leave_helper(false).unwrap();
        g.enter_helper(sp, output, 4).unwrap();
        assert!(g.access(output, 8, false).is_err()); // exact reuse re-arms bitmap
    }
    #[test]
    fn exact_prepared_metadata_errors_and_inactive_words() {
        let p = [1, 2, 3, 4, 4, 200, 0, 0];
        assert!(prepared_valid(&p, 64));
        assert!(!prepared_valid(&p, 65));
        let mut bad = p;
        bad[4] = 5;
        bad[5] = 204;
        assert!(!prepared_valid(&bad, 8));
        let mut bad = p;
        bad[5] = 208;
        assert!(!prepared_valid(&bad, 8));
        assert!(word_valid(&p, &[99, 200, 0, 0], 24));
        assert!(word_valid(&p, &[0, 200, 0, 0], 25));
        assert!(!word_valid(&p, &[99, 200, 0, 0], 25));
        assert!(!word_valid(&p, &[0, 200, 0, 1], 25));
        let p = [0, 0, 0, 0, 0, 0, 6, 0];
        assert!(prepared_valid(&p, 65));
        assert!(!prepared_valid(&p, 64));
        assert!(word_valid(&p, &[0, 0, 6, 0], 0));
        assert!(!word_valid(&p, &[0, 0, 0, 0], 0));
        let mut bad = p;
        bad[0] = 1;
        assert!(!prepared_valid(&bad, 65));
        let mut bad = p;
        bad[7] = 1;
        assert!(!prepared_valid(&bad, 65));
    }
    #[test]
    fn exact_numeric_closure_denies_duplicate_missing_and_oversized_ids() {
        let mut p = MiniCompilerPlan {
            prepare_function: 1,
            word_function: 2,
            prepare_site: 5,
            word_site: 10,
            ordinary_functions: vec![1, 2, 2],
        };
        assert!(catalog(&[], &p).unwrap_err().contains("ids differ"));
        p.ordinary_functions = vec![1, 3];
        assert!(catalog(&[], &p).unwrap_err().contains("function/site"));
        p.ordinary_functions = vec![1, 2, 256];
        assert!(catalog(&[], &p).unwrap_err().contains("ids differ"));
    }
}

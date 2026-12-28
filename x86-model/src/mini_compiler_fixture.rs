//! Fixed ordinary mini compiler model. Input is initial modeled SysV
//! transport, not real input/output. No new instructions or syscalls.
use super::*;
use closed_stream_fixture::{ResultSlot, fixed_fixture_symbols, stack_word};

const CALLS: usize = 39;
const ARG_REGS: [R; 6] = [R::RDI, R::RSI, R::RDX, R::RCX, R::R8, R::R9];
const SAVED: [R; 6] = [R::RBP, R::RBX, R::R12, R::R13, R::R14, R::R15];

/// Relative positions captured from the actual compiler-owned driver
/// object. Function names derive only from bounded numeric MIR identities.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MiniCompilerPlan {
    pub prepare_function: u16,
    pub word_function: u16,
    pub prepare_site: u32,
    pub word_site: u32,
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

struct Pending {
    start_sp: u64,
    return_ip: u64,
    saved: [u64; 6],
    prepare: bool,
    addr: u64,
    entered: bool,
}

/// Decode the retained image, checking exact source-derived call sites,
/// actual arguments, and fresh result-slot writes. This is a finite
/// observation, not an admission token or general external aggregate ABI.
#[doc(hidden)]
pub fn model_closed_mini_compiler_elf(
    bytes: &[u8],
    fuel: u64,
    plan: MiniCompilerPlan,
    source: [u64; 8],
    used: u64,
) -> Result<MiniCompilerObservation, String> {
    if bytes.len() > 16 * 1024 * 1024
        || fuel > 5_000_000
        || plan.prepare_function >= 256
        || plan.word_function >= 256
        || plan.prepare_function == plan.word_function
        || plan.prepare_site == plan.word_site
    {
        return err("mini compiler observation profile bound");
    }
    let prepare_name = format!("rable_fn_{}\0", plan.prepare_function);
    let word_name = format!("rable_fn_{}\0", plan.word_function);
    let [prepare, word, driver] = fixed_fixture_symbols(
        bytes,
        [
            (prepare_name.as_bytes(), 0x02),
            (word_name.as_bytes(), 0x02),
            (b"rable_main\0", 0x12),
        ],
    )?;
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
        if site.checked_add(5).is_none_or(|end| end > driver.1)
            || inst.mnemonic() != M::Call
            || inst.len() != 5
            || Cpu::target(&inst)? != target
        {
            return err("mini exact linked call site mismatch");
        }
    }
    // Existing linker entry calls rable_main directly. No host register or
    // stack content participates: nine immutable source input words only.
    let start = image.instr(image.entry)?;
    if start.mnemonic() != M::Call || Cpu::target(&start)? != driver.0 {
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
    let exit_ip = syscall.ip();
    let mut cpu = Cpu {
        r: [Reg::default(); 16],
        stack: BTreeMap::new(),
        file_fold_window: None,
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
    let mut words = Vec::new();
    let mut pending: Option<Pending> = None;
    let mut driver_entered = false;
    let mut driver_returned = false;
    let driver_sp = initial_sp - 8;
    for steps in 0..fuel {
        let i = cpu.image.instr(cpu.ip)?;
        if cpu.ip == driver.0 {
            if driver_entered
                || cpu.reg(R::RSP)? != driver_sp
                || args::<9>(&cpu)? != input
                || stack_word(&cpu, driver_sp)? != entry_return
            {
                return err("mini driver argument or call identity mismatch");
            }
            driver_entered = true;
        }
        // Only a decoded call from the two exact driver offsets may enter
        // either observed helper. Their internal ordinary callees remain
        // ordinary decoded machine execution under existing stack bounds.
        if cpu.ip == prepare.0 || cpu.ip == word.0 {
            let active = pending
                .as_mut()
                .ok_or("mini helper entry without exact caller observation")?;
            if active.entered
                || active.start_sp != cpu.reg(R::RSP)?
                || active.prepare != (cpu.ip == prepare.0)
            {
                return err("mini helper entry is not exact fresh call");
            }
            active.entered = true;
        }
        let call_kind = if cpu.ip == prepare_site {
            Some(true)
        } else if cpu.ip == word_site {
            Some(false)
        } else {
            None
        };
        let call_saved = if call_kind.is_some() {
            Some(saved(&cpu)?)
        } else {
            None
        };
        let was_ip = cpu.ip;
        let exit = cpu
            .step(&i)
            .map_err(|why| format!("{why} at {:#x} ({:?})", i.ip(), i.mnemonic()))?;
        if let Some(is_prepare) = call_kind {
            if !driver_entered
                || driver_returned
                || pending.is_some()
                || cpu.ip != if is_prepare { prepare.0 } else { word.0 }
            {
                return err("mini exact helper call boundary mismatch");
            }
            let incoming = args::<10>(&cpu)?;
            let sp = cpu.reg(R::RSP)?;
            let addr = incoming[0];
            let n = if is_prepare { 8 } else { 4 };
            let floor = sp.checked_add(8 + 32).ok_or("mini call frame overflow")?;
            if addr < floor
                || addr.checked_add(n * 8).is_none_or(|end| end > driver_sp)
                || !addr.is_multiple_of(8)
                || stack_word(&cpu, sp)? != i.next_ip()
            {
                return err("mini aggregate result pointer outside exact caller frame");
            }
            if is_prepare {
                if prepared.is_some() || !words.is_empty() || incoming[1..] != input {
                    return err("mini prepare must run once on exact runtime input");
                }
            } else {
                let p = prepared.ok_or("mini word call before prepare")?;
                if words.len() >= CALLS || incoming[1..9] != p || incoming[9] != words.len() as u64
                {
                    return err("mini word call prepared argument or index mismatch");
                }
                let old = prepared_addr.ok_or("missing mini prepared slot")?;
                if addr < old + 64 && old < addr + 32 {
                    return err("mini word result overlaps retained prepared slot");
                }
                for (j, &v) in p.iter().enumerate() {
                    if stack_word(&cpu, old + 8 * j as u64)? != v {
                        return err("mini prepared slot changed before output access");
                    }
                }
            }
            cpu.fixture_result = Some(ResultSlot::new_repeated(addr, n as usize, floor)?);
            pending = Some(Pending {
                start_sp: sp,
                return_ip: i.next_ip(),
                saved: call_saved.expect("known call"),
                prepare: is_prepare,
                addr,
                entered: false,
            });
            // Consume the first helper instruction on the next loop without
            // treating its legitimate entry as an unobserved call.
            let first = cpu.image.instr(cpu.ip)?;
            if first.mnemonic() == M::Ret || first.mnemonic() == M::Syscall {
                return err("mini helper missing actual body");
            }
            // The main loop handles the helper's first instruction below
            // through a separate entry flag (no skipped instructions).
        } else if let Some(active) = pending.as_ref() {
            if cpu.ip == active.return_ip {
                if !active.entered
                    || i.mnemonic() != M::Ret
                    || cpu.reg(R::RSP)? != active.start_sp + 8
                    || cpu.reg(R::RAX)? != 0
                    || saved(&cpu)? != active.saved
                {
                    return err("mini aggregate result return ABI mismatch");
                }
                let slot = cpu
                    .fixture_result
                    .take()
                    .ok_or("missing mini result write observer")?;
                let result = slot.fresh_words(&cpu)?;
                if active.prepare {
                    let p: [u64; 8] = result.try_into().map_err(|_| "mini prepare result shape")?;
                    if p[6] > 7 || p[7] > 5 || (p[6] != 0 && p[7] != 0) {
                        return err("mini prepared diagnostic not canonical");
                    }
                    prepared_addr = Some(active.addr);
                    prepared = Some(p);
                } else {
                    let w: [u64; 4] = result.try_into().map_err(|_| "mini output result shape")?;
                    if w[2] > 7 || w[3] > 6 || (w[2] != 0 && w[3] != 0) {
                        return err("mini output diagnostic not canonical");
                    }
                    words.push(w);
                }
                pending = None;
            }
        }
        if was_ip >= driver.0 && was_ip < driver.1 && i.mnemonic() == M::Ret {
            if pending.is_some()
                || cpu.ip != entry_return
                || cpu.reg(R::RSP)? != initial_sp
                || saved(&cpu)? != [0; 6]
                || words.len() != CALLS
            {
                return err("mini driver return boundary mismatch");
            }
            driver_returned = true;
        }
        if let Some(exit_arg) = exit {
            if was_ip != exit_ip || !driver_returned || pending.is_some() || words.len() != CALLS {
                return err("mini model exited before exact prepare/output schedule");
            }
            let p = prepared.ok_or("mini model missing prepare")?;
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
    }
    err("mini compiler x86 fuel exhausted (inconclusive)")
}

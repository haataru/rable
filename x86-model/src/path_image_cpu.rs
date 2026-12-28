//! Private exact linked path compiler CPU observer. All kernel replies
//! remain synthetic and bounded; no host filesystem/executable launch.
use super::path_image_catalog::{
    PathImageMachineCatalog, PathImageMachineOrigin as Origin, PathImageMachinePlan,
    authenticate_path_image_machine_catalog,
};
use super::path_image_cpu_driver::{
    Callback, DriverWatch, PathImageAllocationObservation, PathImageBufferRole,
    PathImageDriverObservation,
};
use super::path_image_cpu_runtime::{ActiveRuntime, RawResult, RuntimeKind, dispatch};
use super::path_image_transport::{
    PathImageTransportLedger, PathImageTransportObservation, PathImageTransportPolicy,
};
use super::{
    Cpu, Instruction, K, M, R, STACK_LOW, STACK_TOP, byte_memory,
    closed_stream_fixture::stack_word, err, path_pair_start::capture_path_pair_start,
};
use iced_x86::{InstructionInfoFactory, OpAccess};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImageMachineObservation {
    pub transport: PathImageTransportObservation,
    pub allocations: Vec<PathImageAllocationObservation>,
    pub releases: Vec<PathImageBufferRole>,
    pub live_buffers: Vec<PathImageAllocationObservation>,
    pub exit_arg: Option<u64>,
    pub instructions: u64,
    pub runtime_calls: usize,
    pub ordinary_calls: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Boundary {
    Startup,
    Driver,
    Internal,
    Runtime,
    Ordinary,
}
#[derive(Clone, Debug)]
struct Frame {
    name: String,
    origin: Origin,
    entry_sp: u64,
    return_to: Option<u64>,
    boundary: Boundary,
    saved: [(u64, u64); 6],
}
fn callee_saved(cpu: &Cpu<'_>) -> Result<[(u64, u64); 6], String> {
    let mut snapshot = [(0, 0); 6];
    for (dst, r) in snapshot
        .iter_mut()
        .zip([R::RBX, R::RBP, R::R12, R::R13, R::R14, R::R15])
    {
        let reg = cpu.r[super::gpr(r)?.0];
        *dst = (reg.known, reg.value & reg.known);
    }
    Ok(snapshot)
}
fn range_contains(range: (u64, u64), lo: u64, hi: u64) -> bool {
    range.0 <= lo && hi <= range.1
}
fn overlaps(range: (u64, u64), lo: u64, hi: u64) -> bool {
    lo < range.1 && range.0 < hi
}
fn actual_range<'a>(
    catalog: &'a PathImageMachineCatalog,
    frame: &Frame,
    pc: u64,
) -> Result<&'a super::path_image_catalog::PathImageMachineRange, String> {
    let range = catalog
        .plan()
        .functions
        .iter()
        .find(|r| r.name == frame.name && r.origin == frame.origin)
        .ok_or("current decoded frame not in exact symbol catalog")?;
    if !(range.start <= pc && pc < range.end) || !catalog.contains_instruction(pc) {
        return err("actual PC outside authenticated reachable instruction");
    }
    Ok(range)
}
fn protected_returns(frames: &[Frame], lo: u64, hi: u64) -> bool {
    frames
        .iter()
        .filter(|f| f.return_to.is_some())
        .any(|f| overlaps((f.entry_sp, f.entry_sp + 8), lo, hi))
}
/// Guard every explicit decoded stack/memory operand. Runtime's mapped
/// access log separately authenticates live initialized bytes and writes;
/// no driver/ordinary access to mutable mapped/static memory is enabled.
fn guard_operands(
    cpu: &Cpu<'_>,
    i: &Instruction,
    frames: &[Frame],
    runtime: Option<&ActiveRuntime>,
    callback: Option<(&Callback, u64)>,
    handoff_sp: u64,
    decoder: (&PathImageMachineCatalog, &mut InstructionInfoFactory),
) -> Result<(), String> {
    let (catalog, info_factory) = decoder;
    let info = info_factory.info(i);
    for k in 0..i.op_count() {
        if i.op_kind(k) != K::Memory || i.mnemonic() == M::Lea {
            continue;
        }
        let access = info.op_access(k);
        if matches!(access, OpAccess::None | OpAccess::NoMemAccess) {
            continue;
        }
        let write = matches!(
            access,
            OpAccess::Write | OpAccess::CondWrite | OpAccess::ReadWrite | OpAccess::ReadCondWrite
        );
        let width = i.memory_size().size();
        if width == 0 {
            return err("unspecified actual memory operand extent");
        }
        let lo = cpu.addr(i)?;
        let hi = lo
            .checked_add(width as u64)
            .ok_or("actual memory operand wraps")?;
        if lo < STACK_TOP && STACK_LOW < hi {
            if lo < STACK_LOW || hi > STACK_TOP || protected_returns(frames, lo, hi) {
                return err("explicit memory operand aliases live return address or escapes stack");
            }
            let floor = cpu
                .reg(R::RSP)?
                .checked_sub(128)
                .ok_or("stack red zone underflow")?
                .max(STACK_LOW);
            if lo < floor {
                return err("actual stack operand below live red zone");
            }
            let allowed = if let Some(active) = runtime {
                hi <= active.entry_sp
            } else if let Some((call, entry)) = callback {
                hi <= entry
                    || range_contains(call.output, lo, hi)
                    || (!write && range_contains(call.outgoing, lo, hi))
            } else if frames.last().is_some_and(|f| f.origin == Origin::Driver) {
                hi <= handoff_sp
                    || (!write && range_contains((handoff_sp + 8, handoff_sp + 88), lo, hi))
            } else {
                false
            };
            if !allowed {
                return err("actual stack operand outside active caller/callee ownership window");
            }
        } else if runtime.is_none() {
            // In a pure callback, the only non-stack operands are compiler
            // literals. Never admit writable Buffer state/mappings, arbitrary
            // image bytes, instruction immediates or another function's data.
            let f = frames.last().ok_or("empty path frame")?;
            let r = actual_range(catalog, f, i.ip())?;
            if write
                || f.origin != Origin::Ordinary
                || !i.is_ip_rel_memory_operand()
                || !matches!(width, 1 | 2 | 4 | 8 | 16)
                || !range_contains((r.start, r.end), lo, hi)
            {
                return err("non-stack operand outside private ordinary inline literal");
            }
            // x86 instructions are at most 15 bytes. Reject overlapping
            // reachable code even when its first byte precedes the literal.
            for pc in lo.saturating_sub(14)..hi {
                if catalog.contains_instruction(pc) && cpu.image.instr(pc)?.next_ip() > lo {
                    return err("ordinary inline literal overlaps reachable instruction");
                }
            }
        }
    }
    // Implicit stack mutations through push/pop must not cross the
    // current function's actual return word; call/return are checked
    // against exact catalog entries separately.
    if i.mnemonic() == M::Pop
        && cpu.reg(R::RSP)? >= frames.last().ok_or("empty path call stack")?.entry_sp
    {
        return err("pop would consume a live call return word");
    }
    Ok(())
}
fn result(
    observed: PathImageDriverObservation,
    exit: Option<u64>,
    instructions: u64,
    runtime_calls: usize,
    ordinary_calls: usize,
) -> PathImageMachineObservation {
    PathImageMachineObservation {
        transport: observed.transport,
        allocations: observed.allocations,
        releases: observed.releases,
        live_buffers: observed.live_buffers,
        exit_arg: exit,
        instructions,
        runtime_calls,
        ordinary_calls,
    }
}

/// Exact retained same-image private model only; the builder must still
/// compare all admitted schedules to the verified original source and
/// retain exact link identity. No execution of generated host images.
#[doc(hidden)]
pub fn model_closed_path_image_elf(
    bytes: &[u8],
    fuel: u64,
    plan: &PathImageMachinePlan,
    policy: PathImageTransportPolicy<'_>,
) -> Result<PathImageMachineObservation, String> {
    if bytes.len() > 1024 * 1024 || fuel > 5_000_000 {
        return err("private path compiler CPU budget exceeded (inconclusive)");
    }
    let catalog = authenticate_path_image_machine_catalog(bytes, plan)?;
    let memory = byte_memory::Memory::new_path_image_fixture()?;
    let (mut cpu, start) = capture_path_pair_start(
        bytes,
        fuel.min(4096),
        policy.argc,
        policy.input,
        policy.output,
        Some(memory),
    )?;
    let start_steps = start.instructions;
    let ledger = PathImageTransportLedger::new(policy, start)?;
    let state = plan.buffer_state.start;
    let mut watch = DriverWatch::new(policy, ledger, state);
    let handoff_sp = cpu.reg(R::RSP)?;
    let return_to = stack_word(&cpu, handoff_sp)?;
    let entry = plan
        .functions
        .iter()
        .find(|r| r.name == "rable_path_pair_handoff" && r.origin == Origin::Driver)
        .ok_or("exact driver symbol absent")?;
    if cpu.ip != entry.start
        || !catalog.contains_instruction(cpu.ip)
        || !plan
            .import_calls
            .iter()
            .any(|c| c.caller == "_start" && c.callee == entry.name && c.return_to == return_to)
    {
        return err("actual startup continuation does not match authenticated link handoff");
    }
    let mut frames = vec![
        Frame {
            name: "_start".into(),
            origin: Origin::Startup,
            entry_sp: handoff_sp + 8,
            return_to: None,
            boundary: Boundary::Startup,
            saved: callee_saved(&cpu)?,
        },
        Frame {
            name: entry.name.clone(),
            origin: Origin::Driver,
            entry_sp: handoff_sp,
            return_to: Some(return_to),
            boundary: Boundary::Driver,
            saved: callee_saved(&cpu)?,
        },
    ];
    let mut runtime: Option<(String, ActiveRuntime)> = None;
    let mut callback: Option<(Callback, u64)> = None;
    let mut driver_result = None;
    let mut runtime_calls = 0usize;
    let mut ordinary_calls = 0usize;
    let mut info_factory = InstructionInfoFactory::new();
    for step in start_steps..fuel {
        let frame = frames.last().ok_or("empty decoded path call stack")?;
        let range = actual_range(&catalog, frame, cpu.ip)?;
        let i = cpu.image.instr(cpu.ip)?;
        let pc = i.ip();
        if i.mnemonic() == M::Syscall {
            let number = cpu.reg(R::RAX)?;
            if frame.boundary == Boundary::Startup {
                let exit = cpu.reg(R::RDI)?;
                if pc != plan.exit_pc
                    || number != 60
                    || frames.len() != 1
                    || driver_result != Some(exit)
                    || runtime.is_some()
                    || callback.is_some()
                {
                    return err("unexpected path startup exit");
                }
                let observed = watch.finish(&cpu, Some(exit))?;
                return Ok(result(
                    observed,
                    Some(exit),
                    step + 1,
                    runtime_calls,
                    ordinary_calls,
                ));
            }
            let (export, active) = runtime
                .as_mut()
                .ok_or("syscall outside actual runtime activation")?;
            if frame.origin != Origin::Runtime || !catalog.runtime_site_allows(pc, export, number) {
                return err("unbound actual path runtime syscall site");
            }
            if matches!(number, 332 | 138) {
                let (out, len) = if number == 332 {
                    (cpu.reg(R::R8)?, 256)
                } else {
                    (cpu.reg(R::RSI)?, 120)
                };
                if protected_returns(
                    &frames,
                    out,
                    out.checked_add(len).ok_or("metadata extent overflow")?,
                ) {
                    return err("metadata output aliases live return word");
                }
            }
            match dispatch(&mut cpu, &mut watch.ledger, active, i.next_ip(), state)? {
                RawResult::Continue => continue,
                RawResult::Missing(_stage) => {
                    let observed = watch.finish(&cpu, None)?;
                    return Ok(result(
                        observed,
                        None,
                        step + 1,
                        runtime_calls,
                        ordinary_calls,
                    ));
                }
            }
        }
        guard_operands(
            &cpu,
            &i,
            &frames,
            runtime.as_ref().map(|(_, a)| a),
            callback.as_ref().map(|(c, sp)| (c, *sp)),
            handoff_sp,
            (&catalog, &mut info_factory),
        )
        .map_err(|why| format!("{} at {pc:#x} ({:?}): {why}", frame.name, i.code()))?;
        if i.mnemonic() == M::Call {
            let call = catalog
                .direct_calls()
                .iter()
                .find(|c| c.instruction == pc && c.caller == frame.name)
                .ok_or("actual path call outside authenticated catalog")?;
            let target = plan
                .functions
                .iter()
                .find(|r| r.name == call.callee)
                .ok_or("actual call target absent")?;
            if Cpu::target(&i)? != target.start || i.next_ip() != call.return_to {
                return err("actual call relocation/return differs");
            }
            let caller_sp = cpu.reg(R::RSP)?;
            let entry_sp = caller_sp
                .checked_sub(8)
                .ok_or("actual call stack underflow")?;
            if caller_sp > frame.entry_sp || entry_sp < STACK_LOW || frames.len() >= 1024 {
                return err("private path call frame/budget differs");
            }
            let boundary = if target.origin == frame.origin {
                Boundary::Internal
            } else {
                match (frame.origin, target.origin) {
                    (Origin::Driver, Origin::Runtime) => {
                        if runtime.is_some() || callback.is_some() {
                            return err("nested cross-role runtime activation");
                        }
                        let kind = RuntimeKind::from_name(&target.name)?;
                        let active = watch.enter_runtime(&mut cpu, kind, entry_sp)?;
                        runtime = Some((target.name.clone(), active));
                        runtime_calls += 1;
                        if runtime_calls > 4096 {
                            return err("private path runtime call budget exceeded");
                        }
                        Boundary::Runtime
                    }
                    (Origin::Driver, Origin::Ordinary) => {
                        if runtime.is_some() || callback.is_some() {
                            return err("nested cross-role ordinary activation");
                        }
                        let prepare = match target.name.as_str() {
                            "rable_mini_path_prepare" => true,
                            "rable_mini_path_word_at" => false,
                            _ => return err("unrecognized private ordinary entry"),
                        };
                        let call =
                            watch.enter_callback(&mut cpu, prepare, caller_sp, handoff_sp)?;
                        callback = Some((call, entry_sp));
                        ordinary_calls += 1;
                        if ordinary_calls > 40 {
                            return err("extra private ordinary call");
                        }
                        Boundary::Ordinary
                    }
                    _ => return err("unexpected actual cross-role path call"),
                }
            };
            if cpu.step(&i)?.is_some()
                || cpu.ip != target.start
                || cpu.reg(R::RSP)? != entry_sp
                || stack_word(&cpu, entry_sp)? != call.return_to
            {
                return err("decoded path call failed actual ABI stack handoff");
            }
            frames.push(Frame {
                name: target.name.clone(),
                origin: target.origin,
                entry_sp,
                return_to: Some(call.return_to),
                boundary,
                saved: callee_saved(&cpu)?,
            });
        } else if i.mnemonic() == M::Ret {
            let ret = frame
                .return_to
                .ok_or("unexpected startup return instruction")?;
            if cpu.reg(R::RSP)? != frame.entry_sp || stack_word(&cpu, frame.entry_sp)? != ret {
                return err("decoded path return word/stack differs");
            }
            if callee_saved(&cpu)? != frame.saved {
                return Err(format!(
                    "{} did not preserve callee-saved register bits",
                    frame.name
                ));
            }
            let boundary = frame.boundary;
            let sp = frame.entry_sp;
            if cpu.step(&i)?.is_some() || cpu.ip != ret || cpu.reg(R::RSP)? != sp + 8 {
                return err("decoded path return did not restore caller");
            }
            frames.pop();
            match boundary {
                Boundary::Runtime => {
                    let (_, active) = runtime
                        .take()
                        .ok_or("runtime return without active helper")?;
                    watch.leave_runtime(&mut cpu, active)?;
                }
                Boundary::Ordinary => {
                    let (call, _) = callback
                        .take()
                        .ok_or("ordinary return without active helper")?;
                    watch.leave_callback(&mut cpu, call)?;
                }
                Boundary::Driver => {
                    if runtime.is_some() || callback.is_some() {
                        return err("driver returned with pending helper");
                    }
                    driver_result = Some(cpu.reg(R::RAX)?);
                }
                Boundary::Internal => {}
                Boundary::Startup => return err("unexpected startup frame return"),
            }
        } else {
            let tail = catalog
                .tail_transfers()
                .iter()
                .find(|t| t.instruction == pc && t.caller == frame.name);
            if cpu
                .step(&i)
                .map_err(|why| format!("{} at {pc:#x} ({:?}): {why}", frame.name, i.code()))?
                .is_some()
            {
                return err("unexpected decoded path exit");
            }
            if let Some(t) = tail {
                let target = plan
                    .functions
                    .iter()
                    .find(|r| r.name == t.callee)
                    .ok_or("tail target absent")?;
                if cpu.ip != target.start
                    || target.origin != frame.origin
                    || cpu.reg(R::RSP)? != frame.entry_sp
                {
                    return err("actual tail transfer/stack differs");
                }
                frames.last_mut().unwrap().name = target.name.clone();
            } else if !(range.start <= cpu.ip && cpu.ip < range.end) {
                return err("decoded path flow escaped exact function");
            }
        }
        let current = frames.last().ok_or("decoded frame stack empty")?;
        if current.origin != Origin::Startup
            && !(STACK_LOW..=current.entry_sp).contains(&cpu.reg(R::RSP)?)
        {
            return err("decoded path stack escaped active frame");
        }
    }
    err("private path compiler CPU fuel exhausted (inconclusive)")
}

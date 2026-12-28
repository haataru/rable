//! Exact private driver's source-level call/owner chronology, observed at
//! actual decoded external call boundaries, not a second implementation
//! of the compiler or host execution.
use super::path_image_cpu_runtime::{ActiveRuntime, BufferTable, RuntimeKind, runtime_return};
use super::path_image_transport::{
    PathImagePrepared, PathImageTransportLedger, PathImageTransportObservation,
    PathImageTransportPolicy, PathImageTransportStop, PathImageWordRecord,
};
use super::{
    Cpu, R,
    closed_stream_fixture::{ResultSlot, stack_word},
    err,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PathImageBufferRole {
    InputPath,
    OutputPath,
    Main,
    Probe,
    Image,
}
use PathImageBufferRole::*;
const ROLES: [PathImageBufferRole; 5] = [InputPath, OutputPath, Main, Probe, Image];
fn capacity(role: PathImageBufferRole) -> u64 {
    match role {
        InputPath | OutputPath => 32,
        Main => 64,
        Probe => 1,
        Image => 312,
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImageAllocationObservation {
    pub role: PathImageBufferRole,
    pub token: u64,
    pub base: u64,
    pub capacity: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PathImageDriverObservation {
    pub transport: PathImageTransportObservation,
    pub allocations: Vec<PathImageAllocationObservation>,
    pub releases: Vec<PathImageBufferRole>,
    pub live_buffers: Vec<PathImageAllocationObservation>,
}
pub(super) struct DriverWatch<'a> {
    policy: PathImageTransportPolicy<'a>,
    pub ledger: PathImageTransportLedger<'a>,
    pub state: u64,
    allocations: Vec<PathImageAllocationObservation>,
    releases: Vec<PathImageBufferRole>,
    input_valid: bool,
    output_valid: bool,
    pair: bool,
    main_len: bool,
    image_len: bool,
    read_index: usize,
    prepared: Option<PathImagePrepared>,
    prepared_window: Option<(u64, u64)>,
    word_window: Option<(u64, u64)>,
    next_word: usize,
    published_writer: bool,
}
fn live_roles(
    table: &BufferTable,
    alloc: &[PathImageAllocationObservation],
) -> Vec<PathImageBufferRole> {
    alloc
        .iter()
        .filter(|a| table.buffers.contains_key(&a.token))
        .map(|a| a.role)
        .collect()
}
impl<'a> DriverWatch<'a> {
    pub(super) fn new(
        policy: PathImageTransportPolicy<'a>,
        ledger: PathImageTransportLedger<'a>,
        state: u64,
    ) -> Self {
        Self {
            policy,
            ledger,
            state,
            allocations: vec![],
            releases: vec![],
            input_valid: false,
            output_valid: false,
            pair: false,
            main_len: false,
            image_len: false,
            read_index: 0,
            prepared: None,
            prepared_window: None,
            word_window: None,
            next_word: 0,
            published_writer: false,
        }
    }
    fn role(&self, token: u64) -> Result<PathImageBufferRole, String> {
        self.allocations
            .iter()
            .find(|r| r.token == token)
            .map(|r| r.role)
            .ok_or("unknown path driver Buffer role".into())
    }
    fn exact_bytes(&self, role: PathImageBufferRole) -> Result<&[u8], String> {
        Ok(match role {
            InputPath => self.policy.input,
            OutputPath => self.policy.output,
            Image => self.ledger.staged_bytes(),
            _ => return err("wrong driver push role"),
        })
    }
    pub(super) fn enter_runtime(
        &mut self,
        cpu: &mut Cpu<'_>,
        kind: RuntimeKind,
        entry_sp: u64,
    ) -> Result<ActiveRuntime, String> {
        use RuntimeKind::*;
        let a = kind.args(cpu)?;
        let before = BufferTable::capture(cpu, self.state)?;
        let live = live_roles(&before, &self.allocations);
        match kind {
            New => {
                let role = *ROLES
                    .get(self.allocations.len())
                    .ok_or("extra path Buffer allocation")?;
                if a[0] != capacity(role)
                    || match role {
                        InputPath => {
                            self.policy.argc != 3 || !(1..=32).contains(&self.policy.input.len())
                        }
                        OutputPath => {
                            !self.input_valid || !(1..=32).contains(&self.policy.output.len())
                        }
                        Main | Probe => !self.pair,
                        Image => {
                            self.next_word != 39
                                || self.ledger.staged_bytes().is_empty()
                                || live != [OutputPath]
                        }
                    }
                {
                    return err("actual Buffer allocation role/capacity/order differs");
                }
            }
            Push => {
                let role = self.role(a[0])?;
                let b = before.buffer(a[0])?;
                let expected = self.exact_bytes(role)?;
                if expected.get(b.len).copied().map(u64::from) != Some(a[1])
                    || &b.bytes[..b.len] != &expected[..b.len]
                    || match role {
                        InputPath => self.input_valid,
                        OutputPath => self.output_valid,
                        Image => self.image_len,
                        _ => true,
                    }
                {
                    return err("actual path/image push chronology or byte differs");
                }
            }
            PathValid => {
                let role = self.role(a[0])?;
                let b = before.buffer(a[0])?;
                if !matches!(role, InputPath | OutputPath)
                    || self.exact_bytes(role)? != b.view().initialized
                    || match role {
                        InputPath => self.input_valid,
                        OutputPath => !self.input_valid || self.output_valid,
                        _ => true,
                    }
                {
                    return err("actual path validation role/order differs");
                }
            }
            PairValid => {
                if self.pair
                    || !self.input_valid
                    || !self.output_valid
                    || self.role(a[0])? != InputPath
                    || self.role(a[1])? != OutputPath
                {
                    return err("actual path pair role/order differs");
                }
            }
            ReaderOpen => {
                if !self.pair
                    || live != [InputPath, OutputPath, Main, Probe]
                    || self.role(a[0])? != InputPath
                {
                    return err("reader opened before exact path/buffer preparation");
                }
                self.ledger.reader_path(before.buffer(a[0])?.view())?;
            }
            ReaderRead => {
                let role = if self.ledger.acquired_bytes().len() == 64 {
                    Probe
                } else {
                    Main
                };
                if self.role(a[1])? != role {
                    return err("reader used incorrect main/probe role");
                }
            }
            Len => {
                let role = self.role(a[0])?;
                if match role {
                    Main => {
                        self.main_len
                            || !self.ledger.prepare_ready()
                            || before.buffer(a[0])?.view().initialized
                                != self.ledger.acquired_bytes()
                    }
                    Image => {
                        self.image_len
                            || self.next_word != 39
                            || before.buffer(a[0])?.view().initialized != self.ledger.staged_bytes()
                    }
                    _ => true,
                } {
                    return err("actual Buffer length call role/phase differs");
                }
            }
            Read => {
                if self.role(a[0])? != Main
                    || !self.main_len
                    || !self.ledger.prepare_ready()
                    || a[1] != self.read_index as u64
                    || self.read_index >= self.ledger.acquired_bytes().len()
                {
                    return err("actual source snapshot read order differs");
                }
            }
            Release => {
                before.buffer(a[0])?;
                self.role(a[0])?;
            }
            WriterCreate => {
                if !self.image_len
                    || self.next_word != 39
                    || live != [OutputPath, Image]
                    || self.role(a[0])? != OutputPath
                {
                    return err("writer created before all exact output bytes");
                }
                self.ledger.writer_path(before.buffer(a[0])?.view())?;
            }
            WriterWrite => {
                if !self.published_writer || live != [Image] || self.role(a[1])? != Image {
                    return err("writer before output path retirement or wrong image owner");
                }
            }
            ReaderClose | WriterClose => {}
        }
        cpu.memory
            .as_mut()
            .ok_or("path memory missing")?
            .begin_path_image_runtime()?;
        Ok(ActiveRuntime {
            kind,
            args: a,
            before,
            entry_sp,
            effect: None,
        })
    }
    pub(super) fn leave_runtime(
        &mut self,
        cpu: &mut Cpu<'_>,
        active: ActiveRuntime,
    ) -> Result<(), String> {
        use RuntimeKind::*;
        let kind = active.kind;
        let a = active.args;
        let result = cpu.reg(R::RAX)?;
        let after = runtime_return(cpu, self.state, &mut self.ledger, active)?;
        match kind {
            New => {
                let role = ROLES[self.allocations.len()];
                let b = after.buffer(result)?;
                self.allocations.push(PathImageAllocationObservation {
                    role,
                    token: result,
                    base: b.base,
                    capacity: b.bytes.len(),
                });
            }
            Release => self.releases.push(self.role(a[0])?),
            PathValid => match self.role(a[0])? {
                InputPath => {
                    self.input_valid = result == 1;
                    if result == 0 {
                        self.ledger.validate_paths(128, None, None)?;
                    }
                }
                OutputPath => {
                    self.output_valid = result == 1;
                    if result == 0 {
                        self.ledger.validate_paths(129, None, None)?;
                    }
                }
                _ => return err("unexpected path validation role"),
            },
            PairValid => self.pair = result == 0,
            Len => match self.role(a[0])? {
                Main => self.main_len = true,
                Image => self.image_len = true,
                _ => return err("unexpected Buffer len role"),
            },
            Read => self.read_index += 1,
            WriterCreate => self.published_writer = result >> 62 == 3,
            _ => {}
        }
        Ok(())
    }
    /// Exact SysV hidden-result pointer then flattened arguments. The
    /// output window must already be in the actual driver frame, distinct
    /// from outgoing stack args and from any earlier prepared data.
    pub(super) fn enter_callback(
        &mut self,
        cpu: &mut Cpu<'_>,
        prepare: bool,
        caller_sp: u64,
        handoff_sp: u64,
    ) -> Result<Callback, String> {
        let table = BufferTable::capture(cpu, self.state)?;
        if live_roles(&table, &self.allocations) != [OutputPath] {
            return err("pure callback while unrelated Buffer owners live");
        }
        let (words, out_words) = if prepare { (9, 8) } else { (9, 4) };
        let out = cpu.reg(R::RDI)?;
        let end = out
            .checked_add((out_words * 8) as u64)
            .ok_or("hidden result extent overflow")?;
        let stack_args = caller_sp
            .checked_add(((words + 1 - 6) * 8) as u64)
            .ok_or("outgoing stack args overflow")?;
        if stack_args > handoff_sp
            || out < stack_args
            || end > handoff_sp
            || !out.is_multiple_of(8)
            || cpu.fixture_result.is_some()
        {
            return err("actual hidden result window outside private driver frame");
        }
        let mut args = [0; 9];
        for (i, r) in [R::RSI, R::RDX, R::RCX, R::R8, R::R9]
            .into_iter()
            .enumerate()
        {
            args[i] = cpu.reg(r)?;
        }
        for (i, dst) in args[5..].iter_mut().enumerate() {
            *dst = stack_word(cpu, caller_sp + (i * 8) as u64)?;
        }
        if prepare {
            if self.prepared.is_some()
                || self.prepared_window.is_some()
                || !self.main_len
                || self.read_index != self.ledger.acquired_bytes().len()
                || self.releases != [Probe, Main, InputPath]
                || !self.ledger.prepare_ready()
            {
                return err("actual prepare must follow exact input snapshot and retirement");
            }
            self.prepared_window = Some((out, end));
        } else {
            let p = self.prepared.ok_or("word callback before prepare")?;
            let expected = [
                p.code[0],
                p.code[1],
                p.code[2],
                p.code[3],
                p.used,
                p.total,
                u64::from(p.source_error),
                u64::from(p.target_error),
                self.next_word as u64,
            ];
            let prep = self.prepared_window.ok_or("missing prepared window")?;
            if self.next_word >= 39
                || args != expected
                || !(end <= prep.0 || out >= prep.1)
                || self.word_window.is_some_and(|w| w != (out, end))
            {
                return err("actual accessor did not use frozen prepared words/index/window");
            }
            self.word_window = Some((out, end));
        }
        let slot = ResultSlot::new_repeated(out, out_words, caller_sp)?;
        if slot.snapshot(cpu)?.iter().any(|&v| v != 0) {
            return err("driver did not initialize hidden result cells to zero");
        }
        cpu.fixture_result = Some(slot);
        Ok(Callback {
            prepare,
            args,
            output: (out, end),
            outgoing: (caller_sp, stack_args),
        })
    }
    pub(super) fn leave_callback(
        &mut self,
        cpu: &mut Cpu<'_>,
        call: Callback,
    ) -> Result<(), String> {
        if cpu.reg(R::RAX)? != 0 {
            return err("actual ordinary helper sentinel differs");
        }
        let slot = cpu
            .fixture_result
            .take()
            .ok_or("hidden result observation missing")?;
        let words = slot.fresh_words(cpu)?;
        let byte = |v: u64| u8::try_from(v).map_err(|_| "noncanonical diagnostic lane".to_string());
        if call.prepare {
            let [c0, c1, c2, c3, used, total, src, tgt]: [u64; 8] = words
                .try_into()
                .map_err(|_| "prepare result shape differs")?;
            let p = PathImagePrepared {
                code: [c0, c1, c2, c3],
                used,
                total,
                source_error: byte(src)?,
                target_error: byte(tgt)?,
            };
            self.ledger
                .prepare(call.args[..8].try_into().unwrap(), call.args[8], p)?;
            self.prepared = Some(p);
        } else {
            let [bits, total, src, tgt]: [u64; 4] =
                words.try_into().map_err(|_| "word result shape differs")?;
            self.ledger.word(
                self.prepared.ok_or("prepared result absent")?,
                PathImageWordRecord {
                    index: self.next_word,
                    bits,
                    total,
                    source_error: byte(src)?,
                    target_error: byte(tgt)?,
                },
            )?;
            self.next_word += 1;
        }
        Ok(())
    }
    pub(super) fn finish(
        mut self,
        cpu: &Cpu<'_>,
        exit: Option<u64>,
    ) -> Result<PathImageDriverObservation, String> {
        if self.ledger.awaiting_validation() {
            let code = exit.ok_or("missing path validation exit")?;
            let status = u8::try_from(code).map_err(|_| "noncanonical path validation status")?;
            self.ledger.validate_paths(status, None, None)?;
        }
        let table = BufferTable::capture(cpu, self.state)?;
        let transport = self.ledger.finish(exit)?;
        let live_buffers = self
            .allocations
            .iter()
            .filter(|a| table.buffers.contains_key(&a.token))
            .cloned()
            .collect::<Vec<_>>();
        let mut want = vec![];
        if transport.prepare_input.is_some() {
            want.extend([Probe, Main, InputPath]);
            if self.published_writer {
                want.push(OutputPath);
            }
            if self.allocations.iter().any(|a| a.role == Image) {
                want.push(Image);
            }
            if !self.published_writer {
                want.push(OutputPath);
            }
        } else {
            want.extend(
                [Image, Probe, Main, OutputPath, InputPath]
                    .into_iter()
                    .filter(|r| self.allocations.iter().any(|a| a.role == *r)),
            );
        }
        // Missing raw response keeps exactly the observed prefix of cleanup;
        // it must not manufacture later releases or a successful exit.
        if matches!(transport.stop, PathImageTransportStop::Missing(_)) {
            if !want.starts_with(&self.releases) {
                return err("missing path run release chronology differs");
            }
        } else if self.releases != want || !table.buffers.is_empty() {
            return err("completed path run retains owner or release chronology differs");
        }
        Ok(PathImageDriverObservation {
            transport,
            allocations: self.allocations,
            releases: self.releases,
            live_buffers,
        })
    }
}
pub(super) struct Callback {
    prepare: bool,
    args: [u64; 9],
    pub output: (u64, u64),
    pub outgoing: (u64, u64),
}

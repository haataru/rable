//! Original proof-owned fixed-path file prefix O0 source plan. The
//! read-only conditional ordinary view remains sealed, not converted
//! into VerifiedProgram or a fabricated effect graph. No native object,
//! new runtime, file path parameter, host access or publication.
use super::asm::{FrameLayout, StackSlot};
#[cfg(test)]
use rable_logic::file_prefix_rule::Reason;
use rable_logic::{
    file_prefix_composite::{
        CompositeCase, CompositeReturn, PrivatePrefixAbi, VerifiedFilePrefixComposite,
    },
    file_prefix_rule::{self as rule, CloseOutcome, ExitRule, Terminal, TransportFailure},
    pure_prefix_continuation::TransportStatus,
};
use rable_mir::{
    Statement, Ty,
    byte_buffer::{LocalType, Op, Operand},
    file_prefix::{
        self, CopyPrefixIds, FilePrefixExit as E, FilePrefixOp as F, FilePrefixPlan,
        MAX_PREFIX_BYTES,
    },
    file_validator::FileValidatorOp as V,
    pure_prefix_continuation::MAX_APPLICATION_STATUS,
};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private file prefix O0 source plan: {why}")
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Runtime {
    New,
    Push,
    Read,
    Length,
    Capacity,
    Release,
    PathValid,
    OpenReadonly,
    ReadInto,
    Close,
    Callback,
}
impl Runtime {
    pub(super) fn signature(self) -> (&'static str, usize, usize) {
        let (name, args) = match self {
            Self::New => crate::buffer_link::FUNCTIONS[0],
            Self::Push => crate::buffer_link::FUNCTIONS[2],
            Self::Read => crate::buffer_link::FUNCTIONS[3],
            Self::Length => crate::buffer_link::FUNCTIONS[5],
            Self::Capacity => crate::buffer_link::FUNCTIONS[6],
            Self::Release => crate::buffer_link::FUNCTIONS[7],
            Self::PathValid => crate::buffer_link::PATH_VALID_FUNCTION,
            Self::OpenReadonly => crate::buffer_link::FILE_FUNCTIONS[0],
            Self::ReadInto => crate::buffer_link::FILE_FUNCTIONS[1],
            Self::Close => crate::buffer_link::FILE_FUNCTIONS[2],
            Self::Callback => return ("rable_entry_scalar", 3, 2),
        };
        (name, args, 1)
    }
}
#[cfg(test)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum OpenReply {
    FileToken(u64),
    HostDenied,
    BadPath,
}
#[cfg(test)]
pub(super) fn decode_open(raw: u64) -> R<OpenReply> {
    if raw > i64::MAX as u64 && raw != i64::MIN as u64 {
        Ok(OpenReply::FileToken(raw))
    } else {
        match raw {
            1 => Ok(OpenReply::HostDenied),
            3 => Ok(OpenReply::BadPath),
            _ => Err(err("unexpected file open reply")),
        }
    }
}
#[cfg(test)]
pub(super) fn decode_read(raw: u64, requested: u64) -> R<(u64, u8)> {
    if requested == 0 || requested > MAX_PREFIX_BYTES {
        return Err(err("file request outside selected positive extent"));
    }
    if raw > 0 && raw <= requested {
        Ok((raw, 0))
    } else {
        match raw {
            0 => Ok((0, 1)),
            v if v == (-10i64) as u64 => Ok((0, 2)),
            _ => Err(err("unexpected full-width read count/status")),
        }
    }
}
#[cfg(test)]
pub(super) fn decode_close(raw: u64) -> R<bool> {
    match raw {
        0 => Ok(true),
        v if v == (-10i64) as u64 => Ok(false),
        _ => Err(err("unexpected close protocol result")),
    }
}
#[cfg(test)]
pub(super) fn decode_application(status: u64, value: u64) -> R<u8> {
    if status != 0 || value > u64::from(MAX_APPLICATION_STATUS) {
        return Err(err("callback application status outside private ABI"));
    }
    Ok(value as u8)
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum BufferRole {
    Path,
    Main,
    Probe,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum ReadRole {
    MainRemaining,
    DistinctProbe,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct SnapshotBinding {
    pub(super) owner: usize,
    pub(super) copy: CopyPrefixIds,
    pub(super) complete: usize,
    pub(super) total: usize,
    pub(super) file: usize,
    pub(super) empty_probe: usize,
    pub(super) limit: u64,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ReadyBinding {
    pub(super) copy: CopyPrefixIds,
    /// All owners/file and primary status must be physically zero.
    pub(super) require_zero: [usize; 5],
    /// Verified complete EOF, consuming close success, Ready flag.
    pub(super) require_true: [usize; 3],
    pub(super) exact_used: usize,
    pub(super) limit: u64,
    pub(super) wrapper: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Action {
    Scalar,
    Empty {
        owner: usize,
    },
    ReserveExact {
        role: BufferRole,
        owner: usize,
        capacity: u64,
        success: usize,
    },
    PushPath {
        owner: usize,
        byte: u8,
        success: usize,
    },
    PathValid {
        path: usize,
        dest: usize,
    },
    /// Before and after read verify exact cap/len and nonaliasing peer;
    /// runtime appends positive bytes, never synthesize push or grow.
    ReadInto {
        role: ReadRole,
        file: usize,
        owner: usize,
        requested: Operand,
        actual: usize,
        status: usize,
        total: usize,
        limit: u64,
        peer: usize,
    },
    Close {
        file: usize,
        success: usize,
    },
    Drop {
        owner: usize,
    },
    Snapshot(SnapshotBinding),
}
impl Action {
    /// Runtime catalog needed by this exact transaction; repeated calls are
    /// chosen from the same existing observer-validated runtime only.
    pub(super) fn imports(self) -> &'static [Runtime] {
        use Runtime as R;
        match self {
            Self::Scalar | Self::Empty { .. } | Self::ReserveExact { capacity: 0, .. } => &[],
            Self::ReserveExact { .. } => &[R::New, R::Capacity, R::Length],
            Self::PushPath { .. } => &[R::Push],
            Self::PathValid { .. } => &[R::PathValid],
            Self::ReadInto { .. } => &[R::ReadInto, R::Capacity, R::Length],
            Self::Close { .. } => &[R::Close],
            Self::Drop { .. } => &[R::Release],
            Self::Snapshot(SnapshotBinding { limit: 0, .. }) => &[R::Capacity, R::Length],
            Self::Snapshot(_) => &[R::Read, R::Capacity, R::Length],
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Tail {
    Goto(usize),
    Branch {
        condition: Operand,
        yes: usize,
        no: usize,
    },
    Open {
        path: usize,
        file: usize,
        error: usize,
        ok: usize,
        err: usize,
    },
    Ready(ReadyBinding),
    /// Runtime full code guard 2..7 and tag 128; no helper.
    Failed {
        code: Operand,
    },
}
impl Tail {
    pub(super) fn imports(self) -> &'static [Runtime] {
        match self {
            Self::Open { .. } => &[Runtime::Capacity, Runtime::Length, Runtime::OpenReadonly],
            Self::Ready(_) => &[Runtime::Callback],
            _ => &[],
        }
    }
}
#[derive(Debug)]
pub(super) struct PrefixInstruction<'p> {
    pub(super) ordinal: usize,
    pub(super) source: &'p F,
    pub(super) action: Action,
}
#[derive(Debug)]
pub(super) struct PrefixBlock<'p> {
    pub(super) id: usize,
    pub(super) source: &'p file_prefix::FilePrefixBlock,
    pub(super) instructions: Vec<PrefixInstruction<'p>>,
    pub(super) tail: Tail,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct TerminalCase<'p> {
    pub(super) proof: &'p CompositeCase,
    pub(super) lifecycle: ExitRule,
    pub(super) terminal: Terminal,
}
#[derive(Debug)]
pub(super) struct PrefixPlan<'p> {
    proof: &'p VerifiedFilePrefixComposite,
    callback: PrivatePrefixAbi<'p>,
    closure: BTreeSet<usize>,
    layout: FrameLayout,
    blocks: Vec<PrefixBlock<'p>>,
    cases: Vec<TerminalCase<'p>>,
}
impl<'p> PrefixPlan<'p> {
    pub(super) fn proof(&self) -> &'p VerifiedFilePrefixComposite {
        self.proof
    }
    pub(super) fn source(&self) -> &'p FilePrefixPlan {
        self.proof.acquisition().plan()
    }
    pub(super) fn callback(&self) -> &PrivatePrefixAbi<'p> {
        &self.callback
    }
    pub(super) fn closure(&self) -> &BTreeSet<usize> {
        &self.closure
    }
    pub(super) fn layout(&self) -> FrameLayout {
        self.layout
    }
    pub(super) fn blocks(&self) -> &[PrefixBlock<'p>] {
        &self.blocks
    }
    pub(super) fn cases(&self) -> &[TerminalCase<'p>] {
        &self.cases
    }
    pub(super) fn role(&self, id: usize) -> R<StackSlot> {
        if id >= self.source().locals.len() {
            return Err(err("original local outside frame"));
        }
        self.layout.slot(id).map_err(|why| format!("{why:?}"))
    }
    /// Private scratch words do not alias source scalar or owner/file roles.
    pub(super) fn scratch(&self, index: usize) -> R<StackSlot> {
        if index >= 4 {
            return Err(err("scratch outside private frame"));
        }
        self.layout
            .slot(self.source().locals.len() + index)
            .map_err(|why| format!("{why:?}"))
    }
}
fn local(p: &FilePrefixPlan, id: usize, t: LocalType) -> R<()> {
    if p.locals.get(id) == Some(&t) {
        Ok(())
    } else {
        Err(err("exact source local type differs"))
    }
}
fn scalar(p: &FilePrefixPlan, v: Operand) -> R<LocalType> {
    match v {
        Operand::U8(_) => Ok(LocalType::U8),
        Operand::U64(_) => Ok(LocalType::U64),
        Operand::Bool(_) => Ok(LocalType::Bool),
        Operand::Local(id) => p
            .locals
            .get(id)
            .copied()
            .filter(|t| matches!(t, LocalType::U8 | LocalType::U64 | LocalType::Bool))
            .ok_or_else(|| err("non-scalar original operand")),
    }
}
fn buffer(p: &FilePrefixPlan, id: usize) -> R<BufferRole> {
    local(p, id, LocalType::Owner)?;
    if id == p.ids.path {
        Ok(BufferRole::Path)
    } else if id == p.ids.main {
        Ok(BufferRole::Main)
    } else if id == p.ids.probe {
        Ok(BufferRole::Probe)
    } else {
        Err(err("unknown owner role"))
    }
}
fn action(p: &FilePrefixPlan, block: usize, op: &F) -> R<Action> {
    use LocalType as T;
    let i = &p.ids;
    use V::*;
    Ok(match op {
        F::SnapshotPrefix {
            owner,
            lo,
            hi,
            used,
        } => {
            if block != p.cutpoints.snapshot
                || buffer(p, *owner)? != BufferRole::Main
                || (*lo, *hi, *used) != (p.copy.lo, p.copy.hi, p.copy.used)
            {
                return Err(err("snapshot not exact original copy boundary"));
            }
            for &id in &[*lo, *hi, *used] {
                local(p, id, T::U64)?;
            }
            Action::Snapshot(SnapshotBinding {
                owner: *owner,
                copy: p.copy,
                complete: i.complete,
                total: i.total,
                file: i.file,
                empty_probe: i.probe,
                limit: p.limit,
            })
        }
        F::Acquisition(Base(Op::Assign { dest, value })) => {
            local(p, *dest, scalar(p, *value)?)?;
            Action::Scalar
        }
        F::Acquisition(Base(Op::Eq { dest, left, right }))
            if scalar(p, *left)? == scalar(p, *right)? =>
        {
            local(p, *dest, T::Bool)?;
            Action::Scalar
        }
        F::Acquisition(LtU64 { dest, left, right })
            if scalar(p, *left)? == T::U64 && scalar(p, *right)? == T::U64 =>
        {
            local(p, *dest, T::Bool)?;
            Action::Scalar
        }
        F::Acquisition(
            CheckedAddU64 { dest, left, right } | CheckedSubU64 { dest, left, right },
        ) if scalar(p, *left)? == T::U64 && scalar(p, *right)? == T::U64 => {
            local(p, *dest, T::U64)?;
            Action::Scalar
        }
        F::Acquisition(Base(Op::Empty { owner })) => {
            buffer(p, *owner)?;
            Action::Empty { owner: *owner }
        }
        F::Acquisition(Base(Op::ReserveTo {
            owner,
            capacity: Operand::U64(capacity),
            success,
        })) => {
            let role = buffer(p, *owner)?;
            let (expected, dest) = match role {
                BufferRole::Path => (p.path.len() as u64, i.path_reserved),
                BufferRole::Main => (p.limit, i.main_reserved),
                BufferRole::Probe => (1, i.probe_reserved),
            };
            if *capacity != expected || *success != dest {
                return Err(err("exact original reserve role/extent differs"));
            }
            local(p, *success, T::Bool)?;
            Action::ReserveExact {
                role,
                owner: *owner,
                capacity: *capacity,
                success: *success,
            }
        }
        F::Acquisition(Base(Op::Push {
            owner,
            byte: Operand::U8(byte),
            success,
        })) => {
            if buffer(p, *owner)? != BufferRole::Path {
                return Err(err("push outside fixed path owner"));
            }
            let n = i
                .path_pushes
                .iter()
                .position(|v| v == success)
                .ok_or_else(|| err("path push not original index"))?;
            if p.path.get(n) != Some(byte) {
                return Err(err("fixed path byte differs"));
            }
            local(p, *success, T::Bool)?;
            Action::PushPath {
                owner: *owner,
                byte: *byte,
                success: *success,
            }
        }
        F::Acquisition(Base(Op::PathValid { path, dest })) => {
            if *path != i.path || *dest != i.path_ok {
                return Err(err("path valid source role differs"));
            }
            local(p, *dest, T::Bool)?;
            Action::PathValid {
                path: *path,
                dest: *dest,
            }
        }
        F::Acquisition(Base(Op::FileReadInto {
            file,
            owner,
            requested,
            actual,
            status,
        })) => {
            if *file != i.file || *actual != i.actual {
                return Err(err("read file/actual role differs"));
            }
            local(p, *file, T::File)?;
            local(p, *actual, T::U64)?;
            local(p, *status, T::U8)?;
            let (role, peer) = if block == p.cutpoints.acquisition.read
                && *owner == i.main
                && *requested == Operand::Local(i.requested)
                && *status == i.status
            {
                (ReadRole::MainRemaining, i.probe)
            } else if block == p.cutpoints.acquisition.probe
                && *owner == i.probe
                && *requested == Operand::U64(1)
                && *status == i.probe_status
            {
                (ReadRole::DistinctProbe, i.main)
            } else {
                return Err(err("read not exact main/probe source request"));
            };
            buffer(p, *owner)?;
            buffer(p, peer)?;
            Action::ReadInto {
                role,
                file: *file,
                owner: *owner,
                requested: *requested,
                actual: *actual,
                status: *status,
                total: i.total,
                limit: p.limit,
                peer,
            }
        }
        F::Acquisition(Base(Op::FileClose { file, success })) => {
            if *file != i.file || ![i.closed, i.denied_closed].contains(success) {
                return Err(err("close source file/branch differs"));
            }
            local(p, *file, T::File)?;
            local(p, *success, T::Bool)?;
            Action::Close {
                file: *file,
                success: *success,
            }
        }
        F::Acquisition(Base(Op::Drop { owner })) => {
            buffer(p, *owner)?;
            Action::Drop { owner: *owner }
        }
        _ => return Err(err("unsupported stored original file prefix operation")),
    })
}
fn tail(p: &FilePrefixPlan, block: usize, exit: &E, wrapper: usize) -> R<Tail> {
    let i = &p.ids;
    let target = |id| {
        if id < p.blocks.len() {
            Ok(id)
        } else {
            Err(err("source edge outside exact graph"))
        }
    };
    Ok(match *exit {
        E::Goto(next) => Tail::Goto(target(next)?),
        E::Branch {
            condition,
            then_block,
            else_block,
        } if scalar(p, condition)? == LocalType::Bool => Tail::Branch {
            condition,
            yes: target(then_block)?,
            no: target(else_block)?,
        },
        E::TryOpenReadonly {
            path,
            file,
            error,
            ok_block,
            err_block,
        } => {
            if (path, file, error) != (i.path, i.file, i.error) {
                return Err(err("open exact typed path/descriptor role differs"));
            }
            local(p, path, LocalType::Owner)?;
            local(p, file, LocalType::File)?;
            local(p, error, LocalType::U8)?;
            Tail::Open {
                path,
                file,
                error,
                ok: target(ok_block)?,
                err: target(err_block)?,
            }
        }
        E::Ready { lo, hi, used } => {
            if block != p.cutpoints.ready || (lo, hi, used) != (p.copy.lo, p.copy.hi, p.copy.used) {
                return Err(err("Ready not original checked snapshot boundary"));
            }
            Tail::Ready(ReadyBinding {
                copy: p.copy,
                require_zero: [i.path, i.main, i.probe, i.file, i.primary],
                require_true: [i.complete, i.closed, i.ready],
                exact_used: i.total,
                limit: p.limit,
                wrapper,
            })
        }
        E::Failed { code } if scalar(p, code)? == LocalType::U8 => Tail::Failed { code },
        _ => return Err(err("unsupported original file prefix exit")),
    })
}
fn transport(t: TransportFailure) -> TransportStatus {
    match t {
        TransportFailure::AllocationDenied => TransportStatus::AllocationDenied,
        TransportFailure::InvalidPath => TransportStatus::InvalidPath,
        TransportFailure::OpenDenied => TransportStatus::OpenDenied,
        TransportFailure::ReadError => TransportStatus::ReadError,
        TransportFailure::Oversize => TransportStatus::Oversize,
    }
}
fn cases(proof: &VerifiedFilePrefixComposite) -> R<Vec<TerminalCase<'_>>> {
    let n = proof.acquisition().plan().limit;
    let rule = rule::bounded_file_prefix(n);
    rule::check_rule(&rule).map_err(|why| format!("{why:?}"))?;
    if proof.cases().len() != if n == 0 { 10 } else { 16 } {
        return Err(err("symbolic terminal cardinality differs"));
    }
    let mut cases = Vec::new();
    for &reason in proof.acquisition().possible_reasons() {
        let lifecycle = *rule
            .exits
            .iter()
            .find(|r| r.reason == reason)
            .ok_or_else(|| err("source proof reason outside rule"))?;
        let closes = if lifecycle.file_opened {
            vec![Some(CloseOutcome::Closed), Some(CloseOutcome::Error)]
        } else {
            vec![None]
        };
        for close in closes {
            let terminal = rule::finish(&rule, reason, close).map_err(|why| format!("{why:?}"))?;
            let result = match terminal {
                Terminal::SnapshotReady => CompositeReturn::Application {
                    max_used: n,
                    max_result: MAX_APPLICATION_STATUS,
                },
                Terminal::Failed(t) => {
                    let code = transport(t);
                    CompositeReturn::Transport {
                        code,
                        result: code.tagged_code(),
                    }
                }
                Terminal::CloseError => {
                    let code = TransportStatus::CloseError;
                    CompositeReturn::Transport {
                        code,
                        result: code.tagged_code(),
                    }
                }
            };
            let mut matching = proof
                .cases()
                .iter()
                .filter(|c| c.reason == reason && c.close == close && c.returned == result);
            let source = matching
                .next()
                .ok_or_else(|| err("original symbolic terminal case mismatch"))?;
            if matching.next().is_some()
                || lifecycle.created != lifecycle.dropped
                || lifecycle.close_attempts != u8::from(close.is_some())
                || (terminal == Terminal::SnapshotReady
                    && (!lifecycle.copy_prefix_before_drop || close != Some(CloseOutcome::Closed)))
            {
                return Err(err(
                    "conditional acquisition/close/cleanup obligation differs",
                ));
            }
            cases.push(TerminalCase {
                proof: source,
                lifecycle,
                terminal,
            });
        }
    }
    if cases.len() != proof.cases().len() {
        return Err(err("incomplete original symbolic cases"));
    }
    Ok(cases)
}
fn bind_callback(abi: &PrivatePrefixAbi<'_>, limit: u64) -> R<BTreeSet<usize>> {
    let program = abi.program();
    let entries = abi.entries();
    if abi.limit() != limit
        || abi.wrapper_index() == abi.helper_index()
        || program
            .functions
            .get(abi.wrapper_index())
            .is_none_or(|f| !std::ptr::eq(f, entries.wrapper))
        || program
            .functions
            .get(abi.helper_index())
            .is_none_or(|f| !std::ptr::eq(f, entries.helper))
    {
        return Err(err("selected private conditional wrapper identity differs"));
    }
    for f in [entries.wrapper, entries.helper] {
        if !f.total
            || !f.verified
            || f.ret != Ty::U8
            || f.params.len() != 3
            || f.params
                .iter()
                .any(|&p| f.locals.get(p).is_none_or(|l| l.ty != Ty::U64 || l.mutable))
        {
            return Err(err("private conditional three-word ABI differs"));
        }
    }
    // Preserve the original view's reached proof queries. Never obtain a
    // VerifiedProgram via reconstruction or weaken the conditional wrapper
    // precondition. A later emitter must use this view and guard used<=N.
    let names = program
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect::<BTreeMap<_, _>>();
    let mut edges = BTreeMap::<usize, BTreeSet<usize>>::new();
    let mut queue = vec![abi.wrapper_index()];
    let mut closure = BTreeSet::new();
    while let Some(id) = queue.pop() {
        if !closure.insert(id) {
            continue;
        }
        let f = &program.functions[id];
        if !f.total || !f.verified {
            return Err(err("unverified/un-total callback dependency"));
        }
        for (block, b) in f.blocks.iter().enumerate() {
            for s in &b.statements {
                match s {
                    Statement::Call {
                        function,
                        args,
                        dest,
                    } => {
                        let callee = *names
                            .get(function.as_str())
                            .ok_or_else(|| err("callback exact dependency absent"))?;
                        let target = &program.functions[callee];
                        if args.len() != target.params.len()
                            || f.locals.get(*dest).is_none_or(|l| l.ty != target.ret)
                            || args
                                .iter()
                                .zip(&target.params)
                                .any(|(a, &p)| target.locals.get(p).is_none_or(|l| l.ty != a.ty))
                        {
                            return Err(err("private wrapper exact dependency type differs"));
                        }
                        edges.entry(id).or_default().insert(callee);
                        queue.push(callee);
                    }
                    Statement::Check { id, .. }
                        if !abi.check_proved(&f.name, *id)
                            && !abi.block_unreachable(&f.name, block) =>
                    {
                        return Err(err("original private callback check not proved"));
                    }
                    _ => {}
                }
            }
        }
    }
    if !closure.contains(&abi.helper_index()) {
        return Err(err("wrapper did not call original analyzer"));
    }
    fn visit(
        id: usize,
        edges: &BTreeMap<usize, BTreeSet<usize>>,
        active: &mut BTreeSet<usize>,
        done: &mut BTreeSet<usize>,
    ) -> R<()> {
        if done.contains(&id) {
            return Ok(());
        }
        if !active.insert(id) {
            return Err(err("recursive private callback outside first own O0 scope"));
        }
        if let Some(children) = edges.get(&id) {
            for &c in children {
                visit(c, edges, active, done)?;
            }
        }
        active.remove(&id);
        done.insert(id);
        Ok(())
    }
    visit(
        abi.wrapper_index(),
        &edges,
        &mut BTreeSet::new(),
        &mut BTreeSet::new(),
    )?;
    Ok(closure)
}
pub(super) fn plan_file_prefix(proof: &VerifiedFilePrefixComposite) -> R<PrefixPlan<'_>> {
    let original = proof.source();
    original.recheck().map_err(|why| format!("{why:?}"))?;
    let p = proof.acquisition().plan();
    file_prefix::check(p).map_err(|why| format!("{why:?}"))?;
    if p != original.acquisition().plan()
        || proof.continuation().plan() != original.continuation()
        || p.path != file_prefix::FIXED_PATH
        || p.limit > MAX_PREFIX_BYTES
        || proof.acquisition().max_read_requests() != p.limit + 1
        || proof.continuation().plan().limit() != p.limit
        || p.effects != [rable_syntax::Effect::Alloc, rable_syntax::Effect::Io]
    {
        return Err(err(
            "original fixed-path proof partition/effects/extent differs",
        ));
    }
    let callback = proof.private_abi()?;
    let closure = bind_callback(&callback, p.limit)?;
    let mut blocks = vec![];
    let (mut snapshots, mut ready, mut main_reads, mut probe_reads, mut opens) = (0, 0, 0, 0, 0);
    for (id, b) in p.blocks.iter().enumerate() {
        let mut instructions = vec![];
        for (ordinal, source) in b.ops.iter().enumerate() {
            let action = action(p, id, source)?;
            match action {
                Action::Snapshot(_) => snapshots += 1,
                Action::ReadInto {
                    role: ReadRole::MainRemaining,
                    ..
                } => main_reads += 1,
                Action::ReadInto {
                    role: ReadRole::DistinctProbe,
                    ..
                } => probe_reads += 1,
                _ => {}
            }
            instructions.push(PrefixInstruction {
                ordinal,
                source,
                action,
            });
        }
        let tail = tail(p, id, &b.exit, callback.wrapper_index())?;
        match tail {
            Tail::Open { .. } => opens += 1,
            Tail::Ready(_) => ready += 1,
            _ => {}
        }
        blocks.push(PrefixBlock {
            id,
            source: b,
            instructions,
            tail,
        });
    }
    if (snapshots, ready, main_reads, probe_reads, opens) != (1, 1, 1, 1, 1) {
        return Err(err(
            "exact stored file acquisition/Ready site inventory differs",
        ));
    }
    // The existing source check and symbolic rule establish the only
    // backedge's decreasing remaining extent and conditional ordinary
    // lifecycle. Do not infer arbitrary loops or wall clock progress.
    let layout = FrameLayout::new(p.locals.len() + 4).map_err(|why| format!("{why:?}"))?;
    if layout.frame_bytes() > 4096 {
        return Err(err("private source frame extent"));
    }
    Ok(PrefixPlan {
        proof,
        callback,
        closure,
        layout,
        blocks,
        cases: cases(proof)?,
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_prefix_composite::verify_file_prefix_composite;
    use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
    const ACQUIRE: &str =
        include_str!("../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");
    const ENTRY: &str =
        include_str!("../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt");
    fn source(n: u64) -> String {
        format!("{ACQUIRE}\n{ENTRY}")
            .replace("\r\n", "\n")
            .replace(
                "vec_try_reserve(&mut main_bytes, 16)",
                &format!("vec_try_reserve(&mut main_bytes, {n})"),
            )
            .replace("total < 16", &format!("total < {n}"))
            .replace("total <= 16", &format!("total <= {n}"))
            .replace(
                "proof_cap(&main_bytes) == 16",
                &format!("proof_cap(&main_bytes) == {n}"),
            )
            .replace("16 - total", &format!("{n} - total"))
            .replace("total == 16", &format!("total == {n}"))
    }
    #[test]
    fn exact_zero_one_full_acquisition_and_symbolic_cleanup() {
        for n in [0, 1, 16] {
            let original =
                check_file_prefix_composite_source(&rable_syntax::parse(&source(n)).unwrap())
                    .unwrap();
            let proof = verify_file_prefix_composite(&original).unwrap();
            let p = plan_file_prefix(&proof).unwrap();
            assert!(std::ptr::eq(p.proof(), &proof));
            assert_eq!(p.source().limit, n);
            assert_eq!(p.source().path, *b"input.txt");
            assert_eq!(p.cases().len(), if n == 0 { 10 } else { 16 });
            assert_eq!(
                p.cases()
                    .iter()
                    .filter(|c| c.terminal == Terminal::SnapshotReady)
                    .count(),
                if n == 0 { 1 } else { 2 }
            );
            assert!(p.cases().iter().any(|c| c.proof.reason == Reason::ProbeEof
                && c.proof.close == Some(CloseOutcome::Error)
                && c.terminal == Terminal::CloseError));
            assert!(p.closure().contains(&p.callback().helper_index()));
            assert!(p.closure().contains(&p.callback().wrapper_index()));
            for (i, b) in p.blocks().iter().enumerate() {
                assert_eq!(b.id, i);
                assert_eq!(
                    b.tail.imports().contains(&Runtime::OpenReadonly),
                    matches!(b.tail, Tail::Open { .. })
                );
                assert_eq!(
                    b.tail.imports().contains(&Runtime::Callback),
                    matches!(b.tail, Tail::Ready(_))
                );
                assert!(std::ptr::eq(b.source, &p.source().blocks[i]));
                for (j, op) in b.instructions.iter().enumerate() {
                    assert_eq!(op.ordinal, j);
                    assert!(std::ptr::eq(op.source, &b.source.ops[j]));
                    assert!(op.action.imports().iter().all(|r| r.signature().2 == 1));
                }
            }
            let Tail::Ready(ready) = p.blocks()[p.source().cutpoints.ready].tail else {
                panic!("missing exact Ready")
            };
            assert_eq!(ready.wrapper, p.callback().wrapper_index());
            assert_eq!(ready.limit, n);
            assert_eq!(ready.copy, p.source().copy);
            assert!(p.layout().frame_bytes().is_multiple_of(16));
            assert_ne!(p.role(p.source().ids.file).unwrap(), p.scratch(0).unwrap());
            assert!(p.scratch(4).is_err());
        }
    }
    #[test]
    fn exact_runtime_reply_domains_and_transport_precedence() {
        assert_eq!(decode_open(1).unwrap(), OpenReply::HostDenied);
        assert!(decode_open(i64::MIN as u64).is_err());
        assert_eq!(
            decode_open((i64::MIN as u64) + 1).unwrap(),
            OpenReply::FileToken((i64::MIN as u64) + 1)
        );
        assert_eq!(decode_read(3, 3).unwrap(), (3, 0));
        assert_eq!(decode_read(0, 3).unwrap(), (0, 1));
        assert_eq!(decode_read((-10i64) as u64, 3).unwrap(), (0, 2));
        assert!(decode_read(4, 3).is_err());
        assert!(decode_read(0, 0).is_err());
        assert!(!decode_close((-10i64) as u64).unwrap());
        assert!(decode_close(1).is_err());
        assert_eq!(decode_application(0, 127).unwrap(), 127);
        assert!(decode_application(0, 128).is_err());
        assert!(decode_application(1, 0).is_err());
        assert_eq!(Runtime::Callback.signature(), ("rable_entry_scalar", 3, 2));
        let rule = rule::bounded_file_prefix(16);
        assert_eq!(
            rule::finish(&rule, Reason::ProbeEof, Some(CloseOutcome::Error)).unwrap(),
            Terminal::CloseError
        );
        assert_eq!(
            rule::finish(&rule, Reason::ProbeData, Some(CloseOutcome::Error)).unwrap(),
            Terminal::CloseError
        );
    }
}

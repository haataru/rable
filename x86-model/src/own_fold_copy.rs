//! Distinct register-only original conditional FileFold callback adjunct.
//! Observes the same CPU instructions as the existing outer file watcher.
//! No host operation, effect policy, or public backend admission.
use super::{Cpu, Image, Instruction, K, M, R, STACK_LOW, STACK_TOP, err};
use std::collections::{BTreeMap, BTreeSet};
#[path = "own_fold_copy_stack.rs"]
mod stack;
pub use stack::{StackedCopyCall, StackedCopyIngress, StackedCopyInstall, StackedCopyPlan};

type Result<T> = std::result::Result<T, String>;
const ARGS: [R; 6] = [R::RDI, R::RSI, R::RDX, R::RCX, R::R8, R::R9];
const PRESERVED: [R; 5] = [R::RBX, R::R12, R::R13, R::R14, R::R15];
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum FoldCopyNamespace {
    Fold,
    Formatter,
    Stream,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct FoldCopyId {
    pub namespace: FoldCopyNamespace,
    pub source: usize,
    pub observer: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum FoldCopyRoot {
    Init,
    Step,
    Finish,
    Formatter,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FoldCopyEdgeKind {
    Jump,
    BranchTrue,
    BranchFalse,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FoldCopyEdge {
    pub from: usize,
    pub to: usize,
    pub kind: FoldCopyEdgeKind,
    pub backedge: bool,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FoldCopyBranch {
    /// Exact function-relative direct target.
    pub target: usize,
    pub conditional: bool,
    pub source: Option<FoldCopyEdge>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FoldCopyBlock {
    pub block: usize,
    pub live: bool,
    pub ranked: bool,
}
#[derive(Clone, Debug)]
pub struct FoldCopyFrame {
    pub id: FoldCopyId,
    pub start: u64,
    pub end: u64,
    pub frame_bytes: usize,
    /// Full original incoming register words, including hidden pointer first.
    pub wire_words: usize,
    pub hidden_words: Option<usize>,
    pub local_words: usize,
    pub entry_block: usize,
    pub entry_jump: usize,
    /// Raw function-relative instruction offsets.
    pub blocks: BTreeMap<usize, FoldCopyBlock>,
    pub branches: BTreeMap<usize, FoldCopyBranch>,
    pub checkpoints: BTreeSet<usize>,
    pub local_writes: BTreeMap<usize, i32>,
    pub hidden_stores: BTreeMap<usize, usize>,
    pub return_sites: BTreeMap<usize, usize>,
    pub traps: BTreeSet<usize>,
}
#[derive(Clone, Copy, Debug)]
pub struct FoldCopyCall {
    pub caller: FoldCopyId,
    pub offset: usize,
    pub callee: FoldCopyId,
    /// Exact private caller's ascending hidden-buffer base displacement.
    pub hidden_base: Option<i32>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FoldCopyResult {
    Scalar(u64),
    Hidden(Vec<u64>),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FoldCopyOrigin {
    pub caller: FoldCopyId,
    pub activation: usize,
    pub offset: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FoldCopyEvent {
    /// Source arguments exclude hidden pointer. The actual CALL supplies it
    /// via the independently bound original root/caller result bank.
    Enter {
        id: FoldCopyId,
        activation: usize,
        origin: Option<FoldCopyOrigin>,
        args: Vec<u64>,
        result: FoldCopyResult,
    },
    /// One required checkpoint group per actual visit of a declared PC.
    Checkpoint {
        id: FoldCopyId,
        activation: usize,
        offset: usize,
        slots: Vec<(i32, u64)>,
        rax: Option<u64>,
        args: Vec<(usize, u64)>,
    },
    Edge {
        id: FoldCopyId,
        activation: usize,
        offset: usize,
        edge: FoldCopyEdge,
    },
    Return {
        id: FoldCopyId,
        activation: usize,
        offset: usize,
    },
}
#[derive(Clone, Debug)]
pub struct FoldCopyActivity {
    pub root: FoldCopyRoot,
    pub events: Vec<FoldCopyEvent>,
}
#[derive(Clone, Debug)]
pub struct OwnFoldCopyPlan {
    pub frames: Vec<FoldCopyFrame>,
    pub calls: Vec<FoldCopyCall>,
    pub activities: Vec<FoldCopyActivity>,
}
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct FoldCopyStats {
    pub roots: usize,
    pub nested_calls: usize,
    pub returns: usize,
    pub checkpoints: usize,
    pub blocks: usize,
    pub edges: usize,
    pub rank_headers: usize,
    pub backedges: usize,
    pub hidden_words: usize,
    pub hidden_bytes: usize,
    /// Complete positive incoming moves observed after their actual stores.
    pub stack_ingress_words: usize,
    /// Complete nested outgoing moves observed after their actual stores.
    pub stack_outgoing_words: usize,
}
#[derive(Clone, Copy)]
pub(super) struct RootBinding {
    pub(super) root: FoldCopyRoot,
    pub(super) site: Option<u64>,
    pub(super) target: (u64, u64),
}
struct Activation {
    id: FoldCopyId,
    activation: usize,
    entry_sp: u64,
    return_pc: u64,
    caller_sp: u64,
    caller_rbp: u64,
    preserved: [u64; 5],
    caller_snapshot: Vec<Option<u8>>,
    hidden: Option<u64>,
    hidden_written: usize,
    result: FoldCopyResult,
    rbp: u64,
    current_block: Option<usize>,
    expected_block: Option<usize>,
    incoming: Vec<u64>,
    stack: stack::State,
}
enum After {
    Call {
        activation: Box<Activation>,
        root: bool,
    },
    Return,
    Hidden {
        address: u64,
        word: u64,
    },
    Branch {
        offset: usize,
        branch: FoldCopyBranch,
    },
    StackWord(stack::WordStep),
    Plain,
}
fn address(rbp: u64, disp: i32) -> Result<u64> {
    rbp.checked_add_signed(i64::from(disp))
        .ok_or_else(|| "own fold Copy displacement overflow".into())
}
fn valid_disp(frame: &FoldCopyFrame, d: i32) -> bool {
    d < 0 && d.unsigned_abs() as usize <= frame.frame_bytes && d.unsigned_abs().is_multiple_of(8)
}
fn local(rbp: u64, frame: &FoldCopyFrame, disp: i32) -> Result<u64> {
    if !valid_disp(frame, disp) {
        return err("own fold Copy frame slot extent");
    }
    address(rbp, disp)
}
fn snapshot(cpu: &Cpu<'_>, lo: u64) -> Result<Vec<Option<u8>>> {
    if !(STACK_LOW..=STACK_TOP).contains(&lo) || STACK_TOP - lo > 32768 {
        return err("own fold Copy caller snapshot extent");
    }
    Ok((lo..STACK_TOP)
        .map(|p| cpu.stack.get(&p).copied())
        .collect())
}
fn actual_word(cpu: &Cpu<'_>, addr: u64, w: u64) -> Result<()> {
    if w.to_le_bytes()
        .iter()
        .enumerate()
        .any(|(i, b)| cpu.stack.get(&(addr + i as u64)) != Some(b))
    {
        return err("own fold Copy hidden result actual bytes differ");
    }
    Ok(())
}
fn branch_kind(m: M) -> bool {
    matches!(
        m,
        M::Je | M::Jne | M::Ja | M::Jae | M::Jb | M::Jbe | M::Jl | M::Jle | M::Jg | M::Jge
    )
}
fn allowed(m: M) -> bool {
    branch_kind(m)
        || matches!(
            m,
            M::Mov
                | M::Lea
                | M::Push
                | M::Pop
                | M::Add
                | M::Sub
                | M::Imul
                | M::And
                | M::Or
                | M::Xor
                | M::Not
                | M::Neg
                | M::Cmp
                | M::Test
                | M::Jmp
                | M::Sete
                | M::Setne
                | M::Seta
                | M::Setae
                | M::Setb
                | M::Setbe
                | M::Setl
                | M::Setle
                | M::Setg
                | M::Setge
                | M::Movzx
                | M::Movsx
                | M::Movsxd
                | M::Shl
                | M::Shr
                | M::Sar
                | M::Cqo
                | M::Div
                | M::Idiv
                | M::Ud2
                | M::Call
                | M::Ret
        )
}
/// Independent decoding of exact unresolved own callback text for its
/// branch map. Local E8 placeholders are not resolved here. The whole linked
/// validator re-decodes actual ranges and targets again.
#[doc(hidden)]
pub fn decode_fold_copy_branches(bytes: &[u8]) -> Result<BTreeMap<usize, FoldCopyBranch>> {
    use super::{Decoder, DecoderOptions};
    if bytes.is_empty() || bytes.len() > 1024 * 1024 {
        return err("own fold Copy raw branch decode extent");
    }
    let mut result = BTreeMap::new();
    let mut offsets = BTreeSet::new();
    let mut decoder = Decoder::with_ip(64, bytes, 0, DecoderOptions::NONE);
    while decoder.can_decode() {
        let i = decoder.decode();
        let m = i.mnemonic();
        let off = i.ip() as usize;
        if i.is_invalid()
            || !allowed(m)
            || !offsets.insert(off)
            || i.has_lock_prefix()
            || i.has_rep_prefix()
            || i.has_repne_prefix()
            || i.segment_prefix() != R::None
        {
            return err("own fold Copy raw closed instruction decode differs");
        }
        if m == M::Jmp || branch_kind(m) {
            let target = usize::try_from(Cpu::target(&i)?)
                .map_err(|_| "own fold Copy raw branch target extent")?;
            if target >= bytes.len() || branch_kind(m) && target as u64 == i.next_ip() {
                return err("own fold Copy raw direct branch target outside body");
            }
            result.insert(
                off,
                FoldCopyBranch {
                    target,
                    conditional: branch_kind(m),
                    source: None,
                },
            );
        }
    }
    if result.values().any(|b| !offsets.contains(&b.target)) {
        return err("own fold Copy raw branch target inside instruction");
    }
    Ok(result)
}
fn prologue_end(f: &FoldCopyFrame) -> usize {
    if f.frame_bytes == 0 { 4 } else { 11 }
}
fn epilogue_mov(f: &FoldCopyFrame, off: usize) -> bool {
    off.checked_add(4)
        .is_some_and(|ret| f.return_sites.contains_key(&ret))
}
fn epilogue_pop(f: &FoldCopyFrame, off: usize) -> bool {
    off.checked_add(1)
        .is_some_and(|ret| f.return_sites.contains_key(&ret))
}
fn exact_register(i: &Instruction, op: u32, reg: R) -> bool {
    i.op_kind(op) == K::Register && i.op_register(op) == reg
}
fn validate_frame_instruction(f: &FoldCopyFrame, off: usize, i: &Instruction) -> Result<()> {
    let m = i.mnemonic();
    let reg = i.op0_register().full_register();
    if off == 0 {
        if m != M::Push || !exact_register(i, 0, R::RBP) || i.len() != 1 {
            return err("own fold Copy actual prologue PUSH");
        }
    } else if off == 1 {
        if m != M::Mov
            || !exact_register(i, 0, R::RBP)
            || !exact_register(i, 1, R::RSP)
            || i.len() != 3
        {
            return err("own fold Copy actual prologue MOV");
        }
    } else if off == 4 && f.frame_bytes != 0 {
        if m != M::Sub
            || !exact_register(i, 0, R::RSP)
            || i.op1_kind() != K::Immediate32to64
            || i.immediate32to64() != f.frame_bytes as i64
            || i.len() != 7
        {
            return err("own fold Copy actual fixed frame reservation");
        }
    } else if epilogue_mov(f, off) {
        if m != M::Mov
            || !exact_register(i, 0, R::RSP)
            || !exact_register(i, 1, R::RBP)
            || i.len() != 3
        {
            return err("own fold Copy actual epilogue MOV");
        }
    } else if epilogue_pop(f, off) {
        if m != M::Pop || !exact_register(i, 0, R::RBP) || i.len() != 1 {
            return err("own fold Copy actual epilogue POP");
        }
    } else if matches!(m, M::Push | M::Pop) || matches!(reg, R::RSP | R::RBP) {
        return err("own fold Copy unauthorized frame register instruction");
    }
    Ok(())
}
pub(super) struct Watch<'p> {
    plan: &'p OwnFoldCopyPlan,
    frames: BTreeMap<FoldCopyId, &'p FoldCopyFrame>,
    sites: BTreeMap<(FoldCopyId, usize), &'p FoldCopyCall>,
    roots: BTreeMap<u64, (FoldCopyRoot, FoldCopyId)>,
    active: Vec<Activation>,
    current: Option<usize>,
    cursor: usize,
    next_activation: usize,
    pending: Option<(u64, After)>,
    stats: FoldCopyStats,
    stack: Option<stack::Catalog<'p>>,
}
impl<'p> Watch<'p> {
    pub(super) fn new(
        plan: &'p OwnFoldCopyPlan,
        bindings: &[RootBinding],
        fuel: u64,
    ) -> Result<Self> {
        Self::new_mode(plan, bindings, fuel, None, 6)
    }
    pub(super) fn new_stacked(
        plan: &'p OwnFoldCopyPlan,
        stack: &'p StackedCopyPlan,
        bindings: &[RootBinding],
        fuel: u64,
        limit: usize,
    ) -> Result<Self> {
        if !matches!(limit, 12 | 13) {
            return err("stacked Copy exact Fold12/Stream13 policy");
        }
        Self::new_mode(plan, bindings, fuel, Some(stack), limit)
    }
    fn new_mode(
        plan: &'p OwnFoldCopyPlan,
        bindings: &[RootBinding],
        fuel: u64,
        stack: Option<&'p StackedCopyPlan>,
        limit: usize,
    ) -> Result<Self> {
        let stream = limit == 13;
        if plan.frames.is_empty()
            || plan.frames.len() > 128
            || plan.calls.len() > 8192
            || plan.activities.len() > if stream { 33 } else { 259 }
            || plan
                .activities
                .iter()
                .any(|r| r.events.is_empty() || r.events.len() > 16384)
            || plan
                .activities
                .iter()
                .map(|r| r.events.len() as u64)
                .sum::<u64>()
                > fuel
        {
            return err("own fold Copy bounded descriptor/activity extent");
        }
        let mut frames = BTreeMap::new();
        let mut symbols = BTreeSet::new();
        let mut ranges = vec![];
        for f in &plan.frames {
            if f.id.source >= 64
                || f.id.observer >= 64
                || f.end <= f.start
                || f.end - f.start > 1024 * 1024
                || f.frame_bytes > 2048
                || !f.frame_bytes.is_multiple_of(16)
                || f.wire_words > limit
                || (f.id.namespace == FoldCopyNamespace::Stream) != stream
                || f.hidden_words
                    .is_some_and(|n| n == 0 || n > 32 || f.wire_words == 0)
                || f.local_words > f.frame_bytes / 8
                || f.blocks.is_empty()
                || f.blocks.len() > 256
                || f.return_sites.is_empty()
                || f.traps.len() > 257
                || frames.insert(f.id, f).is_some()
                || !symbols.insert((f.id.namespace, f.id.observer))
            {
                return err("own fold Copy exact scoped function shape");
            }
            ranges.push((f.start, f.end));
            let ids = f.blocks.values().map(|b| b.block).collect::<BTreeSet<_>>();
            if ids.len() != f.blocks.len()
                || !f
                    .blocks
                    .values()
                    .any(|b| b.block == f.entry_block && b.live)
                || f.blocks.iter().any(|(at, b)| {
                    b.live && !f.checkpoints.contains(at) || !b.live && !f.traps.contains(at)
                })
                || f.local_writes.keys().any(|at| !f.checkpoints.contains(at))
                || f.local_writes
                    .values()
                    .any(|d| !valid_disp(f, *d) || d.unsigned_abs() as usize > f.local_words * 8)
                || f.hidden_stores
                    .values()
                    .any(|n| f.hidden_words.is_none_or(|w| *n >= w))
            {
                return err("own fold Copy exact live block/local/hidden catalog");
            }
        }
        ranges.sort_unstable();
        if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
            return err("own fold Copy overlapping scoped ranges");
        }
        let mut sites = BTreeMap::new();
        for call in &plan.calls {
            let parent = *frames
                .get(&call.caller)
                .ok_or("own fold Copy caller absent")?;
            let child = *frames
                .get(&call.callee)
                .ok_or("own fold Copy callee absent")?;
            if call.callee.namespace != call.caller.namespace
                || call.hidden_base.is_some() != child.hidden_words.is_some()
                || sites.insert((call.caller, call.offset), call).is_some()
            {
                return err("own fold Copy exact local call role");
            }
            if let Some(base) = call.hidden_base {
                let words = child
                    .hidden_words
                    .ok_or("own fold Copy call hidden shape absent")?;
                let end = base
                    .checked_add((words as i32 - 1) * 8)
                    .ok_or("own fold Copy hidden result bank overflow")?;
                if !valid_disp(parent, base)
                    || !valid_disp(parent, end)
                    || end.unsigned_abs() as usize <= parent.local_words * 8
                {
                    return err("own fold Copy hidden result bank aliases source local or frame");
                }
            }
        }
        let mut roots = BTreeMap::new();
        for b in bindings {
            let f = frames
                .values()
                .find(|f| (f.start, f.end) == b.target)
                .ok_or("own fold Copy original root range absent")?;
            let (ns, observer) = if stream {
                match b.root {
                    FoldCopyRoot::Init => (FoldCopyNamespace::Stream, 0),
                    FoldCopyRoot::Step => (FoldCopyNamespace::Stream, 1),
                    _ => return err("stacked Copy Stream root role"),
                }
            } else {
                match b.root {
                    FoldCopyRoot::Init => (FoldCopyNamespace::Fold, 0),
                    FoldCopyRoot::Step => (FoldCopyNamespace::Fold, 1),
                    FoldCopyRoot::Finish => (FoldCopyNamespace::Fold, 2),
                    FoldCopyRoot::Formatter => (FoldCopyNamespace::Formatter, 0),
                }
            };
            if f.id.namespace != ns || f.id.observer != observer {
                return err("own fold Copy root namespace/index differs");
            }
            if let Some(site) = b.site
                && roots.insert(site, (b.root, f.id)).is_some()
            {
                return err("own fold Copy duplicate root site");
            }
        }
        let root_order = plan.activities.iter().map(|a| a.root).collect::<Vec<_>>();
        if !root_order.is_empty() {
            let report = bindings.iter().any(|b| b.root == FoldCopyRoot::Formatter);
            let mut required = vec![FoldCopyRoot::Init];
            required.extend(std::iter::repeat_n(
                FoldCopyRoot::Step,
                root_order
                    .iter()
                    .filter(|r| **r == FoldCopyRoot::Step)
                    .count(),
            ));
            if !stream {
                required.push(FoldCopyRoot::Finish);
            }
            if report {
                required.push(FoldCopyRoot::Formatter);
            }
            if root_order != required {
                return err("own fold Copy original ordered root activities differ");
            }
        }
        let stack = stack
            .map(|s| stack::Catalog::new(s, &frames, &sites))
            .transpose()?;
        Ok(Self {
            plan,
            frames,
            sites,
            roots,
            active: vec![],
            current: None,
            cursor: 0,
            next_activation: 0,
            pending: None,
            stats: FoldCopyStats::default(),
            stack,
        })
    }
    /// Decode actual linked ranges and validate every static map entry
    /// against an instruction boundary and original scoped target.
    pub(super) fn validate(&self, image: &Image<'_>) -> Result<()> {
        for f in self.frames.values() {
            if image.entry >= f.start && image.entry < f.end {
                return err("own fold Copy source body is process entry");
            }
            let mut pc = f.start;
            let mut offsets = BTreeSet::new();
            let block_offsets = f
                .blocks
                .iter()
                .map(|(off, b)| (b.block, *off))
                .collect::<BTreeMap<_, _>>();
            while pc < f.end {
                let i = image.instr(pc)?;
                let off = (pc - f.start) as usize;
                if i.next_ip() > f.end || !allowed(i.mnemonic()) || !offsets.insert(off) {
                    return err("own fold Copy actual closed instruction extent");
                }
                validate_frame_instruction(f, off, &i)?;
                if let Some(s) = &self.stack {
                    s.validate(f, off, &i)?;
                }
                match i.mnemonic() {
                    M::Call => {
                        let s = self
                            .sites
                            .get(&(f.id, off))
                            .ok_or("own fold Copy unlisted actual static call")?;
                        if i.len() != 5 || Cpu::target(&i)? != self.frames[&s.callee].start {
                            return err("own fold Copy actual direct E8 target");
                        }
                    }
                    M::Ret => {
                        if !f.return_sites.contains_key(&off) || i.len() != 1 {
                            return err("own fold Copy unlisted actual return");
                        }
                    }
                    M::Ud2 => {
                        if !f.traps.contains(&off) {
                            return err("own fold Copy unlisted actual trap");
                        }
                    }
                    m if m == M::Jmp || branch_kind(m) => {
                        let b = f
                            .branches
                            .get(&off)
                            .ok_or("own fold Copy unlisted actual branch")?;
                        if b.conditional != branch_kind(m)
                            || b.target as u64 >= f.end - f.start
                            || Cpu::target(&i)? != f.start + b.target as u64
                            || b.conditional && i.next_ip() == f.start + b.target as u64
                        {
                            return err("own fold Copy actual branch target differs");
                        }
                        if let Some(e) = b.source {
                            if block_offsets.get(&e.to) != Some(&b.target)
                                || !block_offsets.contains_key(&e.from)
                                || (e.kind == FoldCopyEdgeKind::BranchTrue) != (m == M::Jne)
                                || (e.kind != FoldCopyEdgeKind::BranchTrue) != (m == M::Jmp)
                            {
                                return err("own fold Copy actual original CFG edge differs");
                            }
                        } else if f.blocks.contains_key(&b.target)
                            && (off != f.entry_jump
                                || block_offsets.get(&f.entry_block) != Some(&b.target)
                                || m != M::Jmp)
                        {
                            return err("own fold Copy internal branch enters original block");
                        }
                    }
                    _ => {}
                }
                if let Some(d) = f.local_writes.get(&off)
                    && (i.mnemonic() != M::Mov
                        || i.op0_kind() != K::Memory
                        || i.op1_kind() != K::Register
                        || i.memory_base() != R::RBP
                        || i.memory_index() != R::None
                        || i.memory_displacement64() as i64 != i64::from(*d)
                        || Cpu::width(&i, 0)? != 8)
                {
                    return err("own fold Copy static local write differs");
                }
                if f.hidden_stores.contains_key(&off)
                    && (i.mnemonic() != M::Mov
                        || i.op0_kind() != K::Memory
                        || i.memory_base() != R::RDX
                        || i.memory_index() != R::None
                        || i.op1_register() != R::RAX
                        || Cpu::width(&i, 0)? != 8)
                {
                    return err("own fold Copy static hidden write differs");
                }
                pc = i.next_ip();
            }
            if pc != f.end
                || !offsets.contains(&0)
                || !offsets.contains(&1)
                || f.frame_bytes != 0 && !offsets.contains(&4)
                || f.blocks
                    .keys()
                    .chain(f.checkpoints.iter())
                    .chain(f.traps.iter())
                    .chain(f.local_writes.keys())
                    .chain(f.hidden_stores.keys())
                    .chain(f.return_sites.keys())
                    .chain(f.branches.keys())
                    .any(|at| !offsets.contains(at))
                || self
                    .sites
                    .keys()
                    .filter(|(id, _)| *id == f.id)
                    .any(|(_, at)| !offsets.contains(at))
                || f.branches.values().any(|b| !offsets.contains(&b.target))
                || f.branches.get(&f.entry_jump).is_none_or(|b| {
                    b.conditional
                        || b.source.is_some()
                        || block_offsets.get(&f.entry_block) != Some(&b.target)
                })
            {
                return err("own fold Copy metadata not on actual instruction boundary");
            }
            if let Some(s) = &self.stack {
                s.coverage(f.id, &offsets)?;
            }
            for (&at, &block) in &f.return_sites {
                if !block_offsets.contains_key(&block)
                    || at < 4
                    || !offsets.contains(&(at - 4))
                    || !offsets.contains(&(at - 1))
                    || image.instr(f.start + at as u64)?.mnemonic() != M::Ret
                {
                    return err("own fold Copy return/epilogue catalog differs");
                }
            }
            for at in &f.traps {
                if image.instr(f.start + *at as u64)?.mnemonic() != M::Ud2 {
                    return err("own fold Copy declared trap is not actual trap");
                }
            }
            for &at in f.branches.keys() {
                let i = image.instr(f.start + at as u64)?;
                if i.mnemonic() != M::Jmp && !branch_kind(i.mnemonic()) {
                    return err("own fold Copy declared branch is not actual branch");
                }
            }
            for (&(id, at), s) in &self.sites {
                if id == f.id {
                    let i = image.instr(f.start + at as u64)?;
                    if i.mnemonic() != M::Call || Cpu::target(&i)? != self.frames[&s.callee].start {
                        return err("own fold Copy declared call is not actual call");
                    }
                }
            }
        }
        for (&pc, &(_, id)) in &self.roots {
            let i = image.instr(pc)?;
            if i.mnemonic() != M::Call || i.len() != 5 || Cpu::target(&i)? != self.frames[&id].start
            {
                return err("own fold Copy original caller root E8 differs");
            }
        }
        Ok(())
    }
    fn event(&mut self) -> Result<FoldCopyEvent> {
        let r = self.current.ok_or("own fold Copy source activity absent")?;
        let e = self.plan.activities[r]
            .events
            .get(self.cursor)
            .cloned()
            .ok_or("own fold Copy extra actual source checkpoint")?;
        self.cursor += 1;
        Ok(e)
    }
    fn entering(
        &mut self,
        cpu: &Cpu<'_>,
        i: &Instruction,
        id: FoldCopyId,
        origin: Option<FoldCopyOrigin>,
        hidden_base: Option<i32>,
    ) -> Result<Activation> {
        let f = self.frames[&id];
        let FoldCopyEvent::Enter {
            id: want,
            activation,
            origin: expected_origin,
            args,
            result,
        } = self.event()?
        else {
            return err("own fold Copy actual call out of source chronology");
        };
        if want != id
            || activation != self.next_activation
            || expected_origin != origin
            || args.len() + usize::from(f.hidden_words.is_some()) != f.wire_words
            || i.mnemonic() != M::Call
            || i.len() != 5
            || Cpu::target(i)? != f.start
            || self.active.len() >= 8
        {
            return err("own fold Copy actual call/source activation differs");
        }
        let hidden = match (&result, f.hidden_words) {
            (FoldCopyResult::Scalar(_), None) => None,
            (FoldCopyResult::Hidden(words), Some(n)) if words.len() == n => Some(cpu.reg(R::RDI)?),
            _ => return err("own fold Copy actual result role differs"),
        };
        let sp = cpu.reg(R::RSP)?;
        let caller_rbp = cpu.reg(R::RBP)?;
        if !sp.is_multiple_of(16) || !(STACK_TOP - 32768..=STACK_TOP).contains(&sp) {
            return err("own fold Copy caller stack geometry");
        }
        if let Some(h) = hidden {
            if h < sp + f.wire_words.saturating_sub(6) as u64 * 8
                || !h.is_multiple_of(8)
                || h.checked_add(f.hidden_words.unwrap() as u64 * 8)
                    .is_none_or(|end| end > STACK_TOP)
            {
                return err("own fold Copy caller hidden destination extent");
            }
            if let Some(base) = hidden_base {
                let parent = self
                    .active
                    .last()
                    .ok_or("own fold Copy hidden parent absent")?;
                if h != local(parent.rbp, self.frames[&parent.id], base)? {
                    return err("own fold Copy actual private hidden destination differs");
                }
            } else if origin.is_some() {
                return err("own fold Copy nested hidden destination unbound");
            }
        } else if hidden_base.is_some() {
            return err("own fold Copy scalar call has hidden bank");
        }
        let mut incoming = vec![];
        for (index, word) in args.into_iter().enumerate() {
            let ordinal = index + usize::from(hidden.is_some());
            let got = if ordinal < 6 {
                cpu.reg(ARGS[ordinal])?
            } else {
                let slot = sp
                    .checked_add((ordinal - 6) as u64 * 8)
                    .ok_or("stacked Copy caller stack slot overflow")?;
                if self.stack.is_none() || slot.checked_add(8).is_none_or(|end| end > STACK_TOP) {
                    return err("stacked Copy caller stack argument outside area");
                }
                let w = cpu.mem(slot, 8)?;
                incoming.push(w);
                w
            };
            if got != word {
                return err("own fold Copy actual original call argument differs");
            }
        }
        let mut preserved = [0; 5];
        for (p, r) in preserved.iter_mut().zip(PRESERVED) {
            *p = cpu.reg(r)?;
        }
        self.next_activation += 1;
        Ok(Activation {
            id,
            activation,
            entry_sp: sp - 8,
            return_pc: i.next_ip(),
            caller_sp: sp,
            caller_rbp,
            preserved,
            caller_snapshot: snapshot(cpu, sp)?,
            hidden,
            hidden_written: 0,
            result,
            rbp: sp - 16,
            current_block: None,
            expected_block: Some(f.entry_block),
            incoming,
            stack: stack::State::default(),
        })
    }
    fn checkpoint(&mut self, cpu: &Cpu<'_>, id: FoldCopyId, off: usize) -> Result<()> {
        let f = self.frames[&id];
        let FoldCopyEvent::Checkpoint {
            id: expected,
            activation,
            offset,
            slots,
            rax,
            args,
        } = self.event()?
        else {
            return err("own fold Copy required actual checkpoint missing/out of order");
        };
        let a = self
            .active
            .last_mut()
            .ok_or("own fold Copy missing checkpoint activation")?;
        if expected != id
            || activation != a.activation
            || offset != off
            || cpu.reg(R::RBP)? != a.rbp
        {
            return err("own fold Copy checkpoint source activation/PC differs");
        }
        if slots.len() > 256 || args.len() > 6 {
            return err("own fold Copy checkpoint extent");
        }
        let mut seen = BTreeSet::new();
        for (d, w) in slots {
            if !seen.insert(d) || cpu.mem(local(a.rbp, f, d)?, 8)? != w {
                return err("own fold Copy actual checkpoint word differs");
            }
        }
        if rax.is_some_and(|w| cpu.reg(R::RAX) != Ok(w)) {
            return err("own fold Copy actual checkpoint RAX differs");
        }
        let mut seen = BTreeSet::new();
        for (i, w) in args {
            if i >= 6 || !seen.insert(i) || cpu.reg(ARGS[i])? != w {
                return err("own fold Copy actual checkpoint argument differs");
            }
        }
        if let Some(b) = f.blocks.get(&off) {
            if !b.live || a.expected_block.take() != Some(b.block) {
                return err("own fold Copy extra/reordered actual original block");
            }
            a.current_block = Some(b.block);
            self.stats.blocks += 1;
            self.stats.rank_headers += usize::from(b.ranked);
        }
        self.stats.checkpoints += 1;
        Ok(())
    }
    pub(super) fn before(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<()> {
        if self.pending.is_some() {
            return err("own fold Copy incomplete prior instruction observation");
        }
        if self.active.is_empty() {
            if let Some(&(role, id)) = self.roots.get(&i.ip()) {
                if self.current.is_some()
                    || self
                        .plan
                        .activities
                        .get(self.stats.roots)
                        .is_none_or(|r| r.root != role)
                {
                    return err("own fold Copy unexpected actual root activity");
                }
                self.current = Some(self.stats.roots);
                self.cursor = 0;
                self.next_activation = 0;
                let activation = self.entering(cpu, i, id, None, None)?;
                self.pending = Some((
                    i.ip(),
                    After::Call {
                        activation: Box::new(activation),
                        root: true,
                    },
                ));
            } else if self
                .frames
                .values()
                .any(|f| f.start <= i.ip() && i.ip() < f.end)
                || i.mnemonic() == M::Call
                    && self.frames.values().any(|f| Cpu::target(i) == Ok(f.start))
            {
                return err("own fold Copy untracked actual conditional closure entry");
            }
            return Ok(());
        }
        let a = self.active.last().unwrap();
        let id = a.id;
        let f = self.frames[&id];
        if i.ip() < f.start || i.ip() >= f.end {
            return err("own fold Copy actual PC escaped active frame");
        }
        let off = (i.ip() - f.start) as usize;
        if off >= prologue_end(f)
            && !epilogue_pop(f, off)
            && i.mnemonic() != M::Ret
            && (cpu.reg(R::RBP)? != a.rbp || cpu.reg(R::RSP)? != a.rbp - f.frame_bytes as u64)
        {
            return err("own fold Copy actual private SP/RBP geometry");
        }
        if epilogue_pop(f, off) && (cpu.reg(R::RBP)? != a.rbp || cpu.reg(R::RSP)? != a.rbp) {
            return err("own fold Copy actual saved frame pop differs");
        }
        if f.blocks.get(&off).is_some_and(|b| !b.live) {
            return err("own fold Copy actual proof-dead block executed");
        }
        if f.checkpoints.contains(&off) {
            self.checkpoint(cpu, id, off)?;
        }
        let a = self.active.last().unwrap();
        let stacked = self
            .stack
            .as_ref()
            .map(|s| s.before(f, a, off, cpu))
            .transpose()?
            .flatten();
        let after = match i.mnemonic() {
            M::Call => {
                let s = *self
                    .sites
                    .get(&(id, off))
                    .ok_or("own fold Copy unlisted actual nested call")?;
                if a.expected_block.is_some() || a.current_block.is_none() {
                    return err("own fold Copy call outside original block");
                }
                let origin = FoldCopyOrigin {
                    caller: id,
                    activation: a.activation,
                    offset: off,
                };
                if let Some(stack) = &self.stack {
                    stack.check_call(f, a, off)?;
                    self.active.last_mut().unwrap().stack.consumed();
                }
                let activation = self.entering(cpu, i, s.callee, Some(origin), s.hidden_base)?;
                After::Call {
                    activation: Box::new(activation),
                    root: false,
                }
            }
            M::Ret => {
                let activation = a.activation;
                if cpu.reg(R::RSP)? != a.entry_sp
                    || cpu.reg(R::RBP)? != a.caller_rbp
                    || cpu.mem(a.entry_sp, 8)? != a.return_pc
                    || a.expected_block.is_some()
                    || f.return_sites.get(&off).copied() != a.current_block
                    || a.hidden_written != f.hidden_words.unwrap_or(0)
                    || !a.stack.complete()
                {
                    return err("own fold Copy actual return/frame/source block differs");
                }
                let wanted = match &a.result {
                    FoldCopyResult::Scalar(w) => *w,
                    FoldCopyResult::Hidden(_) => 0,
                };
                if cpu.reg(R::RAX)? != wanted {
                    return err("own fold Copy full scalar/hidden sentinel result differs");
                }
                if self.event()?
                    != (FoldCopyEvent::Return {
                        id,
                        activation,
                        offset: off,
                    })
                {
                    return err("own fold Copy actual return out of source chronology");
                }
                After::Return
            }
            M::Ud2 => return err("own fold Copy actual guard/dead trap reached"),
            m if m == M::Jmp || branch_kind(m) => {
                if !a.stack.complete() {
                    return err("stacked Copy branch during outgoing epoch");
                }
                let branch = *f
                    .branches
                    .get(&off)
                    .ok_or("own fold Copy actual branch absent")?;
                After::Branch {
                    offset: off,
                    branch,
                }
            }
            _ => {
                let mut after = stacked.map_or(After::Plain, After::StackWord);
                if i.op0_kind() == K::Memory || i.op1_kind() == K::Memory {
                    let addr = cpu.addr(i)?;
                    if let Some(&lane) = f.hidden_stores.get(&off) {
                        let h = a
                            .hidden
                            .ok_or("own fold Copy actual hidden pointer absent")?;
                        let FoldCopyResult::Hidden(words) = &a.result else {
                            return err("own fold Copy scalar hidden store");
                        };
                        let word = *words
                            .get(lane)
                            .ok_or("own fold Copy hidden lane outside source shape")?;
                        if lane != a.hidden_written
                            || addr != h + 8 * lane as u64
                            || i.mnemonic() != M::Mov
                            || i.op0_kind() != K::Memory
                            || i.op1_register() != R::RAX
                            || i.memory_base() != R::RDX
                            || i.memory_index() != R::None
                            || Cpu::width(i, 0)? != 8
                            || cpu.reg(R::RAX)? != word
                        {
                            return err("own fold Copy actual hidden store lane/value differs");
                        }
                        after = After::Hidden {
                            address: addr,
                            word,
                        };
                    } else if !stacked.is_some_and(|s| s.positive_read()) {
                        if i.memory_base() != R::RBP
                            || i.memory_index() != R::None
                            || cpu.reg(R::RBP)? != a.rbp
                            || addr < a.rbp - f.frame_bytes as u64
                            || addr.checked_add(8).is_none_or(|end| end > a.rbp)
                            || !addr.is_multiple_of(8)
                            || (i.mnemonic() != M::Lea
                                && Cpu::width(i, if i.op0_kind() == K::Memory { 0 } else { 1 })?
                                    != 8)
                        {
                            return err("own fold Copy unauthorized actual memory access");
                        }
                        if i.op0_kind() == K::Memory && addr >= a.rbp - f.local_words as u64 * 8 {
                            let expected = f
                                .local_writes
                                .get(&off)
                                .ok_or("own fold Copy source local write outside exact site")?;
                            if addr != local(a.rbp, f, *expected)? {
                                return err(
                                    "own fold Copy actual source local write address differs",
                                );
                            }
                        }
                    }
                }
                after
            }
        };
        self.pending = Some((i.ip(), after));
        Ok(())
    }
    /// Observe the real instruction after the existing outer scratch access
    /// hook consumed its events. No Cpu::step or fake memory event here.
    pub(super) fn after(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<()> {
        let Some((ip, action)) = self.pending.take() else {
            return Ok(());
        };
        if ip != i.ip() {
            return err("own fold Copy before/after instruction identity");
        }
        match action {
            After::Call {
                activation: a,
                root,
            } => {
                if cpu.ip != self.frames[&a.id].start
                    || cpu.reg(R::RSP)? != a.entry_sp
                    || cpu.mem(a.entry_sp, 8)? != a.return_pc
                    || cpu.reg(R::RBP)? != a.caller_rbp
                {
                    return err("own fold Copy actual CALL transfer differs");
                }
                self.active.push(*a);
                if root {
                    self.stats.roots += 1;
                } else {
                    self.stats.nested_calls += 1;
                }
            }
            After::Return => {
                let a = self
                    .active
                    .pop()
                    .ok_or("own fold Copy actual return without activation")?;
                if cpu.ip != a.return_pc
                    || cpu.reg(R::RSP)? != a.caller_sp
                    || cpu.reg(R::RBP)? != a.caller_rbp
                {
                    return err("own fold Copy actual RET transfer differs");
                }
                let mut expected = a.caller_snapshot;
                if let Some(h) = a.hidden {
                    let FoldCopyResult::Hidden(words) = &a.result else {
                        return err("own fold Copy return hidden role");
                    };
                    for (lane, word) in words.iter().enumerate() {
                        let addr = h + lane as u64 * 8;
                        actual_word(cpu, addr, *word)?;
                        let off = usize::try_from(addr - a.caller_sp)
                            .map_err(|_| "own fold Copy result bank offset")?;
                        let dst = expected
                            .get_mut(off..off + 8)
                            .ok_or("own fold Copy result bank outside caller")?;
                        for (b, w) in dst.iter_mut().zip(word.to_le_bytes()) {
                            *b = Some(w);
                        }
                    }
                }
                if snapshot(cpu, a.caller_sp)? != expected
                    || PRESERVED
                        .iter()
                        .zip(a.preserved)
                        .any(|(r, w)| cpu.reg(*r) != Ok(w))
                {
                    return err("own fold Copy caller bytes or preserved registers changed");
                }
                self.stats.returns += 1;
                if self.active.is_empty() {
                    let root = self
                        .current
                        .take()
                        .ok_or("own fold Copy root return without activity")?;
                    if self.cursor != self.plan.activities[root].events.len() {
                        return err("own fold Copy incomplete original root chronology");
                    }
                }
            }
            After::Hidden { address, word } => {
                actual_word(cpu, address, word)?;
                self.active
                    .last_mut()
                    .ok_or("own fold Copy hidden write activation")?
                    .hidden_written += 1;
                self.stats.hidden_words += 1;
                self.stats.hidden_bytes += 8;
            }
            After::Branch { offset, branch } => {
                let a = self
                    .active
                    .last()
                    .ok_or("own fold Copy branch activation")?;
                let id = a.id;
                let target = self.frames[&id].start + branch.target as u64;
                let took = cpu.ip == target;
                if !took && (!branch.conditional || cpu.ip != i.next_ip()) {
                    return err("own fold Copy actual decoded branch transfer differs");
                }
                if took && let Some(edge) = branch.source {
                    let activation = a.activation;
                    if a.current_block != Some(edge.from) || a.expected_block.is_some() {
                        return err("own fold Copy original edge from wrong source block");
                    }
                    if self.event()?
                        != (FoldCopyEvent::Edge {
                            id,
                            activation,
                            offset,
                            edge,
                        })
                    {
                        return err("own fold Copy actual original edge/rank chronology differs");
                    }
                    self.active.last_mut().unwrap().expected_block = Some(edge.to);
                    self.stats.edges += 1;
                    self.stats.backedges += usize::from(edge.backedge);
                }
            }
            After::StackWord(step) => {
                if cpu.ip != i.next_ip() {
                    return err("stacked Copy word instruction transfer differs");
                }
                self.active
                    .last_mut()
                    .ok_or("stacked Copy word activation absent")?
                    .stack
                    .after(cpu, step)?;
                match step.completed_store() {
                    Some(stack::StoreKind::Ingress) => self.stats.stack_ingress_words += 1,
                    Some(stack::StoreKind::Outgoing) => self.stats.stack_outgoing_words += 1,
                    None => {}
                }
            }
            After::Plain => {
                if cpu.ip != i.next_ip() {
                    return err("own fold Copy untracked actual control transfer");
                }
            }
        }
        if let Some(a) = self.active.last() {
            let f = self.frames[&a.id];
            if !(f.start..f.end).contains(&cpu.ip)
                || cpu.reg(R::RSP)? < STACK_TOP - 32768
                || cpu.reg(R::RSP)? > STACK_TOP
            {
                return err("own fold Copy actual control/stack escaped activation");
            }
        }
        Ok(())
    }
    pub(super) fn finish(&self) -> Result<FoldCopyStats> {
        if !self.active.is_empty()
            || self.current.is_some()
            || self.pending.is_some()
            || self.stats.roots != self.plan.activities.len()
            || self.stats.returns != self.stats.roots + self.stats.nested_calls
        {
            return err("own fold Copy incomplete original source activity at exit");
        }
        Ok(self.stats)
    }
}

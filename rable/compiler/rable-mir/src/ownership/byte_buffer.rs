//! Typed operation IR for the first single-owner byte-buffer profile.
//!
//! This is an independent, staged CFG with restricted source lowering, no executable
//! MIR representation, encoder, or native admission. Structural checking
//! generates ownership events directly from operations; it is NOT VC checking.
use super::cfg::{Event, FlowState, Issue as OwnershipIssue, Location};
use super::{Access, Frame, OwnedPlace};
use crate::{BlockId, Local, LocalId, Ty};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

mod source;
pub use source::{lower_source, lower_source_file, lower_source_multi};

/// Maximum number of distinct declared physical owner locals in the staged profile.
pub const MAX_OWNERS: usize = 4;
pub const MAX_FILES: usize = 1;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnerKind {
    Bytes,
    Text,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LocalType {
    Owner,
    /// A separate linear read-only file capability, not a byte-buffer owner or scalar.
    File,
    U8,
    U64,
    Bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Operand {
    Local(LocalId),
    U8(u8),
    U64(u64),
    Bool(bool),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Op {
    Assign {
        dest: LocalId,
        value: Operand,
    },
    Eq {
        dest: LocalId,
        left: Operand,
        right: Operand,
    },
    /// Status 0 = byte read, 1 = EOF, 2 = host error. The byte is zero
    /// on non-success. Both distinct slots are written on normal return.
    ReadStdinByte {
        byte: LocalId,
        status: LocalId,
    },
    /// True exactly when one byte was written.
    WriteStdoutByte {
        byte: Operand,
        success: LocalId,
    },
    /// Creates a logically empty live owner without native allocation.
    Empty {
        owner: LocalId,
    },
    /// Absolute capacity request: <= current cap succeeds unchanged.
    ReserveTo {
        owner: LocalId,
        capacity: Operand,
        success: LocalId,
    },
    /// Appends into reserved capacity; full means false, unchanged.
    Push {
        owner: LocalId,
        byte: Operand,
        success: LocalId,
    },
    /// Append the entire initialized prefix of a distinct same-kind source.
    /// Both owners retain their identities. Checked length <= 1 MiB;
    /// enough capacity succeeds deterministically, otherwise exact growth
    /// either succeeds or returns false with both owners unchanged.
    AppendOwner {
        dst: LocalId,
        src: LocalId,
        success: LocalId,
    },
    Len {
        owner: LocalId,
        dest: LocalId,
    },
    /// Test UTF-8 validity of exactly the initialized byte prefix (empty is valid).
    /// A shared access; never modifies length, capacity or bytes.
    Utf8Valid {
        owner: LocalId,
        dest: LocalId,
    },
    /// Retag a byte owner as text; the proof must establish valid UTF-8 of
    /// exactly the initialized prefix. Does not change the physical local.
    IntoText {
        owner: LocalId,
    },
    /// Consume the text view and return the same byte owner.
    IntoBytes {
        owner: LocalId,
    },
    /// Requires a separate proof of index < initialized length.
    At {
        owner: LocalId,
        index: Operand,
        dest: LocalId,
    },
    /// Shared application pathname policy: initialized bytes, strict UTF-8,
    /// 1..=4095 bytes, no interior NUL. No host interaction.
    PathValid {
        path: LocalId,
        dest: LocalId,
    },
    /// Exclusive read into Bytes spare capacity. Proof must establish positive
    /// request <= spare; the separate acyclic pilot admits only request=1.
    /// Status 0/1/2 is Data/EOF/error;
    /// actual is initialized on every ordinary edge, zero on EOF/error.
    FileReadInto {
        file: LocalId,
        owner: LocalId,
        requested: Operand,
        actual: LocalId,
        status: LocalId,
    },
    /// Consumes a live File on both ordinary success/error results.
    FileClose {
        file: LocalId,
        success: LocalId,
    },
    /// Consumes the live owner; a host release failure has no normal successor.
    Drop {
        owner: LocalId,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Exit {
    Goto(BlockId),
    Branch {
        condition: Operand,
        then_block: BlockId,
        else_block: BlockId,
    },
    /// Consuming UTF-8 test: same live owner becomes Text on the Ok edge,
    /// remains Bytes on Err, with identical initialized prefix and identity.
    TryIntoText {
        owner: LocalId,
        ok_block: BlockId,
        err_block: BlockId,
    },
    /// Borrows a live path buffer. Ok creates the sole fresh File; Err
    /// initializes a separate u8 error payload. The path is never consumed.
    TryOpenReadonly {
        path: LocalId,
        file: LocalId,
        error: LocalId,
        ok_block: BlockId,
        err_block: BlockId,
    },
    Return(Option<Operand>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Block {
    pub ops: Vec<Op>,
    pub exit: Exit,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BufferFunction {
    /// At most four Owner locals in the staged profile; legacy admission allows one. Neither parameters nor return may own a buffer.
    pub locals: Vec<LocalType>,
    pub params: Vec<LocalId>,
    /// None denotes a unit return.
    pub return_type: Option<LocalType>,
    pub entry: BlockId,
    pub blocks: Vec<Block>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Issue {
    Ownership(OwnershipIssue),
    OwnerCount,
    WrongOwnerKind,
    DifferentOwnerKinds,
    InvalidLocal,
    OwnerOperand,
    WrongType,
    InvalidParameter,
    InvalidReturn,
    InvalidEntry,
    InvalidSuccessor,
    UninitializedScalar,
    AliasedReadOutputs,
    AliasedOwners,
    AliasedSuccessors,
    IoOperationCount,
    IoCycle,
    OwningResultCycle,
    FileProfile,
    FileCount,
    FileOperationCount,
    FileNotLive,
    FileAlreadyLive,
    FileJoin,
    LiveFileAtReturn,
    FileCycle,
    FileErrorPayloadWrite,
    InvalidFileRequest,
}

impl From<OwnershipIssue> for Issue {
    fn from(issue: OwnershipIssue) -> Self {
        Self::Ownership(issue)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Diagnostic {
    pub location: Location,
    pub issue: Issue,
}

type Result<T> = std::result::Result<T, Issue>;
type CheckResult<T> = std::result::Result<T, Diagnostic>;

fn diag(location: Location, issue: impl Into<Issue>) -> Diagnostic {
    Diagnostic {
        location,
        issue: issue.into(),
    }
}

impl BufferFunction {
    fn local_type(&self, id: LocalId) -> Result<LocalType> {
        self.locals.get(id).copied().ok_or(Issue::InvalidLocal)
    }

    fn operand_type(&self, operand: Operand) -> Result<LocalType> {
        let ty = match operand {
            Operand::Local(id) => self.local_type(id)?,
            Operand::U8(_) => LocalType::U8,
            Operand::U64(_) => LocalType::U64,
            Operand::Bool(_) => LocalType::Bool,
        };
        if matches!(ty, LocalType::Owner | LocalType::File) {
            return Err(Issue::OwnerOperand);
        }
        Ok(ty)
    }

    fn expect_local(&self, local: LocalId, ty: LocalType) -> Result<()> {
        if self.local_type(local)? != ty {
            return Err(Issue::WrongType);
        }
        Ok(())
    }

    fn expect_operand(&self, op: Operand, ty: LocalType) -> Result<()> {
        if self.operand_type(op)? != ty {
            return Err(Issue::WrongType);
        }
        Ok(())
    }

    fn check_op(&self, op: &Op) -> Result<()> {
        match *op {
            Op::Assign { dest, value } => self.expect_local(dest, self.operand_type(value)?),
            Op::Eq { dest, left, right } => {
                self.expect_local(dest, LocalType::Bool)?;
                self.expect_operand(right, self.operand_type(left)?)
            }
            Op::ReadStdinByte { byte, status } => {
                self.expect_local(byte, LocalType::U8)?;
                self.expect_local(status, LocalType::U8)?;
                if byte == status {
                    return Err(Issue::AliasedReadOutputs);
                }
                Ok(())
            }
            Op::WriteStdoutByte { byte, success } => {
                self.expect_operand(byte, LocalType::U8)?;
                self.expect_local(success, LocalType::Bool)
            }
            Op::Empty { owner }
            | Op::Drop { owner }
            | Op::IntoText { owner }
            | Op::IntoBytes { owner } => self.expect_local(owner, LocalType::Owner),
            Op::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                self.expect_local(owner, LocalType::Owner)?;
                self.expect_operand(capacity, LocalType::U64)?;
                self.expect_local(success, LocalType::Bool)
            }
            Op::Push {
                owner,
                byte,
                success,
            } => {
                self.expect_local(owner, LocalType::Owner)?;
                self.expect_operand(byte, LocalType::U8)?;
                self.expect_local(success, LocalType::Bool)
            }
            Op::AppendOwner { dst, src, success } => {
                self.expect_local(dst, LocalType::Owner)?;
                self.expect_local(src, LocalType::Owner)?;
                self.expect_local(success, LocalType::Bool)?;
                if dst == src {
                    return Err(Issue::AliasedOwners);
                }
                Ok(())
            }
            Op::Len { owner, dest } => {
                self.expect_local(owner, LocalType::Owner)?;
                self.expect_local(dest, LocalType::U64)
            }
            Op::Utf8Valid { owner, dest } => {
                self.expect_local(owner, LocalType::Owner)?;
                self.expect_local(dest, LocalType::Bool)
            }
            Op::At { owner, index, dest } => {
                self.expect_local(owner, LocalType::Owner)?;
                self.expect_operand(index, LocalType::U64)?;
                self.expect_local(dest, LocalType::U8)
            }
            Op::PathValid { path, dest } => {
                self.expect_local(path, LocalType::Owner)?;
                self.expect_local(dest, LocalType::Bool)
            }
            Op::FileReadInto {
                file,
                owner,
                requested,
                actual,
                status,
            } => {
                self.expect_local(file, LocalType::File)?;
                self.expect_local(owner, LocalType::Owner)?;
                self.expect_operand(requested, LocalType::U64)?;
                self.expect_local(actual, LocalType::U64)?;
                self.expect_local(status, LocalType::U8)?;
                if requested == Operand::Local(actual) {
                    return Err(Issue::AliasedReadOutputs);
                }
                if requested == Operand::U64(0) {
                    return Err(Issue::InvalidFileRequest);
                }
                Ok(())
            }
            Op::FileClose { file, success } => {
                self.expect_local(file, LocalType::File)?;
                self.expect_local(success, LocalType::Bool)
            }
        }
    }

    fn check_exit(&self, exit: &Exit) -> Result<()> {
        match *exit {
            Exit::Branch { condition, .. } => self.expect_operand(condition, LocalType::Bool),
            Exit::TryIntoText {
                owner,
                ok_block,
                err_block,
            } => {
                self.expect_local(owner, LocalType::Owner)?;
                if ok_block == err_block {
                    return Err(Issue::AliasedSuccessors);
                }
                Ok(())
            }
            Exit::TryOpenReadonly {
                path,
                file,
                error,
                ok_block,
                err_block,
            } => {
                self.expect_local(path, LocalType::Owner)?;
                self.expect_local(file, LocalType::File)?;
                self.expect_local(error, LocalType::U8)?;
                if ok_block == err_block {
                    return Err(Issue::AliasedSuccessors);
                }
                Ok(())
            }
            Exit::Return(value) => {
                if value.map(|v| self.operand_type(v)).transpose()? != self.return_type {
                    return Err(Issue::InvalidReturn);
                }
                Ok(())
            }
            Exit::Goto(_) => Ok(()),
        }
    }
}

fn successors(exit: &Exit) -> [Option<BlockId>; 2] {
    match *exit {
        Exit::Goto(to) => [Some(to), None],
        Exit::Branch {
            then_block,
            else_block,
            ..
        } => [Some(then_block), Some(else_block)],
        Exit::TryIntoText {
            ok_block,
            err_block,
            ..
        }
        | Exit::TryOpenReadonly {
            ok_block,
            err_block,
            ..
        } => [Some(ok_block), Some(err_block)],
        Exit::Return(_) => [None, None],
    }
}

#[derive(Clone)]
struct Flow<'a> {
    owner: FlowState<'a>,
    kinds: BTreeMap<LocalId, OwnerKind>,
    scalars: BTreeSet<LocalId>,
    /// Independent resource domain. No file slot participates in buffer loans.
    files: BTreeSet<LocalId>,
}

impl Flow<'_> {
    fn read(&self, value: Operand) -> Result<()> {
        if let Operand::Local(id) = value
            && !self.scalars.contains(&id)
        {
            return Err(Issue::UninitializedScalar);
        }
        Ok(())
    }

    fn access(&mut self, local: LocalId, mode: Access) -> Result<()> {
        self.owner.step(&Event::Access {
            place: OwnedPlace::local(local),
            mode,
        })?;
        Ok(())
    }

    fn require_kind(&self, local: LocalId, kind: OwnerKind) -> Result<()> {
        if self.kinds.get(&local) != Some(&kind) {
            return Err(Issue::WrongOwnerKind);
        }
        Ok(())
    }

    /// The ownership trace is derived here, not passed as an untrusted
    /// sidecar. Status/destination writes occur on every normal successor.
    fn apply(&mut self, op: &Op) -> Result<()> {
        match *op {
            Op::Assign { dest, value } => {
                self.read(value)?;
                self.scalars.insert(dest);
            }
            Op::Eq { dest, left, right } => {
                self.read(left)?;
                self.read(right)?;
                self.scalars.insert(dest);
            }
            Op::ReadStdinByte { byte, status } => {
                self.read(Operand::Local(byte))?;
                self.scalars.insert(byte);
                self.scalars.insert(status);
            }
            Op::WriteStdoutByte { byte, success } => {
                self.read(byte)?;
                self.scalars.insert(success);
            }
            Op::Empty { owner } => {
                self.owner.step(&Event::Open(owner))?;
                self.owner
                    .step(&Event::Initialize(OwnedPlace::local(owner)))?;
                self.kinds.insert(owner, OwnerKind::Bytes);
            }
            Op::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                self.read(capacity)?;
                self.access(owner, Access::Exclusive)?;
                self.require_kind(owner, OwnerKind::Bytes)?;
                self.scalars.insert(success);
            }
            Op::Push {
                owner,
                byte,
                success,
            } => {
                self.read(byte)?;
                self.access(owner, Access::Exclusive)?;
                self.require_kind(owner, OwnerKind::Bytes)?;
                self.scalars.insert(success);
            }
            Op::AppendOwner { dst, src, success } => {
                self.access(dst, Access::Exclusive)?;
                self.access(src, Access::Shared)?;
                // Static types already rule out aliasing the same physical
                // owner ID. A successful or failed append preserves kinds.
                if self.kinds.get(&dst) != self.kinds.get(&src) {
                    return Err(Issue::WrongOwnerKind);
                }
                self.scalars.insert(success);
            }
            Op::Len { owner, dest } => {
                self.access(owner, Access::Shared)?;
                self.scalars.insert(dest);
            }
            Op::Utf8Valid { owner, dest } => {
                self.access(owner, Access::Shared)?;
                self.require_kind(owner, OwnerKind::Bytes)?;
                self.scalars.insert(dest);
            }
            Op::IntoText { owner } => {
                self.access(owner, Access::Exclusive)?;
                self.require_kind(owner, OwnerKind::Bytes)?;
                self.kinds.insert(owner, OwnerKind::Text);
            }
            Op::IntoBytes { owner } => {
                self.access(owner, Access::Exclusive)?;
                self.require_kind(owner, OwnerKind::Text)?;
                self.kinds.insert(owner, OwnerKind::Bytes);
            }
            Op::At { owner, index, dest } => {
                self.read(index)?;
                self.access(owner, Access::Shared)?;
                self.scalars.insert(dest);
            }
            Op::PathValid { path, dest } => {
                self.access(path, Access::Shared)?;
                self.scalars.insert(dest);
            }
            Op::FileReadInto {
                file,
                owner,
                requested,
                actual,
                status,
            } => {
                if !self.files.contains(&file) {
                    return Err(Issue::FileNotLive);
                }
                self.read(requested)?;
                self.read(Operand::Local(actual))?;
                self.access(owner, Access::Exclusive)?;
                self.require_kind(owner, OwnerKind::Bytes)?;
                self.scalars.insert(actual);
                self.scalars.insert(status);
            }
            Op::FileClose { file, success } => {
                if !self.files.remove(&file) {
                    return Err(Issue::FileNotLive);
                }
                self.scalars.insert(success);
            }
            Op::Drop { owner } => {
                self.owner.step(&Event::Drop(OwnedPlace::local(owner)))?;
                self.owner.step(&Event::Close(owner))?;
                self.kinds.remove(&owner);
            }
        }
        Ok(())
    }

    fn propagate(&mut self, edge: &Self) -> Result<bool> {
        let owner_changed = self.owner.propagate(&edge.owner)?;
        if self.kinds != edge.kinds {
            return Err(Issue::DifferentOwnerKinds);
        }
        if self.files != edge.files {
            return Err(Issue::FileJoin);
        }
        let before = self.scalars.len();
        self.scalars.retain(|id| edge.scalars.contains(id));
        Ok(owner_changed || before != self.scalars.len())
    }
}

/// Check static local types, all structural edges and definite
/// initialization plus balanced ownership on reachable normal exits.
/// The IR is not executable based on this check: it has not proved At's
/// bounds, a resource/host contract, or behavior of emitted machine code.
pub fn check(function: &BufferFunction) -> CheckResult<()> {
    check_with_limit(function, 1, false)
}

/// Structural checker for up to four distinct owner locals. This staged API
/// is not by itself native admission: all proof/model/backend consumers must
/// support the same resource profile before accepting this result.
pub fn check_multi(function: &BufferFunction) -> CheckResult<()> {
    check_with_limit(function, MAX_OWNERS, false)
}

/// Separate staged acyclic File profile. This is structural checking, not proof
/// of request/capacity, path contents, or host response semantics.
pub fn check_file(function: &BufferFunction) -> CheckResult<()> {
    check_with_limit(function, MAX_OWNERS, true)
}

fn writes_scalar(op: &Op, id: LocalId) -> bool {
    match *op {
        Op::Assign { dest, .. }
        | Op::Eq { dest, .. }
        | Op::Len { dest, .. }
        | Op::At { dest, .. }
        | Op::Utf8Valid { dest, .. }
        | Op::PathValid { dest, .. } => dest == id,
        Op::ReserveTo { success, .. }
        | Op::Push { success, .. }
        | Op::AppendOwner { success, .. }
        | Op::WriteStdoutByte { success, .. }
        | Op::FileClose { success, .. } => success == id,
        Op::ReadStdinByte { byte, status } => byte == id || status == id,
        Op::FileReadInto { actual, status, .. } => actual == id || status == id,
        Op::Empty { .. } | Op::IntoText { .. } | Op::IntoBytes { .. } | Op::Drop { .. } => false,
    }
}

fn check_with_limit(
    function: &BufferFunction,
    owner_limit: usize,
    file_profile: bool,
) -> CheckResult<()> {
    let n = function.blocks.len();
    let setup = |issue| diag(Location::Setup, issue);
    let tracked: BTreeSet<_> = function
        .locals
        .iter()
        .enumerate()
        .filter_map(|(id, ty)| (*ty == LocalType::Owner).then_some(id))
        .collect();
    if tracked.len() > owner_limit {
        return Err(setup(Issue::OwnerCount));
    }
    let files: BTreeSet<_> = function
        .locals
        .iter()
        .enumerate()
        .filter_map(|(id, ty)| (*ty == LocalType::File).then_some(id))
        .collect();
    if (!file_profile && !files.is_empty()) || (file_profile && files.len() != MAX_FILES) {
        return Err(setup(Issue::FileCount));
    }
    if matches!(
        function.return_type,
        Some(LocalType::Owner | LocalType::File)
    ) {
        return Err(setup(Issue::InvalidReturn));
    }
    if function.entry >= n {
        return Err(setup(Issue::InvalidEntry));
    }

    let mut params = BTreeSet::new();
    for &id in &function.params {
        if id >= function.locals.len()
            || tracked.contains(&id)
            || files.contains(&id)
            || !params.insert(id)
        {
            return Err(setup(Issue::InvalidParameter));
        }
    }
    let mut reads = 0;
    let mut writes = 0;
    if file_profile && !function.params.is_empty() {
        return Err(setup(Issue::InvalidParameter));
    }
    let mut has_try = false;
    let mut file_reads = 0;
    let mut error_payload = None;
    for (block, b) in function.blocks.iter().enumerate() {
        for (index, op) in b.ops.iter().enumerate() {
            if matches!(
                op,
                Op::PathValid { .. } | Op::FileReadInto { .. } | Op::FileClose { .. }
            ) && !file_profile
            {
                return Err(diag(Location::Event { block, index }, Issue::FileProfile));
            }
            if matches!(op, Op::FileReadInto { .. }) {
                file_reads += 1;
                if file_reads > 1 {
                    return Err(diag(
                        Location::Event { block, index },
                        Issue::FileOperationCount,
                    ));
                }
            }
            if matches!(op, Op::ReadStdinByte { .. }) {
                reads += 1;
            }
            if matches!(op, Op::WriteStdoutByte { .. }) {
                writes += 1;
            }
            if reads > 1 || writes > 1 {
                return Err(diag(
                    Location::Event { block, index },
                    Issue::IoOperationCount,
                ));
            }
            function
                .check_op(op)
                .map_err(|e| diag(Location::Event { block, index }, e))?;
        }
        has_try |= matches!(b.exit, Exit::TryIntoText { .. });
        if let Exit::TryOpenReadonly { error, .. } = b.exit {
            if !file_profile {
                return Err(diag(Location::Terminator(block), Issue::FileProfile));
            }
            if error_payload.replace(error).is_some() {
                return Err(diag(Location::Terminator(block), Issue::FileOperationCount));
            }
        }
        function
            .check_exit(&b.exit)
            .map_err(|e| diag(Location::Terminator(block), e))?;
        for to in successors(&b.exit).into_iter().flatten() {
            if to >= n {
                return Err(diag(
                    Location::Edge { from: block, to },
                    Issue::InvalidSuccessor,
                ));
            }
        }
    }

    if file_profile {
        let error = error_payload.ok_or_else(|| setup(Issue::FileOperationCount))?;
        if reads + writes != 0 {
            return Err(setup(Issue::FileProfile));
        }
        for (block, b) in function.blocks.iter().enumerate() {
            for (index, op) in b.ops.iter().enumerate() {
                if writes_scalar(op, error) {
                    return Err(diag(
                        Location::Event { block, index },
                        Issue::FileErrorPayloadWrite,
                    ));
                }
            }
        }
    }
    if reads + writes > 0 || has_try || file_profile {
        // The first stream profile is acyclic, not just one static I/O site:
        // a cyclic edge could execute a single read/write site repeatedly.
        // Check all structural edges (including unreachable ones).
        let mut indegree = vec![0usize; n];
        for b in &function.blocks {
            for to in successors(&b.exit).into_iter().flatten() {
                indegree[to] += 1;
            }
        }
        let mut ready: VecDeque<_> = (0..n).filter(|&id| indegree[id] == 0).collect();
        let mut visited = 0;
        while let Some(id) = ready.pop_front() {
            visited += 1;
            for to in successors(&function.blocks[id].exit).into_iter().flatten() {
                indegree[to] -= 1;
                if indegree[to] == 0 {
                    ready.push_back(to);
                }
            }
        }
        if visited != n {
            return Err(setup(if file_profile {
                Issue::FileCycle
            } else if has_try {
                Issue::OwningResultCycle
            } else {
                Issue::IoCycle
            }));
        }
    }

    // Only the owner participates in the existing linear-slot analysis.
    // Unit is an internal leaf marker for that analysis, not a Rable
    // value/ABI representation and not the type presented to operands.
    let locals: Vec<_> = function
        .locals
        .iter()
        .enumerate()
        .map(|(i, ty)| Local {
            name: format!("v{i}"),
            ty: match ty {
                LocalType::Owner | LocalType::File => Ty::Unit,
                LocalType::U8 => Ty::U8,
                LocalType::U64 => Ty::U64,
                LocalType::Bool => Ty::Bool,
            },
            mutable: true,
        })
        .collect();
    let frame = Frame::selected(&locals, tracked).map_err(|e| setup(Issue::Ownership(e.into())))?;
    let mut incoming = vec![None; n];
    incoming[function.entry] = Some(Flow {
        owner: FlowState::empty(&frame),
        kinds: BTreeMap::new(),
        scalars: params,
        files: BTreeSet::new(),
    });
    let mut queue = VecDeque::from([function.entry]);
    let mut queued = vec![false; n];
    queued[function.entry] = true;
    while let Some(block) = queue.pop_front() {
        queued[block] = false;
        let mut state = incoming[block]
            .clone()
            .expect("queued blocks have incoming state");
        let b = &function.blocks[block];
        for (index, op) in b.ops.iter().enumerate() {
            state
                .apply(op)
                .map_err(|e| diag(Location::Event { block, index }, e))?;
        }
        let at = Location::Terminator(block);
        match b.exit {
            Exit::Branch { condition, .. } => state.read(condition).map_err(|e| diag(at, e))?,
            Exit::Return(value) => {
                if let Some(value) = value {
                    state.read(value).map_err(|e| diag(at, e))?;
                }
                state.owner.finish().map_err(|e| diag(at, Issue::from(e)))?;
                if !state.files.is_empty() {
                    return Err(diag(at, Issue::LiveFileAtReturn));
                }
            }
            Exit::TryIntoText { owner, .. } => {
                state
                    .access(owner, Access::Exclusive)
                    .map_err(|e| diag(at, e))?;
                state
                    .require_kind(owner, OwnerKind::Bytes)
                    .map_err(|e| diag(at, e))?;
            }
            Exit::TryOpenReadonly {
                path, file, error, ..
            } => {
                state
                    .access(path, Access::Shared)
                    .map_err(|e| diag(at, e))?;
                if state.files.contains(&file) {
                    return Err(diag(at, Issue::FileAlreadyLive));
                }
                if state.scalars.contains(&error) {
                    return Err(diag(at, Issue::FileErrorPayloadWrite));
                }
            }
            Exit::Goto(_) => (),
        }
        // Both structural successors are considered, including the zero-
        // iteration loop exit. Owner joins are finite; scalar intersection
        // can only discard initializedness, so every node eventually stabilizes.
        for to in successors(&b.exit).into_iter().flatten() {
            let mut edge = state.clone();
            if let Exit::TryIntoText {
                owner, ok_block, ..
            } = b.exit
                && to == ok_block
            {
                edge.kinds.insert(owner, OwnerKind::Text);
            }
            if let Exit::TryOpenReadonly {
                file,
                error,
                ok_block,
                ..
            } = b.exit
            {
                if to == ok_block {
                    edge.files.insert(file);
                } else {
                    edge.scalars.insert(error);
                }
            }
            let changed = match &mut incoming[to] {
                Some(prev) => prev
                    .propagate(&edge)
                    .map_err(|e| diag(Location::Edge { from: block, to }, e))?,
                vacant @ None => {
                    *vacant = Some(edge);
                    true
                }
            };
            if changed && !queued[to] {
                queued[to] = true;
                queue.push_back(to);
            }
        }
    }
    Ok(())
}

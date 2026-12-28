//! Staged, ordinary abstract sequences of fully initialized closed values.
//! A separate typed graph: structural checks alone grant no proof, execution or other
//! admission follows from a structural check. Owner slots never occur
//! in copy value operands.
use crate::{BlockId, LocalId, Ty};

mod check;
mod shape;
pub use crate::lower::sequence::{lower_module, lower_source};
pub use check::{check, check_copy_module, check_module};
pub use rable_syntax::Effect;
pub use shape::{ElementShape, shape, validate_value};

pub type ShapeId = usize;
pub const MAX_CAPACITY: u64 = 64;
pub const MAX_LEAVES: usize = 32;
pub const MAX_LIVE_OWNERS: usize = 4;
pub const MAX_LIVE_CELLS: usize = MAX_LIVE_OWNERS * MAX_CAPACITY as usize;
pub const MAX_SHAPES: usize = 64;
pub const MAX_LOCALS: usize = 256;
pub const MAX_BLOCKS: usize = 256;
pub const MAX_OPS: usize = 4096;
pub const MAX_WORK: usize = 65_536;
pub const MAX_VALUE_NODES: usize = 4096;
pub const MAX_NAME_BYTES: usize = 1024;
pub const MAX_FUNCTIONS: usize = 32;
pub const MAX_PARAMS: usize = 8;
pub const MAX_CALL_DEPTH: usize = 8;
pub const MAX_RETURNS: usize = 256;
pub type FunctionId = usize;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Value {
    I8(i8),
    I16(i16),
    I32(i32),
    I64(i64),
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    Bool(bool),
    /// Values follow the nominal declaration's field order.
    Record {
        name: String,
        fields: Vec<Value>,
    },
    Array(Vec<Value>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LoanMode {
    Shared,
    Exclusive,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnerFlavor {
    Vector,
    Utf8Text,
}

/// Exact owner role, not an element-width alias. Text is restricted to the
/// canonical U8 shape; the checked graph validates this before flow replay.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OwnerType {
    pub shape: ShapeId,
    pub flavor: OwnerFlavor,
}
impl OwnerType {
    pub const fn vector(shape: ShapeId) -> Self {
        Self {
            shape,
            flavor: OwnerFlavor::Vector,
        }
    }
    pub const fn text(shape: ShapeId) -> Self {
        Self {
            shape,
            flavor: OwnerFlavor::Utf8Text,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LocalKind {
    Value(ShapeId),
    Owner(OwnerType),
    /// A call-scoped whole-owner reference, never an owning local or
    /// a by-value operand. These roles can only be immutable formals.
    Shared(ShapeId),
    Exclusive(ShapeId),
}

impl LocalKind {
    pub fn owner_type(self) -> Option<OwnerType> {
        match self {
            Self::Owner(owner) => Some(owner),
            _ => None,
        }
    }
    pub fn storage_type(self) -> Option<OwnerType> {
        match self {
            Self::Owner(owner) => Some(owner),
            Self::Shared(shape) | Self::Exclusive(shape) => Some(OwnerType::vector(shape)),
            Self::Value(_) => None,
        }
    }
    pub fn loan(self) -> Option<(LoanMode, ShapeId)> {
        match self {
            Self::Shared(shape) => Some((LoanMode::Shared, shape)),
            Self::Exclusive(shape) => Some((LoanMode::Exclusive, shape)),
            Self::Value(_) | Self::Owner(_) => None,
        }
    }

    pub fn shape(self) -> ShapeId {
        match self {
            Self::Value(shape) | Self::Shared(shape) | Self::Exclusive(shape) => shape,
            Self::Owner(owner) => owner.shape,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LocalDecl {
    pub kind: LocalKind,
    pub mutable: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Operand {
    Local(LocalId),
    Literal { shape: ShapeId, value: Value },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CallArg {
    Copy(Operand),
    Take(LocalId),
    /// Lend an actual live owning caller role for this entire direct call.
    Share(LocalId),
    Mut(LocalId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallDest {
    Unit,
    Copy(LocalId),
    Owner(LocalId),
}

impl CallDest {
    pub fn from_copy(dest: Option<LocalId>) -> Self {
        dest.map_or(Self::Unit, Self::Copy)
    }

    /// None means an owner destination, not a unit destination.
    pub fn copy_dest(self) -> Option<Option<LocalId>> {
        match self {
            Self::Unit => Some(None),
            Self::Copy(id) => Some(Some(id)),
            Self::Owner(_) => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Op {
    Copy {
        dest: LocalId,
        value: Operand,
    },
    /// Copy the exact declaration-order field of a fully initialized record.
    Project {
        source: LocalId,
        field: usize,
        dest: LocalId,
    },
    Empty {
        owner: LocalId,
    },
    ReserveTo {
        owner: LocalId,
        target: Operand,
        success: LocalId,
    },
    Push {
        owner: LocalId,
        value: Operand,
        success: LocalId,
    },
    At {
        owner: LocalId,
        index: Operand,
        dest: LocalId,
    },
    Len {
        owner: LocalId,
        dest: LocalId,
    },
    /// Text-only initialized byte operations; never a raw vector mutation.
    TextLen {
        owner: LocalId,
        dest: LocalId,
    },
    TextAt {
        owner: LocalId,
        index: Operand,
        dest: LocalId,
    },
    /// Append the full validated source prefix to a distinct mutable Text
    /// owner, preserving the source. Growth is fallible and atomic.
    TextAppend {
        dst: LocalId,
        src: LocalId,
        success: LocalId,
    },
    /// Move the same initialized owner from validated UTF-8 to raw bytes.
    IntoBytes {
        source: LocalId,
        dest: LocalId,
    },
    Move {
        source: LocalId,
        dest: LocalId,
    },
    Drop {
        owner: LocalId,
    },
    /// A module-only direct call; Take transfers the unique owner, while
    /// Share/Mut lend one distinct whole owner until normal call return.
    Call {
        callee: FunctionId,
        args: Vec<CallArg>,
        dest: CallDest,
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
    /// Some initializes exactly one fresh copy slot; None leaves it vacant.
    TryPop {
        owner: LocalId,
        dest: LocalId,
        some_block: BlockId,
        none_block: BlockId,
    },
    /// Select only an initialized element; Some returns its old copy and
    /// installs value, None leaves the owner and destination unchanged.
    TryReplace {
        owner: LocalId,
        index: Operand,
        value: Operand,
        dest: LocalId,
        some_block: BlockId,
        none_block: BlockId,
    },
    /// Consume the unique byte owner. Exactly one branch receives its same
    /// backing identity/capacity/prefix, reclassified as valid Text on Ok.
    TryFromUtf8 {
        source: LocalId,
        ok_dest: LocalId,
        err_dest: LocalId,
        ok_block: BlockId,
        err_block: BlockId,
    },
    Return(Option<Operand>),
    ReturnOwner(LocalId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Block {
    pub ops: Vec<Op>,
    pub exit: Exit,
}

/// Closed, acyclic, one-frame graph. Result is a copy value or unit,
/// never an owner or reference. Exact validated shapes are retained.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequenceProgram {
    pub shapes: Vec<Ty>,
    pub locals: Vec<LocalDecl>,
    pub entry: BlockId,
    pub blocks: Vec<Block>,
    pub result: Option<ShapeId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FunctionResult {
    Unit,
    Copy(ShapeId),
    Owner(OwnerType),
}

impl FunctionResult {
    pub fn from_copy(result: Option<ShapeId>) -> Self {
        result.map_or(Self::Unit, Self::Copy)
    }

    /// None means an owner result, not a unit result.
    pub fn copy_result(self) -> Option<Option<ShapeId>> {
        match self {
            Self::Unit => Some(None),
            Self::Copy(shape) => Some(Some(shape)),
            Self::Owner(_) => None,
        }
    }
}

/// Every normal copy result must equal one exact listed alternative.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReturnAlternative {
    Literal(Value),
    Param(LocalId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnerOrigin {
    Fresh,
    TransferParam(LocalId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CapacityTerm {
    Literal(u64),
    OldCapacity(LocalId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CopyTerm {
    Literal(Value),
    Param(LocalId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PrefixTerm {
    Literal(Vec<CopyTerm>),
    OldPrefix(LocalId),
    Append {
        owner_param: LocalId,
        value: CopyTerm,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnerState {
    pub capacity: CapacityTerm,
    pub prefix: PrefixTerm,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnerRelation {
    pub origin: OwnerOrigin,
    pub states: Vec<OwnerState>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReturnRelation {
    Unit,
    Copy(Vec<ReturnAlternative>),
    Owner(OwnerRelation),
}

impl ReturnRelation {
    pub fn copy_alternatives(&self) -> Option<&[ReturnAlternative]> {
        match self {
            Self::Copy(alternatives) => Some(alternatives),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequenceFunction {
    pub name: String,
    pub params: Vec<LocalId>,
    pub locals: Vec<LocalDecl>,
    pub entry: BlockId,
    pub blocks: Vec<Block>,
    pub result: FunctionResult,
    pub effects: Vec<Effect>,
    pub returns: ReturnRelation,
}

/// Separate, closed module: all frames refer to one exact shape table.
/// Static admission certifies neither dynamic bounds nor contracts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequenceModule {
    pub shapes: Vec<Ty>,
    pub functions: Vec<SequenceFunction>,
    pub entry: FunctionId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Issue {
    Limit,
    InvalidShape,
    DuplicateShape,
    NominalMismatch,
    InvalidValue,
    InvalidLocal,
    WrongType,
    ImmutableOwner,
    InvalidEntry,
    InvalidSuccessor,
    DuplicateInitialization,
    UninitializedValue,
    OwnerNotLive,
    OwnerJoin,
    OutstandingOwner,
    InvalidReturn,
    Alias,
    ResourcePeak,
    Cycle,
    UnsupportedCall,
    InvalidFunction,
    InvalidParameter,
    InvalidEffect,
    InvalidRelation,
    CallCycle,
    CallDepth,
    InvalidOrigin,
    UnsupportedOwnerTransfer,
    UnsupportedLoan,
    UnsupportedText,
    InvalidField,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Diagnostic {
    pub block: Option<BlockId>,
    pub op: Option<usize>,
    pub issue: Issue,
}

/// Relative structural upper bounds, not authority to execute or infer
/// dynamic bounds. Peak cells conservatively assumes maximum capacity
/// for every simultaneously live typed owner.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedSequence {
    pub shapes: Vec<ElementShape>,
    pub peak_owners: usize,
    pub peak_cells: usize,
    pub work: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ModuleDiagnostic {
    pub function: Option<FunctionId>,
    pub block: Option<BlockId>,
    pub op: Option<usize>,
    pub issue: Issue,
}

/// Function-local static work and transitive owner/cell peaks, indexed by
/// FunctionId. The module maxima conservatively include all declared functions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedSequenceModule {
    pub shapes: Vec<ElementShape>,
    pub functions: Vec<CheckedSequence>,
    pub peak_owners: usize,
    pub peak_cells: usize,
    pub peak_locals: usize,
    pub call_depth: usize,
    pub work: usize,
}

/// Ordinary pure ABI only. The actual function body remains in ordinary MIR;
/// it is never fabricated as an owned-sequence frame or proof relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequencePureSignature {
    pub(crate) name: String,
    pub(crate) params: Vec<ShapeId>,
    pub(crate) result: ShapeId,
}
impl SequencePureSignature {
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn params(&self) -> &[ShapeId] {
        &self.params
    }
    pub fn result(&self) -> ShapeId {
        self.result
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum CanonicalSequenceBody {
    Sequence(SequenceFunction),
    Pure(SequencePureSignature),
}

/// Canonical declaration IDs are the global source IDs, not indices into an
/// independently accepted SequenceModule. This representation has no legacy
/// execution/conversion authority.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalSequenceBodies {
    pub(crate) shapes: Vec<Ty>,
    pub(crate) bodies: Vec<CanonicalSequenceBody>,
    pub(crate) entry: FunctionId,
}
impl CanonicalSequenceBodies {
    pub fn shapes(&self) -> &[Ty] {
        &self.shapes
    }
    pub fn len(&self) -> usize {
        self.bodies.len()
    }
    pub fn is_empty(&self) -> bool {
        self.bodies.is_empty()
    }
    pub fn entry(&self) -> FunctionId {
        self.entry
    }
    pub fn body(&self, id: FunctionId) -> Option<&SequenceFunction> {
        match self.bodies.get(id)? {
            CanonicalSequenceBody::Sequence(body) => Some(body),
            CanonicalSequenceBody::Pure(_) => None,
        }
    }
    pub fn pure_signature(&self, id: FunctionId) -> Option<&SequencePureSignature> {
        match self.bodies.get(id)? {
            CanonicalSequenceBody::Pure(signature) => Some(signature),
            CanonicalSequenceBody::Sequence(_) => None,
        }
    }
}
pub(crate) use crate::lower::sequence::lower_canonical_bodies;
pub(crate) use check::check_canonical_bodies;

/// Resource-side structural bounds only. Pure helper body locals, work and
/// depth are deliberately not included; a separate ordinary proof/metered
/// replay must establish mixed execution. Pure declaration slots remain None.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedCanonicalSequenceBodies {
    pub shapes: Vec<ElementShape>,
    pub functions: Vec<Option<CheckedSequence>>,
    pub peak_owners: usize,
    pub peak_cells: usize,
    pub peak_sequence_locals: usize,
    pub sequence_call_depth: usize,
    pub sequence_work: usize,
}

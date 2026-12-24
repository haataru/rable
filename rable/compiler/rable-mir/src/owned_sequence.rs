//! Staged, ordinary abstract sequences of fully initialized closed values.
//! A separate typed graph: structural checks alone grant no proof, execution or other
//! admission follows from a structural check. Owner slots never occur
//! in copy value operands.
use crate::{BlockId, LocalId, Ty};

mod check;
mod shape;
pub use crate::lower::sequence::{lower_module, lower_source};
pub use check::{check, check_module};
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
pub enum LocalKind {
    Value(ShapeId),
    Owner(ShapeId),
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
pub enum Op {
    Copy {
        dest: LocalId,
        value: Operand,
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
    Move {
        source: LocalId,
        dest: LocalId,
    },
    Drop {
        owner: LocalId,
    },
    /// A module-only direct copy-valued call, never a resource transfer.
    Call {
        callee: FunctionId,
        args: Vec<Operand>,
        dest: Option<LocalId>,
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
    Return(Option<Operand>),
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

/// Every normal result must equal one of the exact listed alternatives.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReturnAlternative {
    Unit,
    Literal(Value),
    Param(LocalId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SequenceFunction {
    pub name: String,
    pub params: Vec<LocalId>,
    pub locals: Vec<LocalDecl>,
    pub entry: BlockId,
    pub blocks: Vec<Block>,
    pub result: Option<ShapeId>,
    pub effects: Vec<Effect>,
    pub returns: Vec<ReturnAlternative>,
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

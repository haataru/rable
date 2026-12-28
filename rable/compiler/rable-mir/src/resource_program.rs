//! Staged typed multi-function logical byte-owner program. Structural
//! checking is independent of the legacy closed-effect and pure MIR routes.
//! No resource proof, execution or native admission follows from this IR.
pub use crate::byte_buffer::Operand;
use crate::{BinOp, BlockId, LocalId};

mod check;
mod source;
pub use check::check;
pub use source::{lower_canonical_resource_bodies, lower_source};

pub const MAX_CAPACITY: u64 = 64;
pub const MAX_LIVE_OWNERS: usize = 4;
pub const MAX_FUNCTIONS: usize = 64;
pub const MAX_PARAMS: usize = 8;
pub const MAX_DEPTH: usize = 8;
pub const MAX_LOCALS: usize = 256;
pub const MAX_BLOCKS: usize = 256;
pub const MAX_OPS: usize = 4096;
pub const MAX_WORK: usize = 65536;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScalarType {
    U8,
    U64,
    Bool,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LocalKind {
    Scalar(ScalarType),
    Owner,
    Shared,
    Exclusive,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParamMode {
    Scalar(ScalarType),
    Take,
    Share,
    Mut,
}
impl ParamMode {
    pub fn kind(self) -> LocalKind {
        match self {
            Self::Scalar(t) => LocalKind::Scalar(t),
            Self::Take => LocalKind::Owner,
            Self::Share => LocalKind::Shared,
            Self::Mut => LocalKind::Exclusive,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ResourceParam {
    pub local: LocalId,
    pub mode: ParamMode,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ResourceLocal {
    pub kind: LocalKind,
    pub mutable: bool,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResultMode {
    Unit,
    Scalar(ScalarType),
    Owner,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReturnOrigin {
    Fresh,
    TransferParam(LocalId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallArg {
    Scalar(Operand),
    Take(LocalId),
    Share(LocalId),
    Mut(LocalId),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallDest {
    Unit,
    Scalar(LocalId),
    Owner(LocalId),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ResourceOp {
    Assign {
        dest: LocalId,
        value: Operand,
    },
    Binary {
        dest: LocalId,
        op: BinOp,
        left: Operand,
        right: Operand,
    },
    Not {
        dest: LocalId,
        value: Operand,
    },
    Empty {
        owner: LocalId,
    },
    Move {
        source: LocalId,
        dest: LocalId,
    },
    ReserveTo {
        owner: LocalId,
        capacity: Operand,
        success: LocalId,
    },
    Push {
        owner: LocalId,
        byte: Operand,
        success: LocalId,
    },
    Len {
        owner: LocalId,
        dest: LocalId,
    },
    At {
        owner: LocalId,
        index: Operand,
        dest: LocalId,
    },
    Drop {
        owner: LocalId,
    },
    Call {
        callee: usize,
        args: Vec<CallArg>,
        dest: CallDest,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResourceExit {
    Goto(BlockId),
    Branch {
        condition: Operand,
        then_block: BlockId,
        else_block: BlockId,
    },
    ReturnUnit,
    ReturnScalar(Operand),
    ReturnOwner(LocalId),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResourceBlock {
    pub ops: Vec<ResourceOp>,
    pub exit: ResourceExit,
}

/// Contract-only immutable observations. None can grant executable
/// ownership authority. Current and old resource snapshots have distinct
/// definedness rules; a returned owner remains a single transfer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Snapshot {
    Current(LocalId),
    Old(LocalId),
    Result,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractExpr {
    pub ty: ScalarType,
    pub kind: ContractKind,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ContractKind {
    U8(u8),
    U64(u64),
    Bool(bool),
    Scalar(LocalId),
    OldScalar(LocalId),
    ResultScalar,
    Binder(usize),
    Len(Snapshot),
    Cap(Snapshot),
    At {
        owner: Snapshot,
        index: Box<ContractExpr>,
    },
    Binary {
        op: BinOp,
        left: Box<ContractExpr>,
        right: Box<ContractExpr>,
    },
    Not(Box<ContractExpr>),
    Forall {
        binder: usize,
        lo: Box<ContractExpr>,
        hi: Box<ContractExpr>,
        body: Box<ContractExpr>,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResourceFunction {
    pub name: String,
    pub params: Vec<ResourceParam>,
    pub locals: Vec<ResourceLocal>,
    pub result: ResultMode,
    pub return_origin: Option<ReturnOrigin>,
    pub entry: BlockId,
    pub blocks: Vec<ResourceBlock>,
    pub requires: Vec<ContractExpr>,
    pub ensures: Vec<ContractExpr>,
}
/// The resource-profile type itself fixes the effect set to [Alloc].
/// A source function with any other declared effects is not lowered here.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResourceProgram {
    pub functions: Vec<ResourceFunction>,
    pub entry: usize,
}

// A pure declaration is an external scalar boundary in this projection,
// never a fabricated resource body or a resource proof. Its actual body
// belongs to the ordinary MIR of the same canonical source module.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalPureSignature {
    name: String,
    params: Vec<ResourceParam>,
    result: ResultMode,
}
impl CanonicalPureSignature {
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn params(&self) -> &[ResourceParam] {
        &self.params
    }
    pub fn result(&self) -> ResultMode {
        self.result
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum CanonicalBody {
    Resource(ResourceFunction),
    Pure(CanonicalPureSignature),
}

/// Single global source-order function catalog for the first mixed
/// resource/ordinary-call boundary. Constructed only by the checked source
/// projection. Pure bodies are not lowered or proved here; callers must
/// separately bind the ordinary MIR and verify actual pure execution.
/// Structural checks cover resource ownership, not numeric obligations,
/// allocation outcomes, pure execution, or native admission.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalResourceBodies {
    functions: Vec<CanonicalBody>,
    entry: usize,
}
impl CanonicalResourceBodies {
    pub fn len(&self) -> usize {
        self.functions.len()
    }
    pub fn is_empty(&self) -> bool {
        self.functions.is_empty()
    }
    pub fn entry(&self) -> usize {
        self.entry
    }
    pub fn body(&self, id: usize) -> Option<&ResourceFunction> {
        match self.functions.get(id)? {
            CanonicalBody::Resource(body) => Some(body),
            CanonicalBody::Pure(_) => None,
        }
    }
    pub fn pure_signature(&self, id: usize) -> Option<&CanonicalPureSignature> {
        match self.functions.get(id)? {
            CanonicalBody::Pure(signature) => Some(signature),
            CanonicalBody::Resource(_) => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Issue {
    Limit,
    InvalidEntry,
    InvalidFunction,
    InvalidLocal,
    InvalidParameter,
    WrongType,
    InvalidContract,
    InvalidOrigin,
    InvalidSuccessor,
    DuplicateInitialization,
    UninitializedScalar,
    OwnerNotLive,
    OwnerJoin,
    OutstandingOwner,
    InvalidReturn,
    Alias,
    InvalidBorrow,
    ResourcePeak,
    Cycle,
    UnsupportedOperation,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Diagnostic {
    pub function: Option<usize>,
    pub block: Option<BlockId>,
    pub op: Option<usize>,
    pub issue: Issue,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ResourceBounds {
    pub peak_owners: usize,
    pub depth: usize,
    pub work: usize,
}
/// Computed structural metrics, not admission authority.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedResources {
    pub functions: Vec<ResourceBounds>,
}

pub(super) fn binary_type(op: BinOp, left: ScalarType, right: ScalarType) -> Option<ScalarType> {
    use BinOp::*;
    use ScalarType::Bool;
    if left != right {
        return None;
    }
    match op {
        Add | Sub if left != Bool => Some(left),
        Lt | Le | Gt | Ge if left != Bool => Some(Bool),
        Eq | Ne => Some(Bool),
        And | Or if left == Bool => Some(Bool),
        _ => None,
    }
}

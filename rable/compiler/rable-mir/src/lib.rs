//! Typed, explicit-local control-flow IR and checked lowering from Rable syntax.
//!
//! Expression trees are side-effect-free. Runtime arithmetic and array accesses
//! have dominating, numbered checks. Identifiers resolve to lexical local IDs,
//! not names. Quantifier binders and compiler temporaries have fresh IDs too.
//! This is a CFG with mutable locations; it is deliberately not labelled SSA.
//! See this crate's README for the implemented subset and exact semantics.
pub mod bulk_stream_loop;
pub mod canonical_program;
pub mod declared_read_paths;
mod effect_loop_source;
pub mod file_prefix;
pub mod file_prefix_composite;
pub mod file_validator;
pub mod heap_map_graph;
pub mod line_abi;
pub mod line_output_abi;
pub mod line_output_fields;
pub mod owned_sequence;
pub mod ownership;
pub mod pure_byte_io;
pub mod pure_file_fold;
pub mod pure_line_io;
pub mod pure_line_output;
pub mod pure_prefix_continuation;
pub mod pure_stream_transition;
pub mod resource_execution;
pub mod resource_program;
pub mod stream_loop;
pub mod typed_map_scalar;
pub use ownership::byte_buffer;
pub use rable_syntax::{BinOp, Diagnostic, Span, UnOp};
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    Bool,
    Unit,
    Array(Box<Ty>, usize),
    /// Unsized logical slice; admissible only as a referent.
    Slice(Box<Ty>),
    Record {
        name: String,
        fields: Vec<(String, Ty)>,
    },
    Enum {
        name: String,
        variants: Vec<String>,
    },
    Sum {
        name: String,
        variants: Vec<(String, Vec<Ty>)>,
    },
    Ref {
        mutable: bool,
        inner: Box<Ty>,
    },
}
pub const MAX_SHARED_SLICE_LEN: usize = 64;

impl Ty {
    /// Domain of the ghost-only structural equality extension. Layouts
    /// remain those already admitted for closed initialized owned values;
    /// this is neither runtime equality nor a new ABI permission.
    pub fn proof_value_equality(&self) -> bool {
        match self {
            Self::Record { .. } => self.record_layout().is_some(),
            Self::Array(..) => self.owned_record_array_layout().is_some(),
            _ => false,
        }
    }

    /// Element shape of an admissible read-only dynamic slice reference.
    pub fn shared_slice(&self) -> Option<&Ty> {
        let (element, mutable) = self.borrowed_slice()?;
        (!mutable).then_some(element)
    }
    /// Element shape and capability of an internal scalar dynamic slice reference.
    pub fn borrowed_slice(&self) -> Option<(&Ty, bool)> {
        let Self::Ref { mutable, inner } = self else {
            return None;
        };
        let Self::Slice(element) = inner.as_ref() else {
            return None;
        };
        (element.is_integer() || **element == Self::Bool).then_some((element.as_ref(), *mutable))
    }
    /// Shape of an admissible internal shared array reference. This is an
    /// ABI/type restriction, not a proof of a reference's lifetime.
    pub fn shared_array(&self) -> Option<(&Ty, usize)> {
        let (element, len, mutable) = self.borrowed_array()?;
        (!mutable).then_some((element, len))
    }
    /// Type of an admissible internal fixed-array reference, including its
    /// read/write capability. This is not a lifetime or aliasing proof.
    pub fn borrowed_array(&self) -> Option<(&Ty, usize, bool)> {
        let Self::Ref { mutable, inner } = self else {
            return None;
        };
        let Self::Array(element, len) = inner.as_ref() else {
            return None;
        };
        (*len <= 256 && (element.is_integer() || **element == Self::Bool)).then_some((
            element.as_ref(),
            *len,
            *mutable,
        ))
    }
    /// Bit width of a fixed-width integer, excluding bool, unit and aggregates.
    pub fn integer_width(&self) -> Option<u32> {
        Some(match self {
            Self::I8 | Self::U8 => 8,
            Self::I16 | Self::U16 => 16,
            Self::I32 | Self::U32 => 32,
            Self::I64 | Self::U64 => 64,
            _ => return None,
        })
    }
    /// Inclusive mathematical bounds of a fixed-width integer representation.
    pub fn integer_bounds(&self) -> Option<(i128, i128)> {
        Some(match self {
            Self::I8 => (i8::MIN as i128, i8::MAX as i128),
            Self::I16 => (i16::MIN as i128, i16::MAX as i128),
            Self::I32 => (i32::MIN as i128, i32::MAX as i128),
            Self::I64 => (i64::MIN as i128, i64::MAX as i128),
            Self::U8 => (0, u8::MAX as i128),
            Self::U16 => (0, u16::MAX as i128),
            Self::U32 => (0, u32::MAX as i128),
            Self::U64 => (0, u64::MAX as i128),
            _ => return None,
        })
    }
    pub fn is_integer(&self) -> bool {
        self.integer_bounds().is_some()
    }
    pub fn is_signed_integer(&self) -> bool {
        self.integer_bounds().is_some_and(|(lo, _)| lo < 0)
    }
}
pub type LocalId = usize;
pub type BlockId = usize;
pub type CheckId = u32;
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Local {
    pub name: String,
    pub ty: Ty,
    pub mutable: bool,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub ty: Ty,
    pub kind: ExprKind,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Int(i128),
    Bool(bool),
    Unit,
    Local(LocalId),
    Result,
    Old(LocalId),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// Specification-only exact equality of closed initialized owned records
    /// or record arrays. Both operands must have the same nominal type.
    ValueEq(Box<Expr>, Box<Expr>),
    Unary(UnOp, Box<Expr>),
    Cast(Box<Expr>),
    Record(Vec<Expr>),
    Field(Box<Expr>, usize),
    EnumVariant(usize),
    SumVariant {
        variant: usize,
        fields: Vec<Expr>,
    },
    SumTag(Box<Expr>),
    SumField {
        base: Box<Expr>,
        variant: usize,
        field: usize,
    },
    Index(Box<Expr>, Box<Expr>),
    SliceIndex {
        base: Box<Expr>,
        start: Box<Expr>,
        len: Box<Expr>,
        index: Box<Expr>,
    },
    Len(Box<Expr>),
    Array(Vec<Expr>),
    Borrow {
        mutable: bool,
        local: LocalId,
    },
    /// Exact dynamic shared view; only legal as a call argument.
    BorrowSlice {
        local: LocalId,
        start: Box<Expr>,
        len: Box<Expr>,
    },
    /// Call-only shared subslice of an exact shared dynamic reference parameter.
    /// start/len are relative immutable u64 snapshots; no independent owner.
    BorrowSharedSubslice {
        parent: LocalId,
        start: Box<Expr>,
        len: Box<Expr>,
    },
    /// Call-only exclusive child of an exact exclusive dynamic reference parameter.
    /// The whole parent origin is reserved through the call.
    BorrowExclusiveSubslice {
        parent: LocalId,
        start: Box<Expr>,
        len: Box<Expr>,
    },
    Deref(Box<Expr>),
    Quantifier {
        universal: bool,
        local: LocalId,
        lower: Box<Expr>,
        upper: Box<Expr>,
        body: Box<Expr>,
    },
    Fits {
        ty: Ty,
        value: Box<Expr>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Place {
    Local(LocalId),
    Index {
        local: LocalId,
        index: Expr,
    },
    DerefIndex {
        local: LocalId,
        index: Expr,
    },
    /// A statically checked direct owned record field or subrecord path.
    /// Indices are declaration-order field indices, not flattened offsets.
    Field {
        local: LocalId,
        path: Vec<usize>,
    },
    /// A statically checked owned scalar-array field and a checked relative
    /// dynamic index. The path never contains an index or a dereference.
    FieldIndex {
        local: LocalId,
        path: Vec<usize>,
        index: Expr,
    },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckKind {
    Bounds,
    Overflow,
    Division,
    Assertion,
    Shift,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Statement {
    Call {
        dest: LocalId,
        function: String,
        args: Vec<Expr>,
    },
    Assign {
        place: Place,
        value: Expr,
    },
    Check {
        id: CheckId,
        kind: CheckKind,
        predicate: Expr,
        span: Span,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Terminator {
    Goto(BlockId),
    Branch {
        condition: Expr,
        then_block: BlockId,
        else_block: BlockId,
    },
    Return(Expr),
    Unreachable,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BasicBlock {
    pub statements: Vec<Statement>,
    pub terminator: Terminator,
    pub invariants: Vec<Expr>,
    pub decreases: Option<Expr>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    pub locals: Vec<Local>,
    pub params: Vec<LocalId>,
    pub ret: Ty,
    pub entry: BlockId,
    pub blocks: Vec<BasicBlock>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub total: bool,
    pub verified: bool,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Program {
    pub functions: Vec<Function>,
}
mod lower;
pub use lower::lower;

mod entry;
pub use entry::{freestanding_entry, freestanding_scalar_entry};

mod modules;
pub use modules::{ModuleUnit, RawModuleUnit, resolve_modules, resolve_project_modules};

mod record_layout;
pub use record_layout::{
    MAX_RECORD_ARRAY_ELEMENTS, MAX_RECORD_DEPTH, MAX_RECORD_FIELDS, MAX_RECORD_LAYOUT_NODES,
    MAX_RECORD_WORDS, MAX_SUM_DEPTH, MAX_SUM_PAYLOAD_FIELDS, MAX_SUM_VARIANTS, MAX_SUM_WORDS,
    RecordArrayLayout, RecordFieldLayout, RecordLayout, SumFieldLayout, SumLayout,
    SumVariantLayout,
};

mod artifact;
pub use artifact::{
    ARTIFACT_VERSION, EncodingError, EncodingErrorKind, MAX_ARTIFACT_BYTES, MAX_ARTIFACT_DEPTH,
    MAX_ARTIFACT_FUNCTIONS, MAX_ARTIFACT_NODES, MAX_ARTIFACT_STRING_BYTES, decode_program,
    encode_program,
};

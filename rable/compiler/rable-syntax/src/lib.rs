//! Rable surface syntax. Spans are half-open UTF-8 byte ranges.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    pub message: String,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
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
    Array(Box<Type>, usize),
    /// Fixed length selected by an exact u64 compile-time constant.
    ArrayConst(Box<Type>, String),
    Slice(Box<Type>),
    Ref {
        mutable: bool,
        inner: Box<Type>,
    },
    Named(String, Vec<Type>),
    /// Explicit non-type argument in a generic argument list only.
    ConstArg(ConstArgument),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstArgument {
    Literal(u64),
    Name(String),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
    BitNot,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstScalar {
    Int(i128),
    Bool(bool),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExprKind {
    Int(i128),
    Bool(bool),
    /// Compiler-generated typed literal after constant resolution.
    ConstValue {
        ty: Type,
        value: ConstScalar,
    },
    Var(String),
    Result,
    Old(Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Unary(UnOp, Box<Expr>),
    Index(Box<Expr>, Box<Expr>),
    RangeIndex {
        base: Box<Expr>,
        start: Box<Expr>,
        end: Box<Expr>,
    },
    Len(Box<Expr>),
    Array(Vec<Expr>),
    Call(String, Vec<Expr>),
    /// Transient frontend node. Method elaboration replaces it before a
    /// parsed program reaches the ordinary lowering pipeline.
    MethodCall {
        receiver: Box<Expr>,
        name: String,
        name_span: Span,
        args: Vec<Expr>,
    },
    GenericCall {
        name: String,
        type_args: Vec<Type>,
        args: Vec<Expr>,
    },
    Cast {
        target: Type,
        operand: Box<Expr>,
    },
    Record {
        name: String,
        type_args: Vec<Type>,
        fields: Vec<(String, Expr)>,
    },
    Field(Box<Expr>, String),
    EnumVariant {
        name: String,
        type_args: Vec<Type>,
        variant: String,
    },
    /// Explicit generic payload construction, not a generic function call.
    EnumConstruct {
        name: String,
        type_args: Vec<Type>,
        variant: String,
        args: Vec<Expr>,
    },
    IsVariant {
        value: Box<Expr>,
        enum_name: String,
        type_args: Vec<Type>,
        variant: String,
    },
    Payload {
        value: Box<Expr>,
        enum_name: String,
        type_args: Vec<Type>,
        variant: String,
        index: usize,
    },
    Borrow {
        mutable: bool,
        expr: Box<Expr>,
    },
    Deref(Box<Expr>),
    Quantifier {
        universal: bool,
        name: String,
        ty: Type,
        lower: Box<Expr>,
        upper: Box<Expr>,
        body: Box<Expr>,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
    pub span: Span,
}
/// Explicitly declared host effects. Nonempty declarations are not yet admitted
/// by the ordinary pure MIR pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effect {
    Alloc,
    Io,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Function {
    pub name: String,
    pub generics: Vec<String>,
    /// Explicit bounded u64 constant parameters, following type parameters.
    pub const_generics: Vec<String>,
    pub params: Vec<Param>,
    pub ret: Type,
    pub total: bool,
    pub verified: bool,
    pub effects: Vec<Effect>,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub decreases: Option<Expr>,
    pub body: Vec<Stmt>,
    pub span: Span,
}
impl Function {
    pub fn is_generic(&self) -> bool {
        !self.generics.is_empty() || !self.const_generics.is_empty()
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StmtKind {
    /// A statement-only lexical scope, not a value or loop target.
    Block(Vec<Stmt>),
    Let {
        name: String,
        ty: Option<Type>,
        mutable: bool,
        value: Expr,
    },
    Assign {
        target: Expr,
        value: Expr,
    },
    If {
        condition: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
    },
    While {
        condition: Expr,
        invariants: Vec<Expr>,
        decreases: Option<Expr>,
        body: Vec<Stmt>,
    },
    /// Half-open range with explicit induction type and pure invariants.
    /// Endpoints are evaluated before the loop binding enters scope.
    ForRange {
        name: String,
        ty: Type,
        start: Expr,
        end: Expr,
        invariants: Vec<Expr>,
        body: Vec<Stmt>,
    },
    Match {
        scrutinee: Expr,
        arms: Vec<MatchArm>,
    },
    /// Unlabeled control transfer to the innermost enclosing loop.
    Break,
    Continue,
    Return(Option<Expr>),
    Assert(Expr),
    Expr(Expr),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchArm {
    pub enum_name: String,
    pub type_args: Vec<Type>,
    pub variant: String,
    pub bindings: Vec<String>,
    pub body: Vec<Stmt>,
    pub span: Span,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructDecl {
    pub name: String,
    /// Scalar type parameters, followed by any const parameters.
    pub generics: Vec<String>,
    /// Immutable u64 capacity binders. Never runtime locals.
    pub const_generics: Vec<String>,
    pub fields: Vec<Param>,
    pub span: Span,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnumDecl {
    pub name: String,
    pub generics: Vec<String>,
    pub variants: Vec<(String, Vec<Type>)>,
    pub span: Span,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstDecl {
    pub name: String,
    pub ty: Type,
    pub value: Expr,
    pub span: Span,
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Program {
    pub functions: Vec<Function>,
    pub structs: Vec<StructDecl>,
    pub enums: Vec<EnumDecl>,
    pub constants: Vec<ConstDecl>,
}
/// One source file, still unlinked with imports and module declarations intact.
/// All spans are relative to its own bytes; visibility is validated by the resolver.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModuleFile {
    pub program: Program,
    pub modules: Vec<ModuleDecl>,
    pub imports: Vec<ImportDecl>,
    pub public: std::collections::BTreeSet<String>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleDecl {
    pub name: String,
    pub span: Span,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportDecl {
    /// Crate-relative components, excluding the keyword `crate`, including the item.
    pub path: Vec<String>,
    /// None selects the final path component as the local name.
    pub alias: Option<String>,
    pub span: Span,
}
mod lexer;
mod methods;
mod parser;

/// Parse an entire standalone source file. Module directives require
/// `parse_module`; visibility markers on standalone items have no effect.
pub fn parse(source: &str) -> Result<Program, Vec<Diagnostic>> {
    let tokens = lexer::lex(source).map_err(|d| vec![d])?;
    parser::module_file(&tokens, false)
        .map(|file| file.program)
        .map_err(|d| vec![d])
}

/// Parse one project source file without loading, resolving or linking any files.
/// Errors never produce a partial module.
pub fn parse_module(source: &str) -> Result<ModuleFile, Vec<Diagnostic>> {
    let tokens = lexer::lex(source).map_err(|d| vec![d])?;
    parser::module_file(&tokens, true).map_err(|d| vec![d])
}

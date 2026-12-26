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
        type_args: Vec<Type>,
        args: Vec<Expr>,
    },
    /// Pending explicitly qualified trait call, erased before ordinary MIR.
    TraitCall {
        implementer: Type,
        interface: String,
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
    /// Canonical generic function templates restricted to scalar type
    /// arguments by ordinary method elaboration. Not a proof certificate.
    pub scalar_only_generic_functions: std::collections::BTreeSet<String>,
    /// Source-only ordinary static bounds; erased before concrete MIR.
    pub trait_metadata: TraitMetadata,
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
/// Parsed project input before method elaboration. Its ordinary declarations
/// and pending methods are inseparable until a fallible elaboration step
/// succeeds. Use the module declarations for source discovery, not lowering.
///
/// ```compile_fail
/// let raw = rable_syntax::parse_project_module("fn main() {}").unwrap();
/// let _incomplete_program = raw.file.program;
/// ```
#[derive(Debug)]
pub struct RawProjectModule {
    file: ModuleFile,
    methods: Vec<ProjectMethod>,
    traits: ProjectTraits,
    method_calls: bool,
    identifiers: std::collections::BTreeMap<String, Span>,
}

impl RawProjectModule {
    pub(crate) fn new(
        file: ModuleFile,
        methods: Vec<ProjectMethod>,
        traits: ProjectTraits,
        method_calls: bool,
        tokens: &[lexer::Token<'_>],
    ) -> Self {
        // Ordinary files do not pay for a source-identifier inventory.
        let mut identifiers = std::collections::BTreeMap::new();
        if method_calls || !methods.is_empty() || traits.pending_span().is_some() {
            for token in tokens {
                if token.kind == lexer::Kind::Word {
                    identifiers
                        .entry(token.text.to_owned())
                        .or_insert(token.span);
                }
            }
        }
        Self {
            file,
            methods,
            traits,
            method_calls,
            identifiers,
        }
    }

    /// The unresolved child declarations are sufficient for file discovery.
    pub fn modules(&self) -> &[ModuleDecl] {
        &self.file.modules
    }

    pub fn imports(&self) -> &[ImportDecl] {
        &self.file.imports
    }

    pub fn has_pending_methods(&self) -> bool {
        self.method_calls || !self.methods.is_empty()
    }

    /// Consume the unresolved project input into explicit parts for the
    /// ordinary module resolver. This is not a Program accepted by lowering.
    pub fn into_parts(self) -> RawProjectParts {
        RawProjectParts {
            functions: self.file.program.functions,
            structs: self.file.program.structs,
            enums: self.file.program.enums,
            constants: self.file.program.constants,
            modules: self.file.modules,
            imports: self.file.imports,
            public: self.file.public,
            methods: self.methods,
            traits: self.traits,
            method_calls: self.method_calls,
            identifiers: self.identifiers,
        }
    }

    /// Apply the currently admitted file-local method profile. In particular,
    /// module-visible method resolution has not been enabled by raw parsing.
    /// No ordinary Program can be extracted from a failed transition.
    pub fn elaborate_local(mut self) -> Result<ModuleFile, Vec<Diagnostic>> {
        if let Some(span) = self.traits.pending_span() {
            return Err(vec![Diagnostic {
                span,
                message: "traits require ordinary project resolution".into(),
            }]);
        }
        if self.has_pending_methods() {
            methods::elaborate(&mut self.file, self.methods, &self.identifiers)
                .map_err(|d| vec![d])?;
        }
        Ok(self.file)
    }
}

/// Unresolved project parts for canonical module rewriting; deliberately not
/// an ordinary Program accepted by any lowering profile.
pub struct RawProjectParts {
    pub functions: Vec<Function>,
    pub structs: Vec<StructDecl>,
    pub enums: Vec<EnumDecl>,
    pub constants: Vec<ConstDecl>,
    pub modules: Vec<ModuleDecl>,
    pub imports: Vec<ImportDecl>,
    pub public: std::collections::BTreeSet<String>,
    pub methods: Vec<ProjectMethod>,
    pub traits: ProjectTraits,
    pub method_calls: bool,
    pub identifiers: std::collections::BTreeMap<String, Span>,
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
mod traits;
pub use methods::{
    ProjectMethod, ResolvedMethod, direct_scalar_evidence, elaborate_resolved_methods,
};
pub use traits::{
    ProjectTraits, ResolvedTraitImpl, TraitDecl, TraitImpl, TraitMetadata, TraitSignature,
    TypeBound, implementer_token,
};

/// Parse an entire standalone source file. Module directives require
/// `parse_module`; visibility markers on standalone items have no effect.
pub fn parse(source: &str) -> Result<Program, Vec<Diagnostic>> {
    let tokens = lexer::lex(source).map_err(|d| vec![d])?;
    parser::module_file(&tokens, false)
        .map_err(|d| vec![d])?
        .elaborate_local()
        .map(|file| file.program)
}

/// Parse one project file before elaboration, without exposing incomplete
/// ordinary declarations. This stage accepts only syntax; semantic errors
/// in pending methods still cause the subsequent elaboration to fail.
pub fn parse_project_module(source: &str) -> Result<RawProjectModule, Vec<Diagnostic>> {
    let tokens = lexer::lex(source).map_err(|d| vec![d])?;
    parser::module_file(&tokens, true).map_err(|d| vec![d])
}

/// Parse one project source file and elaborate its existing local method
/// profile. Module loading and ordinary name resolution remain separate.
/// Errors never produce a partial module.
pub fn parse_module(source: &str) -> Result<ModuleFile, Vec<Diagnostic>> {
    parse_project_module(source)?.elaborate_local()
}

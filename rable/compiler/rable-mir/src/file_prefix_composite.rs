//! Exact standalone composite source partition. No composite proof, ordinary
//! effect admission, host execution or public entry route is established.
use crate::file_prefix::{CheckedFilePrefixSource, check_file_prefix_source};
use crate::pure_prefix_continuation::{PurePrefixContinuation, lower_standalone};
use rable_syntax::{
    self as ast, BinOp, Diagnostic, Expr, ExprKind as E, Function, MatchArm, Span, Stmt,
    StmtKind as S, Type,
};

const ACQUISITION: &str = "acquire_prefix";
const ANALYZE: &str = "analyze";
const ENTRY: &str = "main";
const TRANSPORT_TAG: i128 = 128;

fn fail(span: Span, message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        span,
        message: message.into(),
    }]
}

fn prefix_args() -> Vec<Type> {
    vec![Type::Named("FilePrefix".into(), vec![]), Type::U8]
}

fn prefix_result() -> Type {
    Type::Named("Result".into(), prefix_args())
}

fn named(expr: &Expr, name: &str) -> bool {
    matches!(&expr.kind, E::Var(actual) if actual == name)
}

fn field(expr: &Expr, owner: &str, name: &str) -> bool {
    matches!(&expr.kind, E::Field(base, actual) if actual == name && named(base, owner))
}

fn call(expr: &Expr, name: &str, arity: usize) -> bool {
    matches!(&expr.kind, E::Call(actual, args) if actual == name && args.len() == arity)
}

fn ordinary_binding(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
        && chars.all(|c| c == '_' || c.is_ascii_alphanumeric())
        && !matches!(
            name,
            ACQUISITION | ANALYZE | ENTRY | "FilePrefix" | "Result"
        )
        && !name.starts_with("__rable_")
}

/// Facts of the exactly matched entry boundary. The original function body
/// remains retained separately, so a later independent proof can bind these
/// names and its actual arithmetic rather than trusting supplied metadata.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FilePrefixEntryBindings {
    acquired: String,
    snapshot: String,
    error: String,
}

impl FilePrefixEntryBindings {
    pub fn acquired(&self) -> &str {
        &self.acquired
    }
    pub fn snapshot(&self) -> &str {
        &self.snapshot
    }
    pub fn error(&self) -> &str {
        &self.error
    }
}

fn return_value(arm: &MatchArm) -> Option<&Expr> {
    match arm.body.as_slice() {
        [
            Stmt {
                kind: S::Return(Some(value)),
                ..
            },
        ] => Some(value),
        _ => None,
    }
}

fn entry_shape(f: &Function) -> Result<FilePrefixEntryBindings, Vec<Diagnostic>> {
    if f.name != ENTRY
        || !f.verified
        || f.total
        || f.is_generic()
        || !f.params.is_empty()
        || f.ret != Type::U8
        || f.decreases.is_some()
        || f.effects.len() != 2
        || !f.effects.contains(&ast::Effect::Alloc)
        || !f.effects.contains(&ast::Effect::Io)
        || f.requires.iter().any(|e| e.kind != E::Bool(true))
    {
        return Err(fail(
            f.span,
            "composite entry requires closed verified non-total main()->u8 effects [Alloc, Io]",
        ));
    }
    let outcome = |e: &Expr| {
        matches!(&e.kind, E::Call(name,args) if name == "proof_file_composite_outcome"
            && args.len() == 1 && args[0].kind == E::Result)
    };
    let closed = |e: &Expr| call(e, "proof_file_all_resources_closed", 0);
    if f.ensures.len() != 2
        || f.ensures.iter().filter(|e| outcome(e)).count() != 1
        || f.ensures.iter().filter(|e| closed(e)).count() != 1
    {
        return Err(fail(
            f.span,
            "composite entry requires exact outcome and all-resources-closed clauses",
        ));
    }

    // One evaluation of acquisition, no other statements before or after.
    let [decl, dispatch] = f.body.as_slice() else {
        return Err(fail(
            f.span,
            "composite entry requires exactly acquisition and Result dispatch",
        ));
    };
    let S::Let {
        name: acquired,
        ty: Some(ty),
        mutable: false,
        value,
    } = &decl.kind
    else {
        return Err(fail(
            decl.span,
            "expected immutable typed prefix Result acquisition",
        ));
    };
    if *ty != prefix_result() || !ordinary_binding(acquired) || !call(value, ACQUISITION, 0) {
        return Err(fail(
            decl.span,
            "acquisition must call the actual parameterless acquire_prefix",
        ));
    }
    let S::Match { scrutinee, arms } = &dispatch.kind else {
        return Err(fail(dispatch.span, "expected exact acquired Result match"));
    };
    if !named(scrutinee, acquired) || arms.len() != 2 {
        return Err(fail(
            dispatch.span,
            "composite dispatch must match the acquired Result once",
        ));
    }
    let (mut ok, mut err) = (None, None);
    for arm in arms {
        if arm.enum_name != "Result"
            || arm.type_args != prefix_args()
            || arm.bindings.len() != 1
            || !ordinary_binding(&arm.bindings[0])
            || arm.bindings[0] == *acquired
        {
            return Err(fail(
                arm.span,
                "expected exact Result<FilePrefix,u8> with fresh payload binder",
            ));
        }
        let slot = match arm.variant.as_str() {
            "Ok" => &mut ok,
            "Err" => &mut err,
            _ => return Err(fail(arm.span, "expected only Ok and Err")),
        };
        if slot.replace(arm).is_some() {
            return Err(fail(arm.span, "duplicate composite Result arm"));
        }
    }
    let (Some(ok), Some(err)) = (ok, err) else {
        return Err(fail(dispatch.span, "missing composite Result arm"));
    };
    let snapshot = &ok.bindings[0];
    let error = &err.bindings[0];
    // Distinct roles even across disjoint lexical arms keep the later proof
    // and any future lowering binding unambiguous in this initial profile.
    if snapshot == error {
        return Err(fail(
            dispatch.span,
            "snapshot and failure bindings must be distinct",
        ));
    }

    // An Ok payload is the Copy record returned only after the acquisition
    // proof's normal close/drop cutpoint. The actual source call must use all
    // three fields in positional order, with no calculations or substitutions.
    let success = return_value(ok).is_some_and(|value| {
        matches!(&value.kind, E::Call(name,args) if name == ANALYZE
            && args.len() == 3 && args.iter().zip(["lo","hi","used"])
                .all(|(arg,lane)| field(arg,snapshot,lane)))
    });
    if !success {
        return Err(fail(
            ok.span,
            "Ok must return the actual analyze(snapshot.lo,snapshot.hi,snapshot.used)",
        ));
    }

    // The exact source expression is a u8 result operation. Its definedness
    // and disjoint high tag still need an independent proof over the actual
    // acquisition failure codes (never an arbitrary u8).
    let failure = return_value(err).is_some_and(|value| {
        matches!(&value.kind, E::Binary(BinOp::Add,left,right)
            if left.kind == E::Int(TRANSPORT_TAG) && named(right,error))
    });
    if !failure {
        return Err(fail(
            err.span,
            "Err must return exactly 128 + its transport error payload",
        ));
    }
    Ok(FilePrefixEntryBindings {
        acquired: acquired.clone(),
        snapshot: snapshot.clone(),
        error: error.clone(),
    })
}

/// Immutable checked projection of one actual standalone parsed source.
/// It is not a proof of the composed entry or an executable admission token.
/// Acquisition and ordinary helper proofs must be established separately
/// from these exact partitions, followed by an independent entry proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedFilePrefixComposite {
    source: ast::Program,
    acquisition: CheckedFilePrefixSource,
    continuation: PurePrefixContinuation,
    entry: Function,
    bindings: FilePrefixEntryBindings,
}

impl CheckedFilePrefixComposite {
    pub fn acquisition(&self) -> &CheckedFilePrefixSource {
        &self.acquisition
    }
    pub fn continuation(&self) -> &PurePrefixContinuation {
        &self.continuation
    }
    pub fn entry(&self) -> &Function {
        &self.entry
    }
    pub fn bindings(&self) -> &FilePrefixEntryBindings {
        &self.bindings
    }

    /// Reconstruct the checked partitions and entry from the complete retained
    /// AST, including source identity. Equal graph alone is not sufficient.
    pub fn recheck(&self) -> Result<(), Vec<Diagnostic>> {
        let rebuilt = check_file_prefix_composite_source(&self.source)?;
        if *self != rebuilt {
            return Err(fail(
                self.entry.span,
                "composite checked source projection changed",
            ));
        }
        self.acquisition.recheck()?;
        self.continuation
            .checked_entries()
            .map_err(|why| fail(self.entry.span, why))?;
        Ok(())
    }
}

/// Match the closed shape of the initial composite profile. The input is the
/// complete standalone parsed Program, not a resolved project or a pair of
/// independently selected programs. Standalone parsing rejects mod/import
/// directives; no declaration may be discarded by this projection.
pub fn check_file_prefix_composite_source(
    program: &ast::Program,
) -> Result<CheckedFilePrefixComposite, Vec<Diagnostic>> {
    let span = program
        .functions
        .first()
        .map_or(Span::default(), |f| f.span);
    if program.functions.len() != 3
        || program.structs.len() != 1
        || !program.enums.is_empty()
        || !program.constants.is_empty()
        || !program.scalar_only_generic_functions.is_empty()
        || program.trait_metadata != Default::default()
    {
        return Err(fail(
            span,
            "composite requires precisely FilePrefix and the three standalone declarations",
        ));
    }
    let unique = |name: &str| {
        let mut matches = program.functions.iter().filter(|f| f.name == name);
        let f = matches
            .next()
            .ok_or_else(|| fail(span, format!("missing exact {name} declaration")))?;
        if matches.next().is_some() {
            return Err(fail(span, format!("ambiguous {name} declaration")));
        }
        Ok(f)
    };
    let acquisition = unique(ACQUISITION)?;
    let analyze = unique(ANALYZE)?;
    let entry = unique(ENTRY)?;
    let bindings = entry_shape(entry)?;

    let acquisition = check_file_prefix_source(&ast::Program {
        structs: program.structs.clone(),
        functions: vec![acquisition.clone()],
        ..Default::default()
    })?;
    // The helper declaration is copied from the original source, including
    // its actual body/contracts/signature. No replacement function, caller
    // graph, helper requires, or parameter identities are invented.
    let continuation = lower_standalone(
        &ast::Program {
            functions: vec![analyze.clone()],
            ..Default::default()
        },
        ANALYZE,
        acquisition.plan().limit,
    )?;

    Ok(CheckedFilePrefixComposite {
        source: program.clone(),
        acquisition,
        continuation,
        entry: entry.clone(),
        bindings,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    const ACQUIRE: &str = include_str!("../tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");
    const MAIN: &str = include_str!("../tests/fixtures/file-prefix/composite-entry-draft.rb.txt");

    #[test]
    fn exact_reconstruction_rejects_replaced_entry_bindings_or_actual_helper_source() {
        let source = ast::parse(&format!("{ACQUIRE}\n{MAIN}")).unwrap();
        let checked = check_file_prefix_composite_source(&source).unwrap();
        checked.recheck().unwrap();

        let mut changed = checked.clone();
        changed.entry.body.reverse();
        assert!(changed.recheck().is_err());
        let mut changed = checked.clone();
        changed.bindings.snapshot = "other".into();
        assert!(changed.recheck().is_err());
        let mut changed = checked.clone();
        changed
            .source
            .functions
            .iter_mut()
            .find(|f| f.name == ANALYZE)
            .unwrap()
            .body[0]
            .kind = S::Return(Some(Expr {
            span: Span::default(),
            kind: E::Int(42),
        }));
        assert!(changed.recheck().is_err());
        let mut changed = checked;
        let mut altered = source;
        altered.functions.retain(|f| f.name == ACQUISITION);
        altered.functions[0].requires.push(Expr {
            span: Span::default(),
            kind: E::Bool(true),
        });
        changed.acquisition = check_file_prefix_source(&altered).unwrap();
        // Changes to the actual parsed source bind even when the graph matches.
        assert!(changed.recheck().is_err());
    }
}

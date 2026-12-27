//! Ordinary pure continuation projection for bounded Copy-prefix inputs.
//! No file acquisition, source effect admission, native ABI or public route.
use crate::{Function, Program, RawModuleUnit, Ty, lower};
use rable_syntax::{
    self as ast, BinOp, Diagnostic, Expr, ExprKind as E, Span, Stmt, StmtKind, Type,
};

pub const MAX_PREFIX_CONTINUATION_BYTES: u64 = 16;
pub const MAX_APPLICATION_STATUS: u8 = 127;
const WRAPPER: &str = "__rable_prefix_continuation";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PurePrefixContinuation {
    original: ast::Program,
    entry_name: String,
    limit: u64,
    projection: Program,
    helper: usize,
    wrapper: usize,
}

#[derive(Clone, Copy, Debug)]
pub struct PrefixContinuationEntries<'a> {
    pub helper: &'a Function,
    pub wrapper: &'a Function,
}

impl PurePrefixContinuation {
    pub fn projection(&self) -> &Program {
        &self.projection
    }
    pub fn entry_name(&self) -> &str {
        &self.entry_name
    }
    pub fn limit(&self) -> u64 {
        self.limit
    }

    /// Reconstruct the complete wrapper and exact helper identity from the
    /// stored resolved source. No caller-supplied graph or entry index can
    /// stand in for the actual ordinary continuation.
    pub fn checked_entries(&self) -> Result<PrefixContinuationEntries<'_>, String> {
        let rebuilt = transform(&self.original, &self.entry_name, self.limit)
            .map_err(|why| format!("prefix continuation reconstruction: {why:?}"))?;
        if self.projection != rebuilt.projection
            || self.helper != rebuilt.helper
            || self.wrapper != rebuilt.wrapper
        {
            return Err("prefix continuation differs from exact reconstructed graph".into());
        }
        self.entries()
    }

    fn entries(&self) -> Result<PrefixContinuationEntries<'_>, String> {
        let get = |index: usize, name: &str| {
            self.projection
                .functions
                .get(index)
                .filter(|f| f.name == name)
                .ok_or_else(|| "missing exact ordinary prefix continuation identity".to_string())
        };
        let helper = get(self.helper, &self.entry_name)?;
        let wrapper = get(self.wrapper, WRAPPER)?;
        if self.helper == self.wrapper || !signature(helper) || !signature(wrapper) {
            return Err(
                "prefix continuation requires distinct exact verified total scalar entries".into(),
            );
        }
        Ok(PrefixContinuationEntries { helper, wrapper })
    }
}

fn signature(f: &Function) -> bool {
    f.verified
        && f.total
        && f.ret == Ty::U8
        && f.params.len() == 3
        && f.params.iter().enumerate().all(|(i, &id)| {
            !f.params[..i].contains(&id)
                && f.locals
                    .get(id)
                    .is_some_and(|l| !l.mutable && l.ty == Ty::U64)
        })
}
fn fail(span: Span, message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        span,
        message: message.into(),
    }]
}
fn expr(span: Span, kind: E) -> Expr {
    Expr { span, kind }
}
fn var(span: Span, name: &str) -> Expr {
    expr(span, E::Var(name.into()))
}
fn le(span: Span, left: Expr, right: u64) -> Expr {
    expr(
        span,
        E::Binary(
            BinOp::Le,
            Box::new(left),
            Box::new(expr(span, E::Int(right.into()))),
        ),
    )
}
fn entry_identifier(name: &str) -> bool {
    let mut chars = name.chars();
    chars
        .next()
        .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
        && chars.all(|c| c == '_' || c.is_ascii_alphanumeric())
        && name != "main"
        && !name.starts_with("__rable_")
}

fn transform(
    original: &ast::Program,
    entry: &str,
    limit: u64,
) -> Result<PurePrefixContinuation, Vec<Diagnostic>> {
    let span = Span::default();
    if limit > MAX_PREFIX_CONTINUATION_BYTES || !entry_identifier(entry) {
        return Err(fail(
            span,
            "invalid prefix continuation bound or root entry identifier",
        ));
    }
    if original.functions.iter().any(|f| {
        f.name == WRAPPER || f.name == "main" || !f.total || !f.verified || !f.effects.is_empty()
    }) {
        return Err(fail(
            span,
            "prefix continuation requires only explicitly verified total effect-free ordinary functions, no main or private wrapper",
        ));
    }
    let mut matching = original.functions.iter().filter(|f| f.name == entry);
    let helper = matching
        .next()
        .ok_or_else(|| fail(span, "missing exact resolved root prefix continuation"))?;
    if matching.next().is_some()
        || helper.is_generic()
        || helper.params.len() != 3
        || helper.params.iter().any(|p| p.ty != Type::U64 || p.mutable)
        || helper.ret != Type::U8
    {
        return Err(fail(
            helper.span,
            "selected prefix helper must be a non-generic immutable (u64,u64,u64)->u8 verified total function",
        ));
    }
    let [lo, hi, used] = helper.params.as_slice() else {
        return Err(fail(helper.span, "missing prefix helper scalar arguments"));
    };
    // Deliberately do not copy any helper requires. This wrapper must prove
    // the actual call for arbitrary words and every used in 0..=N, including
    // noncanonical padding. That domain overapproximates acquired snapshots.
    let wrapper = ast::Function {
        name: WRAPPER.into(),
        generics: vec![],
        const_generics: vec![],
        params: helper.params.clone(),
        ret: Type::U8,
        total: true,
        verified: true,
        effects: vec![],
        requires: vec![le(span, var(span, &used.name), limit)],
        ensures: vec![le(
            span,
            expr(span, E::Result),
            u64::from(MAX_APPLICATION_STATUS),
        )],
        decreases: None,
        body: vec![Stmt {
            span,
            kind: StmtKind::Return(Some(expr(
                span,
                E::Call(
                    helper.name.clone(),
                    [lo, hi, used]
                        .into_iter()
                        .map(|p| var(span, &p.name))
                        .collect(),
                ),
            ))),
        }],
        span,
    };
    let mut transformed = original.clone();
    transformed.functions.push(wrapper);
    let projection = lower(&transformed)?;
    if projection.functions.iter().any(|f| !f.total || !f.verified) {
        return Err(fail(
            span,
            "all lowered prefix continuation functions must be explicitly verified and total",
        ));
    }
    let index = |name: &str| {
        let mut matches = projection
            .functions
            .iter()
            .enumerate()
            .filter(|(_, f)| f.name == name);
        let (i, _) = matches
            .next()
            .ok_or_else(|| fail(span, "missing lowered prefix continuation identity"))?;
        if matches.next().is_some() {
            return Err(fail(span, "ambiguous lowered prefix continuation identity"));
        }
        Ok(i)
    };
    let plan = PurePrefixContinuation {
        original: original.clone(),
        entry_name: entry.into(),
        limit,
        helper: index(entry)?,
        wrapper: index(WRAPPER)?,
        projection,
    };
    plan.entries().map_err(|why| fail(span, why))?;
    Ok(plan)
}

/// Use the same ordinary lowering and exact private wrapper reconstruction
/// for an actual standalone pure partition. The caller must retain and
/// recheck the complete composite source; this is not a public root selector.
pub(crate) fn lower_standalone(
    source: &ast::Program,
    entry: &str,
    limit: u64,
) -> Result<PurePrefixContinuation, Vec<Diagnostic>> {
    transform(source, entry, limit)
}

/// Select an actual root declaration before module elaboration and resolve
/// the whole ordinary project. An imported alias or internal canonical name
/// is not a root declaration. Only a pure symbolic projection is produced.
pub fn lower_project(
    units: Vec<RawModuleUnit>,
    root_entry: &str,
    limit: u64,
) -> Result<PurePrefixContinuation, Vec<Diagnostic>> {
    if limit > MAX_PREFIX_CONTINUATION_BYTES || !entry_identifier(root_entry) {
        return Err(fail(
            Span::default(),
            "invalid prefix continuation bound or root entry identifier",
        ));
    }
    let mut seen = false;
    let original = crate::modules::resolve_project_modules_with(units, |path, _, parts| {
        if path.is_empty() {
            let count = parts
                .functions
                .iter()
                .filter(|f| f.name == root_entry)
                .count();
            if seen || count != 1 {
                return Err(fail(
                    Span::default(),
                    "prefix continuation requires exactly one actual selected root declaration",
                ));
            }
            seen = true;
        }
        if parts
            .functions
            .iter()
            .any(|f| f.name == WRAPPER || !f.effects.is_empty() || !f.total || !f.verified)
        {
            return Err(fail(
                Span::default(),
                "prefix continuation source functions must be explicitly verified, total and effect-free",
            ));
        }
        Ok(())
    })?;
    if !seen {
        return Err(fail(
            Span::default(),
            "missing actual root prefix continuation declaration",
        ));
    }
    transform(&original, root_entry, limit)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn plan() -> PurePrefixContinuation {
        let source = "#[verified] #[total] fn analyze(w:u64,x:u64,n:u64)->u8 requires{n<=16} ensures{result<=127}{return 42;}";
        lower_project(
            vec![RawModuleUnit {
                path: vec![],
                file: rable_syntax::parse_project_module(source).unwrap(),
                offset: 0,
            }],
            "analyze",
            16,
        )
        .unwrap()
    }
    #[test]
    fn exact_reconstruction_rejects_modified_domain_range_identity_and_argument_binding() {
        let p = plan();
        assert!(p.checked_entries().is_ok());
        let mut bad = p.clone();
        bad.projection.functions[bad.wrapper].requires.clear();
        assert!(bad.checked_entries().is_err());
        let mut bad = p.clone();
        bad.projection.functions[bad.wrapper].ensures.clear();
        assert!(bad.checked_entries().is_err());
        let mut bad = p.clone();
        bad.projection.functions[bad.wrapper].params.swap(0, 1);
        assert!(bad.checked_entries().is_err());
        let mut bad = p.clone();
        bad.helper = bad.wrapper;
        assert!(bad.checked_entries().is_err());
        let mut bad = p;
        bad.limit = 0;
        assert!(bad.checked_entries().is_err());
    }
}

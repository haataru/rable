//! Distinct proof-only packed output continuation for one completed line.
//! It describes a pure returned value, not an actual stdout operation.
use crate::{Function, Program, RawModuleUnit, Ty, lower, pure_line_io as read};
use rable_syntax::{self as ast, BinOp, Diagnostic, Expr, ExprKind, Span, Stmt, StmtKind, Type};

// The lexer forbids this prefix in source; canonical module mangling
// starts with a numeric path component, not these compiler-only suffixes.
// They are inserted only AFTER ordinary canonical source resolution.
const ENTRY: &str = "__rable_module_line_output_continuation";
const WORDS: [&str; 3] = [
    "__rable_module_line_output_lo",
    "__rable_module_line_output_hi",
    "__rable_module_line_output_used",
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PureLineOutput {
    projection: Program,
    entry: usize,
}

impl PureLineOutput {
    pub fn projection(&self) -> &Program {
        &self.projection
    }

    pub fn entry_index(&self) -> usize {
        self.entry
    }

    pub fn checked_entry(&self) -> Result<&Function, String> {
        let f = self
            .projection
            .functions
            .get(self.entry)
            .ok_or("missing output continuation")?;
        if f.name != ENTRY || !f.total || !f.verified {
            return Err("invalid output continuation identity".into());
        }
        let expected = [Ty::U64, Ty::U64, Ty::U64, Ty::U8];
        if f.params.len() != expected.len()
            || !f
                .params
                .iter()
                .zip(expected)
                .all(|(&id, ty)| f.locals.get(id).is_some_and(|l| l.ty == ty && !l.mutable))
            || f.params
                .iter()
                .enumerate()
                .any(|(i, id)| f.params[..i].contains(id))
        {
            return Err("invalid output continuation parameters".into());
        }
        let Ty::Record { fields, .. } = &f.ret else {
            return Err("line output requires a record return".into());
        };
        // Exact structural transport shape; the nominal record name is not
        // prescribed, and output is never selected by a source-provided name.
        let expected = [
            ("lo", Ty::U64),
            ("hi", Ty::U64),
            ("used", Ty::U64),
            ("status", Ty::U8),
        ];
        if fields.len() != expected.len()
            || !fields
                .iter()
                .zip(expected)
                .all(|((name, ty), (want, sort))| name == want && *ty == sort)
        {
            return Err(
                "line output requires fields lo:u64, hi:u64, used:u64, status:u8 in order".into(),
            );
        }
        Ok(f)
    }
}

fn error(offset: usize, span: Span, message: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic {
        span: Span {
            start: offset.saturating_add(span.start),
            end: offset.saturating_add(span.end),
        },
        message: message.into(),
    }]
}

fn project_root(f: &mut ast::Function, offset: usize) -> Result<(), Vec<Diagnostic>> {
    let mut budget = 200_000;
    if f.is_generic()
        || !f.params.is_empty()
        || !matches!(&f.ret, Type::Named(_,args) if args.is_empty())
        || !f.verified
        || f.total
        || f.effects != [ast::Effect::Io]
        || !f.requires.is_empty()
        || f.decreases.is_some()
        || f.ensures.is_empty()
        || !f
            .ensures
            .iter()
            .all(|e| read::result_contract(e, 1, &mut budget, true))
    {
        return Err(error(
            offset,
            f.span,
            "line output requires #[verified] parameterless Io-only main returning a record with result-only field postconditions",
        ));
    }
    // State created exactly as the existing scalar profile. No actual output
    // effect or second modeled read is recognized.
    read::project_read_prefix(f, offset)
}

/// Normalize the three mutable read destinations by immutable private
/// arguments and local copies. This is done after canonical resolution, so
/// source cannot refer to or capture compiler-generated parameter names.
fn normalize(f: &mut ast::Function) -> Result<(), Vec<Diagnostic>> {
    let span = f.span;
    let [lo, hi, used, kind] = f.params.as_slice() else {
        return Err(error(0, span, "invalid canonical read parameters"));
    };
    if [lo, hi, used]
        .iter()
        .any(|p| p.ty != Type::U64 || !p.mutable)
        || kind.ty != Type::U8
        || kind.mutable
    {
        return Err(error(0, span, "invalid canonical read parameter types"));
    }
    let mut prefix = Vec::new();
    for (param, fresh) in [lo, hi, used].into_iter().zip(WORDS) {
        prefix.push(Stmt {
            span: param.span,
            kind: StmtKind::Let {
                name: param.name.clone(),
                ty: Some(Type::U64),
                mutable: true,
                value: Expr {
                    kind: ExprKind::Var(fresh.into()),
                    span: param.span,
                },
            },
        });
    }
    for (param, fresh) in f.params.iter_mut().zip(WORDS) {
        param.name = fresh.into();
        param.mutable = false;
    }
    let domain_span = f
        .requires
        .first()
        .ok_or_else(|| error(0, span, "missing completed-read domain"))?
        .span;
    let names = [
        WORDS[0].into(),
        WORDS[1].into(),
        WORDS[2].into(),
        f.params[3].name.clone(),
    ];
    f.requires = read::domain(domain_span, &names);
    // Compiler-owned extent obligation is a postcondition, never an assumed
    // read or output bound. The status field is already typed u8.
    f.ensures.push(Expr {
        span,
        kind: ExprKind::Binary(
            BinOp::Le,
            Box::new(Expr {
                span,
                kind: ExprKind::Field(
                    Box::new(Expr {
                        span,
                        kind: ExprKind::Result,
                    }),
                    "used".into(),
                ),
            }),
            Box::new(Expr {
                span,
                kind: ExprKind::Int(16),
            }),
        ),
    });
    prefix.append(&mut f.body);
    f.body = prefix;
    f.name = ENTRY.into();
    Ok(())
}

pub fn lower_project(units: Vec<RawModuleUnit>) -> Result<PureLineOutput, Vec<Diagnostic>> {
    let mut resolved = read::resolve_line_project(units, project_root)?;
    // No original source can refer to this generated identity. Canonical
    // references to the original main remain "main", which ordinary
    // lowering rejects as a callable process entrypoint or missing function.
    if resolved.functions.iter().any(|f| f.name == ENTRY) {
        return Err(error(
            0,
            Span::default(),
            "reserved line output continuation identity",
        ));
    }
    let f = resolved
        .functions
        .iter_mut()
        .find(|f| f.name == "main")
        .ok_or_else(|| error(0, Span::default(), "missing canonical line output root"))?;
    normalize(f)?;
    let projection = lower(&resolved)?;
    if projection.functions.iter().any(|f| !f.total || !f.verified) {
        return Err(error(
            0,
            Span::default(),
            "line output requires every lowered continuation function to be explicitly total and verified",
        ));
    }
    let entry = projection
        .functions
        .iter()
        .position(|f| f.name == ENTRY)
        .ok_or_else(|| error(0, Span::default(), "missing typed line output continuation"))?;
    let plan = PureLineOutput { projection, entry };
    plan.checked_entry()
        .map_err(|why| error(0, Span::default(), why))?;
    Ok(plan)
}

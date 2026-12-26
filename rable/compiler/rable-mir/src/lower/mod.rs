//! Lower only operations with an explicit representation. A rejected function
//! never contributes a partial CFG to the returned program.
use std::collections::{BTreeMap, BTreeSet};

use super::*;
use rable_syntax as ast;

mod calls;
mod constants;
mod enums;
mod expr;
mod loans;
mod mono;
mod records;
mod references;
pub(crate) mod sequence;
mod slices;
use loans::Binding;
use records::Nominals;
mod stmt;

type R<T> = Result<T, Diagnostic>;

fn error(span: Span, message: impl Into<String>) -> Diagnostic {
    Diagnostic {
        span,
        message: message.into(),
    }
}

pub fn lower(program: &ast::Program) -> Result<Program, Vec<Diagnostic>> {
    // Until typed effect operations are admitted by every consumer, never
    // erase a nonempty declared effect into the pure MIR pipeline.
    if let Some(function) = program.functions.iter().find(|f| !f.effects.is_empty()) {
        return Err(vec![Diagnostic {
            span: function.span,
            message: "nonempty effects are not supported by the pure MIR pipeline".into(),
        }]);
    }
    let concrete = mono::preprocess(program).map_err(|e| vec![e])?;
    lower_concrete(
        &concrete.program,
        &concrete.record_arguments,
        &concrete.sum_arguments,
        &concrete.function_arguments,
    )
}

fn lower_concrete(
    program: &ast::Program,
    record_arguments: &[(ast::Type, Span)],
    sum_arguments: &[(ast::Type, Span)],
    function_arguments: &[(ast::Type, Span)],
) -> Result<Program, Vec<Diagnostic>> {
    if program.structs.len().saturating_add(program.enums.len()) > 1024 {
        return Err(vec![error(
            Span::default(),
            "concrete nominal declaration limit 1024 exceeded",
        )]);
    }
    let mut errors = Vec::new();
    let mut functions = Vec::new();
    let mut declarations = BTreeMap::new();
    for f in &program.functions {
        if matches!(f.name.as_str(), "is_variant" | "payload") {
            errors.push(error(f.span, "reserved variant accessor name"));
        }
        if declarations.insert(f.name.as_str(), f).is_some() {
            errors.push(error(f.span, format!("duplicate function '{}'", f.name)));
        }
    }
    let mut names = BTreeSet::new();
    let nominals = match resolve_nominal_catalog(
        program,
        &declarations,
        record_arguments,
        sum_arguments,
        function_arguments,
        true,
    ) {
        Ok(nominals) => nominals,
        Err(ds) => {
            errors.extend(ds);
            return Err(errors);
        }
    };
    for f in &program.functions {
        if !names.insert(&f.name) {
            continue;
        }
        match Builder::function(f, &declarations, &nominals) {
            Ok(f) => functions.push(f),
            Err(e) => errors.push(e),
        }
    }
    if errors.is_empty() {
        calls::acyclic(&functions, &declarations)?;
        Ok(Program { functions })
    } else {
        Err(errors)
    }
}

fn resolve_nominal_catalog(
    program: &ast::Program,
    declarations: &BTreeMap<&str, &ast::Function>,
    record_arguments: &[(ast::Type, Span)],
    sum_arguments: &[(ast::Type, Span)],
    function_arguments: &[(ast::Type, Span)],
    allow_nested_sum: bool,
) -> Result<Nominals, Vec<Diagnostic>> {
    let mut nominals = records::collect(&program.structs, declarations)?;
    // Phantom type arguments must be valid owned layouts too. The nominal
    // record catalog is already resolved, including every unused DAG edge.
    for (argument, span) in record_arguments {
        if records::closed_owned_value_type(argument, &nominals).is_none() {
            return Err(vec![error(
                *span,
                "generic record argument has invalid bounded owned layout",
            )]);
        }
    }
    // Validate the old payload argument domain before catalog construction,
    // retaining diagnostics for invalid phantom record/array arguments.
    // Defer only exact declared direct payload-bearing sum identities.
    let nested_candidates: BTreeSet<_> = program
        .enums
        .iter()
        .filter(|item| item.variants.iter().any(|(_, fields)| !fields.is_empty()))
        .map(|item| item.name.as_str())
        .collect();
    let mut deferred_sums = Vec::new();
    for (argument, span) in sum_arguments {
        let pending_sum = allow_nested_sum
            && matches!(argument, ast::Type::Named(name, args) if args.is_empty() && nested_candidates.contains(name.as_str()));
        if pending_sum {
            deferred_sums.push((argument, span));
        } else if records::closed_owned_value_type(argument, &nominals).is_none() {
            return Err(vec![error(
                *span,
                "generic sum argument has invalid bounded owned layout",
            )]);
        }
    }
    enums::collect(
        &program.enums,
        declarations,
        &mut nominals,
        allow_nested_sum,
    )?;
    for (argument, span) in deferred_sums {
        if !enums::valid_payload_argument(argument, &nominals, allow_nested_sum) {
            return Err(vec![error(
                *span,
                "generic sum argument has invalid bounded owned layout",
            )]);
        }
    }
    for (argument, span) in function_arguments {
        // Unit and borrowed values are not in the source type-argument grammar.
        // result_type is the private call ABI's closed owned-value check; unlike
        // a payload slot, this domain includes independently validated sums.
        if calls::result_type(argument, &nominals).is_none() {
            return Err(vec![error(
                *span,
                "generic function argument has unsupported owned ABI layout",
            )]);
        }
    }
    Ok(nominals)
}

fn ty(t: &ast::Type, span: Span, nominals: &Nominals) -> R<Ty> {
    Ok(match t {
        ast::Type::I8 => Ty::I8,
        ast::Type::I16 => Ty::I16,
        ast::Type::I32 => Ty::I32,
        ast::Type::I64 => Ty::I64,
        ast::Type::U8 => Ty::U8,
        ast::Type::U16 => Ty::U16,
        ast::Type::U32 => Ty::U32,
        ast::Type::U64 => Ty::U64,
        ast::Type::Bool => Ty::Bool,
        ast::Type::Unit => Ty::Unit,
        ast::Type::Array(elem, n) => {
            if i64::try_from(*n).is_err() {
                return Err(error(
                    span,
                    "array length exceeds the representable index range",
                ));
            }
            let elem = ty(elem, span, nominals)?;
            checked_array_type(elem, *n, span)?
        }
        ast::Type::ArrayConst(..) => return Err(error(span, "unlowered named array capacity")),
        ast::Type::ConstArg(_) => {
            return Err(error(span, "const argument is not a standalone type"));
        }
        ast::Type::Ref { .. } | ast::Type::Slice(_) => {
            return Err(error(
                span,
                "references and unsized slices are not supported by this MIR; use a fixed-size array by value",
            ));
        }
        ast::Type::Named(name, args) => {
            if !args.is_empty() {
                return Err(error(span, "generic types are not supported by this MIR"));
            }
            nominals
                .get(name)
                .cloned()
                .ok_or_else(|| error(span, format!("unknown nominal type '{name}'")))?
        }
    })
}

/// Existing nested scalar arrays remain available as local values. Owned
/// record arrays are strictly one-dimensional; never hide a record under
/// an intermediate array layer.
fn contains_record_array(t: &Ty) -> bool {
    let mut current = t;
    while let Ty::Array(elem, ..) = current {
        if matches!(elem.as_ref(), Ty::Record { .. }) {
            return true;
        }
        current = elem;
    }
    false
}
fn checked_array_type(elem: Ty, n: usize, span: Span) -> R<Ty> {
    if matches!(elem, Ty::Enum { .. } | Ty::Sum { .. }) {
        return Err(error(span, "arrays of enums are not supported"));
    }
    if contains_record_array(&elem) {
        return Err(error(span, "nested arrays of records are not supported"));
    }
    let a = Ty::Array(Box::new(elem), n);
    if matches!(&a,Ty::Array(elem,..) if matches!(elem.as_ref(),Ty::Record{..}))
        && a.owned_record_array_layout().is_none()
    {
        return Err(error(
            span,
            "owned record array exceeds bounded element, depth or 32-word layout",
        ));
    }
    Ok(a)
}

fn needs(found: &Ty, expected: &Ty, span: Span) -> R<()> {
    if found == expected {
        Ok(())
    } else {
        Err(error(
            span,
            format!("expected {expected:?}, found {found:?}"),
        ))
    }
}

fn numeric(t: &Ty) -> bool {
    t.is_integer()
}

fn index_type(t: &Ty) -> bool {
    matches!(t, Ty::I64 | Ty::U64)
}

fn binary(op: BinOp, l: Expr, r: Expr, t: Ty) -> Expr {
    Expr {
        ty: t,
        kind: ExprKind::Binary(op, Box::new(l), Box::new(r)),
    }
}
fn unary(op: UnOp, x: Expr, t: Ty) -> Expr {
    Expr {
        ty: t,
        kind: ExprKind::Unary(op, Box::new(x)),
    }
}
fn int(n: i128, t: Ty) -> Expr {
    Expr {
        ty: t,
        kind: ExprKind::Int(n),
    }
}
fn boolean(b: bool) -> Expr {
    Expr {
        ty: Ty::Bool,
        kind: ExprKind::Bool(b),
    }
}
fn unit() -> Expr {
    Expr {
        ty: Ty::Unit,
        kind: ExprKind::Unit,
    }
}
fn empty() -> BasicBlock {
    BasicBlock {
        statements: vec![],
        terminator: Terminator::Unreachable,
        invariants: vec![],
        decreases: None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Runtime,
    Requires,
    Ensures,
    Invariant,
    Measure,
}
/// A while loop has an existing continue header; a range loop lazily
/// allocates its shared checked increment block at the first continue.
struct LoopTarget {
    break_target: BlockId,
    continue_target: Option<BlockId>,
}
struct Builder<'a> {
    declarations: &'a BTreeMap<&'a str, &'a ast::Function>,
    nominals: &'a Nominals,
    f: Function,
    scopes: Vec<BTreeMap<String, Binding>>,
    current: Option<BlockId>,
    next_check: CheckId,
    call_loans: Vec<(LocalId, bool)>,
    // Source scalar reference parameters, distinct from source &[T;1].
    scalar_ref_params: BTreeSet<LocalId>,
    // One exclusive aggregate in/out cell: internal owned local, not source return.
    exclusive_owned_target: Option<LocalId>,
    // Compiler-controlled mutable counters, read-only via source bindings.
    range_indices: BTreeSet<LocalId>,
    loop_targets: Vec<LoopTarget>,
}

impl<'a> Builder<'a> {
    fn function(
        src: &ast::Function,
        declarations: &'a BTreeMap<&'a str, &'a ast::Function>,
        nominals: &'a Nominals,
    ) -> R<Function> {
        if src.is_generic() {
            return Err(error(
                src.span,
                "generic functions require monomorphization, which is not supported by this MIR",
            ));
        }
        if src.decreases.is_some() {
            return Err(error(
                src.span,
                "function-level decreases is not supported; recursive calls are not supported",
            ));
        }
        let source_ret = ty(&src.ret, src.span, nominals)?;
        let exclusive_owned = calls::exclusive_owned_result(src, nominals)?;
        let ret = exclusive_owned.clone().unwrap_or(source_ret.clone());
        if src.name == "main" && matches!(ret, Ty::Enum { .. }) {
            return Err(error(src.span, "process entrypoint cannot return an enum"));
        }
        if exclusive_owned.is_none()
            && matches!(ret, Ty::Record { .. } | Ty::Array(..) | Ty::Sum { .. })
        {
            if src.name == "main" {
                return Err(error(
                    src.span,
                    "process entrypoint cannot return an aggregate",
                ));
            }
            if !src.total {
                return Err(error(
                    src.span,
                    "aggregate result functions must be explicitly #[total]",
                ));
            }
            if calls::result_type(&src.ret, nominals).is_none() {
                return Err(error(
                    src.span,
                    "aggregate result must be a bounded owned record or scalar sum, a scalar array of length <= 16, or a bounded owned record array",
                ));
            }
            // Validate the entire signature even when no source call site
            // refers to this helper. Aggregate results consume one hidden
            // ABI word, including zero-length array results.
            calls::parameters(src, &ret, nominals, src.span)?;
        }
        let has_reference = src
            .params
            .iter()
            .any(|p| matches!(p.ty, ast::Type::Ref { .. }));
        if has_reference {
            for p in &src.params {
                if matches!(p.ty, ast::Type::Ref { .. })
                    && calls::reference_type(&p.ty, nominals).is_none()
                {
                    return Err(error(
                        p.span,
                        "only shared or exclusive references to scalars, fixed scalar arrays of length 0..=256, shared/exclusive scalar slices, or shared bounded records and record arrays are supported as parameters",
                    ));
                }
            }
            if src.name == "main" {
                return Err(error(
                    src.span,
                    "process entrypoint cannot accept shared references or exclusive references",
                ));
            }
            if !src.total {
                return Err(error(
                    src.span,
                    "functions with reference parameters must be explicitly #[total]",
                ));
            }
            if calls::result_type(&src.ret, nominals).is_none() {
                return Err(error(
                    src.span,
                    "shared or exclusive reference helper requires an admissible callable result",
                ));
            }
            calls::parameters(src, &ret, nominals, src.span)?;
        }
        let mut b = Self {
            declarations,
            nominals,
            f: Function {
                name: src.name.clone(),
                locals: vec![],
                params: vec![],
                ret,
                entry: 0,
                blocks: vec![empty()],
                requires: vec![],
                ensures: vec![],
                total: src.total,
                verified: src.verified,
            },
            scopes: vec![BTreeMap::new()],
            current: Some(0),
            next_check: 0,
            call_loans: vec![],
            scalar_ref_params: BTreeSet::new(),
            exclusive_owned_target: None,
            range_indices: BTreeSet::new(),
            loop_targets: vec![],
        };
        for p in &src.params {
            let t = if let Some(t) = calls::reference_type(&p.ty, nominals) {
                t
            } else {
                ty(&p.ty, p.span, nominals)?
            };
            if p.mutable
                && (matches!(t, Ty::Record { .. } | Ty::Sum { .. })
                    || t.owned_record_array_layout().is_some())
            {
                return Err(error(
                    p.span,
                    "record parameters must be immutable; sum parameters must also be immutable",
                ));
            }
            let id = b.declare(&p.name, t, p.mutable, p.span)?;
            if calls::scalar_referent(&p.ty).is_some() {
                b.scalar_ref_params.insert(id);
            }
            if calls::shared_owned_reference(&p.ty, nominals).is_some() {
                b.scopes
                    .last_mut()
                    .expect("parameter scope")
                    .insert(p.name.clone(), Binding::SnapshotRef(id));
            }
            if calls::exclusive_owned_reference(&p.ty, nominals).is_some() {
                let target = b.reserve(
                    format!("$owned{}", b.f.locals.len()),
                    b.f.locals[id].ty.clone(),
                    true,
                );
                b.exclusive_owned_target = Some(target);
                b.scopes.last_mut().expect("parameter scope").insert(
                    p.name.clone(),
                    Binding::ExclusiveOwnedRef { input: id, target },
                );
                b.emit(Statement::Assign {
                    place: Place::Local(target),
                    value: b.local(id),
                });
            }
            b.f.params.push(id);
        }
        b.f.requires = b.formulas(&src.requires, Mode::Requires)?;
        b.f.ensures = b.formulas(&src.ensures, Mode::Ensures)?;
        b.body(&src.body)?;
        if b.current.is_some() {
            if let Some(target) = b.exclusive_owned_target {
                b.finish(Terminator::Return(b.local(target)));
                return Ok(b.f);
            }
            if b.f.ret != Ty::Unit {
                return Err(error(
                    src.span,
                    "reachable fallthrough in function returning a non-unit value",
                ));
            }
            b.finish(Terminator::Return(unit()));
        }
        Ok(b.f)
    }

    fn formulas(&mut self, xs: &[ast::Expr], mode: Mode) -> R<Vec<Expr>> {
        xs.iter()
            .map(|x| self.expr(x, Some(&Ty::Bool), mode))
            .collect()
    }
    fn binding(&self, name: &str) -> Option<Binding> {
        self.scopes.iter().rev().find_map(|s| s.get(name).copied())
    }
    fn lookup(&self, name: &str) -> Option<LocalId> {
        match self.binding(name)? {
            Binding::Value(id) => Some(id),
            Binding::Loan { .. }
            | Binding::Slice { .. }
            | Binding::SnapshotRef(_)
            | Binding::ExclusiveOwnedRef { .. } => None,
        }
    }
    fn lookup_at(&self, name: &str, span: Span) -> R<LocalId> {
        match self.binding(name) {
            Some(Binding::Value(id)) => Ok(id),
            Some(Binding::SnapshotRef(_) | Binding::ExclusiveOwnedRef { .. }) => Err(error(
                span,
                "reference parameters are not first-class; explicitly dereference or forward them",
            )),
            Some(Binding::Loan { .. }) => Err(error(
                span,
                "lexical loans are not first-class values; explicitly dereference the loan",
            )),
            Some(Binding::Slice { .. }) => Err(error(
                span,
                "lexical slices are not first-class values; use only slice indexing or len",
            )),
            None => Err(error(span, format!("unknown local '{name}'"))),
        }
    }
    fn reserve(&mut self, name: String, ty: Ty, mutable: bool) -> LocalId {
        let n = self.f.locals.len();
        self.f.locals.push(Local { name, ty, mutable });
        n
    }
    fn declare(&mut self, name: &str, t: Ty, mutable: bool, span: Span) -> R<LocalId> {
        if self.scopes.last().unwrap().contains_key(name) {
            return Err(error(
                span,
                format!("duplicate local '{name}' in this scope"),
            ));
        }
        let id = self.reserve(name.to_owned(), t, mutable);
        self.scopes
            .last_mut()
            .unwrap()
            .insert(name.to_owned(), Binding::Value(id));
        Ok(id)
    }
    fn local(&self, id: LocalId) -> Expr {
        Expr {
            ty: self.f.locals[id].ty.clone(),
            kind: ExprKind::Local(id),
        }
    }
    fn block(&mut self) -> BlockId {
        let n = self.f.blocks.len();
        self.f.blocks.push(empty());
        n
    }
    fn here(&self) -> BlockId {
        self.current
            .expect("internal invariant: no statement lowered after terminator")
    }
    fn emit(&mut self, s: Statement) {
        let b = self.here();
        self.f.blocks[b].statements.push(s);
    }
    fn finish(&mut self, t: Terminator) {
        let b = self.here();
        self.f.blocks[b].terminator = t;
        self.current = None;
    }
    fn check(&mut self, kind: CheckKind, predicate: Expr, span: Span) -> R<()> {
        let id = self.next_check;
        self.next_check = id
            .checked_add(1)
            .ok_or_else(|| error(span, "too many checks"))?;
        self.emit(Statement::Check {
            id,
            kind,
            predicate,
            span,
        });
        Ok(())
    }
    fn bounds(&mut self, index: &Expr, n: usize, span: Span) -> R<()> {
        let nonnegative = binary(BinOp::Ge, index.clone(), int(0, index.ty.clone()), Ty::Bool);
        let below = binary(
            BinOp::Lt,
            index.clone(),
            int(n as i128, index.ty.clone()),
            Ty::Bool,
        );
        self.check(
            CheckKind::Bounds,
            binary(BinOp::And, nonnegative, below, Ty::Bool),
            span,
        )
    }
}

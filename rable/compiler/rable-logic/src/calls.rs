//! Validate the closed call graph and compute a deterministic dependency order.
//! All syntactic call edges participate, even those later proved unreachable.
use crate::{Finding, Verdict};
use rable_mir::{Expr, ExprKind, Function, Local, Place, Program, Statement, Terminator, Ty};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub(super) struct Graph<'a> {
    functions: BTreeMap<&'a str, &'a Function>,
    deps: BTreeMap<&'a str, BTreeSet<&'a str>>,
    pub order: Vec<&'a Function>,
    pub uses_finite_words: bool,
}

/// Owned nominal values, including zero-length arrays whose element
/// declaration still determines their exact type identity.
fn record_value(ty: &Ty) -> bool {
    matches!(ty, Ty::Record { .. })
        || matches!(ty, Ty::Array(elem, _) if matches!(elem.as_ref(), Ty::Record { .. }))
}
/// Exact array field shape; unlike the ordinary scalar array limit, owned
/// record cells are bounded by their full recursively flattened layout.
pub(super) fn record_field_array(ty: &Ty) -> bool {
    matches!(ty, Ty::Array(elem,n) if scalar(elem) && *n<=rable_mir::MAX_RECORD_ARRAY_ELEMENTS)
        || ty.owned_record_array_layout().is_some()
}
pub(super) fn scalar(ty: &Ty) -> bool {
    ty.is_integer() || *ty == Ty::Bool
}
fn identifier(s: &str) -> bool {
    let mut b = s.bytes();
    s.len() <= 1024
        && b.next()
            .is_some_and(|x| x.is_ascii_alphabetic() || x == b'_')
        && b.all(|x| x.is_ascii_alphanumeric() || x == b'_')
}
/// Shared canonical record shape is a bounded tree of owned scalar leaves.
/// Keep the exact nominal type and immediate field order, never just the
/// flattened word count. The scanner separately checks all child names
/// across the entire program, including dead MIR annotations.
pub(super) fn record_fields(ty: &Ty) -> Option<&[(String, Ty)]> {
    let Ty::Record { name, fields } = ty else {
        return None;
    };
    ty.record_layout()?;
    if !identifier(name) || fields.iter().any(|(n, _)| !identifier(n)) {
        return None;
    }
    Some(fields)
}
/// Unit enum tags are private canonical indices, but enum typing is
/// nominal, not integer typing. This validation is independent of the
/// source frontend and is applied to every MIR occurrence.
pub(super) fn enum_variants(ty: &Ty) -> Option<&[String]> {
    let Ty::Enum { name, variants } = ty else {
        return None;
    };
    if !identifier(name) || variants.is_empty() || variants.len() > 16 {
        return None;
    }
    let mut names = BTreeSet::new();
    if variants
        .iter()
        .any(|v| !identifier(v) || !names.insert(v.as_str()))
    {
        return None;
    }
    Some(variants)
}
pub(super) fn enum_type(ty: &Ty) -> bool {
    matches!(ty, Ty::Enum { .. })
}
pub(super) fn sum_type(ty: &Ty) -> bool {
    matches!(ty, Ty::Sum { .. })
}
pub(super) fn tagged_type(ty: &Ty) -> bool {
    enum_type(ty) || sum_type(ty)
}
/// Validate the complete shared flattened sum layout even for unused variants.
/// Symbolic slots have one logical term per declared payload field; flattened
/// ABI words are counted independently (zero-width fields still have identity).
pub(super) fn sum_variants(ty: &Ty) -> Option<&[(String, Vec<Ty>)]> {
    let Ty::Sum { name, variants } = ty else {
        return None;
    };
    ty.sum_layout()?;
    if !identifier(name) || variants.iter().any(|(n, _)| !identifier(n)) {
        return None;
    }
    Some(variants)
}
pub(super) fn sum_words(ty: &Ty) -> Option<usize> {
    sum_variants(ty)?;
    Some(ty.sum_layout()?.words)
}
pub(super) fn sum_field(ty: &Ty, variant: usize, field: usize) -> Option<(usize, &Ty)> {
    let variants = sum_variants(ty)?;
    let fields = &variants.get(variant)?.1;
    // This is a logical symbolic slot index, not an ABI word offset.
    let offset = variants
        .iter()
        .take(variant)
        .map(|(_, f)| f.len())
        .sum::<usize>();
    let ty = fields.get(field)?;
    Some((offset.checked_add(field)?, ty))
}
/// Internal value ABI: each scalar contributes one word, a fixed array
/// contributes its element count (including zero). A shared or exclusive
/// array reference consumes one pointer word under the internal ABI.
/// No raw pointers, nested arrays or unit arguments are modeled.
pub(super) fn arg_words(ty: &Ty) -> Option<usize> {
    if scalar(ty) {
        return Some(1);
    }
    match ty {
        Ty::Array(elem, n) if scalar(elem) && *n <= 16 => Some(*n),
        Ty::Array(..) => ty.owned_record_array_layout().map(|l| l.words),
        Ty::Record { .. } => ty.record_layout().map(|layout| layout.words),
        Ty::Enum { .. } => enum_variants(ty).map(|_| 1),
        Ty::Sum { .. } => sum_words(ty),
        Ty::Ref { .. } if ty.borrowed_array().is_some() => Some(1),
        Ty::Ref { .. } if ty.borrowed_slice().is_some() => Some(2),
        _ => None,
    }
}
/// Caller slots are disjoint owned places or immutable parameter bindings.
pub(super) fn reference_origin(arg: &Expr) -> Option<(usize, bool)> {
    if let Some((_, exclusive)) = arg.ty.borrowed_slice() {
        return match &arg.kind {
            ExprKind::BorrowSlice { local, .. } | ExprKind::Local(local) => {
                Some((*local, exclusive))
            }
            ExprKind::BorrowSharedSubslice { parent, .. } if !exclusive => Some((*parent, false)),
            ExprKind::BorrowExclusiveSubslice { parent, .. } if exclusive => Some((*parent, true)),
            _ => None,
        };
    }
    let (_, _, exclusive) = arg.ty.borrowed_array()?;
    match &arg.kind {
        ExprKind::Borrow { local, mutable } if *mutable == exclusive => Some((*local, exclusive)),
        ExprKind::Local(id) => Some((*id, exclusive)),
        _ => None,
    }
}
/// Result ABI contributes no additional words for a scalar or Unit, or one hidden
/// caller-owned result slot argument for a fixed scalar aggregate. The
/// compiler-generated pointer is not a symbolic source-level value.
fn result_words(ty: &Ty) -> Option<usize> {
    if scalar(ty) || *ty == Ty::Unit {
        return Some(0);
    }
    match ty {
        Ty::Array(elem, n) if scalar(elem) && *n <= 16 => Some(1),
        Ty::Array(..) => ty.owned_record_array_layout().map(|_| 1),
        Ty::Record { .. } if record_fields(ty).is_some() => Some(1),
        Ty::Enum { .. } if enum_variants(ty).is_some() => Some(0),
        Ty::Sum { .. } if sum_variants(ty).is_some() => Some(1),
        _ => None,
    }
}
pub(super) fn signature_valid(f: &Function) -> bool {
    if !f.total || f.params.len() > 512 {
        return false;
    }
    let Some(mut words) = result_words(&f.ret) else {
        return false;
    };
    let mut ids = BTreeSet::new();
    for &p in &f.params {
        if !ids.insert(p) {
            return false;
        }
        let Some(l) = f.locals.get(p) else {
            return false;
        };
        if l.mutable {
            return false;
        }
        let Some(n) = arg_words(&l.ty) else {
            return false;
        };
        let Some(total) = words.checked_add(n) else {
            return false;
        };
        words = total;
        if words > 32 {
            return false;
        }
    }
    true
}
fn unknown(function: &str, obligation: impl Into<String>) -> Finding {
    Finding {
        function: function.to_owned(),
        obligation: obligation.into(),
        verdict: Verdict::Unknown,
        counterexample: vec![],
    }
}
impl<'a> Graph<'a> {
    pub fn build(program: &'a Program) -> Result<Self, Finding> {
        if program.functions.is_empty() {
            return Err(unknown("", "empty program"));
        }
        if program.functions.len() > 512 {
            return Err(unknown("", "function count limit exceeded"));
        }
        let mut graph = Self {
            functions: BTreeMap::new(),
            deps: BTreeMap::new(),
            order: vec![],
            uses_finite_words: false,
        };
        for f in &program.functions {
            if graph.functions.insert(&f.name, f).is_some() {
                return Err(unknown(&f.name, "duplicate function name"));
            }
        }
        graph.uses_finite_words = validate_nominals(program, &graph.functions)?;
        let mut called = BTreeSet::new();
        for f in &program.functions {
            let mut deps = BTreeSet::new();
            for block in &f.blocks {
                for s in &block.statements {
                    let Statement::Call {
                        dest,
                        function,
                        args,
                    } = s
                    else {
                        continue;
                    };
                    let callee = graph
                        .functions
                        .get(function.as_str())
                        .ok_or_else(|| unknown(&f.name, format!("unknown callee {function}")))?;
                    if function == "main" {
                        return Err(unknown(&f.name, "calls to main are forbidden"));
                    }
                    if !callee.total {
                        return Err(unknown(
                            &f.name,
                            format!("callee {function} must be explicitly total"),
                        ));
                    }
                    if result_words(&callee.ret).is_none() {
                        return Err(unknown(
                            &f.name,
                            format!(
                                "callee {function} must have supported Unit, scalar or fixed scalar aggregate result"
                            ),
                        ));
                    }
                    if !signature_valid(callee) {
                        return Err(unknown(
                            &f.name,
                            format!(
                                "callee {function}: invalid immutable value signature (scalar, flat records, or fixed scalar arrays <=16, <=32 ABI words including aggregate result slot)"
                            ),
                        ));
                    }
                    if f.locals.get(*dest).is_none_or(|d| d.ty != callee.ret) {
                        return Err(unknown(
                            &f.name,
                            format!("call {function}: invalid destination type"),
                        ));
                    }
                    if args.len() != callee.params.len() {
                        return Err(unknown(&f.name, format!("call {function}: arity mismatch")));
                    }
                    for (&p, arg) in callee.params.iter().zip(args) {
                        if callee.locals.get(p).is_none_or(|l| {
                            arg_words(&l.ty).is_none() || l.ty != arg.ty || l.mutable
                        }) {
                            return Err(unknown(
                                &f.name,
                                format!(
                                    "call {function}: arguments must match immutable scalar, record, or fixed scalar array parameters"
                                ),
                            ));
                        }
                    }
                    deps.insert(callee.name.as_str());
                    called.insert(callee.name.as_str());
                }
            }
            graph.deps.insert(f.name.as_str(), deps);
        }
        // An immutable-parameter declaration alone is not sufficient for MIR
        // constructed by clients. Reject every write to parameter places.
        for name in called {
            let f = graph.functions[name];
            for block in &f.blocks {
                for s in &block.statements {
                    let dest = match s {
                        Statement::Assign {
                            place:
                                Place::Local(l)
                                | Place::Index { local: l, .. }
                                | Place::Field { local: l, .. }
                                | Place::FieldIndex { local: l, .. },
                            ..
                        } => Some(*l),
                        Statement::Call { dest, .. } => Some(*dest),
                        Statement::Check { .. }
                        | Statement::Assign {
                            place: Place::DerefIndex { .. },
                            ..
                        } => None,
                    };
                    if dest.is_some_and(|id| f.params.contains(&id)) {
                        return Err(unknown(name, "callable helper writes its parameter"));
                    }
                }
            }
        }
        // Kahn-style elimination in source order; no recursion or stack growth.
        let mut done = BTreeSet::new();
        while graph.order.len() != program.functions.len() {
            let previous = graph.order.len();
            for f in &program.functions {
                if !done.contains(f.name.as_str()) && graph.deps[f.name.as_str()].is_subset(&done) {
                    done.insert(f.name.as_str());
                    graph.order.push(f);
                }
            }
            if previous == graph.order.len() {
                let name = program
                    .functions
                    .iter()
                    .find(|f| !done.contains(f.name.as_str()))
                    .map(|f| f.name.as_str())
                    .unwrap_or("");
                return Err(unknown(name, "recursive call graph is unsupported"));
            }
        }
        Ok(graph)
    }
    pub fn callee(&self, name: &str) -> Option<&'a Function> {
        self.functions.get(name).copied()
    }
    pub fn dependencies(&self, name: &str) -> &BTreeSet<&'a str> {
        &self.deps[name]
    }
}

// Validate the nominal table reconstructed from *all* MIR type occurrences,
// including dead blocks and inline constructor/projection nodes. The same
// nominal name may not silently denote two different layouts.
fn validate_nominals<'a>(
    program: &'a Program,
    functions: &BTreeMap<&'a str, &'a Function>,
) -> Result<bool, Finding> {
    struct Scanner<'a, 'f> {
        layouts: BTreeMap<&'a str, &'a Ty>,
        functions: &'f BTreeMap<&'a str, &'a Function>,
        work: usize,
        allow_old_ref: bool,
        uses_finite_words: bool,
        // Only a call-local exclusive child suspends its immediate parent.
        // Later raw expression operands must not access the reserved origin.
        suspended_subslice_parents: BTreeSet<usize>,
    }
    impl<'a> Scanner<'a, '_> {
        fn tick(&mut self, depth: usize) -> Result<(), String> {
            if depth > 64 {
                return Err("MIR nominal scan depth limit".into());
            }
            self.work = self
                .work
                .checked_sub(1)
                .ok_or("MIR nominal scan work limit")?;
            Ok(())
        }
        fn ty(&mut self, ty: &'a Ty, nested: bool, depth: usize) -> Result<(), String> {
            self.tick(depth)?;
            match ty {
                Ty::Record { name, .. } => {
                    if nested {
                        return Err("nested record type is unsupported".into());
                    }
                    let fields = record_fields(ty).ok_or("invalid nominal record layout")?;
                    if self.functions.contains_key(name.as_str()) {
                        return Err("nominal record name conflicts with function".into());
                    }
                    if let Some(prior) = self.layouts.insert(name, ty)
                        && prior != ty
                    {
                        return Err("conflicting layouts for nominal record name".into());
                    }
                    // Record children are the only newly supported nested
                    // types. Validate them as nominal declarations rather
                    // than treating a flattened word layout as identity.
                    for (_, child) in fields {
                        if !scalar(child)
                            && !matches!(child, Ty::Record { .. })
                            && !record_field_array(child)
                        {
                            return Err("unsupported record field type".into());
                        }
                        self.ty(child, false, depth + 1)?;
                    }
                }
                Ty::Enum { name, .. } => {
                    if nested {
                        return Err("nested enum type is unsupported".into());
                    }
                    enum_variants(ty).ok_or("invalid nominal enum layout")?;
                    if self.functions.contains_key(name.as_str()) {
                        return Err("nominal enum name conflicts with function".into());
                    }
                    if let Some(prior) = self.layouts.insert(name, ty)
                        && prior != ty
                    {
                        return Err("conflicting layouts for nominal enum name".into());
                    }
                }
                Ty::Sum { name, .. } => {
                    if nested {
                        return Err("nested sum type is unsupported".into());
                    }
                    let variants = sum_variants(ty).ok_or("invalid nominal sum layout")?;
                    if self.functions.contains_key(name.as_str()) {
                        return Err("nominal sum name conflicts with function".into());
                    }
                    if let Some(prior) = self.layouts.insert(name, ty)
                        && prior != ty
                    {
                        return Err("conflicting layouts for nominal sum name".into());
                    }
                    // Direct nested sums participate in the same nominal
                    // catalog. The complete checked layout excludes sums
                    // hidden in arrays, records or reference values.
                    for (_, fields) in variants {
                        for child in fields {
                            self.ty(child, false, depth + 1)?;
                        }
                    }
                }
                Ty::Array(inner, _) if matches!(inner.as_ref(), Ty::Record { .. }) => {
                    if nested || ty.owned_record_array_layout().is_none() {
                        return Err("invalid owned record array layout".into());
                    }
                    // Validate the element declaration even at length zero.
                    self.ty(inner, false, depth + 1)?;
                }
                Ty::Array(inner, _) => self.ty(inner, true, depth + 1)?,
                Ty::Slice(_) => return Err("unsized slice cannot be a value type".into()),
                Ty::Ref { inner, .. } => {
                    if nested {
                        return Err("nested references are unsupported".into());
                    }
                    if let Some((elem, _)) = ty.borrowed_slice() {
                        self.ty(elem, true, depth + 1)?;
                    } else if ty.borrowed_array().is_some() {
                        self.ty(inner, true, depth + 1)?;
                    } else {
                        return Err("invalid fixed-array or shared slice reference".into());
                    }
                }
                _ => {}
            }
            Ok(())
        }
        /// A logical reference may occur only directly as a call argument or
        /// the operand of a dereference. The latter is always the
        /// immutable parameter binding (or its entry snapshot in a contract).
        fn ref_operand(
            &mut self,
            f: &'a Function,
            e: &'a Expr,
            depth: usize,
            allow_old: bool,
            allow_borrow: bool,
        ) -> Result<(), String> {
            self.tick(depth)?;
            self.ty(&e.ty, false, 0)?;
            if e.ty.borrowed_array().is_none() && e.ty.borrowed_slice().is_none() {
                return Err("invalid reference operand".into());
            }
            match &e.kind {
                ExprKind::Local(id) | ExprKind::Old(id)
                    if matches!(e.kind, ExprKind::Local(_)) || allow_old =>
                {
                    if self.suspended_subslice_parents.contains(id) {
                        return Err("access to suspended exclusive subslice parent".into());
                    }
                    let local = f.locals.get(*id).ok_or("invalid reference parameter")?;
                    if !f.params.contains(id) || local.ty != e.ty || local.mutable {
                        return Err("reference binding must be an immutable parameter".into());
                    }
                }
                ExprKind::Borrow { mutable, local } if allow_borrow => {
                    let (elem, n, exclusive) = e.ty.borrowed_array()
                        .ok_or("invalid fixed-array reference operand")?;
                    let owner = f.locals.get(*local).ok_or("invalid borrowed array owner")?;
                    if *mutable != exclusive || !matches!(&owner.ty, Ty::Array(t, len) if t.as_ref() == elem && *len == n) || (exclusive && !owner.mutable) {
                        return Err("borrowed owner has wrong array type or mode".into());
                    }
                }
                ExprKind::BorrowSharedSubslice { parent, start, len }
                | ExprKind::BorrowExclusiveSubslice { parent, start, len } if allow_borrow => {
                    if self.suspended_subslice_parents.contains(parent) {
                        return Err("access to suspended exclusive subslice parent".into());
                    }
                    let owner = f.locals.get(*parent).ok_or("invalid subslice parent")?;
                    let expected_exclusive = matches!(e.kind, ExprKind::BorrowExclusiveSubslice { .. });
                    if e.ty.borrowed_slice().is_none_or(|(_, exclusive)| exclusive != expected_exclusive)
                        || owner.ty != e.ty || owner.mutable || !f.params.contains(parent)
                        || !captured_u64(&f.locals, start) || !captured_u64(&f.locals, len)
                    {
                        return Err("subslice requires exact immutable parameter mode and captured u64 coordinates".into());
                    }
                    self.expr(f, start, depth + 1, false)?;
                    self.expr(f, len, depth + 1, false)?;
                }
                ExprKind::BorrowSlice { local, start, len } if allow_borrow => {
                    let (elem, exclusive) = e.ty.borrowed_slice().ok_or("invalid slice reference operand")?;
                    let owner = f.locals.get(*local).ok_or("invalid borrowed slice owner")?;
                    if !matches!(&owner.ty, Ty::Array(t, n) if t.as_ref() == elem && *n <= crate::term::MAX_CELLS)
                        || start.ty != Ty::U64 || len.ty != Ty::U64 || (exclusive && !owner.mutable) {
                        return Err("borrowed slice owner or extent type mismatch".into());
                    }
                    self.expr(f, start, depth + 1, false)?;
                    self.expr(f, len, depth + 1, false)?;
                }
                _ => return Err(
                    "reference may only be forwarded, borrowed at call, or dereferenced from a parameter".into(),
                ),
            }
            Ok(())
        }
        // A slice is an unsized view, never an ordinary MIR value. Only
        // Len and Index may consume a direct dereference of a borrowed slice
        // parameter (including old in postconditions).
        fn slice_operand(
            &mut self,
            f: &'a Function,
            e: &'a Expr,
            depth: usize,
            math: bool,
        ) -> Result<(), String> {
            self.tick(depth)?;
            let Ty::Slice(elem) = &e.ty else {
                return Err("expected slice operand".into());
            };
            let ExprKind::Deref(reference) = &e.kind else {
                return Err("slice operand must dereference an exact parameter".into());
            };
            if reference.ty.borrowed_slice().map(|(t, _)| t) != Some(elem.as_ref()) {
                return Err("slice dereference element mismatch".into());
            }
            self.ref_operand(f, reference, depth + 1, math && self.allow_old_ref, false)
        }
        fn expr(
            &mut self,
            f: &'a Function,
            e: &'a Expr,
            depth: usize,
            math: bool,
        ) -> Result<(), String> {
            self.tick(depth)?;
            self.ty(&e.ty, false, 0)?;
            use ExprKind::*;
            if matches!(
                &e.kind,
                Unary(rable_mir::UnOp::BitNot, _)
                    | Binary(
                        rable_mir::BinOp::BitAnd
                            | rable_mir::BinOp::BitOr
                            | rable_mir::BinOp::BitXor
                            | rable_mir::BinOp::Shl
                            | rable_mir::BinOp::Shr,
                        _,
                        _
                    )
            ) {
                self.uses_finite_words = true;
            }
            if matches!(e.ty, Ty::Ref { .. }) {
                return Err("reference value may not escape its call or dereference".into());
            }
            if matches!(e.ty, Ty::Record { .. })
                && !matches!(
                    &e.kind,
                    Record(_)
                        | Field(..)
                        | Index(..)
                        | SumField { .. }
                        | Local(_)
                        | Old(_)
                        | Result
                )
            {
                return Err("invalid expression of nominal record type".into());
            }
            if matches!(e.ty, Ty::Array(..))
                && record_value(&e.ty)
                && !matches!(
                    &e.kind,
                    Array(_) | Field(..) | SumField { .. } | Local(_) | Old(_) | Result
                )
            {
                return Err("invalid expression of owned record array type".into());
            }
            if enum_type(&e.ty) && !matches!(&e.kind, EnumVariant(_) | Local(_) | Old(_) | Result) {
                return Err("invalid expression of nominal enum type".into());
            }
            if sum_type(&e.ty)
                && !matches!(
                    &e.kind,
                    SumVariant { .. } | SumField { .. } | Local(_) | Old(_) | Result
                )
            {
                return Err("invalid expression of nominal sum type".into());
            }
            match &e.kind {
                SliceIndex {
                    base,
                    start,
                    len,
                    index,
                } => {
                    if !math {
                        return Err("slice logical index is specification-only".into());
                    }
                    let Ty::Array(elem, n) = &base.ty else {
                        return Err(
                            "slice logical index requires fixed scalar array backing".into()
                        );
                    };
                    if !scalar(elem) || *n > crate::term::MAX_CELLS || **elem != e.ty {
                        return Err("slice logical index backing or result type mismatch".into());
                    }
                    if [start, len, index].iter().any(|e| e.ty != Ty::U64) {
                        return Err("slice logical index coordinates must be u64".into());
                    }
                    for x in [base, start, len, index] {
                        self.expr(f, x, depth + 1, math)?;
                    }
                }
                SumVariant { variant, fields } => {
                    let variants = sum_variants(&e.ty)
                        .ok_or("sum constructor requires valid nominal layout")?;
                    let (_, expected) = variants
                        .get(*variant)
                        .ok_or("sum variant tag out of range")?;
                    if fields.len() != expected.len()
                        || fields.iter().zip(expected).any(|(x, t)| x.ty != *t)
                    {
                        return Err("sum constructor payload shape or type mismatch".into());
                    }
                    for x in fields {
                        self.expr(f, x, depth + 1, math)?;
                    }
                }
                SumTag(base) => {
                    sum_variants(&base.ty).ok_or("sum tag requires valid nominal sum")?;
                    if e.ty != Ty::U64 {
                        return Err("sum tag projection must have u64 type".into());
                    }
                    self.expr(f, base, depth + 1, math)?;
                }
                SumField {
                    base,
                    variant,
                    field,
                } => {
                    let (_, t) = sum_field(&base.ty, *variant, *field)
                        .ok_or("sum payload projection index out of range")?;
                    if *t != e.ty {
                        return Err("sum payload projection type mismatch".into());
                    }
                    self.expr(f, base, depth + 1, math)?;
                }
                EnumVariant(tag) => {
                    let variants = enum_variants(&e.ty)
                        .ok_or("enum constructor requires valid nominal enum")?;
                    if *tag >= variants.len() {
                        return Err("enum variant tag out of range".into());
                    }
                }
                Record(xs) => {
                    let fields = record_fields(&e.ty)
                        .ok_or("record construction requires valid nominal record")?;
                    if fields.len() != xs.len()
                        || xs.iter().zip(fields).any(|(x, (_, ty))| x.ty != *ty)
                    {
                        return Err("record constructor shape or field type mismatch".into());
                    }
                    for x in xs {
                        self.expr(f, x, depth + 1, math)?;
                    }
                }
                Field(base, k) => {
                    let fields =
                        record_fields(&base.ty).ok_or("field requires valid nominal record")?;
                    if fields.get(*k).is_none_or(|(_, t)| *t != e.ty) {
                        return Err("record projection index or field type mismatch".into());
                    }
                    self.expr(f, base, depth + 1, math)?;
                }
                ValueEq(left, right) => {
                    if !math
                        || e.ty != Ty::Bool
                        || left.ty != right.ty
                        || !left.ty.proof_value_equality()
                    {
                        return Err("owned value equality requires exact same admitted type in a specification".into());
                    }
                    self.expr(f, left, depth + 1, math)?;
                    self.expr(f, right, depth + 1, math)?;
                }
                Binary(op, a, b) => {
                    use rable_mir::BinOp as B;
                    if matches!(op, B::BitAnd | B::BitOr | B::BitXor)
                        && (!a.ty.is_integer() || a.ty != b.ty || a.ty != e.ty)
                    {
                        return Err("invalid finite-word bitwise operands or result".into());
                    }
                    if matches!(op, B::Shl | B::Shr)
                        && (!a.ty.is_integer() || b.ty != Ty::U64 || a.ty != e.ty)
                    {
                        return Err("invalid finite-word shift operand or count type".into());
                    }

                    if record_value(&a.ty) || record_value(&b.ty) {
                        return Err(
                            "whole-record and record-array binary operations are unsupported"
                                .into(),
                        );
                    }
                    if [&a.ty, &b.ty]
                        .iter()
                        .any(|t| sum_type(t) && t.sum_layout().is_none_or(|l| !l.scalar_only))
                    {
                        return Err("aggregate sum equality is unsupported".into());
                    }
                    if (tagged_type(&a.ty) || tagged_type(&b.ty))
                        && (!matches!(op, rable_mir::BinOp::Eq | rable_mir::BinOp::Ne)
                            || a.ty != b.ty
                            || e.ty != Ty::Bool)
                    {
                        return Err(
                            "enum operands require equality on identical nominal type".into()
                        );
                    }
                    self.expr(f, a, depth + 1, math)?;
                    self.expr(f, b, depth + 1, math)?;
                }
                Index(a, b) => {
                    if (matches!(a.kind, Field(..))
                        || record_value(&a.ty)
                        || matches!(e.ty, Ty::Record { .. }))
                        && !(record_field_array(&a.ty)
                            && matches!(&a.ty,Ty::Array(elem,_) if elem.as_ref()==&e.ty)
                            && matches!(b.ty, Ty::I64 | Ty::U64))
                    {
                        return Err("invalid record array projection index type".into());
                    }
                    if matches!(a.ty, Ty::Record { .. }) || matches!(b.ty, Ty::Record { .. }) {
                        return Err("record indexing is unsupported".into());
                    }
                    if tagged_type(&a.ty) || tagged_type(&b.ty) {
                        return Err("enum indexing is unsupported".into());
                    }
                    if let Ty::Slice(elem) = &a.ty {
                        if elem.as_ref() != &e.ty || b.ty != Ty::U64 {
                            return Err("slice index element or index type mismatch".into());
                        }
                        self.slice_operand(f, a, depth + 1, math)?;
                    } else {
                        self.expr(f, a, depth + 1, math)?;
                    }
                    self.expr(f, b, depth + 1, math)?;
                }
                Deref(a) => {
                    let (elem, n, _) =
                        a.ty.borrowed_array()
                            .ok_or("dereference requires borrowed array parameter")?;
                    if !matches!(&e.ty,Ty::Array(t,len) if t.as_ref()==elem && *len==n) {
                        return Err("dereference result type mismatch".into());
                    }
                    self.ref_operand(f, a, depth + 1, math && self.allow_old_ref, false)?;
                }
                Len(a)
                    if matches!(a.kind, Field(..))
                        || matches!(&a.ty, Ty::Array(..)) && record_value(&a.ty) =>
                {
                    if e.ty != Ty::U64 || !record_field_array(&a.ty) {
                        return Err("invalid record array length projection".into());
                    }
                    self.expr(f, a, depth + 1, math)?;
                }
                Len(a) if matches!(a.ty, Ty::Slice(_)) => {
                    if e.ty != Ty::U64 {
                        return Err("slice length must be u64".into());
                    }
                    self.slice_operand(f, a, depth + 1, math)?;
                }
                Unary(rable_mir::UnOp::BitNot, a) => {
                    if !a.ty.is_integer() || e.ty != a.ty {
                        return Err("invalid finite-word complement operand or result".into());
                    }
                    self.expr(f, a, depth + 1, math)?;
                }
                Unary(_, a) | Cast(a) | Len(a) => {
                    if matches!(a.ty, Ty::Record { .. }) {
                        return Err(
                            "record unary operations, casts and length are unsupported".into()
                        );
                    }
                    if tagged_type(&a.ty) {
                        return Err("enum arithmetic, casts and indexing are unsupported".into());
                    }
                    self.expr(f, a, depth + 1, math)?;
                }
                Array(xs) => {
                    let Ty::Array(elem, n) = &e.ty else {
                        return Err("array constructor requires array type".into());
                    };
                    if xs.len() != *n || xs.iter().any(|x| x.ty != **elem) {
                        return Err("array constructor shape or element type mismatch".into());
                    }
                    for x in xs {
                        self.expr(f, x, depth + 1, math)?;
                    }
                }
                Fits { ty, value } => {
                    if matches!(ty, Ty::Record { .. }) || matches!(value.ty, Ty::Record { .. }) {
                        return Err("record Fits is unsupported".into());
                    }
                    if tagged_type(ty) || tagged_type(&value.ty) {
                        return Err("enum Fits is unsupported".into());
                    }
                    self.ty(ty, false, 0)?;
                    self.expr(f, value, depth + 1, math)?;
                }
                Quantifier {
                    local,
                    lower,
                    upper,
                    body,
                    ..
                } => {
                    if f.locals
                        .get(*local)
                        .is_some_and(|l| matches!(l.ty, Ty::Ref { .. }))
                    {
                        return Err("reference cannot be a quantifier binder".into());
                    }
                    if tagged_type(&lower.ty) || tagged_type(&upper.ty) {
                        return Err("enum quantifiers are unsupported".into());
                    }
                    self.expr(f, lower, depth + 1, math)?;
                    self.expr(f, upper, depth + 1, math)?;
                    self.expr(f, body, depth + 1, math)?;
                }
                Borrow { .. }
                | BorrowSlice { .. }
                | BorrowSharedSubslice { .. }
                | BorrowExclusiveSubslice { .. } => {
                    return Err("borrow only allowed as direct reference call argument".into());
                }
                Local(id) | Old(id) => {
                    let local = f.locals.get(*id);
                    if local.is_some_and(|l| matches!(l.ty, Ty::Ref { .. })) {
                        return Err("forged reference local annotation or escaped reference".into());
                    }
                    if (record_value(&e.ty)
                        || tagged_type(&e.ty)
                        || local.is_some_and(|l| record_value(&l.ty) || tagged_type(&l.ty)))
                        && (local.is_none_or(|l| l.ty != e.ty)
                            || (matches!(e.kind, Old(_))
                                && (!math || !self.allow_old_ref || !f.params.contains(id))))
                    {
                        return Err("record local or old annotation mismatch".into());
                    }
                }
                Result => {
                    if (record_value(&f.ret)
                        || record_value(&e.ty)
                        || tagged_type(&f.ret)
                        || tagged_type(&e.ty))
                        && (f.ret != e.ty || !math || !self.allow_old_ref)
                    {
                        return Err("record result annotation mismatch".into());
                    }
                }
                Int(_) | Bool(_) | Unit => {}
            }
            Ok(())
        }
        fn function(&mut self, f: &'a Function) -> Result<(), String> {
            let mut captures = BTreeSet::new();
            let aggregate = matches!(f.ret, Ty::Record { .. } | Ty::Array(..) | Ty::Sum { .. });
            if enum_type(&f.ret) && f.name == "main" {
                return Err("main cannot return enum".into());
            }
            if aggregate {
                if f.name == "main" {
                    return Err("main cannot return an aggregate".into());
                }
                if result_words(&f.ret).is_none() {
                    return Err("unsupported aggregate result shape".into());
                }
                if !signature_valid(f) {
                    return Err("aggregate result requires total immutable value signature (<=32 ABI words including result slot)".into());
                }
            }
            if matches!(f.ret, Ty::Ref { .. }) {
                return Err("reference return is unsupported".into());
            }
            self.ty(&f.ret, false, 0)?;
            let mut has_ref = false;
            for (id, l) in f.locals.iter().enumerate() {
                if matches!(l.ty, Ty::Ref { .. }) {
                    if !f.params.contains(&id)
                        || l.mutable
                        || (l.ty.borrowed_array().is_none() && l.ty.borrowed_slice().is_none())
                    {
                        return Err(
                            "references only permitted as immutable array reference parameter bindings".into(),
                        );
                    }
                    has_ref = true;
                }
            }
            if has_ref && (f.name == "main" || !signature_valid(f)) {
                return Err(
                    "array reference parameter requires internal total immutable value ABI".into(),
                );
            }
            for &id in &f.params {
                if f.locals.get(id).is_some_and(|l| {
                    (record_value(&l.ty) || matches!(l.ty, Ty::Sum { .. })) && l.mutable
                }) {
                    return Err("record parameters must be immutable".into());
                }
            }
            for l in &f.locals {
                self.ty(&l.ty, false, 0)?;
            }
            self.allow_old_ref = false;
            for e in &f.requires {
                self.expr(f, e, 0, true)?;
            }
            self.allow_old_ref = true;
            for e in &f.ensures {
                self.expr(f, e, 0, true)?;
            }
            self.allow_old_ref = false;
            for b in &f.blocks {
                self.tick(0)?;
                for e in b.invariants.iter().chain(&b.decreases) {
                    self.expr(f, e, 0, true)?;
                }
                for st in &b.statements {
                    self.tick(0)?;
                    match st {
                        Statement::Assign { place, value } => {
                            let local = match place {
                                Place::Local(l)
                                | Place::Index { local: l, .. }
                                | Place::DerefIndex { local: l, .. }
                                | Place::Field { local: l, .. }
                                | Place::FieldIndex { local: l, .. } => *l,
                            };
                            let decl = f.locals.get(local).ok_or("invalid assignment local")?;
                            if let Place::Field { path, .. } = place {
                                if !decl.mutable || f.params.contains(&local) {
                                    return Err("record field update requires mutable owned nonparameter root".into());
                                }
                                let (_, terminal) = decl
                                    .ty
                                    .record_field_path(path)
                                    .ok_or("invalid record field assignment path")?;
                                if terminal != &value.ty {
                                    return Err(
                                        "record field update requires exact nominal terminal type"
                                            .into(),
                                    );
                                }
                            } else if let Place::FieldIndex { path, index, .. } = place {
                                if !decl.mutable || f.params.contains(&local) {
                                    return Err("record array field update requires mutable owned nonparameter root".into());
                                }
                                let (_, terminal) = decl
                                    .ty
                                    .record_field_path(path)
                                    .ok_or("invalid record array field assignment path")?;
                                if !(record_field_array(terminal)
                                    && matches!(terminal,Ty::Array(elem,_) if elem.as_ref()==&value.ty))
                                    || !matches!(index.ty, Ty::I64 | Ty::U64)
                                    || matches!(index.kind,ExprKind::Local(id) if f.locals.get(id).is_none_or(|l|l.ty!=index.ty))
                                {
                                    return Err(
                                        "record array field index or element type mismatch".into(),
                                    );
                                }
                            } else if let Place::Index { index, .. } = place
                                && (record_value(&decl.ty) || record_value(&value.ty))
                            {
                                if !decl.mutable
                                    || f.params.contains(&local)
                                    || decl.ty.owned_record_array_layout().is_none()
                                    || !matches!(&decl.ty,Ty::Array(elem,_) if elem.as_ref()==&value.ty)
                                    || !matches!(index.ty, Ty::I64 | Ty::U64)
                                    || matches!(index.kind,ExprKind::Local(id) if f.locals.get(id).is_none_or(|l|l.ty!=index.ty))
                                {
                                    return Err("record array cell update requires mutable owned nonparameter root and exact element/index type".into());
                                }
                            } else if (record_value(&decl.ty)
                                || record_value(&value.ty)
                                || tagged_type(&decl.ty)
                                || tagged_type(&value.ty))
                                && (!matches!(place, Place::Local(_)) || decl.ty != value.ty)
                            {
                                return Err(
                                    "record assignment requires exact owned nominal type".into()
                                );
                            }
                            let referent_write = matches!(place, Place::DerefIndex { .. });
                            if referent_write {
                                let Place::DerefIndex { index, .. } = place else {
                                    unreachable!()
                                };
                                let shape = if let Some((elem, _, exclusive)) =
                                    decl.ty.borrowed_array()
                                {
                                    exclusive
                                        && elem == &value.ty
                                        && matches!(index.ty, Ty::I64 | Ty::U64)
                                } else if let Some((elem, exclusive)) = decl.ty.borrowed_slice() {
                                    exclusive && elem == &value.ty && index.ty == Ty::U64
                                } else {
                                    false
                                };
                                if !shape || !f.params.contains(&local) || decl.mutable {
                                    return Err("invalid exclusive referent store".into());
                                }
                            } else if matches!(decl.ty, Ty::Ref { .. }) {
                                return Err("reference slot cannot be assigned or written".into());
                            }
                            if !referent_write
                                && f.params.contains(&local)
                                && (aggregate
                                    || f.locals.get(local).is_some_and(|l| {
                                        record_value(&l.ty) || matches!(l.ty, Ty::Sum { .. })
                                    }))
                            {
                                return Err("immutable aggregate-return or record parameters cannot be assigned".into());
                            }
                            if let Place::Index { index, .. }
                            | Place::DerefIndex { index, .. }
                            | Place::FieldIndex { index, .. } = place
                            {
                                self.expr(f, index, 0, false)?;
                            }
                            self.expr(f, value, 0, false)?;
                        }
                        Statement::Check { predicate, .. } => {
                            if predicate.ty != Ty::Bool {
                                return Err("check predicate must be bool".into());
                            }
                            self.expr(f, predicate, 0, true)?;
                        }
                        Statement::Call { dest, args, .. } => {
                            if f.locals
                                .get(*dest)
                                .is_some_and(|l| matches!(l.ty, Ty::Ref { .. }))
                            {
                                return Err("reference call result destination forbidden".into());
                            }
                            if (aggregate
                                || f.locals
                                    .get(*dest)
                                    .is_some_and(|l| record_value(&l.ty) || tagged_type(&l.ty)))
                                && f.params.contains(dest)
                            {
                                return Err(
                                    "aggregate-return parameters cannot receive call results"
                                        .into(),
                                );
                            }
                            let mut origins = BTreeMap::new();
                            for x in args {
                                if matches!(x.ty, Ty::Ref { .. }) {
                                    self.ref_operand(f, x, 0, false, true)?;
                                    if let ExprKind::BorrowSharedSubslice { start, len, .. }
                                    | ExprKind::BorrowExclusiveSubslice {
                                        start, len, ..
                                    } = &x.kind
                                    {
                                        for coordinate in [start, len] {
                                            if let ExprKind::Local(id) = coordinate.kind {
                                                captures.insert(id);
                                            }
                                        }
                                    }
                                    let (origin, exclusive) = reference_origin(x)
                                        .ok_or("invalid reference call origin")?;
                                    if let Some(prior) = origins.insert(origin, exclusive)
                                        && (prior || exclusive)
                                    {
                                        return Err(
                                            "call arguments alias an exclusive array".into()
                                        );
                                    }
                                    if matches!(x.kind, ExprKind::BorrowExclusiveSubslice { .. }) {
                                        self.suspended_subslice_parents.insert(origin);
                                    }
                                } else {
                                    self.expr(f, x, 0, false)?;
                                }
                            }
                            self.suspended_subslice_parents.clear();
                        }
                    }
                }
                match &b.terminator {
                    Terminator::Branch { condition, .. } => {
                        if condition.ty != Ty::Bool {
                            return Err("branch condition must be bool".into());
                        }
                        self.expr(f, condition, 0, false)?;
                    }
                    Terminator::Return(e) => {
                        if e.ty != f.ret {
                            return Err("return type mismatch".into());
                        }
                        self.expr(f, e, 0, false)?;
                    }
                    _ => {}
                }
            }
            check_subslice_captures(f, &captures, &mut self.work)
        }
    }
    let mut scan = Scanner {
        layouts: BTreeMap::new(),
        functions,
        work: 1_000_000,
        allow_old_ref: false,
        uses_finite_words: false,
        suspended_subslice_parents: BTreeSet::new(),
    };
    for f in &program.functions {
        scan.function(f).map_err(|why| unknown(&f.name, why))?;
    }
    Ok(scan.uses_finite_words)
}

/// Subslice coordinates are either literal u64s or immutable typed
/// snapshots. No deferred expression evaluation, stale old() or reference
///-valued operand is admitted.
pub(super) fn captured_u64(locals: &[Local], e: &Expr) -> bool {
    if e.ty != Ty::U64 {
        return false;
    }
    match e.kind {
        ExprKind::Int(n) => u64::try_from(n).is_ok(),
        ExprKind::Local(id) => locals
            .get(id)
            .is_some_and(|l| l.ty == Ty::U64 && !l.mutable),
        _ => false,
    }
}

fn capture_assignment(st: &Statement) -> Option<usize> {
    match st {
        Statement::Assign {
            place: Place::Local(id),
            ..
        }
        | Statement::Call { dest: id, .. } => Some(*id),
        _ => None,
    }
}

/// Definite initialization only for the new captured coordinates. All
/// syntactic predecessor edges count, independent of SMT path pruning.
/// The state is a must-set of initialized scalar locals; no loan states
/// or existing proof semantics are broadened.
fn check_subslice_captures(
    f: &Function,
    tracked: &BTreeSet<usize>,
    work: &mut usize,
) -> Result<(), String> {
    if tracked.is_empty() {
        return Ok(());
    }
    fn charge(work: &mut usize, amount: usize) -> Result<(), String> {
        *work = work
            .checked_sub(amount)
            .ok_or("shared subslice capture flow limit")?;
        Ok(())
    }
    if f.entry >= f.blocks.len() {
        return Err("invalid shared subslice entry".into());
    }
    charge(work, f.blocks.len())?;
    let entry: BTreeSet<_> = f
        .params
        .iter()
        .copied()
        .filter(|id| tracked.contains(id))
        .collect();
    let mut generated = Vec::with_capacity(f.blocks.len());
    for block in &f.blocks {
        charge(work, block.statements.len())?;
        generated.push(
            block
                .statements
                .iter()
                .filter_map(capture_assignment)
                .filter(|id| tracked.contains(id))
                .collect::<BTreeSet<_>>(),
        );
    }
    let mut incoming = vec![None; f.blocks.len()];
    incoming[f.entry] = Some(entry.clone());
    let mut queue = VecDeque::from([f.entry]);
    let mut queued = vec![false; f.blocks.len()];
    queued[f.entry] = true;
    while let Some(index) = queue.pop_front() {
        queued[index] = false;
        let prior = incoming[index]
            .as_ref()
            .ok_or("missing capture flow state")?;
        charge(
            work,
            prior
                .len()
                .checked_add(generated[index].len())
                .and_then(|n| n.checked_add(1))
                .ok_or("shared subslice capture flow limit")?,
        )?;
        let mut out = prior.clone();
        out.extend(&generated[index]);
        let successors = match f.blocks[index].terminator {
            Terminator::Goto(next) => [Some(next), None],
            Terminator::Branch {
                then_block,
                else_block,
                ..
            } => [Some(then_block), Some(else_block)],
            Terminator::Return(_) | Terminator::Unreachable => [None, None],
        };
        for next in successors.into_iter().flatten() {
            let slot = incoming
                .get_mut(next)
                .ok_or("invalid shared subslice flow edge")?;
            charge(
                work,
                out.len()
                    .checked_add(slot.as_ref().map_or(0, BTreeSet::len))
                    .and_then(|n| n.checked_add(1))
                    .ok_or("shared subslice capture flow limit")?,
            )?;
            let changed = if let Some(previous) = slot {
                let before = previous.len();
                previous.retain(|id| out.contains(id));
                previous.len() != before
            } else {
                *slot = Some(out.clone());
                true
            };
            if changed && !queued[next] {
                queued[next] = true;
                queue.push_back(next);
            }
        }
    }
    for (index, block) in f.blocks.iter().enumerate() {
        // A structurally unreachable block cannot claim an arbitrary
        // uninitialized local as a coordinate. It can still use a typed
        // parameter or an explicit local initialization before the use.
        let prior = incoming[index].as_ref().unwrap_or(&entry);
        charge(
            work,
            prior
                .len()
                .checked_add(block.statements.len())
                .ok_or("shared subslice capture flow limit")?,
        )?;
        let mut initialized = prior.clone();
        for st in &block.statements {
            if let Statement::Call { args, .. } = st {
                charge(work, args.len())?;
                for arg in args {
                    if let ExprKind::BorrowSharedSubslice { start, len, .. }
                    | ExprKind::BorrowExclusiveSubslice { start, len, .. } = &arg.kind
                    {
                        for coordinate in [start, len] {
                            if let ExprKind::Local(id) = coordinate.kind
                                && !initialized.contains(&id)
                            {
                                return Err(
                                    if matches!(arg.kind, ExprKind::BorrowSharedSubslice { .. }) {
                                        "uninitialized shared subslice coordinate".into()
                                    } else {
                                        "uninitialized exclusive subslice coordinate".into()
                                    },
                                );
                            }
                        }
                    }
                }
            }
            if let Some(id) = capture_assignment(st)
                && tracked.contains(&id)
            {
                initialized.insert(id);
            }
        }
    }
    Ok(())
}

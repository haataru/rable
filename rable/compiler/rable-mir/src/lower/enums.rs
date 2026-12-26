//! Unit enums and bounded owned sums with exhaustive matching. Tags are
//! private typed constructors. All active fields are copied by value.
use super::*;

const MAX_SUM_CATALOG_NODES: usize = 200_000;
const MAX_NOMINALS: usize = 1024;
pub(super) fn collect(
    items: &[ast::EnumDecl],
    functions: &BTreeMap<&str, &ast::Function>,
    nominals: &mut Nominals,
    allow_nested_sum: bool,
) -> Result<(), Vec<Diagnostic>> {
    if items.len() > MAX_NOMINALS.saturating_sub(nominals.len()) {
        return Err(vec![error(
            items[MAX_NOMINALS.saturating_sub(nominals.len())].span,
            format!("nominal declaration limit {MAX_NOMINALS} exceeded"),
        )]);
    }
    let mut catalog = BTreeMap::new();
    let mut errors = vec![];
    for item in items {
        if catalog.insert(item.name.as_str(), item).is_some()
            || nominals.contains_key(&item.name)
            || functions.contains_key(item.name.as_str())
        {
            errors.push(error(
                item.span,
                format!("duplicate or conflicting enum name '{}'", item.name),
            ));
        }
        if !item.generics.is_empty() {
            errors.push(error(
                item.span,
                "unspecialized generic enum reached typed lowering",
            ));
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    // Generic instances are sorted by canonical name, not by dependency.
    // Resolve every declaration (even unused ones) in a deterministic DAG.
    let mut active = BTreeSet::new();
    let mut remaining = MAX_SUM_CATALOG_NODES;
    for &name in catalog.keys() {
        resolve(
            name,
            &catalog,
            nominals,
            &mut active,
            1,
            &mut remaining,
            allow_nested_sum,
        )
        .map_err(|e| vec![e])?;
    }
    Ok(())
}

/// The argument sidecar is checked after the entire enum catalog is resolved.
/// No record, array element or resource profile gains a new payload type.
pub(super) fn valid_payload_argument(
    t: &ast::Type,
    nominals: &Nominals,
    allow_nested_sum: bool,
) -> bool {
    if allow_nested_sum
        && let ast::Type::Named(name, args) = t
        && args.is_empty()
        && nominals
            .get(name)
            .is_some_and(|ty| ty.sum_layout().is_some())
    {
        return true;
    }
    records::closed_owned_value_type(t, nominals).is_some()
}

// Preflight expanded tree accounting before cloning a cached nested sum. A
// zero-width record array still contributes its declared element metadata.
fn payload_stats(t: &Ty) -> Option<(usize, usize)> {
    if t.is_integer() || *t == Ty::Bool {
        Some((1, 1))
    } else if let Ty::Array(elem, n) = t {
        if elem.is_integer() || **elem == Ty::Bool {
            (*n <= MAX_RECORD_ARRAY_ELEMENTS).then_some((*n, 2))
        } else {
            let layout = t.owned_record_array_layout()?;
            let (_, nodes) = elem.record_layout_stats()?;
            Some((layout.words, nodes.checked_add(1)?))
        }
    } else if matches!(t, Ty::Sum { .. }) {
        let (layout, nodes) = t.sum_layout_stats()?;
        Some((layout.words, nodes))
    } else {
        let (layout, nodes) = t.record_layout_stats()?;
        Some((layout.words, nodes))
    }
}

fn resolve<'a>(
    name: &'a str,
    catalog: &BTreeMap<&'a str, &'a ast::EnumDecl>,
    nominals: &mut Nominals,
    active: &mut BTreeSet<&'a str>,
    level: usize,
    remaining: &mut usize,
    allow_nested_sum: bool,
) -> R<()> {
    if nominals.contains_key(name) {
        return Ok(());
    }
    let item = catalog[name];
    if !active.insert(name) {
        return Err(error(
            item.span,
            format!("recursive sum layout involving '{name}'"),
        ));
    }
    if level > MAX_SUM_DEPTH {
        return Err(error(
            item.span,
            format!("sum layout exceeds depth {MAX_SUM_DEPTH}"),
        ));
    }
    if !(1..=MAX_SUM_VARIANTS).contains(&item.variants.len()) {
        return Err(error(
            item.span,
            format!("enum requires 1..={MAX_SUM_VARIANTS} unit variants or owned payload variants"),
        ));
    }
    let mut names = BTreeSet::new();
    let mut variants = Vec::with_capacity(item.variants.len());
    let mut slots = 0usize;
    let mut words = 1usize;
    let mut nodes = 1usize;
    for (name, payload) in &item.variants {
        if !names.insert(name) {
            return Err(error(item.span, format!("duplicate enum variant '{name}'")));
        }
        slots = slots
            .checked_add(payload.len())
            .ok_or_else(|| error(item.span, "payload slot count overflow"))?;
        if slots > MAX_SUM_PAYLOAD_FIELDS {
            return Err(error(
                item.span,
                "sum requires at most 15 total payload slots",
            ));
        }
        let mut fields = Vec::with_capacity(payload.len());
        for field in payload {
            let bad_field = || {
                error(
                    item.span,
                    format!(
                        "payload-bearing variant '{name}' requires scalar integer or bool, a bounded owned record, scalar array, owned record array or direct bounded payload-bearing sum field"
                    ),
                )
            };
            let owned;
            let ty = if allow_nested_sum
                && let ast::Type::Named(child, args) = field
                && args.is_empty()
                && catalog.contains_key(child.as_str())
            {
                // Direct dependencies only; arrays and records of sums are
                // still rejected by the unchanged closed owned-value helper.
                // A cached child may be deeper than this DFS path; the final
                // checked layout also rechecks the fully expanded depth.
                let (&child, _) = catalog
                    .get_key_value(child.as_str())
                    .expect("catalog child");
                resolve(
                    child,
                    catalog,
                    nominals,
                    active,
                    level + 1,
                    remaining,
                    allow_nested_sum,
                )?;
                let t = &nominals[child];
                if !matches!(t, Ty::Sum { .. }) {
                    return Err(bad_field());
                }
                t
            } else {
                owned = records::closed_owned_value_type(field, nominals).ok_or_else(bad_field)?;
                &owned
            };
            let (width, child_nodes) = payload_stats(ty).ok_or_else(bad_field)?;
            words = words
                .checked_add(width)
                .ok_or_else(|| error(item.span, "sum layout word count overflow"))?;
            if words > MAX_SUM_WORDS {
                return Err(error(
                    item.span,
                    "owned sum exceeds 32 flattened words (including tag) or bounded payload layout",
                ));
            }
            nodes = nodes
                .checked_add(child_nodes)
                .ok_or_else(|| error(item.span, "sum layout node count overflow"))?;
            if nodes > MAX_RECORD_LAYOUT_NODES || nodes > *remaining {
                return Err(error(
                    item.span,
                    "sum layout catalog metadata limit exceeded",
                ));
            }
            fields.push(ty.clone());
        }
        variants.push((name.clone(), fields));
    }
    let ty = if slots == 0 {
        nodes = 1 + variants.len();
        Ty::Enum {
            name: item.name.clone(),
            variants: variants.into_iter().map(|(n, _)| n).collect(),
        }
    } else {
        let t = Ty::Sum {
            name: item.name.clone(),
            variants,
        };
        let (layout, checked_nodes) = t.sum_layout_stats().ok_or_else(|| {
            error(item.span, "owned sum exceeds 32 flattened words (including tag) or bounded payload layout (including depth)")
        })?;
        if layout.words != words || checked_nodes != nodes {
            return Err(error(item.span, "invalid sum layout accounting"));
        }
        t
    };
    *remaining = remaining
        .checked_sub(nodes)
        .ok_or_else(|| error(item.span, "sum layout catalog metadata limit exceeded"))?;
    active.remove(name);
    nominals.insert(item.name.clone(), ty);
    Ok(())
}
/// Resolve a variant against the exact closed nominal type. Returns the
/// canonical declaration index and active payload field types.
fn info(t: &Ty, name: &str, variant: &str, span: Span) -> R<(usize, Vec<Ty>)> {
    match t {
        Ty::Enum {
            name: actual,
            variants,
        } => {
            if name != actual {
                return Err(error(
                    span,
                    format!("expected enum '{actual}', found '{name}'"),
                ));
            }
            let index = variants.iter().position(|v| v == variant).ok_or_else(|| {
                error(
                    span,
                    format!("unknown variant '{variant}' of enum '{name}'"),
                )
            })?;
            Ok((index, vec![]))
        }
        Ty::Sum {
            name: actual,
            variants,
        } => {
            if name != actual {
                return Err(error(
                    span,
                    format!("expected enum '{actual}', found '{name}'"),
                ));
            }
            let (index, (_, fields)) = variants
                .iter()
                .enumerate()
                .find(|(_, (n, _))| n == variant)
                .ok_or_else(|| {
                    error(
                        span,
                        format!("unknown variant '{variant}' of enum '{name}'"),
                    )
                })?;
            Ok((index, fields.clone()))
        }
        _ => Err(error(span, format!("nominal type '{name}' is not an enum"))),
    }
}
fn tag_eq(value: Expr, index: usize) -> Expr {
    match value.ty {
        Ty::Enum { .. } => {
            let tag = Expr {
                ty: value.ty.clone(),
                kind: ExprKind::EnumVariant(index),
            };
            binary(BinOp::Eq, value, tag, Ty::Bool)
        }
        Ty::Sum { .. } => {
            let tag = Expr {
                ty: Ty::U64,
                kind: ExprKind::SumTag(Box::new(value)),
            };
            binary(BinOp::Eq, tag, int(index as i128, Ty::U64), Ty::Bool)
        }
        _ => unreachable!("tag_eq called after enum shape validation"),
    }
}
fn payload_expr(base: Expr, variant: usize, field: usize, t: Ty) -> Expr {
    Expr {
        ty: t,
        kind: ExprKind::SumField {
            base: Box::new(base),
            variant,
            field,
        },
    }
}
impl Builder<'_> {
    pub(super) fn unit_variant(
        &mut self,
        name: &str,
        variant: &str,
        span: Span,
        mode: Mode,
    ) -> R<Expr> {
        let t = self
            .nominals
            .get(name)
            .cloned()
            .ok_or_else(|| error(span, format!("unknown enum '{name}'")))?;
        let (index, fields) = info(&t, name, variant, span)?;
        if !fields.is_empty() {
            return Err(error(
                span,
                format!(
                    "variant '{variant}' requires {} payload fields",
                    fields.len()
                ),
            ));
        }
        match t {
            Ty::Enum { .. } => Ok(Expr {
                ty: t,
                kind: ExprKind::EnumVariant(index),
            }),
            Ty::Sum { .. } => {
                let v = Expr {
                    ty: t,
                    kind: ExprKind::SumVariant {
                        variant: index,
                        fields: vec![],
                    },
                };
                Ok(if mode == Mode::Runtime {
                    self.materialize(v)
                } else {
                    v
                })
            }
            _ => unreachable!(),
        }
    }
    pub(super) fn sum_constructor(
        &mut self,
        name: &str,
        variant: &str,
        args: &[ast::Expr],
        span: Span,
        mode: Mode,
    ) -> R<Expr> {
        let t = self.nominals.get(name).cloned().ok_or_else(|| {
            error(
                span,
                format!("unknown enum '{name}' (qualified external calls are not supported)"),
            )
        })?;
        let (index, fields) = info(&t, name, variant, span)?;
        if fields.is_empty() {
            return Err(error(
                span,
                "unit variant must use a bare constructor without parentheses",
            ));
        }
        if fields.len() != args.len() {
            return Err(error(
                span,
                format!(
                    "variant '{variant}' requires {} payload fields, found {}",
                    fields.len(),
                    args.len()
                ),
            ));
        }
        let mut values = Vec::with_capacity(fields.len());
        for (arg, t) in args.iter().zip(fields) {
            let v = self.expr(arg, Some(&t), mode)?;
            values.push(if mode == Mode::Runtime {
                self.materialize(v)
            } else {
                v
            });
        }
        let v = Expr {
            ty: t,
            kind: ExprKind::SumVariant {
                variant: index,
                fields: values,
            },
        };
        Ok(if mode == Mode::Runtime {
            self.materialize(v)
        } else {
            v
        })
    }
    pub(super) fn is_variant(
        &mut self,
        value: &ast::Expr,
        name: &str,
        variant: &str,
        span: Span,
        mode: Mode,
    ) -> R<Expr> {
        let v = self.expr(value, None, mode)?;
        let (index, _) = info(&v.ty, name, variant, span)?;
        Ok(tag_eq(v, index))
    }
    pub(super) fn payload(
        &mut self,
        value: &ast::Expr,
        name: &str,
        variant: &str,
        index: usize,
        span: Span,
        mode: Mode,
    ) -> R<Expr> {
        let v = self.expr(value, None, mode)?;
        let (tag, fields) = info(&v.ty, name, variant, span)?;
        let t = fields.get(index).cloned().ok_or_else(|| {
            error(
                span,
                format!("payload field index {index} out of range for variant '{variant}'"),
            )
        })?;
        let v = payload_expr(v, tag, index, t);
        // SumField is intrinsically partial. Its active-tag guard must be
        // checked by proof/interpretation; the backend also retains the trap.
        // No synthetic Check ID or assumption about unreachable reads.
        Ok(if mode == Mode::Runtime {
            self.materialize(v)
        } else {
            v
        })
    }
    pub(super) fn match_statement(
        &mut self,
        scrutinee: &ast::Expr,
        arms: &[ast::MatchArm],
        span: Span,
    ) -> R<()> {
        let value = self.expr(scrutinee, None, Mode::Runtime)?;
        let (name, variants) = match &value.ty {
            Ty::Enum { name, variants } => (
                name,
                variants.iter().map(String::as_str).collect::<Vec<_>>(),
            ),
            Ty::Sum { name, variants } => (
                name,
                variants.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
            ),
            _ => return Err(error(scrutinee.span, "match scrutinee must be an enum")),
        };
        let mut seen = BTreeSet::new();
        let mut resolved = vec![];
        // Validate the complete pattern partition and bindings before
        // lowering any arm. Bindings are immutable and local to the arm.
        for a in arms {
            if !a.type_args.is_empty() {
                return Err(error(a.span, "unlowered enum type arguments"));
            }
            if &a.enum_name != name {
                return Err(error(
                    a.span,
                    format!("match arm uses '{}', expected enum '{name}'", a.enum_name),
                ));
            }
            if !variants.contains(&a.variant.as_str()) {
                return Err(error(
                    a.span,
                    format!("unknown match variant '{}'", a.variant),
                ));
            }
            if !seen.insert(a.variant.as_str()) {
                return Err(error(
                    a.span,
                    format!("duplicate match variant '{}'", a.variant),
                ));
            }
            let (index, fields) = info(&value.ty, &a.enum_name, &a.variant, a.span)?;
            if a.bindings.len() != fields.len() {
                return Err(error(
                    a.span,
                    format!(
                        "match variant '{}' requires {} payload bindings, found {}",
                        a.variant,
                        fields.len(),
                        a.bindings.len()
                    ),
                ));
            }
            let mut names = BTreeSet::new();
            for binding in &a.bindings {
                if !names.insert(binding) {
                    return Err(error(
                        a.span,
                        format!("duplicate match binding '{binding}'"),
                    ));
                }
            }
            resolved.push((index, fields));
        }
        if let Some(missing) = variants.iter().find(|v| !seen.contains(**v)) {
            return Err(error(
                span,
                format!("nonexhaustive match, missing variant '{missing}'"),
            ));
        }
        let scrutinee = self.materialize(value);
        let mut live_ends = Vec::new();
        for (a, (index, fields)) in arms.iter().zip(resolved) {
            let condition = tag_eq(scrutinee.clone(), index);
            let arm = self.block();
            let next = self.block();
            self.finish(Terminator::Branch {
                condition,
                then_block: arm,
                else_block: next,
            });
            self.current = Some(arm);
            self.scopes.push(BTreeMap::new());
            for (field, (binding, t)) in a.bindings.iter().zip(fields).enumerate() {
                let id = self.declare(binding, t.clone(), false, a.span)?;
                let v = payload_expr(scrutinee.clone(), index, field, t);
                self.emit(Statement::Assign {
                    place: Place::Local(id),
                    value: v,
                });
            }
            self.body_in_scope(&a.body)?;
            self.scopes.pop();
            if let Some(end) = self.current {
                live_ends.push(end);
            }
            self.current = Some(next);
        }
        self.finish(Terminator::Unreachable);
        if !live_ends.is_empty() {
            let join = self.block();
            for id in live_ends {
                self.f.blocks[id].terminator = Terminator::Goto(join);
            }
            self.current = Some(join);
        }
        Ok(())
    }
}

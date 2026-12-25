//! Nominal owned records with bounded recursive scalar layout. No dynamic
//! fields, references, nested arrays, sums or layout conversions.
use super::*;

pub(super) type Nominals = BTreeMap<String, Ty>;
const MAX_RECORDS: usize = 1024;
const MAX_LAYOUT_CATALOG_NODES: usize = 200_000;

pub(super) fn collect(
    items: &[ast::StructDecl],
    functions: &BTreeMap<&str, &ast::Function>,
) -> Result<Nominals, Vec<Diagnostic>> {
    if items.len() > MAX_RECORDS {
        return Err(vec![error(
            items[MAX_RECORDS].span,
            format!("record declaration limit {MAX_RECORDS} exceeded"),
        )]);
    }
    let mut catalog = BTreeMap::new();
    for item in items {
        if catalog.insert(item.name.as_str(), item).is_some()
            || functions.contains_key(item.name.as_str())
        {
            return Err(vec![error(
                item.span,
                format!("duplicate or conflicting record name '{}'", item.name),
            )]);
        }
        if !item.generics.is_empty() || !item.const_generics.is_empty() {
            return Err(vec![error(item.span, "unlowered generic record")]);
        }
        if !(1..=MAX_RECORD_FIELDS).contains(&item.fields.len()) {
            return Err(vec![error(
                item.span,
                format!("record requires 1..={MAX_RECORD_FIELDS} fields"),
            )]);
        }
        let mut names = BTreeSet::new();
        for f in &item.fields {
            if !names.insert(&f.name) {
                return Err(vec![error(
                    f.span,
                    format!("duplicate record field '{}'", f.name),
                )]);
            }
        }
    }

    // Resolve every nominal declaration, including unused definitions, in
    // stable name order. Cached children are already finite concrete trees.
    let mut out = Nominals::new();
    let mut active = BTreeSet::new();
    let mut remaining = MAX_LAYOUT_CATALOG_NODES;
    for &name in catalog.keys() {
        resolve(name, &catalog, &mut out, &mut active, 1, &mut remaining).map_err(|e| vec![e])?;
    }
    Ok(out)
}

fn resolve<'a>(
    name: &'a str,
    catalog: &BTreeMap<&'a str, &'a ast::StructDecl>,
    out: &mut Nominals,
    active: &mut BTreeSet<&'a str>,
    level: usize,
    remaining: &mut usize,
) -> R<()> {
    if out.contains_key(name) {
        return Ok(());
    }
    let item = catalog[name];
    if !active.insert(name) {
        return Err(error(
            item.span,
            format!("recursive record layout involving '{name}'"),
        ));
    }
    if level > MAX_RECORD_DEPTH {
        return Err(error(
            item.span,
            format!("record layout exceeds depth {MAX_RECORD_DEPTH}"),
        ));
    }
    let mut budget = LayoutBudget {
        words: 0,
        depth: 1,
        nodes: 1,
    };
    let mut fields = Vec::with_capacity(item.fields.len());
    for f in &item.fields {
        if f.mutable {
            return Err(error(
                f.span,
                "record fields must be immutable owned scalar, array or record values",
            ));
        }
        let field_ty;
        if let Some(scalar) = calls::scalar(&f.ty) {
            budget.add(1, 1, 1, *remaining, f.span)?;
            field_ty = scalar;
        } else if let ast::Type::Array(elem, n) = &f.ty {
            if *n > MAX_RECORD_ARRAY_ELEMENTS {
                return Err(error(
                    f.span,
                    format!("record array field length exceeds {MAX_RECORD_ARRAY_ELEMENTS}"),
                ));
            }
            if let Some(scalar) = calls::scalar(elem) {
                budget.add(*n, 1, 2, *remaining, f.span)?;
                field_ty = Ty::Array(Box::new(scalar), *n);
            } else if let ast::Type::Named(child, args) = elem.as_ref()
                && args.is_empty()
                && catalog.contains_key(child.as_str())
            {
                // Even a zero-length array depends on its declared record
                // element layout. Never skip this DAG edge.
                resolve(child, catalog, out, active, level + 1, remaining)?;
                let child_ty = &out[child];
                let (layout, nodes) = child_ty
                    .record_layout_stats()
                    .ok_or_else(|| error(f.span, "invalid record array element layout"))?;
                let width = layout
                    .words
                    .checked_mul(*n)
                    .ok_or_else(|| error(f.span, "record array word count overflow"))?;
                budget.add(width, layout.depth + 1, nodes + 1, *remaining, f.span)?;
                field_ty = Ty::Array(Box::new(child_ty.clone()), *n);
            } else {
                return Err(error(
                    f.span,
                    "record fields require a flat scalar array element type or an owned record element",
                ));
            }
        } else if let ast::Type::Named(child, args) = &f.ty
            && args.is_empty()
            && catalog.contains_key(child.as_str())
        {
            resolve(child, catalog, out, active, level + 1, remaining)?;
            let child_ty = &out[child];
            let (layout, nodes) = child_ty
                .record_layout_stats()
                .ok_or_else(|| error(f.span, "invalid nested record layout"))?;
            budget.add(layout.words, layout.depth + 1, nodes, *remaining, f.span)?;
            field_ty = child_ty.clone();
        } else {
            return Err(error(
                f.span,
                "record fields must be scalar integer or bool, flat owned array, or a known owned record",
            ));
        }
        fields.push((f.name.clone(), field_ty));
    }
    if budget.words == 0 {
        return Err(error(
            item.span,
            "record layout requires at least one stored scalar word",
        ));
    }
    let t = Ty::Record {
        name: item.name.clone(),
        fields,
    };
    let (layout, nodes) = t
        .record_layout_stats()
        .ok_or_else(|| error(item.span, "invalid record layout"))?;
    if layout.words != budget.words || layout.depth != budget.depth || nodes != budget.nodes {
        return Err(error(item.span, "invalid record layout accounting"));
    }
    *remaining = remaining
        .checked_sub(nodes)
        .ok_or_else(|| error(item.span, "record catalog layout node limit exceeded"))?;
    active.remove(name);
    out.insert(item.name.clone(), t);
    Ok(())
}
struct LayoutBudget {
    words: usize,
    depth: usize,
    nodes: usize,
}
impl LayoutBudget {
    fn add(
        &mut self,
        words: usize,
        depth: usize,
        nodes: usize,
        remaining: usize,
        span: Span,
    ) -> R<()> {
        self.words = self
            .words
            .checked_add(words)
            .ok_or_else(|| error(span, "record layout word count overflow"))?;
        self.depth = self.depth.max(depth);
        self.nodes = self
            .nodes
            .checked_add(nodes)
            .ok_or_else(|| error(span, "record layout node count overflow"))?;
        if self.words > MAX_RECORD_WORDS {
            return Err(error(
                span,
                format!("record layout exceeds {MAX_RECORD_WORDS} flattened scalar words"),
            ));
        }
        if self.depth > MAX_RECORD_DEPTH {
            return Err(error(
                span,
                format!("record layout exceeds depth {MAX_RECORD_DEPTH}"),
            ));
        }
        if self.nodes > MAX_RECORD_LAYOUT_NODES {
            return Err(error(
                span,
                format!("record layout exceeds {MAX_RECORD_LAYOUT_NODES} structural type nodes"),
            ));
        }
        if self.nodes > remaining {
            return Err(error(span, "record catalog layout node limit exceeded"));
        }
        Ok(())
    }
}
/// Resolve an exact concrete scalar, record, or bounded one-dimensional array.
pub(super) fn closed_owned_value_type(t: &ast::Type, nominals: &Nominals) -> Option<Ty> {
    if let Some(scalar) = calls::scalar(t) {
        return Some(scalar);
    }
    match t {
        ast::Type::Named(name, args) if args.is_empty() => {
            let t = nominals.get(name)?;
            t.record_layout()?;
            Some(t.clone())
        }
        ast::Type::Array(elem, n) if *n <= MAX_RECORD_ARRAY_ELEMENTS => {
            if let Some(scalar) = calls::scalar(elem) {
                Some(Ty::Array(Box::new(scalar), *n))
            } else if let ast::Type::Named(name, args) = elem.as_ref()
                && args.is_empty()
            {
                let t = nominals.get(name)?;
                t.record_layout()?;
                let array = Ty::Array(Box::new(t.clone()), *n);
                array.owned_record_array_layout()?;
                Some(array)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// Declaration-order field identity and its exact resolved type.
/// Does not authorize a read/write or apply an ABI/layout policy.
pub(super) fn record_field<'a>(ty: &'a Ty, name: &str) -> Option<(usize, &'a Ty)> {
    let Ty::Record { fields, .. } = ty else {
        return None;
    };
    fields
        .iter()
        .enumerate()
        .find(|(_, (field, _))| field == name)
        .map(|(index, (_, ty))| (index, ty))
}

/// Validate all named initializers against the exact concrete record.
/// The returned slots preserve source order so callers retain their
/// own evaluation order and choose the declaration-order representation.
pub(super) fn record_initializers<'a>(
    ty: &'a Ty,
    given: &'a [(String, ast::Expr)],
    span: Span,
) -> R<Vec<(usize, &'a Ty, &'a ast::Expr)>> {
    let Ty::Record { name, fields } = ty else {
        return Err(error(span, "expected concrete record initializer"));
    };
    let mut seen = BTreeSet::new();
    let mut selected = Vec::new();
    for (field_name, expr) in given {
        let (index, field_ty) = record_field(ty, field_name).ok_or_else(|| {
            error(
                expr.span,
                format!("unknown field '{field_name}' in record '{name}'"),
            )
        })?;
        if !seen.insert(index) {
            return Err(error(
                expr.span,
                format!("duplicate initializer for field '{field_name}'"),
            ));
        }
        selected.push((index, field_ty, expr));
    }
    for (i, (field, _)) in fields.iter().enumerate() {
        if !seen.contains(&i) {
            return Err(error(
                span,
                format!("missing initializer for field '{field}'"),
            ));
        }
    }
    Ok(selected)
}
impl Builder<'_> {
    pub(super) fn record(
        &mut self,
        name: &str,
        given: &[(String, ast::Expr)],
        span: Span,
        mode: Mode,
    ) -> R<Expr> {
        let t = self
            .nominals
            .get(name)
            .cloned()
            .ok_or_else(|| error(span, format!("unknown record '{name}'")))?;
        let Ty::Record { fields, .. } = &t else {
            return Err(error(
                span,
                format!("nominal type '{name}' is not a record"),
            ));
        };
        let mut by_index = vec![None; fields.len()];
        // The helper returns source order, not declaration order.
        for (index, field_ty, expr) in record_initializers(&t, given, span)? {
            let value = self.expr(expr, Some(field_ty), mode)?;
            let value = if mode == Mode::Runtime {
                self.materialize(value)
            } else {
                value
            };
            by_index[index] = Some(value);
        }
        let values = by_index
            .into_iter()
            .zip(fields)
            .map(|(value, (field, _))| {
                value.ok_or_else(|| error(span, format!("missing initializer for field '{field}'")))
            })
            .collect::<R<Vec<_>>>()?;
        Ok(Expr {
            ty: t,
            kind: ExprKind::Record(values),
        })
    }
    pub(super) fn field(
        &mut self,
        base: &ast::Expr,
        name: &str,
        span: Span,
        mode: Mode,
    ) -> R<Expr> {
        let value = self.expr(base, None, mode)?;
        let result = project(value, name, span)?;
        Ok(if mode == Mode::Runtime {
            self.materialize(result)
        } else {
            result
        })
    }

    /// Index/len of a direct owned field path uses the original place,
    /// not an intermediate by-value copy of each nested aggregate. Its
    /// root read is still checked normally. Other field expressions (e.g.
    /// a returned record) retain the ordinary snapshot semantics.
    pub(super) fn direct_field_base(&mut self, base: &ast::Expr, mode: Mode) -> R<Option<Expr>> {
        if mode != Mode::Runtime || !matches!(base.kind, ast::ExprKind::Field(..)) {
            return Ok(None);
        }
        let mut path = Vec::new();
        let mut root = base;
        while let ast::ExprKind::Field(parent, name) = &root.kind {
            if path.len() >= MAX_RECORD_DEPTH {
                return Err(error(
                    base.span,
                    format!("record field path exceeds depth {MAX_RECORD_DEPTH}"),
                ));
            }
            path.push((name.as_str(), root.span));
            root = parent;
        }
        if !matches!(root.kind, ast::ExprKind::Var(_)) {
            return Ok(None);
        }
        let mut value = self.expr(root, None, mode)?;
        for (name, span) in path.into_iter().rev() {
            value = project(value, name, span)?;
        }
        Ok(Some(value))
    }
}

fn project(value: Expr, name: &str, span: Span) -> R<Expr> {
    if !matches!(&value.ty, Ty::Record { .. }) {
        return Err(error(span, "field projection requires a record"));
    }
    let (index, ty) = record_field(&value.ty, name)
        .ok_or_else(|| error(span, format!("unknown field '{name}'")))?;
    Ok(Expr {
        ty: ty.clone(),
        kind: ExprKind::Field(Box::new(value), index),
    })
}

//! Nominal owned records with bounded recursive scalar layout. No dynamic
//! fields, references, nested arrays, sums or layout conversions.
use super::*;

pub(super) type Nominals = BTreeMap<String, Ty>;
const MAX_RECORDS: usize = 1024;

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
        if !item.generics.is_empty() {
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
    for &name in catalog.keys() {
        resolve(name, &catalog, &mut out, &mut active, 1).map_err(|e| vec![e])?;
    }
    Ok(out)
}

fn resolve<'a>(
    name: &'a str,
    catalog: &BTreeMap<&'a str, &'a ast::StructDecl>,
    out: &mut Nominals,
    active: &mut BTreeSet<&'a str>,
    level: usize,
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
    let mut words = 0usize;
    let mut depth = 1usize;
    let mut fields = Vec::with_capacity(item.fields.len());
    for f in &item.fields {
        if f.mutable {
            return Err(error(
                f.span,
                "record fields must be immutable owned scalar, scalar array or record values",
            ));
        }
        let field_ty;
        let width;
        if let Some(scalar) = calls::scalar(&f.ty) {
            field_ty = scalar;
            width = 1;
        } else if let ast::Type::Array(elem, n) = &f.ty {
            let scalar = calls::scalar(elem).ok_or_else(|| {
                error(
                    f.span,
                    "record fields require a flat scalar array element type",
                )
            })?;
            if *n > MAX_RECORD_ARRAY_ELEMENTS {
                return Err(error(
                    f.span,
                    format!("record array field length exceeds {MAX_RECORD_ARRAY_ELEMENTS}"),
                ));
            }
            field_ty = Ty::Array(Box::new(scalar), *n);
            width = *n;
        } else if let ast::Type::Named(child, args) = &f.ty
            && args.is_empty()
            && catalog.contains_key(child.as_str())
        {
            resolve(child, catalog, out, active, level + 1)?;
            let child_ty = &out[child];
            let layout = child_ty
                .record_layout()
                .ok_or_else(|| error(f.span, "invalid nested record layout"))?;
            depth = depth.max(
                layout
                    .depth
                    .checked_add(1)
                    .ok_or_else(|| error(f.span, "record depth overflow"))?,
            );
            width = layout.words;
            // Do not expand an over-budget tree, even temporarily.
            if depth > MAX_RECORD_DEPTH {
                return Err(error(
                    f.span,
                    format!("record layout exceeds depth {MAX_RECORD_DEPTH}"),
                ));
            }
            if words
                .checked_add(width)
                .is_none_or(|n| n > MAX_RECORD_WORDS)
            {
                return Err(error(
                    f.span,
                    format!("record layout exceeds {MAX_RECORD_WORDS} flattened scalar words"),
                ));
            }
            field_ty = child_ty.clone();
        } else {
            return Err(error(
                f.span,
                "record fields must be scalar integer or bool, flat scalar array, or a known owned record",
            ));
        }
        words = words
            .checked_add(width)
            .ok_or_else(|| error(f.span, "record layout word count overflow"))?;
        if words > MAX_RECORD_WORDS {
            return Err(error(
                f.span,
                format!("record layout exceeds {MAX_RECORD_WORDS} flattened scalar words"),
            ));
        }
        fields.push((f.name.clone(), field_ty));
    }
    if words == 0 {
        return Err(error(
            item.span,
            "record layout requires at least one stored scalar word",
        ));
    }
    let t = Ty::Record {
        name: item.name.clone(),
        fields,
    };
    let layout = t
        .record_layout()
        .ok_or_else(|| error(item.span, "invalid record layout"))?;
    if layout.words != words || layout.depth != depth {
        return Err(error(item.span, "invalid record layout accounting"));
    }
    active.remove(name);
    out.insert(item.name.clone(), t);
    Ok(())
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
        // Respect source initializer order: evaluate and store each value
        // before selecting its declaration-order slot in the aggregate.
        for (field_name, expr) in given {
            let (index, (_, field_ty)) = fields
                .iter()
                .enumerate()
                .find(|(_, (n, _))| n == field_name)
                .ok_or_else(|| {
                    error(
                        expr.span,
                        format!("unknown field '{field_name}' in record '{name}'"),
                    )
                })?;
            if by_index[index].is_some() {
                return Err(error(
                    expr.span,
                    format!("duplicate initializer for field '{field_name}'"),
                ));
            }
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
    let Ty::Record { fields, .. } = &value.ty else {
        return Err(error(span, "field projection requires a record"));
    };
    let (index, (_, ty)) = fields
        .iter()
        .enumerate()
        .find(|(_, (n, _))| n == name)
        .ok_or_else(|| error(span, format!("unknown field '{name}'")))?;
    Ok(Expr {
        ty: ty.clone(),
        kind: ExprKind::Field(Box::new(value), index),
    })
}

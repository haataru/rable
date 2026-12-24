//! Nominal scalar records. No dynamic layout, pointer fields, nested aggregate
//! fields, implicit conversions or field-level update places.
use super::*;

pub(super) type Nominals = BTreeMap<String, Ty>;
const MAX_FIELDS: usize = 16;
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
    let mut out = Nominals::new();
    let mut names = BTreeSet::new();
    let mut errors = vec![];
    for item in items {
        if !names.insert(&item.name) || functions.contains_key(item.name.as_str()) {
            errors.push(error(
                item.span,
                format!("duplicate or conflicting record name '{}'", item.name),
            ));
            continue;
        }
        match layout(item) {
            Ok(t) => {
                out.insert(item.name.clone(), t);
            }
            Err(e) => errors.push(e),
        }
    }
    if errors.is_empty() {
        Ok(out)
    } else {
        Err(errors)
    }
}
fn layout(item: &ast::StructDecl) -> R<Ty> {
    if !item.generics.is_empty() {
        return Err(error(item.span, "generic records are not supported"));
    }
    if !(1..=MAX_FIELDS).contains(&item.fields.len()) {
        return Err(error(
            item.span,
            format!("record requires 1..={MAX_FIELDS} scalar fields"),
        ));
    }
    let mut names = BTreeSet::new();
    let mut fields = Vec::with_capacity(item.fields.len());
    for f in &item.fields {
        if !names.insert(&f.name) {
            return Err(error(
                f.span,
                format!("duplicate record field '{}'", f.name),
            ));
        }
        let t = calls::scalar(&f.ty)
            .filter(|_| !f.mutable)
            .ok_or_else(|| error(f.span, "record fields must be scalar integer or bool"))?;
        fields.push((f.name.clone(), t));
    }
    Ok(Ty::Record {
        name: item.name.clone(),
        fields,
    })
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
        let Ty::Record { fields, .. } = &value.ty else {
            return Err(error(span, "field projection requires a record"));
        };
        let (index, (_, ty)) = fields
            .iter()
            .enumerate()
            .find(|(_, (n, _))| n == name)
            .ok_or_else(|| error(span, format!("unknown field '{name}'")))?;
        let result = Expr {
            ty: ty.clone(),
            kind: ExprKind::Field(Box::new(value), index),
        };
        Ok(if mode == Mode::Runtime {
            self.materialize(result)
        } else {
            result
        })
    }
}

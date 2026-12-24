//! Calls use copied values and a fresh typed destination local. A separate global
//! DAG check rejects even unreachable recursive call sites before admission.
use super::*;

pub(super) fn scalar(ty: &ast::Type) -> Option<Ty> {
    match ty {
        ast::Type::I8 => Some(Ty::I8),
        ast::Type::I16 => Some(Ty::I16),
        ast::Type::I32 => Some(Ty::I32),
        ast::Type::I64 => Some(Ty::I64),
        ast::Type::U8 => Some(Ty::U8),
        ast::Type::U16 => Some(Ty::U16),
        ast::Type::U32 => Some(Ty::U32),
        ast::Type::U64 => Some(Ty::U64),
        ast::Type::Bool => Some(Ty::Bool),
        _ => None,
    }
}

const MAX_ARRAY_ELEMENTS: usize = 16;
const MAX_ABI_WORDS: usize = 32;

/// Only internal bounded scalar-array references enter the typed ABI.
pub(super) fn array_reference(t: &ast::Type) -> Option<Ty> {
    let ast::Type::Ref { mutable, inner } = t else {
        return None;
    };
    let ast::Type::Array(elem, n) = inner.as_ref() else {
        return None;
    };
    let inner = Ty::Array(Box::new(scalar(elem)?), *n);
    let r = Ty::Ref {
        mutable: *mutable,
        inner: Box::new(inner),
    };
    r.borrowed_array()?;
    Some(r)
}

/// Internal dynamic slice references use a two-word private ABI.
pub(super) fn slice_reference(t: &ast::Type) -> Option<Ty> {
    let ast::Type::Ref { mutable, inner } = t else {
        return None;
    };
    let ast::Type::Slice(elem) = inner.as_ref() else {
        return None;
    };
    let r = Ty::Ref {
        mutable: *mutable,
        inner: Box::new(Ty::Slice(Box::new(scalar(elem)?))),
    };
    r.borrowed_slice()?;
    Some(r)
}

/// The source scalar reference is not interchangeable with an array
/// reference. Only its private MIR representation is a one-element cell.
pub(super) fn scalar_referent(t: &ast::Type) -> Option<Ty> {
    let ast::Type::Ref { inner, .. } = t else {
        return None;
    };
    scalar(inner)
}

fn scalar_cell_reference(t: &ast::Type) -> Option<Ty> {
    let ast::Type::Ref { mutable, .. } = t else {
        return None;
    };
    Some(Ty::Ref {
        mutable: *mutable,
        inner: Box::new(Ty::Array(Box::new(scalar_referent(t)?), 1)),
    })
}

/// A shared whole owned aggregate has no observable address or mutations
/// in the pure source profile. Its ABI representation is an immutable value
/// snapshot, checked by the existing concrete owned-value ABI.
pub(super) fn shared_owned_reference(t: &ast::Type, nominals: &Nominals) -> Option<(Ty, usize)> {
    let ast::Type::Ref {
        mutable: false,
        inner,
    } = t
    else {
        return None;
    };
    if !matches!(inner.as_ref(), ast::Type::Named(..) | ast::Type::Array(..)) {
        return None;
    }
    let (ty, width) = parameter_type(inner, nominals)?;
    (ty.record_layout().is_some() || ty.owned_record_array_layout().is_some())
        .then_some((ty, width))
}

pub(super) fn exclusive_owned_reference(t: &ast::Type, nominals: &Nominals) -> Option<(Ty, usize)> {
    let ast::Type::Ref {
        mutable: true,
        inner,
    } = t
    else {
        return None;
    };
    if !matches!(inner.as_ref(), ast::Type::Named(..) | ast::Type::Array(..)) {
        return None;
    }
    let (ty, width) = parameter_type(inner, nominals)?;
    (ty.record_layout().is_some() || ty.owned_record_array_layout().is_some())
        .then_some((ty, width))
}

/// A pure unit-return procedure may normalize exactly one exclusive aggregate
/// place to an owned result. No other reference parameter can alias its cell.
pub(super) fn exclusive_owned_result(f: &ast::Function, nominals: &Nominals) -> R<Option<Ty>> {
    let mut places = f
        .params
        .iter()
        .filter_map(|p| exclusive_owned_reference(&p.ty, nominals));
    let Some((ty, _)) = places.next() else {
        return Ok(None);
    };
    let ref_count = f
        .params
        .iter()
        .filter(|p| matches!(p.ty, ast::Type::Ref { .. }))
        .count();
    if places.next().is_some() || ref_count != 1 || !matches!(f.ret, ast::Type::Unit) {
        return Err(error(
            f.span,
            "exclusive owned procedure requires unit result and exactly one reference parameter",
        ));
    }
    Ok(Some(ty))
}

pub(super) fn reference_type(t: &ast::Type, nominals: &Nominals) -> Option<Ty> {
    scalar_cell_reference(t)
        .or_else(|| array_reference(t))
        .or_else(|| slice_reference(t))
        .or_else(|| shared_owned_reference(t, nominals).map(|(ty, _)| ty))
        .or_else(|| exclusive_owned_reference(t, nominals).map(|(ty, _)| ty))
}

/// Returns the admitted parameter type and its exact flattened ABI width.
fn parameter_type(ty: &ast::Type, nominals: &Nominals) -> Option<(Ty, usize)> {
    if let Some(t) =
        shared_owned_reference(ty, nominals).or_else(|| exclusive_owned_reference(ty, nominals))
    {
        return Some(t);
    }
    if let Some(t) = scalar_cell_reference(ty).or_else(|| array_reference(ty)) {
        return Some((t, 1));
    }
    if let Some(t) = slice_reference(ty) {
        return Some((t, 2));
    }
    if let Some(t) = scalar(ty) {
        return Some((t, 1));
    }
    if let ast::Type::Array(elem, n) = ty {
        if let Some(t) = scalar(elem) {
            return (*n <= MAX_ARRAY_ELEMENTS).then(|| (Ty::Array(Box::new(t), *n), *n));
        }
        if let ast::Type::Named(name, args) = elem.as_ref()
            && args.is_empty()
        {
            let t = nominals.get(name)?;
            if matches!(t, Ty::Record { .. }) {
                let t = Ty::Array(Box::new(t.clone()), *n);
                let layout = t.owned_record_array_layout()?;
                return Some((t, layout.words));
            }
        }
        return None;
    }
    if let ast::Type::Named(name, args) = ty
        && args.is_empty()
    {
        let t = nominals.get(name)?;
        if matches!(t, Ty::Record { .. }) {
            return Some((t.clone(), t.record_layout()?.words));
        }
        if matches!(t, Ty::Sum { .. }) {
            return Some((t.clone(), t.sum_layout()?.words));
        }
        if matches!(t, Ty::Enum { .. }) {
            return Some((t.clone(), 1));
        }
    }
    None
}

/// Aggregate ABI results share the same closed, bounded shape restrictions as
/// arguments. An aggregate result pointer is a private backend convention;
/// no pointer is present in the returned MIR type or local.
pub(super) fn result_type(t: &ast::Type, nominals: &Nominals) -> Option<Ty> {
    if matches!(t, ast::Type::Ref { .. }) {
        return None;
    }
    if matches!(t, ast::Type::Unit) {
        return Some(Ty::Unit);
    }
    parameter_type(t, nominals)
        .map(|(ty, _)| ty)
        .filter(|ty| !matches!(ty, Ty::Ref { .. }))
}

pub(super) fn parameters(
    f: &ast::Function,
    ret: &Ty,
    nominals: &Nominals,
    span: Span,
) -> R<Vec<Ty>> {
    let mut words = usize::from(matches!(
        ret,
        Ty::Array(..) | Ty::Record { .. } | Ty::Sum { .. }
    ));
    f.params.iter().map(|p|{
        if p.mutable{return Err(error(span,format!("callee parameter '{}' must be immutable",p.name)));}
        let (t,width)=parameter_type(&p.ty,nominals).ok_or_else(||error(span,format!(
            "callee parameter '{}' must be scalar integer, bool or enum, a scalar reference, a bounded owned record or sum, a scalar array with length <= {MAX_ARRAY_ELEMENTS} or a bounded owned record array, a shared/exclusive scalar-array reference of length <= 256, or a shared/exclusive scalar-slice reference",
            p.name
        )))?;
        words+=width;
        if words>MAX_ABI_WORDS{return Err(error(span,format!("callee '{}' exceeds {MAX_ABI_WORDS} flattened ABI words (including hidden aggregate result word)",f.name)));}
        Ok(t)
    }).collect()
}

impl Builder<'_> {
    pub(super) fn call(
        &mut self,
        name: &str,
        args: &[ast::Expr],
        span: Span,
        mode: Mode,
    ) -> R<Expr> {
        if mode != Mode::Runtime {
            return Err(error(
                span,
                "calls are not supported in pure specifications",
            ));
        }
        if name == "main" {
            return Err(error(
                span,
                "main is the process entrypoint and cannot be called",
            ));
        }
        if name == self.f.name {
            return Err(error(span, "recursive calls are not supported"));
        }
        let f = self.declarations.get(name).ok_or_else(|| {
            error(
                span,
                format!("unknown function '{name}' (external calls are not supported)"),
            )
        })?;
        if !f.total {
            return Err(error(
                span,
                format!("callee '{name}' must be explicitly #[total]"),
            ));
        }
        if !f.generics.is_empty() {
            return Err(error(span, "generic calls are not supported"));
        }
        let owned_result = exclusive_owned_result(f, self.nominals)?;
        let ret = owned_result.clone().or_else(||result_type(&f.ret,self.nominals))
            .ok_or_else(|| error(span, "callee result must be unit, scalar integer, bool or enum, a bounded owned record or sum, or one-dimensional scalar array of length <= 16 or bounded owned record array"))?;
        if args.len() != f.params.len() {
            return Err(error(
                span,
                format!(
                    "callee '{name}' expects {} arguments, found {}",
                    f.params.len(),
                    args.len()
                ),
            ));
        }
        let params = parameters(f, &ret, self.nominals, span)?;
        let marker = self.call_loans.len();
        let mut writebacks = Vec::new();
        let mut owned_writeback = None;
        // Keep earlier reference actuals reserved while evaluating later
        // values, including any nested calls in those expressions. Every
        // ordinary actual is independently materialized before the next.
        let values = (|| {
            let mut values = Vec::with_capacity(args.len());
            for ((arg, t), param) in args.iter().zip(params).zip(&f.params) {
                if exclusive_owned_reference(&param.ty, self.nominals).is_some() {
                    let (owner, value) = self.exclusive_owned_argument(arg, &t)?;
                    owned_writeback = Some(owner);
                    values.push(value);
                } else if shared_owned_reference(&param.ty, self.nominals).is_some() {
                    values.push(self.shared_owned_argument(arg, &t)?);
                } else if t.borrowed_array().is_some() || t.borrowed_slice().is_some() {
                    values.push(self.reference_argument(
                        arg,
                        &t,
                        scalar_referent(&param.ty),
                        &mut writebacks,
                    )?);
                } else {
                    let v = self.expr(arg, Some(&t), mode)?;
                    values.push(self.materialize(v));
                }
            }
            Ok(values)
        })();
        // A failed call does not leave reservations behind. Nested calls
        // always preserve the reservations owned by their enclosing call.
        if values.is_err() {
            self.call_loans.truncate(marker);
        }
        let values = values?;
        let dest = self.reserve(format!("$call{}", self.f.locals.len()), ret, false);
        self.emit(Statement::Call {
            dest,
            function: name.to_owned(),
            args: values,
        });
        // Commit exclusive scalar outputs before the next source expression.
        // Multiple writebacks have distinct source owners by reservation.
        for (owner, cell) in writebacks {
            let value = Self::cell_element(self.local(cell));
            self.emit(Statement::Assign {
                place: Place::Local(owner),
                value,
            });
        }
        if let Some(owner) = owned_writeback {
            self.emit(Statement::Assign {
                place: Place::Local(owner),
                value: self.local(dest),
            });
        }
        self.call_loans.truncate(marker);
        Ok(if owned_result.is_some() {
            unit()
        } else {
            self.local(dest)
        })
    }
}

pub(super) fn acyclic(
    functions: &[Function],
    declarations: &BTreeMap<&str, &ast::Function>,
) -> Result<(), Vec<Diagnostic>> {
    // Remove leaves and notify their callers. If any nodes remain, they
    // either lie on a cycle or depend on one. No recursive traversal of the
    // user-controlled call graph; no call edge is ignored based on reachability.
    let mut degree = BTreeMap::<&str, usize>::new();
    let mut callers = BTreeMap::<&str, Vec<&str>>::new();
    for f in functions {
        let edges = f
            .blocks
            .iter()
            .flat_map(|b| &b.statements)
            .filter_map(|s| {
                if let Statement::Call { function, .. } = s {
                    Some(function.as_str())
                } else {
                    None
                }
            })
            .collect::<BTreeSet<_>>();
        degree.insert(&f.name, edges.len());
        for callee in edges {
            callers.entry(callee).or_default().push(&f.name);
        }
    }
    let mut queue = degree
        .iter()
        .filter_map(|(&name, &n)| (n == 0).then_some(name))
        .collect::<Vec<_>>();
    while let Some(callee) = queue.pop() {
        if let Some(users) = callers.get(callee) {
            for name in users {
                let n = degree.get_mut(name).expect("known caller");
                *n -= 1;
                if *n == 0 {
                    queue.push(name);
                }
            }
        }
    }
    let errors = degree
        .into_iter()
        .filter(|&(_, n)| n != 0)
        .map(|(name, _)| {
            error(
                declarations[name].span,
                format!("function '{name}' participates in or depends on a recursive call cycle"),
            )
        })
        .collect::<Vec<_>>();
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

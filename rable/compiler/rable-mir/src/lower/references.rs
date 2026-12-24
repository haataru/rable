//! Internal reference parameters are bounded nonescaping views. Scalar
//! references normalize to singleton private cells; the source checker keeps
//! their identity distinct from references to user arrays.
use super::*;

impl Builder<'_> {
    pub(super) fn reference_param(&self, expr: &ast::Expr) -> Option<LocalId> {
        let ast::ExprKind::Var(name) = &expr.kind else {
            return None;
        };
        let Binding::Value(id) = self.binding(name)? else {
            return None;
        };
        (self.f.params.contains(&id)
            && (self.f.locals[id].ty.borrowed_array().is_some()
                || self.f.locals[id].ty.borrowed_slice().is_some()))
        .then_some(id)
    }
    fn referent(&self, id: LocalId) -> Ty {
        let Ty::Ref { inner, .. } = &self.f.locals[id].ty else {
            unreachable!("checked reference parameter")
        };
        (**inner).clone()
    }
    pub(super) fn transient_access(&self, id: LocalId, write: bool, span: Span) -> R<()> {
        if self
            .call_loans
            .iter()
            .any(|&(origin, exclusive)| origin == id && (exclusive || write))
        {
            return Err(error(
                span,
                format!(
                    "'{}' conflicts with a live call-argument reference reservation",
                    self.f.locals[id].name
                ),
            ));
        }
        Ok(())
    }
    pub(super) fn reserve_reference(&mut self, id: LocalId, mutable: bool, span: Span) -> R<()> {
        self.transient_access(id, mutable, span)?;
        self.call_loans.push((id, mutable));
        Ok(())
    }
    pub(super) fn deref_hint(&self, e: &ast::Expr) -> Option<Ty> {
        if let Some(id) = self.reference_param(e) {
            let referent = self.referent(id);
            if self.scalar_ref_params.contains(&id) {
                let Ty::Array(elem, 1) = referent else {
                    unreachable!("scalar reference cell")
                };
                return Some(*elem);
            }
            return Some(referent);
        }
        self.loan_target(e, false)
            .ok()
            .map(|id| self.f.locals[id].ty.clone())
    }
    pub(super) fn cell_element(cell: Expr) -> Expr {
        let Ty::Array(ref elem, 1) = cell.ty else {
            unreachable!("compiler-owned singleton cell")
        };
        Expr {
            ty: (**elem).clone(),
            kind: ExprKind::Index(Box::new(cell), Box::new(int(0, Ty::U64))),
        }
    }

    fn logical_deref(&self, id: LocalId, reference: Expr) -> Expr {
        let deref = Expr {
            ty: self.referent(id),
            kind: ExprKind::Deref(Box::new(reference)),
        };
        if self.scalar_ref_params.contains(&id) {
            Self::cell_element(deref)
        } else {
            deref
        }
    }

    pub(super) fn read_deref(&self, e: &ast::Expr, mode: Mode) -> R<Expr> {
        if let ast::ExprKind::Var(name) = &e.kind
            && let Some(Binding::ExclusiveOwnedRef { input, .. }) = self.binding(name)
        {
            if mode == Mode::Ensures {
                return Ok(Expr {
                    ty: self.f.ret.clone(),
                    kind: ExprKind::Result,
                });
            }
            if mode == Mode::Requires {
                return Ok(self.local(input));
            }
        }
        if let Some(id) = self.reference_param(e) {
            self.transient_access(id, false, e.span)?;
            return Ok(self.logical_deref(id, self.local(id)));
        }
        Ok(self.local(self.loan_target(e, false)?))
    }
    pub(super) fn old_reference_deref(&self, e: &ast::Expr, span: Span) -> R<Expr> {
        if let ast::ExprKind::Var(name) = &e.kind
            && let Some(Binding::SnapshotRef(id) | Binding::ExclusiveOwnedRef { input: id, .. }) =
                self.binding(name)
        {
            return Ok(Expr {
                ty: self.f.locals[id].ty.clone(),
                kind: ExprKind::Old(id),
            });
        }
        let id = self
            .reference_param(e)
            .ok_or_else(|| error(span, "old(*r) expects a reference parameter"))?;
        let old = Expr {
            ty: self.f.locals[id].ty.clone(),
            kind: ExprKind::Old(id),
        };
        Ok(self.logical_deref(id, old))
    }
    /// Unsized logical slice values cannot be copied or stored. Only Index
    /// and Len may request this checked base expression.
    pub(super) fn slice_param_base(&self, base: &ast::Expr, mode: Mode) -> R<Option<Expr>> {
        let (reference, old) = match &base.kind {
            ast::ExprKind::Deref(reference) => (reference.as_ref(), false),
            ast::ExprKind::Old(e) => match &e.kind {
                ast::ExprKind::Deref(reference) => (reference.as_ref(), true),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let Some(id) = self.reference_param(reference) else {
            return Ok(None);
        };
        if self.f.locals[id].ty.borrowed_slice().is_none() {
            return Ok(None);
        }
        if old {
            if mode != Mode::Ensures {
                return Err(error(base.span, "old is only valid in a postcondition"));
            }
            Ok(Some(self.old_reference_deref(reference, base.span)?))
        } else {
            Ok(Some(self.read_deref(reference, mode)?))
        }
    }

    pub(super) fn exclusive_owned_argument(
        &mut self,
        arg: &ast::Expr,
        expected: &Ty,
    ) -> R<(LocalId, Expr)> {
        let id = match &arg.kind {
            ast::ExprKind::Var(name) => match self.binding(name) {
                Some(Binding::ExclusiveOwnedRef { target, .. }) => target,
                _ => {
                    return Err(error(
                        arg.span,
                        "exclusive owned argument requires a whole mutable owner or exact exclusive procedure parameter",
                    ));
                }
            },
            ast::ExprKind::Borrow {
                mutable: true,
                expr,
            } => {
                let ast::ExprKind::Var(name) = &expr.kind else {
                    return Err(error(
                        arg.span,
                        "exclusive owned argument requires a whole mutable owner",
                    ));
                };
                let id = self.lookup_at(name, arg.span)?;
                if !self.f.locals[id].mutable {
                    return Err(error(
                        arg.span,
                        "cannot exclusively borrow immutable aggregate owner",
                    ));
                }
                self.direct_access(id, true, arg.span)?;
                id
            }
            _ => {
                return Err(error(
                    arg.span,
                    "exclusive owned argument requires an explicit mutable borrow",
                ));
            }
        };
        needs(&self.f.locals[id].ty, expected, arg.span)?;
        self.reserve_reference(id, true, arg.span)?;
        Ok((id, self.materialize(self.local(id))))
    }

    pub(super) fn shared_owned_argument(&mut self, arg: &ast::Expr, expected: &Ty) -> R<Expr> {
        // Snapshot only after the actual source place is reserved. The
        // reservation spans all later argument evaluation, even nested calls.
        let id = match &arg.kind {
            ast::ExprKind::Var(name) => match self.binding(name) {
                Some(Binding::SnapshotRef(id))
                | Some(Binding::Loan {
                    target: id,
                    exclusive: false,
                }) => id,
                _ => {
                    return Err(error(
                        arg.span,
                        "shared aggregate reference requires a matching shared loan or reference parameter",
                    ));
                }
            },
            ast::ExprKind::Borrow {
                mutable: false,
                expr,
            } => {
                let ast::ExprKind::Var(name) = &expr.kind else {
                    return Err(error(
                        arg.span,
                        "aggregate reference requires a whole owned local",
                    ));
                };
                let id = self.lookup_at(name, expr.span)?;
                self.direct_access(id, false, arg.span)?;
                id
            }
            _ => {
                return Err(error(
                    arg.span,
                    "shared aggregate reference requires an explicit shared borrow",
                ));
            }
        };
        needs(&self.f.locals[id].ty, expected, arg.span)?;
        self.reserve_reference(id, false, arg.span)?;
        Ok(self.materialize(self.local(id)))
    }

    pub(super) fn reference_argument(
        &mut self,
        arg: &ast::Expr,
        expected: &Ty,
        scalar: Option<Ty>,
        writebacks: &mut Vec<(LocalId, LocalId)>,
    ) -> R<Expr> {
        let span = arg.span;
        if expected.borrowed_slice().is_some() {
            return self.slice_argument(arg, expected);
        }
        let (_, _, mutable) = expected.borrowed_array().expect("validated ABI reference");
        if let Some(id) = self.reference_param(arg) {
            if self.scalar_ref_params.contains(&id) != scalar.is_some() {
                return Err(error(
                    span,
                    "a scalar reference is not a one-element array reference",
                ));
            }
            let v = self.local(id);
            needs(&v.ty, expected, span)?;
            self.reserve_reference(id, mutable, span)?;
            return Ok(v);
        }
        let owner = match &arg.kind {
            ast::ExprKind::Var(name) => match self.binding(name) {
                Some(Binding::Loan { target, exclusive }) => {
                    if exclusive != mutable {
                        return Err(error(
                            span,
                            if exclusive {
                                "exclusive lexical loan cannot be passed as a shared reference"
                            } else {
                                "shared lexical loan cannot be passed as an exclusive reference"
                            },
                        ));
                    }
                    // The lexical loan itself authorizes transfer. Checking
                    // direct owner access here would reject its own valid
                    // exclusive reservation; pending call loans still forbid
                    // reuse of the same origin.
                    self.transient_access(target, mutable, span)?;
                    target
                }
                Some(Binding::Slice { .. }) => {
                    return Err(error(
                        span,
                        "lexical slice cannot be passed as a fixed-array reference",
                    ));
                }
                _ => {
                    return Err(error(
                        span,
                        "reference argument requires an explicit borrow, matching lexical loan, or reference parameter",
                    ));
                }
            },
            ast::ExprKind::Borrow {
                mutable: actual,
                expr,
            } => {
                if *actual != mutable {
                    return Err(error(
                        span,
                        if *actual {
                            "mutable borrow cannot be passed as a shared reference"
                        } else {
                            "shared borrow cannot be passed as an exclusive reference"
                        },
                    ));
                }
                let ast::ExprKind::Var(name) = &expr.kind else {
                    return Err(error(
                        span,
                        if scalar.is_some() {
                            "reference borrow requires a whole owned local scalar"
                        } else {
                            "reference borrow requires a whole owned local array"
                        },
                    ));
                };
                let id = self.lookup_at(name, expr.span)?;
                if matches!(self.f.locals[id].ty, Ty::Ref { .. }) {
                    return Err(error(span, "reference parameter cannot be reborrowed"));
                }
                if mutable && !self.f.locals[id].mutable {
                    return Err(error(
                        span,
                        format!("cannot exclusively borrow immutable '{name}'"),
                    ));
                }
                self.direct_access(id, mutable, span)?;
                id
            }
            _ => {
                return Err(error(
                    span,
                    "reference argument requires an explicit borrow, matching lexical loan, or reference parameter",
                ));
            }
        };
        if let Some(elem) = scalar {
            needs(&self.f.locals[owner].ty, &elem, span)?;
            // Reserve the ORIGINAL place before other arguments are evaluated.
            // No address identity is observable in the source language.
            self.reserve_reference(owner, mutable, span)?;
            let cell_ty = Ty::Array(Box::new(elem), 1);
            let cell = self.reserve(
                format!("$cell{}", self.f.locals.len()),
                cell_ty.clone(),
                mutable,
            );
            self.emit(Statement::Assign {
                place: Place::Local(cell),
                value: Expr {
                    ty: cell_ty,
                    kind: ExprKind::Array(vec![self.local(owner)]),
                },
            });
            if mutable {
                writebacks.push((owner, cell));
            }
            return Ok(Expr {
                ty: expected.clone(),
                kind: ExprKind::Borrow {
                    mutable,
                    local: cell,
                },
            });
        }
        let ty = Ty::Ref {
            mutable,
            inner: Box::new(self.f.locals[owner].ty.clone()),
        };
        if ty.borrowed_array().is_none() {
            return Err(error(
                span,
                "reference owner must be a fixed scalar array of length 0..=256",
            ));
        }
        needs(&ty, expected, span)?;
        self.reserve_reference(owner, mutable, span)?;
        Ok(Expr {
            ty,
            kind: ExprKind::Borrow {
                mutable,
                local: owner,
            },
        })
    }
    pub(super) fn write_scalar_ref(&mut self, id: LocalId, value: &ast::Expr, span: Span) -> R<()> {
        let (elem, _, mutable) = self.f.locals[id]
            .ty
            .borrowed_array()
            .expect("scalar reference cell");
        if !mutable {
            return Err(error(
                span,
                "cannot write through a shared scalar reference",
            ));
        }
        self.transient_access(id, true, span)?;
        let elem = elem.clone();
        let value = self.expr(value, Some(&elem), Mode::Runtime)?;
        self.emit(Statement::Assign {
            place: Place::DerefIndex {
                local: id,
                index: int(0, Ty::U64),
            },
            value,
        });
        Ok(())
    }

    pub(super) fn write_reference_index(
        &mut self,
        id: LocalId,
        index: &ast::Expr,
        value: &ast::Expr,
        span: Span,
    ) -> R<()> {
        if self.scalar_ref_params.contains(&id) {
            return Err(error(span, "a scalar reference cannot be indexed"));
        }
        if self.f.locals[id].ty.borrowed_slice().is_some() {
            return self.write_slice_param_index(id, index, value, span);
        }
        let (elem, n, mutable) = self.f.locals[id]
            .ty
            .borrowed_array()
            .expect("checked reference parameter");
        if !mutable {
            return Err(error(
                span,
                "cannot write through a shared reference parameter",
            ));
        }
        self.transient_access(id, true, span)?;
        let elem = elem.clone();
        let value = self.expr(value, Some(&elem), Mode::Runtime)?;
        // Finish the RHS value before any mutating call in the index.
        let value = self.snapshot_value(value);
        let i = self.expr(index, None, Mode::Runtime)?;
        if !index_type(&i.ty) {
            return Err(error(index.span, "array index must be i64 or u64"));
        }
        self.bounds(&i, n, span)?;
        self.emit(Statement::Assign {
            place: Place::DerefIndex {
                local: id,
                index: i,
            },
            value,
        });
        Ok(())
    }
}

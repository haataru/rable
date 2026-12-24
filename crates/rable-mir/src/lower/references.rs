//! Internal reference parameters are bounded views into existing owned
//! arrays. Only the referent can be mutated through an exclusive reference.
use super::*;

impl Builder<'_> {
    pub(super) fn reference_param(&self, expr: &ast::Expr) -> Option<LocalId> {
        let ast::ExprKind::Var(name) = &expr.kind else {
            return None;
        };
        let Binding::Value(id) = self.binding(name)? else {
            return None;
        };
        (self.f.params.contains(&id) && self.f.locals[id].ty.borrowed_array().is_some())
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
    fn reserve_reference(&mut self, id: LocalId, mutable: bool, span: Span) -> R<()> {
        self.transient_access(id, mutable, span)?;
        self.call_loans.push((id, mutable));
        Ok(())
    }
    pub(super) fn deref_hint(&self, e: &ast::Expr) -> Option<Ty> {
        if let Some(id) = self.reference_param(e) {
            return Some(self.referent(id));
        }
        self.loan_target(e, false)
            .ok()
            .map(|id| self.f.locals[id].ty.clone())
    }
    pub(super) fn read_deref(&self, e: &ast::Expr) -> R<Expr> {
        if let Some(id) = self.reference_param(e) {
            self.transient_access(id, false, e.span)?;
            return Ok(Expr {
                ty: self.referent(id),
                kind: ExprKind::Deref(Box::new(self.local(id))),
            });
        }
        Ok(self.local(self.loan_target(e, false)?))
    }
    pub(super) fn old_reference_deref(&self, e: &ast::Expr, span: Span) -> R<Expr> {
        let id = self
            .reference_param(e)
            .ok_or_else(|| error(span, "old(*r) expects a reference parameter"))?;
        let old = Expr {
            ty: self.f.locals[id].ty.clone(),
            kind: ExprKind::Old(id),
        };
        Ok(Expr {
            ty: self.referent(id),
            kind: ExprKind::Deref(Box::new(old)),
        })
    }
    pub(super) fn reference_argument(&mut self, arg: &ast::Expr, expected: &Ty) -> R<Expr> {
        let span = arg.span;
        let (_, _, mutable) = expected.borrowed_array().expect("validated ABI reference");
        if let Some(id) = self.reference_param(arg) {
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
                        "reference borrow requires a whole owned local array",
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
    pub(super) fn write_reference_index(
        &mut self,
        id: LocalId,
        index: &ast::Expr,
        value: &ast::Expr,
        span: Span,
    ) -> R<()> {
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
        // Evaluate RHS before index. It can contain an independent nested
        // mutating call; the original referent remains owned and initialized.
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

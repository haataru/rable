//! Shared internal reference arguments are read-only views of existing owned
//! arrays. They never enter ordinary value slots or return values.
use super::*;

impl Builder<'_> {
    fn shared_param(&self, expr: &ast::Expr) -> Option<LocalId> {
        let ast::ExprKind::Var(name) = &expr.kind else {
            return None;
        };
        let Binding::Value(id) = self.binding(name)? else {
            return None;
        };
        (self.f.params.contains(&id) && self.f.locals[id].ty.shared_array().is_some()).then_some(id)
    }
    fn referent(&self, id: LocalId) -> Ty {
        let Ty::Ref { inner, .. } = &self.f.locals[id].ty else {
            unreachable!("checked shared parameter")
        };
        (**inner).clone()
    }
    pub(super) fn deref_hint(&self, e: &ast::Expr) -> Option<Ty> {
        if let Some(id) = self.shared_param(e) {
            return Some(self.referent(id));
        }
        self.loan_target(e, false)
            .ok()
            .map(|id| self.f.locals[id].ty.clone())
    }
    pub(super) fn read_deref(&self, e: &ast::Expr) -> R<Expr> {
        if let Some(id) = self.shared_param(e) {
            return Ok(Expr {
                ty: self.referent(id),
                kind: ExprKind::Deref(Box::new(self.local(id))),
            });
        }
        Ok(self.local(self.loan_target(e, false)?))
    }
    pub(super) fn old_shared_deref(&self, e: &ast::Expr, span: Span) -> R<Expr> {
        let id = self
            .shared_param(e)
            .ok_or_else(|| error(span, "old(*r) expects a shared reference parameter"))?;
        let old = Expr {
            ty: self.f.locals[id].ty.clone(),
            kind: ExprKind::Old(id),
        };
        Ok(Expr {
            ty: self.referent(id),
            kind: ExprKind::Deref(Box::new(old)),
        })
    }
    pub(super) fn shared_argument(&self, arg: &ast::Expr, expected: &Ty) -> R<Expr> {
        let span = arg.span;
        if let Some(id) = self.shared_param(arg) {
            let v = self.local(id);
            needs(&v.ty, expected, span)?;
            return Ok(v);
        }
        // Only a live, whole-array shared lexical loan or a direct immutable
        // borrow of an owned array is allowed. No reborrows, pointer copies,
        // temporary address-taking, mutable loans or range slices.
        let owner = match &arg.kind {
            ast::ExprKind::Var(name) => match self.binding(name) {
                Some(Binding::Loan {
                    target,
                    exclusive: false,
                }) => target,
                Some(Binding::Loan {
                    exclusive: true, ..
                }) => {
                    return Err(error(
                        span,
                        "exclusive lexical loan cannot be passed as a shared reference",
                    ));
                }
                Some(Binding::Slice { .. }) => {
                    return Err(error(
                        span,
                        "lexical slice cannot be passed as a shared fixed-array reference",
                    ));
                }
                _ => {
                    return Err(error(
                        span,
                        "shared reference argument requires an explicit borrow, shared lexical loan, or shared parameter",
                    ));
                }
            },
            ast::ExprKind::Borrow {
                mutable: false,
                expr,
            } => {
                let ast::ExprKind::Var(name) = &expr.kind else {
                    return Err(error(
                        span,
                        "shared reference borrow requires a whole owned local array",
                    ));
                };
                let id = self.lookup_at(name, expr.span)?;
                if matches!(self.f.locals[id].ty, Ty::Ref { .. }) {
                    return Err(error(
                        span,
                        "shared reference parameter cannot be reborrowed",
                    ));
                }
                id
            }
            ast::ExprKind::Borrow { mutable: true, .. } => {
                return Err(error(
                    span,
                    "mutable borrow cannot be passed as a shared reference",
                ));
            }
            _ => {
                return Err(error(
                    span,
                    "shared reference argument requires an explicit borrow, shared lexical loan, or shared parameter",
                ));
            }
        };
        self.direct_access(owner, false, span)?;
        let ty = Ty::Ref {
            mutable: false,
            inner: Box::new(self.f.locals[owner].ty.clone()),
        };
        if ty.shared_array().is_none() {
            return Err(error(
                span,
                "shared reference owner must be a fixed scalar array of length 0..=256",
            ));
        }
        needs(&ty, expected, span)?;
        Ok(Expr {
            ty,
            kind: ExprKind::Borrow {
                mutable: false,
                local: owner,
            },
        })
    }
}

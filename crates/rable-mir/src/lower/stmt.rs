use super::*;
use ast::{ExprKind as A, StmtKind as S};

impl Builder<'_> {
    pub(super) fn body(&mut self, xs: &[ast::Stmt]) -> R<()> {
        self.scopes.push(BTreeMap::new());
        let res = self.body_in_scope(xs);
        self.scopes.pop();
        res
    }
    pub(super) fn body_in_scope(&mut self, xs: &[ast::Stmt]) -> R<()> {
        for s in xs {
            if self.current.is_none() {
                return Err(error(s.span, "unreachable statement after return"));
            }
            self.statement(s)?;
        }
        Ok(())
    }
    fn writable(&self, name: &str, span: Span) -> R<LocalId> {
        let id = self.lookup_at(name, span)?;
        if !self.f.locals[id].mutable {
            return Err(error(
                span,
                format!("cannot assign to immutable binding '{name}'"),
            ));
        }
        self.direct_access(id, true, span)?;
        Ok(id)
    }
    fn write_target(&self, e: &ast::Expr) -> R<LocalId> {
        match &e.kind {
            A::Var(name) => self.writable(name, e.span),
            A::Deref(r) => self.loan_target(r, true),
            _ => Err(error(
                e.span,
                "assignment requires a mutable local or an exclusive loan to a whole local",
            )),
        }
    }
    /// Field places are direct paths rooted in an existing mutable owned
    /// local; never evaluate arbitrary dereferences or computed bases.
    fn field_target(&self, target: &ast::Expr) -> R<(LocalId, Vec<usize>, Ty)> {
        let span = target.span;
        let mut names = Vec::new();
        let mut root = target;
        while let A::Field(base, name) = &root.kind {
            if names.len() >= MAX_RECORD_DEPTH {
                return Err(error(
                    span,
                    format!("record field path exceeds depth {MAX_RECORD_DEPTH}"),
                ));
            }
            names.push(name.as_str());
            root = base;
        }
        let A::Var(owner) = &root.kind else {
            return Err(error(
                root.span,
                "record field assignment requires a direct owned local path; no dereference, index or temporary base",
            ));
        };
        let id = self.writable(owner, root.span)?;
        if self.f.params.contains(&id) {
            return Err(error(
                root.span,
                "record field assignment cannot target a parameter",
            ));
        }
        let root_ty = &self.f.locals[id].ty;
        if root_ty.record_layout().is_none() {
            return Err(error(
                root.span,
                "record field assignment requires an owned record local",
            ));
        }
        let mut current = root_ty;
        let mut path = Vec::with_capacity(names.len());
        for name in names.into_iter().rev() {
            let Ty::Record { fields, .. } = current else {
                return Err(error(
                    span,
                    "field assignment path extends through a non-record value",
                ));
            };
            let (index, (_, field_ty)) = fields
                .iter()
                .enumerate()
                .find(|(_, (n, _))| n == name)
                .ok_or_else(|| error(span, format!("unknown field '{name}' in assignment path")))?;
            path.push(index);
            current = field_ty;
        }
        let (_, expected) = root_ty
            .record_field_path(&path)
            .ok_or_else(|| error(span, "invalid record field assignment path"))?;
        Ok((id, path, expected.clone()))
    }
    fn write_field(&mut self, target: &ast::Expr, value: &ast::Expr) -> R<()> {
        let (id, path, expected) = self.field_target(target)?;
        let rhs = self.expr(value, Some(&expected), Mode::Runtime)?;
        // Materialize the exact scalar or full subrecord before writing any
        // destination words. Overlapping copies within the same root are
        // therefore value snapshots, not aliasing updates.
        let rhs = self.materialize(rhs);
        self.emit(Statement::Assign {
            place: Place::Field { local: id, path },
            value: rhs,
        });
        Ok(())
    }
    fn write_field_index(
        &mut self,
        base: &ast::Expr,
        index: &ast::Expr,
        value: &ast::Expr,
        span: Span,
    ) -> R<()> {
        let (id, path, ty) = self.field_target(base)?;
        let Ty::Array(elem, n) = ty else {
            return Err(error(
                base.span,
                "indexed field assignment requires a scalar array field or owned record array field",
            ));
        };
        // Finish evaluation of the RHS before any effectful index. The
        // destination path is static and the index is relative to that exact
        // field, not to the total record's flattened backing.
        let rhs = self.expr(value, Some(&elem), Mode::Runtime)?;
        let rhs = self.materialize(rhs);
        let i = self.expr(index, None, Mode::Runtime)?;
        if !index_type(&i.ty) {
            return Err(error(index.span, "array index must be i64 or u64"));
        }
        self.bounds(&i, n, span)?;
        self.emit(Statement::Assign {
            place: Place::FieldIndex {
                local: id,
                path,
                index: i,
            },
            value: rhs,
        });
        Ok(())
    }
    fn statement(&mut self, s: &ast::Stmt) -> R<()> {
        match &s.kind {
            S::Let {
                name,
                ty: t,
                mutable,
                value,
            } => {
                if let A::Borrow {
                    mutable: exclusive,
                    expr,
                } = &value.kind
                {
                    if *mutable {
                        return Err(error(
                            s.span,
                            "a lexical loan binding cannot be reassigned; use 'let r = &mut x' to change x",
                        ));
                    }
                    return self.declare_loan(name, *exclusive, expr, t.as_ref(), s.span);
                }
                let t = t
                    .as_ref()
                    .map(|t| ty(t, s.span, self.nominals))
                    .transpose()?;
                let v = self.expr(value, t.as_ref(), Mode::Runtime)?;
                let id = self.declare(name, v.ty.clone(), *mutable, s.span)?;
                self.emit(Statement::Assign {
                    place: Place::Local(id),
                    value: v,
                });
            }
            S::Assign { target, value } => match &target.kind {
                A::Var(_) | A::Deref(_) => {
                    let id = self.write_target(target)?;
                    let t = self.f.locals[id].ty.clone();
                    let v = self.expr(value, Some(&t), Mode::Runtime)?;
                    self.emit(Statement::Assign {
                        place: Place::Local(id),
                        value: v,
                    });
                }
                A::Index(base, index) => {
                    if matches!(base.kind, A::Field(..)) {
                        return self.write_field_index(base, index, value, target.span);
                    }
                    if let Some(slice) = self.slice_of(base) {
                        return self.slice_write(slice, index, value, target.span);
                    }
                    if let A::Deref(r) = &base.kind
                        && let Some(id) = self.reference_param(r)
                    {
                        return self.write_reference_index(id, index, value, target.span);
                    }
                    let id = self.write_target(base)?;
                    let Ty::Array(elem, n) = self.f.locals[id].ty.clone() else {
                        return Err(error(
                            base.span,
                            "indexed assignment requires a fixed-size array",
                        ));
                    };
                    // Assignment evaluates the RHS before the index expression.
                    let v = self.expr(value, Some(&elem), Mode::Runtime)?;
                    // The index expression can call a mutating helper.
                    // Complete the RHS evaluation before looking up the place.
                    let v = if matches!(v.ty, Ty::Record { .. }) {
                        self.materialize(v)
                    } else {
                        self.snapshot_value(v)
                    };
                    let i = self.expr(index, None, Mode::Runtime)?;
                    if !index_type(&i.ty) {
                        return Err(error(index.span, "array index must be i64 or u64"));
                    }
                    self.bounds(&i, n, target.span)?;
                    self.emit(Statement::Assign {
                        place: Place::Index {
                            local: id,
                            index: i,
                        },
                        value: v,
                    });
                }
                A::Field(..) => self.write_field(target, value)?,
                _ => {
                    return Err(error(
                        target.span,
                        "assignment target must be a mutable local or an index of a mutable local array",
                    ));
                }
            },
            S::If {
                condition,
                then_body,
                else_body,
            } => {
                let c = self.expr(condition, Some(&Ty::Bool), Mode::Runtime)?;
                let a = self.block();
                let b = self.block();
                self.finish(Terminator::Branch {
                    condition: c,
                    then_block: a,
                    else_block: b,
                });
                self.current = Some(a);
                self.body(then_body)?;
                let a_end = self.current;
                self.current = Some(b);
                self.body(else_body)?;
                let b_end = self.current;
                self.current = None;
                if a_end.is_some() || b_end.is_some() {
                    let join = self.block();
                    for id in [a_end, b_end].into_iter().flatten() {
                        self.f.blocks[id].terminator = Terminator::Goto(join);
                    }
                    self.current = Some(join);
                }
            }
            S::While {
                condition,
                invariants,
                decreases,
                body,
            } => {
                if self.f.total && decreases.is_none() {
                    return Err(error(
                        s.span,
                        "a loop in a #[total] function requires a decreases measure",
                    ));
                }
                let h = self.block();
                self.finish(Terminator::Goto(h));
                self.current = Some(h);
                self.f.blocks[h].invariants = self.formulas(invariants, Mode::Invariant)?;
                if let Some(x) = decreases {
                    let measure = self.expr(x, None, Mode::Measure)?;
                    if !numeric(&measure.ty) {
                        return Err(error(x.span, "decreases measure must be an integer"));
                    }
                    self.f.blocks[h].decreases = Some(measure);
                }
                let c = self.expr(condition, Some(&Ty::Bool), Mode::Runtime)?;
                let body_id = self.block();
                let exit = self.block();
                self.finish(Terminator::Branch {
                    condition: c,
                    then_block: body_id,
                    else_block: exit,
                });
                self.current = Some(body_id);
                self.body(body)?;
                if self.current.is_some() {
                    self.finish(Terminator::Goto(h));
                }
                self.current = Some(exit);
            }
            S::ForRange { .. } => return Err(error(s.span, "range loop lowering not admitted")),
            S::Match { scrutinee, arms } => self.match_statement(scrutinee, arms, s.span)?,
            S::Return(x) => {
                let t = self.f.ret.clone();
                let v = if let Some(x) = x {
                    self.expr(x, Some(&t), Mode::Runtime)?
                } else {
                    needs(&Ty::Unit, &t, s.span)?;
                    unit()
                };
                self.finish(Terminator::Return(v));
            }
            S::Assert(x) => {
                let p = self.expr(x, Some(&Ty::Bool), Mode::Runtime)?;
                self.check(CheckKind::Assertion, p, s.span)?;
            }
            S::Expr(x) => {
                self.expr(x, None, Mode::Runtime)?;
            }
        }
        Ok(())
    }
}

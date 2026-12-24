//! Lexical slice aliases carry only immutable checked local offsets and
//! lengths. Their backing storage is always the original owned array.
use super::*;

#[derive(Clone, Copy)]
pub(super) struct Slice {
    target: LocalId,
    exclusive: bool,
    start: LocalId,
    pub(super) len: LocalId,
}

impl Builder<'_> {
    pub(super) fn slice_of(&self, expr: &ast::Expr) -> Option<Slice> {
        let ast::ExprKind::Var(name) = &expr.kind else {
            return None;
        };
        let Binding::Slice {
            target,
            exclusive,
            start,
            len,
        } = self.binding(name)?
        else {
            return None;
        };
        Some(Slice {
            target,
            exclusive,
            start,
            len,
        })
    }
    pub(super) fn slice_access(&self, s: Slice, write: bool, span: Span) -> R<()> {
        self.transient_access(s.target, write, span)
    }
    pub(super) fn slice_element(&self, s: Slice) -> R<(Ty, usize)> {
        match &self.f.locals[s.target].ty {
            Ty::Array(t, n) => Ok(((**t).clone(), *n)),
            _ => Err(error(Span::default(), "slice owner is not a fixed array")),
        }
    }
    fn capture(&mut self, value: Expr) -> LocalId {
        // A fresh immutable local snapshots the value even if the source is
        // a mutable named offset or is itself already a temporary.
        let id = self.reserve(
            format!("$slice{}", self.f.locals.len()),
            value.ty.clone(),
            false,
        );
        self.emit(Statement::Assign {
            place: Place::Local(id),
            value,
        });
        id
    }
    pub(super) fn declare_slice(
        &mut self,
        name: &str,
        exclusive: bool,
        range: &ast::Expr,
        annotation: Option<&ast::Type>,
        span: Span,
    ) -> R<()> {
        let s = self.capture_range(exclusive, range, annotation, span)?;
        self.scopes.last_mut().unwrap().insert(
            name.to_owned(),
            Binding::Slice {
                target: s.target,
                exclusive: s.exclusive,
                start: s.start,
                len: s.len,
            },
        );
        Ok(())
    }

    fn capture_range(
        &mut self,
        exclusive: bool,
        range: &ast::Expr,
        annotation: Option<&ast::Type>,
        span: Span,
    ) -> R<Slice> {
        let ast::ExprKind::RangeIndex { base, start, end } = &range.kind else {
            unreachable!("slice declaration requires range")
        };
        let ast::ExprKind::Var(owner) = &base.kind else {
            return Err(error(
                base.span,
                "slice owner must be a whole owned local array, not a temporary or reborrow",
            ));
        };
        let target = self.lookup_at(owner, base.span)?;
        let Ty::Array(elem, n) = self.f.locals[target].ty.clone() else {
            return Err(error(
                base.span,
                "slice owner must be a fixed one-dimensional scalar array",
            ));
        };
        if !(elem.is_integer() || *elem == Ty::Bool) {
            return Err(error(
                base.span,
                "slice owner must be a fixed one-dimensional scalar array",
            ));
        }
        if exclusive && !self.f.locals[target].mutable {
            return Err(error(
                base.span,
                format!("cannot exclusively borrow immutable '{owner}'"),
            ));
        }
        self.direct_access(target, exclusive, base.span)?;
        if let Some(annotation) = annotation {
            let ast::Type::Ref { mutable, inner } = annotation else {
                return Err(error(
                    span,
                    "slice requires a reference-to-slice type annotation",
                ));
            };
            if *mutable != exclusive {
                return Err(error(
                    span,
                    "slice mutability differs from its declared type",
                ));
            }
            let ast::Type::Slice(t) = inner.as_ref() else {
                return Err(error(span, "slice annotation must be &[T] or &mut [T]"));
            };
            needs(&elem, &ty(t, span, self.nominals)?, span)?;
        }
        // Endpoints are evaluated before the fresh borrow is active, once
        // each, left-to-right. Both values are immutable local snapshots.
        let start_value = self.expr(start, Some(&Ty::U64), Mode::Runtime)?;
        let start_id = self.capture(start_value);
        let end_value = self.expr(end, Some(&Ty::U64), Mode::Runtime)?;
        let end_id = self.capture(end_value);
        let lo = self.local(start_id);
        let hi = self.local(end_id);
        let ordered = binary(BinOp::Le, lo.clone(), hi.clone(), Ty::Bool);
        let bounded = binary(BinOp::Le, hi.clone(), int(n as i128, Ty::U64), Ty::Bool);
        self.check(
            CheckKind::Bounds,
            binary(BinOp::And, ordered, bounded, Ty::Bool),
            span,
        )?;
        let length =
            self.checked_arith(binary(BinOp::Sub, hi, lo, Ty::U64), Mode::Runtime, span)?;
        let ExprKind::Local(len_id) = length.kind else {
            unreachable!("checked runtime arithmetic materializes a local")
        };
        Ok(Slice {
            target,
            exclusive,
            start: start_id,
            len: len_id,
        })
    }

    /// Derive a call-only child from an incoming dynamic slice parameter.
    /// A shared child requires a shared parent; an exclusive child reserves
    /// the whole exclusive parent origin, even for an empty child.
    fn subslice_argument(&mut self, range: &ast::Expr, expected: &Ty, mutable: bool) -> R<Expr> {
        let ast::ExprKind::RangeIndex { base, start, end } = &range.kind else {
            unreachable!("range argument already matched")
        };
        let ast::ExprKind::Deref(reference) = &base.kind else {
            unreachable!("subslice base already matched")
        };
        let (_, expected_mode) = expected.borrowed_slice().expect("checked slice ABI");
        if mutable != expected_mode {
            return Err(error(
                range.span,
                "subslice borrow mode differs from callee reference",
            ));
        }
        let parent = self.reference_param(reference).ok_or_else(|| {
            error(
                reference.span,
                "subslice parent must be an exact dynamic slice parameter",
            )
        })?;
        if self.f.locals[parent].ty.borrowed_slice().is_none() || self.f.locals[parent].mutable {
            return Err(error(
                reference.span,
                "subslice parent must be an immutable binding of a dynamic slice parameter",
            ));
        }
        needs(&self.f.locals[parent].ty, expected, range.span)?;
        self.transient_access(parent, mutable, reference.span)?;
        let start = self.expr(start, Some(&Ty::U64), Mode::Runtime)?;
        let start_id = self.capture(start);
        let end = self.expr(end, Some(&Ty::U64), Mode::Runtime)?;
        let end_id = self.capture(end);
        let lo = self.local(start_id);
        let hi = self.local(end_id);
        // Bound relative to the parent view, never to its physical owner.
        let referent = self.read_deref(reference, Mode::Runtime)?;
        let parent_len = Expr {
            ty: Ty::U64,
            kind: ExprKind::Len(Box::new(referent)),
        };
        let ordered = binary(BinOp::Le, lo.clone(), hi.clone(), Ty::Bool);
        let bounded = binary(BinOp::Le, hi.clone(), parent_len, Ty::Bool);
        self.check(
            CheckKind::Bounds,
            binary(BinOp::And, ordered, bounded, Ty::Bool),
            range.span,
        )?;
        let len = self.checked_arith(
            binary(BinOp::Sub, hi, lo, Ty::U64),
            Mode::Runtime,
            range.span,
        )?;
        self.check(
            CheckKind::Bounds,
            binary(
                BinOp::Le,
                len.clone(),
                int(MAX_SHARED_SLICE_LEN as i128, Ty::U64),
                Ty::Bool,
            ),
            range.span,
        )?;
        self.reserve_reference(parent, mutable, range.span)?;
        let start = Box::new(self.local(start_id));
        let len = Box::new(len);
        Ok(Expr {
            ty: expected.clone(),
            kind: if mutable {
                ExprKind::BorrowExclusiveSubslice { parent, start, len }
            } else {
                ExprKind::BorrowSharedSubslice { parent, start, len }
            },
        })
    }

    /// The only first-class dynamic slice references are immediate internal
    /// call actuals. Preserve exact captured start/len and reserve the whole
    /// backing origin through evaluation of all subsequent call arguments.
    pub(super) fn slice_argument(&mut self, arg: &ast::Expr, expected: &Ty) -> R<Expr> {
        let span = arg.span;
        let (elem, mutable) = expected.borrowed_slice().expect("checked slice ABI");
        if let Some(id) = self.reference_param(arg) {
            let v = self.local(id);
            needs(&v.ty, expected, span)?;
            self.reserve_reference(id, mutable, span)?;
            return Ok(v);
        }
        if let ast::ExprKind::Borrow {
            mutable: actual,
            expr,
        } = &arg.kind
            && matches!(&expr.kind,ast::ExprKind::RangeIndex{base,..} if matches!(&base.kind,ast::ExprKind::Deref(_)))
        {
            return self.subslice_argument(expr, expected, *actual);
        }
        let s = if let Some(s) = self.slice_of(arg) {
            s
        } else if let ast::ExprKind::Borrow {
            mutable: actual,
            expr,
        } = &arg.kind
            && *actual == mutable
            && matches!(expr.kind, ast::ExprKind::RangeIndex { .. })
        {
            self.capture_range(mutable, expr, None, span)?
        } else {
            return Err(error(
                span,
                if mutable {
                    "exclusive slice argument requires an explicit mutable range borrow, exclusive lexical slice, or exact slice reference parameter"
                } else {
                    "shared slice argument requires an explicit shared range borrow, shared lexical slice, or exact slice reference parameter"
                },
            ));
        };
        if s.exclusive != mutable {
            return Err(error(
                span,
                if mutable {
                    "shared lexical slice cannot be passed as an exclusive slice"
                } else {
                    "exclusive lexical slice cannot be passed as a shared slice"
                },
            ));
        }
        let (actual, n) = self.slice_element(s)?;
        needs(&actual, elem, span)?;
        if n > 256 {
            return Err(error(
                span,
                if mutable {
                    "exclusive slice argument backing array length exceeds 256"
                } else {
                    "shared slice argument backing array length exceeds 256"
                },
            ));
        }
        let len = self.local(s.len);
        // Existing lexical slices may be longer than the current proof ABI
        // profile, but entering the slice ABI requires proving the cap.
        self.check(
            CheckKind::Bounds,
            binary(
                BinOp::Le,
                len.clone(),
                int(MAX_SHARED_SLICE_LEN as i128, Ty::U64),
                Ty::Bool,
            ),
            span,
        )?;
        self.reserve_reference(s.target, mutable, span)?;
        Ok(Expr {
            ty: expected.clone(),
            kind: ExprKind::BorrowSlice {
                local: s.target,
                start: Box::new(self.local(s.start)),
                len: Box::new(len),
            },
        })
    }

    pub(super) fn slice_param_read(
        &mut self,
        base: Expr,
        index: &ast::Expr,
        span: Span,
        mode: Mode,
    ) -> R<Expr> {
        let Ty::Slice(t) = &base.ty else {
            unreachable!("checked slice base")
        };
        let t = (**t).clone();
        let index = self.expr(index, Some(&Ty::U64), mode)?;
        if mode == Mode::Runtime {
            self.slice_param_bounds(&base, &index, span)?;
        }
        let value = Expr {
            ty: t,
            kind: ExprKind::Index(Box::new(base), Box::new(index)),
        };
        Ok(if mode == Mode::Runtime {
            self.materialize(value)
        } else {
            value
        })
    }
    fn slice_param_bounds(&mut self, base: &Expr, index: &Expr, span: Span) -> R<()> {
        // The private ABI's logical length is the only relative bound,
        // never the physical backing array extent.
        let len = Expr {
            ty: Ty::U64,
            kind: ExprKind::Len(Box::new(base.clone())),
        };
        self.check(
            CheckKind::Bounds,
            binary(BinOp::Lt, index.clone(), len, Ty::Bool),
            span,
        )
    }

    pub(super) fn write_slice_param_index(
        &mut self,
        id: LocalId,
        index: &ast::Expr,
        value: &ast::Expr,
        span: Span,
    ) -> R<()> {
        let (elem, mutable) = self.f.locals[id]
            .ty
            .borrowed_slice()
            .expect("checked slice parameter");
        if !mutable {
            return Err(error(span, "cannot write through a shared slice parameter"));
        }
        self.transient_access(id, true, span)?;
        let elem = elem.clone();
        let base = Expr {
            ty: Ty::Slice(Box::new(elem.clone())),
            kind: ExprKind::Deref(Box::new(self.local(id))),
        };
        // Complete the RHS before any effectful index expression. The
        // indexed store then targets the current referent, whose length
        // and origin cannot be changed through the reference binding.
        let value = self.expr(value, Some(&elem), Mode::Runtime)?;
        let value = self.snapshot_value(value);
        let index = self.expr(index, Some(&Ty::U64), Mode::Runtime)?;
        self.slice_param_bounds(&base, &index, span)?;
        self.emit(Statement::Assign {
            place: Place::DerefIndex { local: id, index },
            value,
        });
        Ok(())
    }
    fn checked_slice_offset(
        &mut self,
        s: Slice,
        index: &ast::Expr,
        span: Span,
        n: usize,
    ) -> R<Expr> {
        let i = self.expr(index, Some(&Ty::U64), Mode::Runtime)?;
        // The dynamic view bound is independently checked even when an
        // index would still fall inside the owner array.
        let predicate = binary(BinOp::Lt, i.clone(), self.local(s.len), Ty::Bool);
        self.check(CheckKind::Bounds, predicate, span)?;
        let offset = self.checked_arith(
            binary(BinOp::Add, self.local(s.start), i, Ty::U64),
            Mode::Runtime,
            span,
        )?;
        self.bounds(&offset, n, span)?;
        Ok(offset)
    }
    pub(super) fn slice_read(
        &mut self,
        s: Slice,
        index: &ast::Expr,
        span: Span,
        mode: Mode,
    ) -> R<Expr> {
        self.slice_access(s, false, span)?;
        let (t, n) = self.slice_element(s)?;
        let base = self.local(s.target);
        if mode == Mode::Runtime {
            let offset = self.checked_slice_offset(s, index, span, n)?;
            Ok(self.materialize(Expr {
                ty: t,
                kind: ExprKind::Index(Box::new(base), Box::new(offset)),
            }))
        } else {
            // The proof and reference semantic layers enforce view
            // definedness (including slice extent), not array bounds alone.
            let i = self.expr(index, Some(&Ty::U64), mode)?;
            Ok(Expr {
                ty: t,
                kind: ExprKind::SliceIndex {
                    base: Box::new(base),
                    start: Box::new(self.local(s.start)),
                    len: Box::new(self.local(s.len)),
                    index: Box::new(i),
                },
            })
        }
    }
    pub(super) fn slice_write(
        &mut self,
        s: Slice,
        index: &ast::Expr,
        value: &ast::Expr,
        span: Span,
    ) -> R<()> {
        if !s.exclusive {
            return Err(error(span, "cannot write through a shared slice"));
        }
        self.slice_access(s, true, span)?;
        let (t, n) = self.slice_element(s)?;
        // Assignment follows ordinary indexing semantics: RHS first.
        let value = self.expr(value, Some(&t), Mode::Runtime)?;
        let value = self.snapshot_value(value);
        let offset = self.checked_slice_offset(s, index, span, n)?;
        self.emit(Statement::Assign {
            place: Place::Index {
                local: s.target,
                index: offset,
            },
            value,
        });
        Ok(())
    }
}

use super::*;
use ast::ExprKind as A;

impl Builder<'_> {
    // Numeric literals are context sensitive but never silently converted.
    // Infer a type from a nonliteral peer without evaluating or generating MIR.
    fn hint(&self, x: &ast::Expr) -> Option<Ty> {
        match &x.kind {
            A::Int(_) => None,
            A::ConstValue { ty, .. } => calls::scalar(ty),
            A::Var(n) => self.lookup(n).map(|id| self.f.locals[id].ty.clone()),
            A::Deref(e) => self.deref_hint(e),
            A::Result => Some(if self.exclusive_owned_target.is_some() {
                Ty::Unit
            } else {
                self.f.ret.clone()
            }),
            A::Record { name, .. } | A::EnumVariant { name, .. } => {
                self.nominals.get(name).cloned()
            }
            A::Field(base, name) => {
                records::record_field(&self.hint(base)?, name).map(|(_, ty)| ty.clone())
            }
            A::Cast { target, .. } => calls::scalar(target).filter(Ty::is_integer),
            A::Call(name, _) => {
                if let Some((n, _)) = name.split_once("::") {
                    self.nominals.get(n).cloned()
                } else {
                    self.declarations
                        .get(name.as_str())
                        .and_then(|f| calls::result_type(&f.ret, self.nominals))
                }
            }
            A::IsVariant { .. } => Some(Ty::Bool),
            A::Payload {
                enum_name,
                variant,
                index,
                ..
            } => match self.nominals.get(enum_name)? {
                Ty::Sum { variants, .. } => variants
                    .iter()
                    .find(|(n, _)| n == variant)?
                    .1
                    .get(*index)
                    .cloned(),
                _ => None,
            },
            A::Old(x) | A::Unary(UnOp::Neg | UnOp::BitNot, x) => self.hint(x),
            A::Binary(
                BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Rem
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor,
                a,
                b,
            ) => self.hint(a).or_else(|| self.hint(b)),
            // A shift count's fixed u64 type does not determine the type of
            // an unsuffixed left operand or its result.
            A::Binary(BinOp::Shl | BinOp::Shr, a, _) => self.hint(a),
            A::Binary(..) | A::Bool(_) | A::Quantifier { .. } | A::Unary(UnOp::Not, _) => {
                Some(Ty::Bool)
            }
            A::Len(_) => Some(Ty::U64),
            A::Index(x, _) => {
                if let Some(s) = self.slice_of(x) {
                    self.slice_element(s).map(|(t, _)| t).ok()
                } else {
                    match self.hint(x)? {
                        Ty::Array(t, _) | Ty::Slice(t) => Some(*t),
                        _ => None,
                    }
                }
            }
            A::Array(xs) => Some(Ty::Array(
                Box::new(xs.iter().find_map(|x| self.hint(x))?),
                xs.len(),
            )),
            _ => None,
        }
    }

    fn literal(&self, n: i128, expected: Option<&Ty>, span: Span) -> R<Expr> {
        let t = expected.unwrap_or(&Ty::I64);
        let fits = t
            .integer_bounds()
            .is_some_and(|(lo, hi)| (lo..=hi).contains(&n));
        if !fits {
            return Err(error(
                span,
                format!("integer literal {n} cannot be represented as {t:?}"),
            ));
        }
        Ok(int(n, t.clone()))
    }
    pub(super) fn materialize(&mut self, value: Expr) -> Expr {
        let id = self.reserve(
            format!("$tmp{}", self.f.locals.len()),
            value.ty.clone(),
            false,
        );
        self.emit(Statement::Assign {
            place: Place::Local(id),
            value,
        });
        self.local(id)
    }
    /// Complete a by-value evaluation before lowering the next source
    /// expression, which may call a helper with exclusive reference effects.
    /// Constants and immutable value locals already represent stable values;
    /// everything else is snapshotted without deferring any reads.
    pub(super) fn snapshot_value(&mut self, value: Expr) -> Expr {
        match &value.kind {
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Unit | ExprKind::EnumVariant(_) => {
                value
            }
            ExprKind::Local(id) if !self.f.locals[*id].mutable => value,
            _ => self.materialize(value),
        }
    }
    pub(super) fn checked_arith(&mut self, value: Expr, mode: Mode, span: Span) -> R<Expr> {
        if mode == Mode::Runtime {
            let predicate = Expr {
                ty: Ty::Bool,
                kind: ExprKind::Fits {
                    ty: value.ty.clone(),
                    value: Box::new(value.clone()),
                },
            };
            self.check(CheckKind::Overflow, predicate, span)?;
            Ok(self.materialize(value))
        } else {
            Ok(value)
        }
    }
    fn short_circuit(&mut self, op: BinOp, a: &ast::Expr, b: &ast::Expr) -> R<Expr> {
        let left = self.expr(a, Some(&Ty::Bool), Mode::Runtime)?;
        let rhs = self.block();
        let skip = self.block();
        let join = self.block();
        let id = self.reserve(format!("$bool{}", self.f.locals.len()), Ty::Bool, true);
        let (then_block, else_block) = if op == BinOp::And {
            (rhs, skip)
        } else {
            (skip, rhs)
        };
        self.finish(Terminator::Branch {
            condition: left,
            then_block,
            else_block,
        });
        self.current = Some(skip);
        self.emit(Statement::Assign {
            place: Place::Local(id),
            value: boolean(op == BinOp::Or),
        });
        self.finish(Terminator::Goto(join));
        self.current = Some(rhs);
        let right = self.expr(b, Some(&Ty::Bool), Mode::Runtime)?;
        self.emit(Statement::Assign {
            place: Place::Local(id),
            value: right,
        });
        self.finish(Terminator::Goto(join));
        self.current = Some(join);
        Ok(self.local(id))
    }
    pub(super) fn expr(&mut self, x: &ast::Expr, expected: Option<&Ty>, mode: Mode) -> R<Expr> {
        let span = x.span;
        let v = match &x.kind {
            A::Int(n) => self.literal(*n, expected, span)?,
            A::Bool(b) => boolean(*b),
            A::ConstValue { ty, value } => {
                constants::validated(ty, *value, span)?;
                let t = calls::scalar(ty).expect("validated constant type");
                match value {
                    ast::ConstScalar::Int(n) => int(*n, t),
                    ast::ConstScalar::Bool(b) => boolean(*b),
                }
            }
            A::Var(n) => {
                let id = self.lookup_at(n, span)?;
                if matches!(self.f.locals[id].ty, Ty::Ref { .. }) {
                    return Err(error(
                        span,
                        "reference parameters are not first-class; dereference or forward to a matching helper parameter",
                    ));
                }
                self.direct_access(id, false, span)?;
                self.local(id)
            }
            A::Deref(e) => self.read_deref(e, mode)?,
            A::Result if mode == Mode::Ensures && self.exclusive_owned_target.is_some() => unit(),
            A::Result if mode == Mode::Ensures => Expr {
                ty: self.f.ret.clone(),
                kind: ExprKind::Result,
            },
            A::Result => return Err(error(span, "result is only valid in a postcondition")),
            A::Old(inner) => {
                if mode != Mode::Ensures {
                    return Err(error(span, "old is only valid in a postcondition"));
                }
                if let A::Deref(r) = &inner.kind {
                    self.old_reference_deref(r, span)?
                } else {
                    let A::Var(name) = &inner.kind else {
                        return Err(error(span, "old expects a function parameter name"));
                    };
                    let id = self.lookup_at(name, inner.span)?;
                    if matches!(self.f.locals[id].ty, Ty::Ref { .. }) {
                        return Err(error(span, "old of a reference must use old(*r)"));
                    }
                    if !self.f.params.contains(&id) {
                        return Err(error(
                            inner.span,
                            "old expects a function parameter, not a local binder",
                        ));
                    }
                    Expr {
                        ty: self.f.locals[id].ty.clone(),
                        kind: ExprKind::Old(id),
                    }
                }
            }
            A::Unary(UnOp::Not, x) => {
                unary(UnOp::Not, self.expr(x, Some(&Ty::Bool), mode)?, Ty::Bool)
            }
            A::Unary(UnOp::BitNot, x) => {
                let t = expected
                    .cloned()
                    .or_else(|| self.hint(x))
                    .unwrap_or(Ty::I64);
                if !t.is_integer() {
                    return Err(error(
                        span,
                        format!("bitwise complement requires a fixed-width integer, not {t:?}"),
                    ));
                }
                let operand = self.expr(x, Some(&t), mode)?;
                let value = unary(UnOp::BitNot, operand, t);
                // Bitwise complement is a finite-word operation, not
                // checked mathematical subtraction. Specs retain the term
                // for the proof engine's separate representability guard.
                if mode == Mode::Runtime {
                    self.materialize(value)
                } else {
                    value
                }
            }
            A::Unary(UnOp::Neg, x) => {
                // A minimum signed literal can fit the target type even
                // though its positive magnitude cannot. No widening or
                // unsigned negation is implicit.
                let t = expected
                    .cloned()
                    .or_else(|| self.hint(x))
                    .unwrap_or(Ty::I64);
                if !t.is_signed_integer() {
                    return Err(error(
                        span,
                        format!("negation requires a signed integer, not {t:?}"),
                    ));
                }
                if let A::Int(n @ 0..) = x.kind {
                    self.literal(-n, Some(&t), span)?
                } else {
                    let e = self.expr(x, Some(&t), mode)?;
                    self.checked_arith(unary(UnOp::Neg, e, t), mode, span)?
                }
            }
            A::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
                if mode == Mode::Runtime {
                    self.short_circuit(*op, a, b)?
                } else {
                    let a = self.expr(a, Some(&Ty::Bool), mode)?;
                    let b = self.expr(b, Some(&Ty::Bool), mode)?;
                    binary(*op, a, b, Ty::Bool)
                }
            }
            A::Binary(
                op @ (BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr),
                a,
                b,
            ) => {
                let shift = matches!(op, BinOp::Shl | BinOp::Shr);
                let operand = expected
                    .cloned()
                    .or_else(|| self.hint(a))
                    .or_else(|| if shift { None } else { self.hint(b) })
                    .unwrap_or(Ty::I64);
                let Some(width) = operand.integer_width() else {
                    return Err(error(
                        span,
                        format!(
                            "bitwise or shift operation requires a fixed-width integer, not {operand:?}"
                        ),
                    ));
                };
                let left = self.expr(a, Some(&operand), mode)?;
                let left = if mode == Mode::Runtime {
                    self.snapshot_value(left)
                } else {
                    left
                };
                let right_ty = if shift { &Ty::U64 } else { &operand };
                let right = self.expr(b, Some(right_ty), mode)?;
                if shift && mode == Mode::Runtime {
                    // A well-typed executable u64 count is nonnegative.
                    // Check the *declared* word width before any backend
                    // instruction can mask the count. No arithmetic Fits
                    // check applies to this explicitly truncating operation.
                    let predicate = binary(
                        BinOp::Lt,
                        right.clone(),
                        int(i128::from(width), Ty::U64),
                        Ty::Bool,
                    );
                    self.check(CheckKind::Shift, predicate, span)?;
                }
                let value = binary(*op, left, right, operand);
                if mode == Mode::Runtime {
                    self.materialize(value)
                } else {
                    value
                }
            }
            A::Binary(op, a, b) => {
                let arithmetic = matches!(
                    op,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
                );
                let operand = if arithmetic { expected.cloned() } else { None }
                    .or_else(|| self.hint(a))
                    .or_else(|| self.hint(b))
                    .unwrap_or(Ty::I64);
                let ghost_equality = mode != Mode::Runtime
                    && matches!(op, BinOp::Eq | BinOp::Ne)
                    && operand.proof_value_equality();
                if !(ghost_equality
                    || numeric(&operand)
                    || (matches!(operand, Ty::Bool | Ty::Enum { .. })
                        || operand
                            .sum_layout()
                            .is_some_and(|layout| layout.scalar_only))
                        && matches!(op, BinOp::Eq | BinOp::Ne))
                {
                    return Err(error(
                        span,
                        format!("{op:?} cannot compare or compute values of type {operand:?}"),
                    ));
                }
                let l = self.expr(a, Some(&operand), mode)?;
                let l = if mode == Mode::Runtime {
                    self.snapshot_value(l)
                } else {
                    l
                };
                let r = self.expr(b, Some(&operand), mode)?;
                if ghost_equality {
                    let equality = Expr {
                        ty: Ty::Bool,
                        kind: ExprKind::ValueEq(Box::new(l), Box::new(r)),
                    };
                    if *op == BinOp::Ne {
                        unary(UnOp::Not, equality, Ty::Bool)
                    } else {
                        equality
                    }
                } else if !arithmetic {
                    binary(*op, l, r, Ty::Bool)
                } else if matches!(op, BinOp::Div | BinOp::Rem) {
                    if mode != Mode::Runtime {
                        return Err(error(
                            span,
                            "division and remainder in specifications are not supported (definedness obligation required)",
                        ));
                    }
                    let nonzero = binary(BinOp::Ne, r.clone(), int(0, operand.clone()), Ty::Bool);
                    let valid = if operand.is_signed_integer() {
                        let min = binary(
                            BinOp::Eq,
                            l.clone(),
                            int(
                                operand.integer_bounds().expect("signed integer bounds").0,
                                operand.clone(),
                            ),
                            Ty::Bool,
                        );
                        let neg_one =
                            binary(BinOp::Eq, r.clone(), int(-1, operand.clone()), Ty::Bool);
                        let safe = unary(
                            UnOp::Not,
                            binary(BinOp::And, min, neg_one, Ty::Bool),
                            Ty::Bool,
                        );
                        binary(BinOp::And, nonzero, safe, Ty::Bool)
                    } else {
                        nonzero
                    };
                    self.check(CheckKind::Division, valid, span)?;
                    self.materialize(binary(*op, l, r, operand))
                } else {
                    self.checked_arith(binary(*op, l, r, operand), mode, span)?
                }
            }
            A::Array(xs) => {
                let elem = match expected {
                    Some(Ty::Array(t, n)) if *n == xs.len() => Some((**t).clone()),
                    Some(t) => {
                        return Err(error(
                            span,
                            format!("array literal of length {} does not match {t:?}", xs.len()),
                        ));
                    }
                    None => xs.iter().find_map(|e| self.hint(e)),
                };
                if xs.is_empty() && elem.is_none() {
                    return Err(error(span, "empty array requires an explicit element type"));
                }
                if let Some(t) = &elem {
                    checked_array_type(t.clone(), xs.len(), span)?;
                }
                let mut out = Vec::with_capacity(xs.len());
                let mut t = elem;
                for x in xs {
                    let v = self.expr(x, t.as_ref(), mode)?;
                    if t.is_none() {
                        checked_array_type(v.ty.clone(), xs.len(), span)?;
                    }
                    t = Some(v.ty.clone());
                    // Complete each element's value before the next element
                    // can call a mutating helper; specs remain pure.
                    let v = if mode == Mode::Runtime {
                        self.snapshot_value(v)
                    } else {
                        v
                    };
                    out.push(v);
                }
                Expr {
                    ty: checked_array_type(t.expect("known array element type"), xs.len(), span)?,
                    kind: ExprKind::Array(out),
                }
            }
            A::RangeIndex { .. } => {
                return Err(error(
                    span,
                    "array range is only allowed in a lexical slice borrow declaration",
                ));
            }
            A::Index(arr, idx) => {
                if let Some(slice) = self.slice_of(arr) {
                    self.slice_read(slice, idx, span, mode)?
                } else if let Some(base) = self.slice_param_base(arr, mode)? {
                    self.slice_param_read(base, idx, span, mode)?
                } else {
                    // A direct array literal receives the expected element type
                    // from the indexing context, but an existing array value is
                    // never converted to a different element width.
                    let array_hint = match (&arr.kind, expected) {
                        (A::Array(xs), Some(t)) => Some(Ty::Array(Box::new(t.clone()), xs.len())),
                        _ => None,
                    };
                    let a = match self.direct_field_base(arr, mode)? {
                        Some(place) => place,
                        None => self.expr(arr, array_hint.as_ref(), mode)?,
                    };
                    let Ty::Array(elem, n) = &a.ty else {
                        return Err(error(arr.span, "indexing requires a fixed-size array"));
                    };
                    let i = self.expr(idx, None, mode)?;
                    if !index_type(&i.ty) {
                        return Err(error(idx.span, "array index must be i64 or u64"));
                    }
                    if mode == Mode::Runtime {
                        self.bounds(&i, *n, span)?;
                    }
                    let v = Expr {
                        ty: (**elem).clone(),
                        kind: ExprKind::Index(Box::new(a), Box::new(i)),
                    };
                    if mode == Mode::Runtime {
                        self.materialize(v)
                    } else {
                        v
                    }
                }
            }
            A::Len(a) => {
                if let Some(slice) = self.slice_of(a) {
                    self.slice_access(slice, false, span)?;
                    self.local(slice.len)
                } else if let Some(base) = self.slice_param_base(a, mode)? {
                    Expr {
                        ty: Ty::U64,
                        kind: ExprKind::Len(Box::new(base)),
                    }
                } else {
                    let a = match self.direct_field_base(a, mode)? {
                        Some(place) => place,
                        None => self.expr(a, None, mode)?,
                    };
                    if !matches!(a.ty, Ty::Array(..)) {
                        return Err(error(span, "len requires a fixed-size array"));
                    }
                    Expr {
                        ty: Ty::U64,
                        kind: ExprKind::Len(Box::new(a)),
                    }
                }
            }
            A::Quantifier {
                universal,
                name,
                ty: t,
                lower,
                upper,
                body,
            } => {
                if mode == Mode::Runtime {
                    return Err(error(
                        span,
                        "quantifiers are specification expressions, not executable loops",
                    ));
                }
                let t = ty(t, span, self.nominals)?;
                if !numeric(&t) {
                    return Err(error(span, "bounded quantifier binder must be i64 or u64"));
                }
                let lo = self.expr(lower, Some(&t), mode)?;
                let hi = self.expr(upper, Some(&t), mode)?;
                self.scopes.push(BTreeMap::new());
                let id = self.declare(name, t, false, span)?;
                let pred = self.expr(body, Some(&Ty::Bool), mode)?;
                self.scopes.pop();
                Expr {
                    ty: Ty::Bool,
                    kind: ExprKind::Quantifier {
                        universal: *universal,
                        local: id,
                        lower: Box::new(lo),
                        upper: Box::new(hi),
                        body: Box::new(pred),
                    },
                }
            }
            A::Cast { target, operand } => {
                let t = ty(target, span, self.nominals)?;
                if !t.is_integer() {
                    return Err(error(span, "cast target must be an integer"));
                }
                // The target does not supply an expected source width.
                // Thus cast::<u8>(255) starts from an i64 literal.
                let source = self.expr(operand, None, mode)?;
                if !source.ty.is_integer() {
                    return Err(error(operand.span, "cast operand must be an integer"));
                }
                if mode == Mode::Runtime {
                    self.check(
                        CheckKind::Overflow,
                        Expr {
                            ty: Ty::Bool,
                            kind: ExprKind::Fits {
                                ty: t.clone(),
                                value: Box::new(source.clone()),
                            },
                        },
                        span,
                    )?;
                    self.materialize(Expr {
                        ty: t,
                        kind: ExprKind::Cast(Box::new(source)),
                    })
                } else {
                    // Partial mathematical cast. The proof consumer must
                    // establish target representability before using it.
                    Expr {
                        ty: t,
                        kind: ExprKind::Cast(Box::new(source)),
                    }
                }
            }
            A::EnumVariant {
                name,
                type_args,
                variant,
            } => {
                if !type_args.is_empty() {
                    return Err(error(span, "unlowered enum type arguments"));
                }
                self.unit_variant(name, variant, span, mode)?
            }
            A::EnumConstruct { .. } => {
                return Err(error(
                    span,
                    "generic enum constructor was not monomorphized",
                ));
            }
            A::IsVariant {
                value,
                enum_name,
                type_args,
                variant,
            } => {
                if !type_args.is_empty() {
                    return Err(error(span, "unlowered enum type arguments"));
                }
                self.is_variant(value, enum_name, variant, span, mode)?
            }
            A::Payload {
                value,
                enum_name,
                type_args,
                variant,
                index,
            } => {
                if !type_args.is_empty() {
                    return Err(error(span, "unlowered enum type arguments"));
                }
                self.payload(value, enum_name, variant, *index, span, mode)?
            }
            A::Record {
                name,
                type_args,
                fields,
            } => {
                if !type_args.is_empty() {
                    return Err(error(span, "unlowered record type arguments"));
                }
                self.record(name, fields, span, mode)?
            }
            A::MethodCall { .. } | A::TraitCall { .. } => {
                return Err(error(span, "unelaborated method call"));
            }
            A::Field(base, name) => self.field(base, name, span, mode)?,
            A::Borrow { .. } => {
                return Err(error(
                    span,
                    "a borrow must initialize a lexical loan binding; references may not be stored or escape",
                ));
            }
            A::GenericCall { .. } => return Err(error(span, "generic call was not monomorphized")),
            A::Call(name, args) => {
                if let Some((enum_name, variant)) = name.split_once("::") {
                    self.sum_constructor(enum_name, variant, args, span, mode)?
                } else {
                    self.call(name, args, span, mode)?
                }
            }
        };
        if matches!(v.ty, Ty::Slice(..)) {
            return Err(error(
                span,
                "unsized slice values cannot be copied or stored; use only indexing or len",
            ));
        }
        if let Some(t) = expected {
            needs(&v.ty, t, span)?;
        }
        Ok(v)
    }
}

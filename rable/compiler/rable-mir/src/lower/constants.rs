//! Deterministic scalar compile-time evaluation. This is finite checked
//! runtime arithmetic, not the unbounded arithmetic of contract terms.
use super::*;
use ast::{ConstScalar as C, ExprKind as E, Type};

const MAX_CONSTANTS: usize = 4096;
const MAX_DEPTH: usize = 128;
const MAX_NODES: usize = 200_000;

#[derive(Clone, Debug)]
pub(super) struct Value {
    pub ty: Type,
    pub value: C,
}
pub(super) type Constants = BTreeMap<String, Value>;

pub(super) fn validated(ty: &Type, value: C, span: Span) -> R<()> {
    let t = calls::scalar(ty)
        .ok_or_else(|| error(span, "typed constant must have scalar integer or bool type"))?;
    match value {
        C::Bool(_) if t == Ty::Bool => Ok(()),
        C::Int(n)
            if t.integer_bounds()
                .is_some_and(|(lo, hi)| (lo..=hi).contains(&n)) =>
        {
            Ok(())
        }
        _ => Err(error(
            span,
            format!("constant value cannot be represented as {t:?}"),
        )),
    }
}
fn valid_name(name: &str, span: Span) -> R<()> {
    let mut bytes = name.bytes();
    if name.starts_with("__rable_mono_")
        || !bytes
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        || !bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(error(
            span,
            format!("invalid or reserved constant name '{name}'"),
        ));
    }
    Ok(())
}

pub(super) fn evaluate(program: &ast::Program) -> R<Constants> {
    if program.constants.is_empty() {
        return Ok(Constants::new());
    }
    if program
        .functions
        .len()
        .saturating_add(program.structs.len())
        .saturating_add(program.enums.len())
        > MAX_NODES
    {
        return Err(error(
            Span::default(),
            "constant namespace declaration limit exceeded",
        ));
    }
    if program.constants.len() > MAX_CONSTANTS {
        return Err(error(
            Span::default(),
            "constant declaration limit exceeded",
        ));
    }
    let other_names = program
        .functions
        .iter()
        .map(|x| x.name.as_str())
        .chain(program.structs.iter().map(|x| x.name.as_str()))
        .chain(program.enums.iter().map(|x| x.name.as_str()))
        .collect::<BTreeSet<_>>();
    let mut catalog = BTreeMap::new();
    for c in &program.constants {
        valid_name(&c.name, c.span)?;
        if calls::scalar(&c.ty).is_none() {
            return Err(error(
                c.span,
                format!(
                    "constant '{}' requires a scalar integer or bool type",
                    c.name
                ),
            ));
        }
        if other_names.contains(c.name.as_str()) || catalog.insert(c.name.as_str(), c).is_some() {
            return Err(error(
                c.span,
                format!("duplicate or conflicting constant name '{}'", c.name),
            ));
        }
    }
    let mut ev = Evaluator {
        catalog,
        active: BTreeSet::new(),
        values: BTreeMap::new(),
        remaining: MAX_NODES,
    };
    // All declarations must be valid, even unused. The sorted catalog makes
    // dependency traversal and first diagnostic deterministic.
    let names = ev.catalog.keys().copied().collect::<Vec<_>>();
    for n in names {
        ev.decl(n, ev.catalog[n].span, 0)?;
    }
    Ok(ev.values)
}

struct Typed {
    ty: Type,
    value: Option<C>,
}
struct Evaluator<'a> {
    catalog: BTreeMap<&'a str, &'a ast::ConstDecl>,
    active: BTreeSet<&'a str>,
    values: Constants,
    remaining: usize,
}
impl<'a> Evaluator<'a> {
    fn visit(&mut self, depth: usize, span: Span) -> R<()> {
        if depth > MAX_DEPTH {
            return Err(error(span, "constant evaluation depth limit exceeded"));
        }
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or_else(|| error(span, "constant evaluation node limit exceeded"))?;
        Ok(())
    }
    fn decl(&mut self, name: &str, span: Span, depth: usize) -> R<Value> {
        self.visit(depth, span)?;
        if let Some(v) = self.values.get(name) {
            return Ok(v.clone());
        }
        let c = self
            .catalog
            .get(name)
            .copied()
            .ok_or_else(|| error(span, format!("unknown constant '{name}'")))?;
        if !self.active.insert(c.name.as_str()) {
            return Err(error(
                span,
                format!("constant dependency cycle involving '{name}'"),
            ));
        }
        let value = self
            .expr(&c.value, Some(&c.ty), true, depth + 1)
            .map_err(|mut e| {
                // Keep the expression span while reporting the failing declaration.
                e.message = format!("constant '{}': {}", c.name, e.message);
                e
            })?;
        let value = Value {
            ty: value.ty,
            value: value.value.expect("active constant expression"),
        };
        validated(&value.ty, value.value, c.value.span)?;
        self.active.remove(c.name.as_str());
        self.values.insert(c.name.clone(), value.clone());
        Ok(value)
    }
    fn hint(&mut self, e: &ast::Expr, depth: usize) -> R<Option<Type>> {
        self.visit(depth, e.span)?;
        Ok(match &e.kind {
            E::Int(_) => None,
            E::Bool(_) => Some(Type::Bool),
            E::Var(n) => self.catalog.get(n.as_str()).map(|x| x.ty.clone()),
            E::ConstValue { ty, value } => {
                validated(ty, *value, e.span)?;
                Some(ty.clone())
            }
            E::Cast { target, .. } => {
                integer(target, e.span)?;
                Some(target.clone())
            }
            E::Unary(UnOp::Neg | UnOp::BitNot, x) => self.hint(x, depth + 1)?,
            E::Unary(UnOp::Not, _) => Some(Type::Bool),
            E::Binary(
                BinOp::Add
                | BinOp::Sub
                | BinOp::Mul
                | BinOp::Div
                | BinOp::Rem
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor,
                l,
                r,
            ) => match self.hint(l, depth + 1)? {
                Some(t) => Some(t),
                None => self.hint(r, depth + 1)?,
            },
            E::Binary(BinOp::Shl | BinOp::Shr, l, _) => self.hint(l, depth + 1)?,
            E::Binary(..) => Some(Type::Bool),
            _ => None,
        })
    }
    fn context(
        &mut self,
        expected: Option<&Type>,
        l: &ast::Expr,
        r: Option<&ast::Expr>,
        depth: usize,
    ) -> R<Type> {
        if let Some(t) = expected {
            return Ok(t.clone());
        }
        if let Some(t) = self.hint(l, depth)? {
            return Ok(t);
        }
        if let Some(r) = r
            && let Some(t) = self.hint(r, depth)?
        {
            return Ok(t);
        }
        Ok(Type::I64)
    }
    fn expr(
        &mut self,
        e: &ast::Expr,
        expected: Option<&Type>,
        active: bool,
        depth: usize,
    ) -> R<Typed> {
        let span = e.span;
        self.visit(depth, span)?;
        let d = depth + 1;
        let output = match &e.kind {
            E::Int(n) => literal(
                expected.cloned().unwrap_or(Type::I64),
                C::Int(*n),
                active,
                span,
            )?,
            E::Bool(b) => literal(Type::Bool, C::Bool(*b), active, span)?,
            E::ConstValue { ty, value } => {
                validated(ty, *value, span)?;
                literal(ty.clone(), *value, active, span)?
            }
            E::Var(n) => {
                valid_name(n, span)?;
                // Resolve even in an inactive Boolean arm, so dead syntax
                // cannot hide an unknown/cyclic/invalid declaration.
                let v = self.decl(n, span, d)?;
                literal(v.ty, v.value, active, span)?
            }
            E::Unary(UnOp::Not, x) => {
                let x = self.expr(x, Some(&Type::Bool), active, d)?;
                Typed {
                    ty: Type::Bool,
                    value: x.value.map(|v| C::Bool(!as_bool(v))),
                }
            }
            E::Unary(op @ (UnOp::Neg | UnOp::BitNot), x) => {
                let ty = self.context(expected, x, None, d)?;
                let t = integer(&ty, span)?;
                if *op == UnOp::Neg && !t.is_signed_integer() {
                    return Err(error(span, "constant negation requires a signed integer"));
                }
                // Permit exactly the representable minimum signed literal;
                // do not first reject its positive magnitude.
                if *op == UnOp::Neg
                    && let E::Int(n @ 0..) = x.kind
                {
                    literal(ty, C::Int(-n), active, span)?
                } else {
                    let x = self.expr(x, Some(&ty), active, d)?;
                    let value = if let Some(v) = x.value {
                        let n = as_int(v);
                        let result = if *op == UnOp::Neg {
                            n.checked_neg()
                                .ok_or_else(|| error(span, "constant negation overflow"))?
                        } else {
                            word_value(!word_bits(n, &t), &t)
                        };
                        Some(checked_int(result, &ty, span)?)
                    } else {
                        None
                    };
                    Typed { ty, value }
                }
            }
            E::Binary(op @ (BinOp::And | BinOp::Or), l, r) => {
                let l = self.expr(l, Some(&Type::Bool), active, d)?;
                let skip = l.value.is_some_and(|v| {
                    if *op == BinOp::And {
                        !as_bool(v)
                    } else {
                        as_bool(v)
                    }
                });
                let r = self.expr(r, Some(&Type::Bool), active && !skip, d)?;
                let value = if !active {
                    None
                } else if skip {
                    l.value
                } else {
                    r.value
                };
                Typed {
                    ty: Type::Bool,
                    value,
                }
            }
            E::Binary(op, l, r) => {
                let shift = matches!(op, BinOp::Shl | BinOp::Shr);
                let comparison = matches!(
                    op,
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                );
                let ty = self.context(
                    if comparison { None } else { expected },
                    l,
                    if shift { None } else { Some(r) },
                    d,
                )?;
                let t = calls::scalar(&ty)
                    .ok_or_else(|| error(span, "constant operator requires scalar operands"))?;
                if !t.is_integer() && !(t == Ty::Bool && matches!(op, BinOp::Eq | BinOp::Ne)) {
                    return Err(error(
                        span,
                        "constant operator requires exact integer operands",
                    ));
                }
                let left = self.expr(l, Some(&ty), active, d)?;
                let right = self.expr(r, Some(if shift { &Type::U64 } else { &ty }), active, d)?;
                let value = match (left.value, right.value) {
                    (Some(a), Some(b)) => Some(binary_value(*op, a, b, &ty, &t, span)?),
                    (None, None) => None,
                    _ => unreachable!("both ordinary operands share active state"),
                };
                Typed {
                    ty: if comparison { Type::Bool } else { ty },
                    value,
                }
            }
            E::Cast { target, operand } => {
                integer(target, span)?;
                let x = self.expr(operand, None, active, d)?;
                integer(&x.ty, operand.span)?;
                let value = x
                    .value
                    .map(|v| checked_int(as_int(v), target, span))
                    .transpose()?;
                Typed {
                    ty: target.clone(),
                    value,
                }
            }
            _ => {
                return Err(error(
                    span,
                    "unsupported expression in scalar constant initializer",
                ));
            }
        };
        if let Some(expected) = expected
            && output.ty != *expected
        {
            return Err(error(
                span,
                format!(
                    "constant expression expected {:?}, found {:?}",
                    calls::scalar(expected).unwrap_or(Ty::Unit),
                    calls::scalar(&output.ty).unwrap_or(Ty::Unit)
                ),
            ));
        }
        Ok(output)
    }
}
fn integer(ty: &Type, span: Span) -> R<Ty> {
    calls::scalar(ty).filter(Ty::is_integer).ok_or_else(|| {
        error(
            span,
            "constant operation requires a fixed-width integer type",
        )
    })
}
fn literal(ty: Type, value: C, active: bool, span: Span) -> R<Typed> {
    validated(&ty, value, span)?;
    Ok(Typed {
        ty,
        value: active.then_some(value),
    })
}
fn checked_int(n: i128, ty: &Type, span: Span) -> R<C> {
    let value = C::Int(n);
    validated(ty, value, span).map_err(|_| {
        error(
            span,
            format!(
                "constant arithmetic or cast overflow: value is not representable as {:?}",
                calls::scalar(ty).unwrap_or(Ty::Unit)
            ),
        )
    })?;
    Ok(value)
}
fn as_bool(v: C) -> bool {
    let C::Bool(b) = v else {
        unreachable!("typed Boolean")
    };
    b
}
fn as_int(v: C) -> i128 {
    let C::Int(n) = v else {
        unreachable!("typed integer")
    };
    n
}
fn word_mask(t: &Ty) -> u128 {
    (1u128 << t.integer_width().expect("typed integer")) - 1
}
fn word_bits(n: i128, t: &Ty) -> u128 {
    (n as u128) & word_mask(t)
}
fn word_value(bits: u128, t: &Ty) -> i128 {
    let bits = bits & word_mask(t);
    let width = t.integer_width().expect("typed integer");
    if t.is_signed_integer() && bits & (1u128 << (width - 1)) != 0 {
        bits as i128 - (1i128 << width)
    } else {
        bits as i128
    }
}
fn binary_value(op: BinOp, a: C, b: C, ty: &Type, t: &Ty, span: Span) -> R<C> {
    if *t == Ty::Bool {
        return Ok(C::Bool(if op == BinOp::Eq {
            as_bool(a) == as_bool(b)
        } else {
            as_bool(a) != as_bool(b)
        }));
    }
    let l = as_int(a);
    let r = as_int(b);
    let n = match op {
        BinOp::Eq => return Ok(C::Bool(l == r)),
        BinOp::Ne => return Ok(C::Bool(l != r)),
        BinOp::Lt => return Ok(C::Bool(l < r)),
        BinOp::Le => return Ok(C::Bool(l <= r)),
        BinOp::Gt => return Ok(C::Bool(l > r)),
        BinOp::Ge => return Ok(C::Bool(l >= r)),
        BinOp::Add => l.checked_add(r),
        BinOp::Sub => l.checked_sub(r),
        BinOp::Mul => l.checked_mul(r),
        BinOp::Div | BinOp::Rem => {
            if r == 0 {
                return Err(error(span, "constant division or remainder by zero"));
            }
            if t.is_signed_integer() && r == -1 && t.integer_bounds().is_some_and(|(lo, _)| l == lo)
            {
                return Err(error(
                    span,
                    "constant signed minimum / -1 division or remainder overflow",
                ));
            }
            if op == BinOp::Div {
                l.checked_div(r)
            } else {
                l.checked_rem(r)
            }
        }
        BinOp::BitAnd => Some(word_value(word_bits(l, t) & word_bits(r, t), t)),
        BinOp::BitOr => Some(word_value(word_bits(l, t) | word_bits(r, t), t)),
        BinOp::BitXor => Some(word_value(word_bits(l, t) ^ word_bits(r, t), t)),
        BinOp::Shl | BinOp::Shr => {
            let width = t.integer_width().expect("typed integer");
            let count = u32::try_from(r)
                .ok()
                .filter(|n| *n < width)
                .ok_or_else(|| {
                    error(
                        span,
                        format!("constant shift count must be below declared width {width}"),
                    )
                })?;
            Some(if op == BinOp::Shl {
                word_value(word_bits(l, t) << count, t)
            } else if t.is_signed_integer() {
                l >> count
            } else {
                word_value(word_bits(l, t) >> count, t)
            })
        }
        BinOp::And | BinOp::Or => unreachable!("short circuit handled separately"),
    }
    .ok_or_else(|| error(span, "constant arithmetic overflow"))?;
    checked_int(n, ty, span)
}

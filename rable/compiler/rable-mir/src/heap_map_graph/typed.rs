//! Private typed source projection, intentionally distinct from the existing
//! heap-map Graph accepted by the u64 proof/emitter. Reuses the same parsed
//! source envelope, lexical owner tracker, operation/site and return storage.
use super::{
    Field, HeapMapTier, Lower, MAX_RETURN_VALUES, Operation, OwnerId, ProjectionError, ResultKind,
    ReturnValue, Site, parse_closed_main, reject,
};
use crate::typed_map_scalar::{CollectionType, Scalar, ScalarKind};
use rable_syntax::{BinOp, Expr, ExprKind, Span, StmtKind, Type, UnOp};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypedResultKind {
    Reserve,
    Put(ScalarKind),
    Lookup(ScalarKind),
}

impl TypedResultKind {
    fn raw(self) -> ResultKind {
        match self {
            Self::Reserve => ResultKind::Reserve,
            Self::Put(_) => ResultKind::Put,
            Self::Lookup(_) => ResultKind::Lookup,
        }
    }

    /// The status never gains the payload's type. A reserve has no payload.
    pub fn field_kind(self, field: Field) -> Option<ScalarKind> {
        match (self, field) {
            (_, Field::Status) => Some(ScalarKind::U64),
            (Self::Put(value) | Self::Lookup(value), Field::Value) => Some(value),
            (Self::Reserve, Field::Value) => None,
        }
    }
}

/// Sealed source-bound graph. Canonical words alone are not typed evidence:
/// owner/result/return type catalogs always travel with the graph. There is
/// deliberately no conversion to the legacy Graph or native admission API.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TypedGraph {
    source: String,
    sites: Vec<Site>,
    owner_types: Vec<CollectionType>,
    result_types: Vec<TypedResultKind>,
    return_kind: ScalarKind,
    return_value: ReturnValue,
    allowed_returns: Vec<u64>,
    positive_reserve_sites: usize,
}

impl TypedGraph {
    pub fn tier(&self) -> HeapMapTier {
        HeapMapTier::Slots8
    }
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn sites(&self) -> &[Site] {
        &self.sites
    }
    pub fn owner_types(&self) -> &[CollectionType] {
        &self.owner_types
    }
    pub fn result_types(&self) -> &[TypedResultKind] {
        &self.result_types
    }
    pub fn return_kind(&self) -> ScalarKind {
        self.return_kind
    }
    pub fn return_value(&self) -> ReturnValue {
        self.return_value
    }
    /// Exact canonical typed words, not Linux process exit values.
    pub fn allowed_returns(&self) -> &[u64] {
        &self.allowed_returns
    }
    pub fn positive_reserve_sites(&self) -> usize {
        self.positive_reserve_sites
    }
}

pub(super) fn map_type(ty: &Type) -> Option<CollectionType> {
    let Type::Named(name, args) = ty else {
        return None;
    };
    let [key, value] = args.as_slice() else {
        return None;
    };
    if name != "HashMap" {
        return None;
    }
    Some(CollectionType::Map {
        key: ScalarKind::from_syntax(key).ok()?,
        value: ScalarKind::from_syntax(value).ok()?,
    })
}

pub(super) fn result_type(ty: &Type) -> Option<TypedResultKind> {
    let Type::Named(name, args) = ty else {
        return None;
    };
    match (name.as_str(), args.as_slice()) {
        ("MapReserveResult", []) => Some(TypedResultKind::Reserve),
        ("MapPutResult", [value]) => {
            Some(TypedResultKind::Put(ScalarKind::from_syntax(value).ok()?))
        }
        ("MapLookupResult", [value]) => Some(TypedResultKind::Lookup(
            ScalarKind::from_syntax(value).ok()?,
        )),
        _ => None,
    }
}

/// Typed source integer operands require explicit literal casts. Reject
/// truncation, double casts, dynamic expressions, negative unsigned values,
/// implicit coercion, and alternate signed bit representations.
pub(super) fn literal(expr: &Expr, kind: ScalarKind) -> Result<u64, ProjectionError> {
    let scalar = match (&expr.kind, kind) {
        (ExprKind::Bool(value), ScalarKind::Bool) => Some(Scalar::Bool(*value)),
        (ExprKind::Cast { target, operand }, _) if ScalarKind::from_syntax(target) == Ok(kind) => {
            let n = match &operand.kind {
                ExprKind::Int(n) => Some(*n),
                ExprKind::Unary(UnOp::Neg, inner) => match inner.kind {
                    ExprKind::Int(n) if n >= 0 => n.checked_neg(),
                    _ => None,
                },
                _ => None,
            };
            n.and_then(|n| match kind {
                ScalarKind::U8 => u8::try_from(n).ok().map(Scalar::U8),
                ScalarKind::I16 => i16::try_from(n).ok().map(Scalar::I16),
                ScalarKind::U64 => u64::try_from(n).ok().map(Scalar::U64),
                ScalarKind::Bool => None,
            })
        }
        _ => None,
    };
    scalar
        .and_then(|v| kind.encode(v).ok())
        .ok_or(ProjectionError::Unsupported {
            span: expr.span,
            reason: "expected exact in-range typed scalar literal",
        })
}

pub(super) fn contract(
    expr: &Expr,
    kind: ScalarKind,
    values: &mut BTreeSet<u64>,
) -> Result<(), ProjectionError> {
    match &expr.kind {
        ExprKind::Binary(BinOp::Or, a, b) => {
            contract(a, kind, values)?;
            contract(b, kind, values)?;
        }
        ExprKind::Binary(BinOp::Eq, a, b) => {
            let word = if matches!(a.kind, ExprKind::Result) {
                literal(b, kind)?
            } else if matches!(b.kind, ExprKind::Result) {
                literal(a, kind)?
            } else {
                return reject(expr.span, "expected exact typed result equality");
            };
            values.insert(word);
            if values.len() > MAX_RETURN_VALUES {
                return Err(ProjectionError::Bounds);
            }
        }
        _ => {
            return reject(
                expr.span,
                "expected finite disjunction of typed return equalities",
            );
        }
    }
    Ok(())
}

#[derive(Default)]
pub(super) struct TypedLower {
    pub(super) raw: Lower,
    pub(super) owners: Vec<CollectionType>,
    results: Vec<TypedResultKind>,
}
impl TypedLower {
    pub(super) fn let_owner(
        &mut self,
        name: &str,
        value: &Expr,
        span: Span,
        shape: CollectionType,
    ) -> Result<(), ProjectionError> {
        if matches!(value.kind, ExprKind::Var(_)) {
            let source = self.raw.owner(value)?;
            if self.owners[source] != shape {
                return reject(value.span, "move changes exact map type");
            }
        }
        self.raw.let_owner(name, value, span)?;
        self.owners.push(shape);
        Ok(())
    }

    fn shape(&self, owner: OwnerId) -> (ScalarKind, ScalarKind) {
        let CollectionType::Map { key, value } = self.owners[owner] else {
            unreachable!("typed source only mints map shapes")
        };
        (key, value)
    }

    pub(super) fn let_result(
        &mut self,
        name: &str,
        kind: TypedResultKind,
        expr: &Expr,
        span: Span,
    ) -> Result<(), ProjectionError> {
        // Reserve has the original literal-u64 capacity domain and identical
        // per-site bound; it is not parameterized by key or value.
        if kind == TypedResultKind::Reserve {
            self.raw.let_result(name, ResultKind::Reserve, expr, span)?;
            self.results.push(kind);
            return Ok(());
        }
        let ExprKind::Call(call, args) = &expr.kind else {
            return reject(expr.span, "expected exact typed map intrinsic");
        };
        let dest = self.raw.kinds.len();
        let operation = match (kind, call.as_str(), args.as_slice()) {
            (TypedResultKind::Put(payload), "map_put", [owner, key, value]) => {
                let owner = self.raw.borrowed_owner(owner, true)?;
                let (k, v) = self.shape(owner);
                if payload != v {
                    return reject(expr.span, "put result differs from map value type");
                }
                Operation::Put {
                    owner,
                    key: literal(key, k)?,
                    value: literal(value, v)?,
                    dest,
                }
            }
            (TypedResultKind::Lookup(payload), "map_get" | "map_remove", [owner, key]) => {
                let remove = call == "map_remove";
                let owner = self.raw.borrowed_owner(owner, remove)?;
                let (k, v) = self.shape(owner);
                if payload != v {
                    return reject(expr.span, "lookup result differs from map value type");
                }
                let key = literal(key, k)?;
                if remove {
                    Operation::Remove { owner, key, dest }
                } else {
                    Operation::Get { owner, key, dest }
                }
            }
            _ => {
                return reject(
                    expr.span,
                    "unsupported typed map intrinsic/result type or arity",
                );
            }
        };
        self.raw.add_site(span, operation)?;
        self.raw.kinds.push(kind.raw());
        self.raw.results.insert(name.to_owned(), (dest, kind.raw()));
        self.results.push(kind);
        Ok(())
    }

    fn return_value(&self, expr: &Expr, kind: ScalarKind) -> Result<ReturnValue, ProjectionError> {
        if matches!(expr.kind, ExprKind::Field(..)) {
            let ret = self.raw.return_value(expr)?;
            let ReturnValue::Field { result, field } = ret else {
                unreachable!()
            };
            if self.results[result].field_kind(field) != Some(kind) {
                return reject(expr.span, "result field differs from exact return type");
            }
            Ok(ret)
        } else {
            Ok(ReturnValue::Literal(literal(expr, kind)?))
        }
    }
}

/// Parse once via the existing standalone source parser; share exact lexical
/// ownership, operation/span, reserve capacity and limits with the original
/// closed profile. Map only; no set source, type erasure or legacy fallback.
/// This is structural projection, not verification, machine or public build.
pub fn lower_typed_source(source: &str) -> Result<TypedGraph, ProjectionError> {
    let main = parse_closed_main(
        source,
        |ty| ScalarKind::from_syntax(ty).is_ok(),
        "expected verified no-argument typed scalar main with exact Alloc effect and one finite contract",
    )?;
    lower_typed_main(source, main)
}

pub(super) fn lower_typed_main(
    source: &str,
    main: rable_syntax::Function,
) -> Result<TypedGraph, ProjectionError> {
    let return_kind =
        ScalarKind::from_syntax(&main.ret).map_err(|_| ProjectionError::Unsupported {
            span: main.span,
            reason: "unsupported exact typed map return type",
        })?;
    let mut allowed = BTreeSet::new();
    contract(&main.ensures[0], return_kind, &mut allowed)?;
    let mut lower = TypedLower::default();
    let mut ret = None;
    for (index, stmt) in main.body.iter().enumerate() {
        match &stmt.kind {
            StmtKind::Let {
                name,
                ty: Some(ty),
                mutable,
                value,
            } => {
                lower.raw.fresh_name(name, stmt.span)?;
                if let Some(shape) = map_type(ty).filter(|_| *mutable) {
                    lower.let_owner(name, value, stmt.span, shape)?;
                } else if let Some(kind) = result_type(ty).filter(|_| !*mutable) {
                    lower.let_result(name, kind, value, stmt.span)?;
                } else {
                    return reject(stmt.span, "unsupported typed owner or result type");
                }
            }
            StmtKind::Expr(expr) => {
                let ExprKind::Call(call, args) = &expr.kind else {
                    return reject(stmt.span, "expected direct map drop");
                };
                match (call.as_str(), args.as_slice()) {
                    ("map_drop", [owner]) => {
                        let owner = lower.raw.take_owner(owner)?;
                        lower.raw.add_site(stmt.span, Operation::Drop { owner })?;
                    }
                    _ => return reject(stmt.span, "unsupported typed statement intrinsic"),
                }
            }
            StmtKind::Return(Some(value)) if index + 1 == main.body.len() => {
                if !lower.raw.live.is_empty() {
                    return Err(ProjectionError::Ownership { span: stmt.span });
                }
                ret = Some(lower.return_value(value, return_kind)?);
            }
            _ => return reject(stmt.span, "unsupported statement or early return"),
        }
    }
    let Some(return_value) = ret else {
        return reject(main.span, "missing final return");
    };
    if lower.owners.is_empty() {
        return reject(main.span, "expected at least one typed map owner");
    }
    Ok(TypedGraph {
        source: source.to_owned(),
        sites: lower.raw.sites,
        owner_types: lower.owners,
        result_types: lower.results,
        return_kind,
        return_value,
        allowed_returns: allowed.into_iter().collect(),
        positive_reserve_sites: lower.raw.positive_reserve_sites,
    })
}

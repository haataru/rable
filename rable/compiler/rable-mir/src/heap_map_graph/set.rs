//! Explicit private closed typed Set source projection. A set's idempotent
//! insertion is not MapPut, and its neutral wire payload is never exposed
//! as a result field. No verifier, emitter or public admission is provided.
use super::{
    HeapMapTier, Lower, MAX_OPERATIONS, MAX_POSITIVE_RESERVE_SITES, OwnerId, ProjectionError,
    ResultId, integer, parse_closed_main, reject,
    typed::{contract, literal},
};
use crate::typed_map_scalar::{CollectionType, Scalar, ScalarKind};
use rable_syntax::{Expr, ExprKind, Span, StmtKind, Type};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SetOperation {
    Empty {
        owner: OwnerId,
    },
    Reserve {
        owner: OwnerId,
        target: u64,
        dest: ResultId,
    },
    Insert {
        owner: OwnerId,
        key: Scalar,
        dest: ResultId,
    },
    Contains {
        owner: OwnerId,
        key: Scalar,
        dest: ResultId,
    },
    Remove {
        owner: OwnerId,
        key: Scalar,
        dest: ResultId,
    },
    Move {
        source: OwnerId,
        dest: OwnerId,
    },
    Drop {
        owner: OwnerId,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SetSite {
    pub span: Span,
    pub operation: SetOperation,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SetField {
    Status,
    Present,
    Removed,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SetResultKind {
    Reserve,
    Insert,
    Contains,
    Remove,
}
impl SetResultKind {
    pub fn field_kind(self, field: SetField) -> Option<ScalarKind> {
        match (self, field) {
            (Self::Reserve | Self::Insert, SetField::Status) => Some(ScalarKind::U64),
            (Self::Contains, SetField::Present) | (Self::Remove, SetField::Removed) => {
                Some(ScalarKind::Bool)
            }
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SetReturnValue {
    Literal(Scalar),
    Field { result: ResultId, field: SetField },
}

/// Source bytes, distinct operations and exact immutable key/owner/result
/// witnesses are sealed together. No conversion to Map Graph or TypedGraph.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SetGraph {
    source: String,
    sites: Vec<SetSite>,
    owner_types: Vec<CollectionType>,
    result_types: Vec<SetResultKind>,
    return_kind: ScalarKind,
    return_value: SetReturnValue,
    allowed_returns: Vec<u64>,
    positive_reserve_sites: usize,
}
impl SetGraph {
    pub fn tier(&self) -> HeapMapTier {
        HeapMapTier::Slots8
    }
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn sites(&self) -> &[SetSite] {
        &self.sites
    }
    pub fn owner_types(&self) -> &[CollectionType] {
        &self.owner_types
    }
    pub fn result_types(&self) -> &[SetResultKind] {
        &self.result_types
    }
    pub fn return_kind(&self) -> ScalarKind {
        self.return_kind
    }
    pub fn return_value(&self) -> SetReturnValue {
        self.return_value
    }
    /// Exact canonical typed words, not native Linux process exit values.
    pub fn allowed_returns(&self) -> &[u64] {
        &self.allowed_returns
    }
    pub fn positive_reserve_sites(&self) -> usize {
        self.positive_reserve_sites
    }
}

fn set_type(ty: &Type) -> Option<CollectionType> {
    let Type::Named(name, args) = ty else {
        return None;
    };
    let [key] = args.as_slice() else { return None };
    if name != "HashSet" {
        return None;
    }
    Some(CollectionType::Set {
        key: ScalarKind::from_syntax(key).ok()?,
    })
}
fn result_type(ty: &Type) -> Option<SetResultKind> {
    let Type::Named(name, args) = ty else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    match name.as_str() {
        "SetReserveResult" => Some(SetResultKind::Reserve),
        "SetInsertResult" => Some(SetResultKind::Insert),
        "SetContains" => Some(SetResultKind::Contains),
        "SetRemove" => Some(SetResultKind::Remove),
        _ => None,
    }
}
fn scalar_literal(expr: &Expr, kind: ScalarKind) -> Result<Scalar, ProjectionError> {
    kind.decode(literal(expr, kind)?)
        .map_err(|_| ProjectionError::Unsupported {
            span: expr.span,
            reason: "set scalar literal is not canonical",
        })
}

#[derive(Default)]
struct SetLower {
    // Use only lexical owner/name operations from Lower; no map operations,
    // map result roles, raw Graph or map emitter ever constructed here.
    lexical: Lower,
    owners: Vec<CollectionType>,
    results: Vec<SetResultKind>,
    result_names: BTreeMap<String, ResultId>,
    sites: Vec<SetSite>,
    positive: usize,
}
impl SetLower {
    fn add_site(&mut self, span: Span, operation: SetOperation) -> Result<(), ProjectionError> {
        if self.sites.len() >= MAX_OPERATIONS {
            return Err(ProjectionError::Bounds);
        }
        self.sites.push(SetSite { span, operation });
        Ok(())
    }

    fn let_owner(
        &mut self,
        name: &str,
        value: &Expr,
        span: Span,
        shape: CollectionType,
    ) -> Result<(), ProjectionError> {
        let operation = match &value.kind {
            ExprKind::Call(call, args) if call == "set_empty" && args.is_empty() => {
                SetOperation::Empty {
                    owner: self.lexical.add_owner(name)?,
                }
            }
            ExprKind::Var(_) => {
                let source = self.lexical.owner(value)?;
                if self.owners.get(source) != Some(&shape) {
                    return reject(value.span, "move changes exact set key type");
                }
                let source = self.lexical.take_owner(value)?;
                let dest = self.lexical.add_owner(name)?;
                SetOperation::Move { source, dest }
            }
            _ => return reject(value.span, "unsupported set owner initializer"),
        };
        self.owners.push(shape);
        self.add_site(span, operation)
    }

    fn key(&self, owner: OwnerId, expr: &Expr) -> Result<Scalar, ProjectionError> {
        let Some(CollectionType::Set { key }) = self.owners.get(owner) else {
            return reject(expr.span, "expected exact set owner");
        };
        scalar_literal(expr, *key)
    }

    fn let_result(
        &mut self,
        name: &str,
        kind: SetResultKind,
        expr: &Expr,
        span: Span,
    ) -> Result<(), ProjectionError> {
        let ExprKind::Call(call, args) = &expr.kind else {
            return reject(expr.span, "expected exact set intrinsic");
        };
        let dest = self.results.len();
        let operation = match (kind, call.as_str(), args.as_slice()) {
            (SetResultKind::Reserve, "set_try_reserve", [owner, target]) => {
                let target = integer(target)?;
                if !HeapMapTier::Slots8.allows_capacity(target) {
                    return reject(expr.span, "unsupported set target capacity");
                }
                if target > 0 {
                    self.positive += 1;
                    if self.positive > MAX_POSITIVE_RESERVE_SITES {
                        return Err(ProjectionError::Bounds);
                    }
                }
                SetOperation::Reserve {
                    owner: self.lexical.borrowed_owner(owner, true)?,
                    target,
                    dest,
                }
            }
            (SetResultKind::Insert, "set_insert", [owner, key]) => {
                let owner = self.lexical.borrowed_owner(owner, true)?;
                SetOperation::Insert {
                    owner,
                    key: self.key(owner, key)?,
                    dest,
                }
            }
            (SetResultKind::Contains, "set_contains", [owner, key]) => {
                let owner = self.lexical.borrowed_owner(owner, false)?;
                SetOperation::Contains {
                    owner,
                    key: self.key(owner, key)?,
                    dest,
                }
            }
            (SetResultKind::Remove, "set_remove", [owner, key]) => {
                let owner = self.lexical.borrowed_owner(owner, true)?;
                SetOperation::Remove {
                    owner,
                    key: self.key(owner, key)?,
                    dest,
                }
            }
            _ => return reject(expr.span, "unsupported set intrinsic/result type or arity"),
        };
        self.add_site(span, operation)?;
        self.results.push(kind);
        self.result_names.insert(name.to_owned(), dest);
        Ok(())
    }

    fn return_value(
        &self,
        expr: &Expr,
        kind: ScalarKind,
    ) -> Result<SetReturnValue, ProjectionError> {
        if let ExprKind::Field(base, name) = &expr.kind {
            let ExprKind::Var(local) = &base.kind else {
                return reject(base.span, "expected set result local");
            };
            let Some(&result) = self.result_names.get(local) else {
                return reject(base.span, "unknown set result local");
            };
            let field = match name.as_str() {
                "status" => SetField::Status,
                "present" => SetField::Present,
                "removed" => SetField::Removed,
                _ => return reject(expr.span, "unsupported set result field"),
            };
            if self.results[result].field_kind(field) != Some(kind) {
                return reject(expr.span, "set result field differs from exact return type");
            }
            Ok(SetReturnValue::Field { result, field })
        } else {
            Ok(SetReturnValue::Literal(scalar_literal(expr, kind)?))
        }
    }
}

/// Parse the same closed standalone verified envelope as the typed map
/// dialect. The first set profile has only Bool/U64 observable status
/// returns, canonical Copy key literals and exact call-scoped borrows.
/// No mixed map/set, stored/escaping borrow, external code, or wider tier.
pub fn lower_set_source(source: &str) -> Result<SetGraph, ProjectionError> {
    let main = parse_closed_main(
        source,
        |ty| {
            matches!(
                ScalarKind::from_syntax(ty),
                Ok(ScalarKind::Bool | ScalarKind::U64)
            )
        },
        "expected verified no-argument set bool/u64 main with exact Alloc effect and one finite contract",
    )?;
    let return_kind =
        ScalarKind::from_syntax(&main.ret).map_err(|_| ProjectionError::Unsupported {
            span: main.span,
            reason: "unsupported exact set return type",
        })?;
    let mut allowed = BTreeSet::new();
    contract(&main.ensures[0], return_kind, &mut allowed)?;
    let mut lower = SetLower::default();
    let mut ret = None;
    for (index, stmt) in main.body.iter().enumerate() {
        match &stmt.kind {
            StmtKind::Let {
                name,
                ty: Some(ty),
                mutable,
                value,
            } => {
                lower.lexical.fresh_name(name, stmt.span)?;
                if let Some(shape) = set_type(ty).filter(|_| *mutable) {
                    lower.let_owner(name, value, stmt.span, shape)?;
                } else if let Some(kind) = result_type(ty).filter(|_| !*mutable) {
                    lower.let_result(name, kind, value, stmt.span)?;
                } else {
                    return reject(stmt.span, "unsupported set owner or result type");
                }
            }
            StmtKind::Expr(expr) => {
                let ExprKind::Call(call, args) = &expr.kind else {
                    return reject(stmt.span, "expected direct set drop");
                };
                match (call.as_str(), args.as_slice()) {
                    ("set_drop", [owner]) => {
                        let owner = lower.lexical.take_owner(owner)?;
                        lower.add_site(stmt.span, SetOperation::Drop { owner })?;
                    }
                    _ => return reject(stmt.span, "unsupported set statement intrinsic"),
                }
            }
            StmtKind::Return(Some(value)) if index + 1 == main.body.len() => {
                if !lower.lexical.live.is_empty() {
                    return Err(ProjectionError::Ownership { span: stmt.span });
                }
                ret = Some(lower.return_value(value, return_kind)?);
            }
            _ => return reject(stmt.span, "unsupported set statement or early return"),
        }
    }
    let Some(return_value) = ret else {
        return reject(main.span, "missing final set return");
    };
    if lower.owners.is_empty() {
        return reject(main.span, "expected at least one typed set owner");
    }
    Ok(SetGraph {
        source: source.to_owned(),
        sites: lower.sites,
        owner_types: lower.owners,
        result_types: lower.results,
        return_kind,
        return_value,
        allowed_returns: allowed.into_iter().collect(),
        positive_reserve_sites: lower.positive,
    })
}

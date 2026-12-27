//! Private one-frame typed Map cursor source projection. A cursor introduces
//! one exclusive lexical holder of a shared owner loan. The lender itself
//! is frozen until explicitly ending that exact cursor. No proof, emitter,
//! public compiler admission or general lifetime conversion is provided.
use super::{
    Field, HeapMapTier, MAX_OPERATIONS, Operation, OwnerId, ProjectionError, ResultId,
    TypedResultKind, parse_closed_main, reject,
    typed::{TypedLower, contract, literal, map_type, result_type},
};
use crate::typed_map_scalar::{CollectionType, Scalar, ScalarKind};
use rable_syntax::{Expr, ExprKind, Span, StmtKind, Type};
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_MAP_CURSOR_ACTIVATIONS: usize = 2;
pub const MAX_NEXT_PER_MAP_CURSOR: usize = 10;
pub type CursorId = usize;

/// The existing exact typed map operation grammar is embedded, not
/// converted to an ordinary Graph or TypedGraph. In particular every Map
/// owner and canonical word remains bound to this graph's type witness.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MapIteratorOperation {
    Map(Operation),
    Begin { owner: OwnerId, cursor: CursorId },
    Next { cursor: CursorId, dest: ResultId },
    End { cursor: CursorId },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MapIteratorSite {
    pub span: Span,
    pub operation: MapIteratorOperation,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct MapCursorWitness {
    pub owner: OwnerId,
    pub key: ScalarKind,
    pub value: ScalarKind,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MapIteratorField {
    Status,
    Present,
    Key,
    Value,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MapIteratorResultKind {
    Map(TypedResultKind),
    Next { key: ScalarKind, value: ScalarKind },
}
impl MapIteratorResultKind {
    pub fn field_kind(self, field: MapIteratorField) -> Option<ScalarKind> {
        match (self, field) {
            (Self::Map(kind), MapIteratorField::Status) => kind.field_kind(Field::Status),
            (Self::Map(kind), MapIteratorField::Value) => kind.field_kind(Field::Value),
            (Self::Next { .. }, MapIteratorField::Present) => Some(ScalarKind::Bool),
            (Self::Next { key, .. }, MapIteratorField::Key) => Some(key),
            (Self::Next { value, .. }, MapIteratorField::Value) => Some(value),
            _ => None,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MapIteratorReturnValue {
    Literal(Scalar),
    Field {
        result: ResultId,
        field: MapIteratorField,
    },
}

/// Source bytes, type catalog, activation witness and exact result roles
/// are sealed in this distinct graph. No raw or typed map conversion API.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MapIteratorGraph {
    source: String,
    sites: Vec<MapIteratorSite>,
    owner_types: Vec<CollectionType>,
    cursors: Vec<MapCursorWitness>,
    result_types: Vec<MapIteratorResultKind>,
    return_kind: ScalarKind,
    return_value: MapIteratorReturnValue,
    allowed_returns: Vec<u64>,
    positive_reserve_sites: usize,
}
impl MapIteratorGraph {
    pub fn tier(&self) -> HeapMapTier {
        HeapMapTier::Slots8
    }
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn sites(&self) -> &[MapIteratorSite] {
        &self.sites
    }
    pub fn owner_types(&self) -> &[CollectionType] {
        &self.owner_types
    }
    pub fn cursors(&self) -> &[MapCursorWitness] {
        &self.cursors
    }
    pub fn result_types(&self) -> &[MapIteratorResultKind] {
        &self.result_types
    }
    pub fn return_kind(&self) -> ScalarKind {
        self.return_kind
    }
    pub fn return_value(&self) -> MapIteratorReturnValue {
        self.return_value
    }
    /// Exact canonical typed words, not Linux process status values.
    pub fn allowed_returns(&self) -> &[u64] {
        &self.allowed_returns
    }
    pub fn positive_reserve_sites(&self) -> usize {
        self.positive_reserve_sites
    }
}

fn pair_type(ty: &Type, name: &str) -> Option<(ScalarKind, ScalarKind)> {
    let Type::Named(actual, args) = ty else {
        return None;
    };
    let [key, value] = args.as_slice() else {
        return None;
    };
    if actual != name {
        return None;
    }
    Some((
        ScalarKind::from_syntax(key).ok()?,
        ScalarKind::from_syntax(value).ok()?,
    ))
}
#[derive(Clone, Copy)]
struct Active {
    cursor: CursorId,
    nexts: usize,
}
#[derive(Default)]
struct IteratorLower {
    // Reuse the exact existing typed map source parsing for ordinary
    // operations only. Its temporary subcatalog never becomes a Graph.
    maps: TypedLower,
    sites: Vec<MapIteratorSite>,
    cursors: Vec<MapCursorWitness>,
    cursor_names: BTreeMap<String, CursorId>,
    active: Option<Active>,
    results: Vec<MapIteratorResultKind>,
    result_names: BTreeMap<String, ResultId>,
}
impl IteratorLower {
    fn add(&mut self, span: Span, operation: MapIteratorOperation) -> Result<(), ProjectionError> {
        if self.sites.len() >= MAX_OPERATIONS {
            return Err(ProjectionError::Bounds);
        }
        self.sites.push(MapIteratorSite { span, operation });
        Ok(())
    }
    fn lender_free(&self, owner: OwnerId, span: Span) -> Result<(), ProjectionError> {
        if self
            .active
            .is_some_and(|a| self.cursors[a.cursor].owner == owner)
        {
            return Err(ProjectionError::Ownership { span });
        }
        Ok(())
    }
    fn last_map_site(&mut self, result: Option<ResultId>) -> Result<(), ProjectionError> {
        let Some(site) = self.maps.raw.sites.last().copied() else {
            return reject(Span::default(), "missing typed map site");
        };
        let mut op = site.operation;
        // The map parser has its own temporary result ids. The sealed
        // iterator graph owns a single unified result namespace.
        match &mut op {
            Operation::Empty { .. } => {}
            Operation::Reserve { owner, dest, .. }
            | Operation::Put { owner, dest, .. }
            | Operation::Get { owner, dest, .. }
            | Operation::Remove { owner, dest, .. } => {
                self.lender_free(*owner, site.span)?;
                let Some(id) = result else {
                    return reject(site.span, "missing unified map result");
                };
                *dest = id;
            }
            Operation::Move { source, .. } => self.lender_free(*source, site.span)?,
            Operation::Drop { owner } => self.lender_free(*owner, site.span)?,
        }
        self.add(site.span, MapIteratorOperation::Map(op))
    }
    fn let_map_owner(
        &mut self,
        name: &str,
        value: &Expr,
        span: Span,
        shape: CollectionType,
    ) -> Result<(), ProjectionError> {
        if matches!(value.kind, ExprKind::Var(_)) {
            self.lender_free(self.maps.raw.owner(value)?, value.span)?;
        }
        self.maps.let_owner(name, value, span, shape)?;
        self.last_map_site(None)
    }
    fn let_map_result(
        &mut self,
        name: &str,
        kind: TypedResultKind,
        value: &Expr,
        span: Span,
    ) -> Result<(), ProjectionError> {
        self.maps.let_result(name, kind, value, span)?;
        let dest = self.results.len();
        self.last_map_site(Some(dest))?;
        self.results.push(MapIteratorResultKind::Map(kind));
        self.result_names.insert(name.to_owned(), dest);
        Ok(())
    }

    fn begin(
        &mut self,
        name: &str,
        shape: (ScalarKind, ScalarKind),
        expr: &Expr,
        span: Span,
    ) -> Result<(), ProjectionError> {
        if self.active.is_some() {
            return Err(ProjectionError::Ownership { span: expr.span });
        }
        if self.cursors.len() >= MAX_MAP_CURSOR_ACTIVATIONS {
            return Err(ProjectionError::Bounds);
        }
        let ExprKind::Call(call, args) = &expr.kind else {
            return reject(expr.span, "expected direct map iterator begin");
        };
        let [borrow] = args.as_slice() else {
            return reject(expr.span, "expected one shared owner borrow");
        };
        if call != "map_iter_begin" {
            return reject(expr.span, "expected direct map iterator begin");
        }
        let owner = self.maps.raw.borrowed_owner(borrow, false)?;
        let (key, value) = shape;
        if self.maps.owners.get(owner) != Some(&CollectionType::Map { key, value }) {
            return reject(expr.span, "cursor key/value type differs from exact lender");
        }
        let cursor = self.cursors.len();
        self.add(span, MapIteratorOperation::Begin { owner, cursor })?;
        self.cursors.push(MapCursorWitness { owner, key, value });
        self.cursor_names.insert(name.to_owned(), cursor);
        self.active = Some(Active { cursor, nexts: 0 });
        Ok(())
    }
    fn active_cursor(&self, expr: &Expr) -> Result<Active, ProjectionError> {
        let ExprKind::Var(name) = &expr.kind else {
            return reject(expr.span, "expected direct cursor local");
        };
        let Some(&cursor) = self.cursor_names.get(name) else {
            return Err(ProjectionError::Ownership { span: expr.span });
        };
        self.active
            .filter(|a| a.cursor == cursor)
            .ok_or(ProjectionError::Ownership { span: expr.span })
    }
    fn next(
        &mut self,
        name: &str,
        shape: (ScalarKind, ScalarKind),
        expr: &Expr,
        span: Span,
    ) -> Result<(), ProjectionError> {
        let ExprKind::Call(call, args) = &expr.kind else {
            return reject(expr.span, "expected direct map iterator next");
        };
        let [borrow] = args.as_slice() else {
            return reject(expr.span, "expected one mutable cursor borrow");
        };
        if call != "map_iter_next" {
            return reject(expr.span, "expected direct map iterator next");
        }
        let ExprKind::Borrow {
            mutable: true,
            expr: inner,
        } = &borrow.kind
        else {
            return reject(borrow.span, "expected exact mutable cursor borrow");
        };
        let active = self.active_cursor(inner)?;
        if active.nexts >= MAX_NEXT_PER_MAP_CURSOR {
            return Err(ProjectionError::Bounds);
        }
        let witness = self.cursors[active.cursor];
        if (witness.key, witness.value) != shape {
            return reject(
                expr.span,
                "iterator result key/value differs from exact cursor",
            );
        }
        let dest = self.results.len();
        self.add(
            span,
            MapIteratorOperation::Next {
                cursor: active.cursor,
                dest,
            },
        )?;
        self.results.push(MapIteratorResultKind::Next {
            key: witness.key,
            value: witness.value,
        });
        self.result_names.insert(name.to_owned(), dest);
        self.active = Some(Active {
            cursor: active.cursor,
            nexts: active.nexts + 1,
        });
        Ok(())
    }
    fn end(&mut self, expr: &Expr, span: Span) -> Result<(), ProjectionError> {
        let active = self.active_cursor(expr)?;
        self.add(
            span,
            MapIteratorOperation::End {
                cursor: active.cursor,
            },
        )?;
        self.active = None;
        Ok(())
    }
    fn drop_map(&mut self, expr: &Expr, span: Span) -> Result<(), ProjectionError> {
        let owner = self.maps.raw.owner(expr)?;
        self.lender_free(owner, span)?;
        let owner = self.maps.raw.take_owner(expr)?;
        self.maps.raw.add_site(span, Operation::Drop { owner })?;
        self.last_map_site(None)
    }
    fn return_value(
        &self,
        expr: &Expr,
        kind: ScalarKind,
    ) -> Result<MapIteratorReturnValue, ProjectionError> {
        if let ExprKind::Field(base, name) = &expr.kind {
            let ExprKind::Var(local) = &base.kind else {
                return reject(base.span, "expected iterator result local");
            };
            let Some(&result) = self.result_names.get(local) else {
                return reject(base.span, "unknown iterator result local");
            };
            let field = match name.as_str() {
                "status" => MapIteratorField::Status,
                "present" => MapIteratorField::Present,
                "key" => MapIteratorField::Key,
                "value" => MapIteratorField::Value,
                _ => return reject(expr.span, "unsupported iterator result field"),
            };
            if self.results[result].field_kind(field) != Some(kind) {
                return reject(
                    expr.span,
                    "iterator result field differs from exact return type",
                );
            }
            Ok(MapIteratorReturnValue::Field { result, field })
        } else {
            let scalar =
                kind.decode(literal(expr, kind)?)
                    .map_err(|_| ProjectionError::Unsupported {
                        span: expr.span,
                        reason: "noncanonical iterator return literal",
                    })?;
            Ok(MapIteratorReturnValue::Literal(scalar))
        }
    }
}

/// Parse a standalone typed Map program containing explicit cursor scopes.
/// The ordinary map parser supplies exact typed map operation syntax and
/// lexical owners. Cursor begin/next/end are new distinct source operations.
pub fn lower_map_iterator_source(source: &str) -> Result<MapIteratorGraph, ProjectionError> {
    let main = parse_closed_main(
        source,
        |ty| ScalarKind::from_syntax(ty).is_ok(),
        "expected verified no-argument typed map iterator main with exact Alloc effect and one finite contract",
    )?;
    let return_kind =
        ScalarKind::from_syntax(&main.ret).map_err(|_| ProjectionError::Unsupported {
            span: main.span,
            reason: "unsupported exact iterator return type",
        })?;
    let mut allowed = BTreeSet::new();
    contract(&main.ensures[0], return_kind, &mut allowed)?;
    let mut lower = IteratorLower::default();
    let mut ret = None;
    for (index, stmt) in main.body.iter().enumerate() {
        match &stmt.kind {
            StmtKind::Let {
                name,
                ty: Some(ty),
                mutable,
                value,
            } => {
                lower.maps.raw.fresh_name(name, stmt.span)?;
                if let Some(shape) = map_type(ty).filter(|_| *mutable) {
                    lower.let_map_owner(name, value, stmt.span, shape)?;
                } else if let Some(kind) = result_type(ty).filter(|_| !*mutable) {
                    lower.let_map_result(name, kind, value, stmt.span)?;
                } else if let Some(shape) = pair_type(ty, "MapCursor").filter(|_| *mutable) {
                    lower.begin(name, shape, value, stmt.span)?;
                } else if let Some(shape) = pair_type(ty, "MapIterResult").filter(|_| !*mutable) {
                    lower.next(name, shape, value, stmt.span)?;
                } else {
                    return reject(
                        stmt.span,
                        "unsupported map iterator owner, cursor or result type",
                    );
                }
            }
            StmtKind::Expr(expr) => {
                let ExprKind::Call(call, args) = &expr.kind else {
                    return reject(stmt.span, "expected direct map drop or iterator end");
                };
                match (call.as_str(), args.as_slice()) {
                    ("map_drop", [owner]) => lower.drop_map(owner, stmt.span)?,
                    ("map_iter_end", [cursor]) => lower.end(cursor, stmt.span)?,
                    _ => return reject(stmt.span, "unsupported iterator statement intrinsic"),
                }
            }
            StmtKind::Return(Some(value)) if index + 1 == main.body.len() => {
                if lower.active.is_some() || !lower.maps.raw.live.is_empty() {
                    return Err(ProjectionError::Ownership { span: stmt.span });
                }
                ret = Some(lower.return_value(value, return_kind)?);
            }
            _ => {
                return reject(
                    stmt.span,
                    "unsupported map iterator statement or early return",
                );
            }
        }
    }
    let Some(return_value) = ret else {
        return reject(main.span, "missing final iterator return");
    };
    if lower.maps.owners.is_empty() || lower.cursors.is_empty() {
        return reject(
            main.span,
            "expected at least one typed map owner and cursor activation",
        );
    }
    Ok(MapIteratorGraph {
        source: source.to_owned(),
        sites: lower.sites,
        owner_types: lower.maps.owners,
        cursors: lower.cursors,
        result_types: lower.results,
        return_kind,
        return_value,
        allowed_returns: allowed.into_iter().collect(),
        positive_reserve_sites: lower.maps.raw.positive_reserve_sites,
    })
}

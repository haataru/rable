//! Private, structurally checked first heap-associative source projection.
//! This is not a proof, emitter, public compiler profile or native authority.
//! Every graph comes from exact source bytes; clients cannot install operations.
use rable_syntax::{BinOp, Effect, Expr, ExprKind, Span, StmtKind, Type};
use std::collections::{BTreeMap, BTreeSet};
mod iterator;
mod set;
mod typed;
pub use iterator::{
    CursorId, MAX_MAP_CURSOR_ACTIVATIONS, MAX_NEXT_PER_MAP_CURSOR, MapCursorWitness,
    MapIteratorField, MapIteratorGraph, MapIteratorOperation, MapIteratorResultKind,
    MapIteratorReturnValue, MapIteratorSite, lower_map_iterator_source,
};
pub use set::{
    SetField, SetGraph, SetOperation, SetResultKind, SetReturnValue, SetSite, lower_set_source,
};
pub use typed::{TypedGraph, TypedResultKind, lower_typed_source};

pub type OwnerId = usize;
pub type ResultId = usize;
/// The original default capacity catalog, retained without widening.
pub const CAPACITIES: [u64; 4] = [0, 2, 4, 8];
pub const SLOT_BYTES: u64 = 24;
pub const MAX_LIVE_OWNERS: usize = 2;
pub const MAX_OWNER_LOCALS: usize = 8;
pub const MAX_OPERATIONS: usize = 64;
pub const MAX_POSITIVE_RESERVE_SITES: usize = 3;
const MAX_SOURCE_BYTES: usize = 16_384;
const MAX_RETURN_VALUES: usize = 16;
/// Explicitly sealed finite table extent. The ordinary first profile stays
/// Slots8. Wider source/proof graphs require this separate selector and
/// do not by themselves admit any new native/public build.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum HeapMapTier {
    #[default]
    Slots8,
    Slots16,
    Slots64,
    /// Largest legacy 64-site finite source/proof tier.
    Slots256,
    /// Sparse source/proof tier with a tighter work horizon.
    Slots4096,
}
impl HeapMapTier {
    pub const fn max_slots(self) -> u64 {
        match self {
            Self::Slots8 => 8,
            Self::Slots16 => 16,
            Self::Slots64 => 64,
            Self::Slots256 => 256,
            Self::Slots4096 => 4096,
        }
    }

    pub const fn allows_capacity(self, capacity: u64) -> bool {
        capacity == 0
            || (capacity >= 2 && capacity <= self.max_slots() && capacity.is_power_of_two())
    }

    /// Total stored operation sites, including cleanup and no-op reserves.
    pub const fn max_operations(self) -> usize {
        match self {
            Self::Slots4096 => 16,
            _ => MAX_OPERATIONS,
        }
    }

    /// Positive literal sites, not just consumed responses on one history.
    pub const fn max_positive_reserve_sites(self) -> usize {
        match self {
            Self::Slots4096 => 2,
            _ => MAX_POSITIVE_RESERVE_SITES,
        }
    }

    /// Actual live mappings and proposed temporary mapping together.
    /// Slots4096 has at most two because only two positive sites exist.
    pub const fn peak_mappings(self) -> u64 {
        match self {
            Self::Slots4096 => 2,
            _ => 3,
        }
    }

    /// At most two live map backings plus one proposed temporary table
    /// (two combined mappings in the restricted Slots4096 tier).
    /// This is a finite modeled budget, not physical allocation evidence.
    pub const fn peak_slots(self) -> u64 {
        self.peak_mappings() * self.max_slots()
    }

    /// Exact initialized slot extent, not the OS page-rounded mapping.
    pub const fn max_mapping_bytes(self) -> u64 {
        self.max_slots() * SLOT_BYTES
    }

    /// Tier-specific combined live and temporary mapping budget.
    pub const fn peak_bytes(self) -> u64 {
        self.peak_slots() * SLOT_BYTES
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Operation {
    Empty {
        owner: OwnerId,
    },
    Reserve {
        owner: OwnerId,
        target: u64,
        dest: ResultId,
    },
    Put {
        owner: OwnerId,
        key: u64,
        value: u64,
        dest: ResultId,
    },
    Get {
        owner: OwnerId,
        key: u64,
        dest: ResultId,
    },
    Remove {
        owner: OwnerId,
        key: u64,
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
pub struct Site {
    pub span: Span,
    pub operation: Operation,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Field {
    Status,
    Value,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReturnValue {
    Literal(u64),
    Field { result: ResultId, field: Field },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResultKind {
    Reserve,
    Put,
    Lookup,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Graph {
    tier: HeapMapTier,
    source: String,
    sites: Vec<Site>,
    owner_count: usize,
    result_kinds: Vec<ResultKind>,
    return_value: ReturnValue,
    allowed_returns: Vec<u64>,
    positive_reserve_sites: usize,
}

impl Graph {
    pub fn tier(&self) -> HeapMapTier {
        self.tier
    }
    pub fn source(&self) -> &str {
        &self.source
    }
    pub fn sites(&self) -> &[Site] {
        &self.sites
    }
    pub fn owner_count(&self) -> usize {
        self.owner_count
    }
    pub fn result_count(&self) -> usize {
        self.result_kinds.len()
    }
    pub fn result_kinds(&self) -> &[ResultKind] {
        &self.result_kinds
    }
    pub fn return_value(&self) -> ReturnValue {
        self.return_value
    }
    pub fn allowed_returns(&self) -> &[u64] {
        &self.allowed_returns
    }
    pub fn positive_reserve_sites(&self) -> usize {
        self.positive_reserve_sites
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProjectionError {
    Syntax(Vec<rable_syntax::Diagnostic>),
    Unsupported { span: Span, reason: &'static str },
    Bounds,
    Ownership { span: Span },
}

fn reject<T>(span: Span, reason: &'static str) -> Result<T, ProjectionError> {
    Err(ProjectionError::Unsupported { span, reason })
}

fn integer(expr: &Expr) -> Result<u64, ProjectionError> {
    if let ExprKind::Int(n) = expr.kind
        && let Ok(value) = u64::try_from(n)
    {
        return Ok(value);
    }
    reject(expr.span, "expected exact u64 literal")
}

fn map_type(ty: &Type) -> bool {
    matches!(ty, Type::Named(name, args) if name == "HashMap" && args.as_slice() == [Type::U64, Type::U64])
}

fn result_kind(ty: &Type) -> Option<ResultKind> {
    let Type::Named(name, args) = ty else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    match name.as_str() {
        "MapReserveResult" => Some(ResultKind::Reserve),
        "MapPutResult" => Some(ResultKind::Put),
        "MapLookupResult" => Some(ResultKind::Lookup),
        _ => None,
    }
}

fn return_contract(expr: &Expr, values: &mut BTreeSet<u64>) -> Result<(), ProjectionError> {
    match &expr.kind {
        ExprKind::Binary(BinOp::Or, a, b) => {
            return_contract(a, values)?;
            return_contract(b, values)?;
        }
        ExprKind::Binary(BinOp::Eq, a, b) => {
            let value = if matches!(a.kind, ExprKind::Result) {
                integer(b)?
            } else if matches!(b.kind, ExprKind::Result) {
                integer(a)?
            } else {
                return reject(expr.span, "expected result equality");
            };
            if value > u64::from(u8::MAX) {
                return reject(expr.span, "return contract exceeds bounded exit domain");
            }
            values.insert(value);
            if values.len() > MAX_RETURN_VALUES {
                return Err(ProjectionError::Bounds);
            }
        }
        _ => {
            return reject(
                expr.span,
                "expected finite disjunction of return equalities",
            );
        }
    }
    Ok(())
}

#[derive(Default)]
struct Lower {
    envelope: ProjectionEnvelope,
    names: BTreeSet<String>,
    live: BTreeMap<String, OwnerId>,
    results: BTreeMap<String, (ResultId, ResultKind)>,
    sites: Vec<Site>,
    owners: usize,
    kinds: Vec<ResultKind>,
    positive_reserve_sites: usize,
}

// Only a structural parsing horizon, never proof or emission authority.
// In particular the sparse selection draft may hold 64 stored operations
// before selecting the tier but cannot produce a 64-operation Slots4096 Graph.
#[derive(Clone, Copy)]
struct ProjectionEnvelope {
    capacity_horizon: HeapMapTier,
    operations: usize,
    positive_reserve_sites: usize,
}
impl ProjectionEnvelope {
    const fn exact(tier: HeapMapTier) -> Self {
        Self {
            capacity_horizon: tier,
            operations: tier.max_operations(),
            positive_reserve_sites: tier.max_positive_reserve_sites(),
        }
    }
    const fn minimum(capacity_horizon: HeapMapTier) -> Self {
        Self {
            capacity_horizon,
            operations: MAX_OPERATIONS,
            positive_reserve_sites: MAX_POSITIVE_RESERVE_SITES,
        }
    }
}
impl Default for ProjectionEnvelope {
    fn default() -> Self {
        Self::exact(HeapMapTier::Slots8)
    }
}

// No public fields or conversion from this non-authoritative projection.
// Only seal() can construct the source-bound Graph after checking exact tier
// limits over every stored operation, independently of the parse envelope.
struct LegacyDraft {
    source: String,
    sites: Vec<Site>,
    owner_count: usize,
    result_kinds: Vec<ResultKind>,
    return_value: ReturnValue,
    allowed_returns: Vec<u64>,
    positive_reserve_sites: usize,
}
impl LegacyDraft {
    fn minimum_tier(&self) -> Result<HeapMapTier, ProjectionError> {
        let max = self
            .sites
            .iter()
            .filter_map(|site| match site.operation {
                Operation::Reserve { target, .. } => Some(target),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        Ok(match max {
            0 | 2 | 4 | 8 => HeapMapTier::Slots8,
            16 => HeapMapTier::Slots16,
            32 | 64 => HeapMapTier::Slots64,
            128 | 256 => HeapMapTier::Slots256,
            512 | 1024 | 2048 | 4096 => HeapMapTier::Slots4096,
            _ => return reject(Span::default(), "unsupported capacity tier"),
        })
    }
    fn seal(self, tier: HeapMapTier) -> Result<Graph, ProjectionError> {
        let mut positive = 0;
        for site in &self.sites {
            if let Operation::Reserve { target, .. } = site.operation {
                if !tier.allows_capacity(target) || target.checked_mul(SLOT_BYTES).is_none() {
                    return reject(site.span, "capacity outside selected tier");
                }
                positive += usize::from(target > 0);
            }
        }
        if self.sites.len() > tier.max_operations()
            || positive > tier.max_positive_reserve_sites()
            || positive != self.positive_reserve_sites
        {
            return Err(ProjectionError::Bounds);
        }
        Ok(Graph {
            tier,
            source: self.source,
            sites: self.sites,
            owner_count: self.owner_count,
            result_kinds: self.result_kinds,
            return_value: self.return_value,
            allowed_returns: self.allowed_returns,
            positive_reserve_sites: positive,
        })
    }
}

impl Lower {
    fn fresh_name(&mut self, name: &str, span: Span) -> Result<(), ProjectionError> {
        if !self.names.insert(name.to_owned()) {
            return reject(span, "shadowing or duplicate local");
        }
        Ok(())
    }

    fn owner(&self, expr: &Expr) -> Result<OwnerId, ProjectionError> {
        let ExprKind::Var(name) = &expr.kind else {
            return reject(expr.span, "expected direct owner local");
        };
        self.live
            .get(name)
            .copied()
            .ok_or(ProjectionError::Ownership { span: expr.span })
    }

    fn borrowed_owner(&self, expr: &Expr, expected_mut: bool) -> Result<OwnerId, ProjectionError> {
        match &expr.kind {
            ExprKind::Borrow {
                mutable,
                expr: inner,
            } if *mutable == expected_mut => self.owner(inner),
            _ => reject(expr.span, "expected exact call-scoped owner borrow"),
        }
    }

    fn take_owner(&mut self, expr: &Expr) -> Result<OwnerId, ProjectionError> {
        let id = self.owner(expr)?;
        let ExprKind::Var(name) = &expr.kind else {
            unreachable!()
        };
        self.live.remove(name);
        Ok(id)
    }

    fn add_owner(&mut self, name: &str) -> Result<OwnerId, ProjectionError> {
        if self.owners >= MAX_OWNER_LOCALS || self.live.len() >= MAX_LIVE_OWNERS {
            return Err(ProjectionError::Bounds);
        }
        let id = self.owners;
        self.owners += 1;
        self.live.insert(name.to_owned(), id);
        Ok(id)
    }

    fn add_site(&mut self, span: Span, operation: Operation) -> Result<(), ProjectionError> {
        if self.sites.len() >= self.envelope.operations {
            return Err(ProjectionError::Bounds);
        }
        self.sites.push(Site { span, operation });
        Ok(())
    }

    fn let_owner(&mut self, name: &str, value: &Expr, span: Span) -> Result<(), ProjectionError> {
        let operation = match &value.kind {
            ExprKind::Call(call, args) if call == "map_empty" && args.is_empty() => {
                Operation::Empty {
                    owner: self.add_owner(name)?,
                }
            }
            ExprKind::Var(_) => {
                let source = self.take_owner(value)?;
                let dest = self.add_owner(name)?;
                Operation::Move { source, dest }
            }
            _ => return reject(value.span, "unsupported owner initializer"),
        };
        self.add_site(span, operation)
    }

    fn let_result(
        &mut self,
        name: &str,
        kind: ResultKind,
        value: &Expr,
        span: Span,
    ) -> Result<(), ProjectionError> {
        let ExprKind::Call(call, args) = &value.kind else {
            return reject(value.span, "expected exact map intrinsic");
        };
        let dest = self.kinds.len();
        let operation = match (kind, call.as_str(), args.as_slice()) {
            (ResultKind::Reserve, "map_try_reserve", [owner, target]) => {
                let target = integer(target)?;
                if !self.envelope.capacity_horizon.allows_capacity(target)
                    || target.checked_mul(SLOT_BYTES).is_none()
                {
                    return reject(value.span, "unsupported target capacity");
                }
                if target > 0 {
                    self.positive_reserve_sites += 1;
                    if self.positive_reserve_sites > self.envelope.positive_reserve_sites {
                        return Err(ProjectionError::Bounds);
                    }
                }
                Operation::Reserve {
                    owner: self.borrowed_owner(owner, true)?,
                    target,
                    dest,
                }
            }
            (ResultKind::Put, "map_put", [owner, key, value]) => Operation::Put {
                owner: self.borrowed_owner(owner, true)?,
                key: integer(key)?,
                value: integer(value)?,
                dest,
            },
            (ResultKind::Lookup, "map_get", [owner, key]) => Operation::Get {
                owner: self.borrowed_owner(owner, false)?,
                key: integer(key)?,
                dest,
            },
            (ResultKind::Lookup, "map_remove", [owner, key]) => Operation::Remove {
                owner: self.borrowed_owner(owner, true)?,
                key: integer(key)?,
                dest,
            },
            _ => return reject(value.span, "unsupported map intrinsic/result type or arity"),
        };
        self.kinds.push(kind);
        self.results.insert(name.to_owned(), (dest, kind));
        self.add_site(span, operation)
    }

    fn return_value(&self, expr: &Expr) -> Result<ReturnValue, ProjectionError> {
        if let ExprKind::Field(base, name) = &expr.kind {
            let ExprKind::Var(local) = &base.kind else {
                return reject(base.span, "expected result local");
            };
            let Some(&(result, kind)) = self.results.get(local) else {
                return reject(base.span, "unknown result local");
            };
            let field = match name.as_str() {
                "status" => Field::Status,
                "value" if kind != ResultKind::Reserve => Field::Value,
                _ => return reject(expr.span, "unsupported result field"),
            };
            Ok(ReturnValue::Field { result, field })
        } else {
            Ok(ReturnValue::Literal(integer(expr)?))
        }
    }
}

/// Parse and structurally lower *only* the private first map dialect. No
/// imports, custom declarations, user functions, mutable result values,
/// escaped loans, branches, dynamic operands, or unresolved effects exist.
pub fn lower_source(source: &str) -> Result<Graph, ProjectionError> {
    lower_source_with_tier(source, HeapMapTier::Slots8)
}

// One capacity-only draft horizon shared by legacy projection and dialect classifier.
const LEGACY_MINIMUM_HORIZON: HeapMapTier = HeapMapTier::Slots4096;

/// Classify once from the complete structurally checked raw source.
/// Parsing uses the finite Slots4096 capacity draft horizon only, never tries a
/// narrow proof/emitter, and derives the minimum tier from every stored
/// literal reserve target. This API has no native/public build authority.
/// Even a no-op reserve or a reserve beyond a missing-response prefix is
/// included. Non-capacity literals and comments cannot affect selection.
pub fn lower_source_minimum_tier(source: &str) -> Result<Graph, ProjectionError> {
    let main = parse_legacy_main(source)?;
    lower_legacy_minimum_main(source, main, LEGACY_MINIMUM_HORIZON)
}

fn lower_legacy_minimum_main(
    source: &str,
    main: rable_syntax::Function,
    capacity_horizon: HeapMapTier,
) -> Result<Graph, ProjectionError> {
    let draft = lower_legacy_draft(source, ProjectionEnvelope::minimum(capacity_horizon), main)?;
    let tier = draft.minimum_tier()?;
    if tier.max_slots() > capacity_horizon.max_slots() {
        return reject(
            Span::default(),
            "minimum tier outside parse capacity horizon",
        );
    }
    draft.seal(tier)
}

/// Select an exact private capacity tier; no inference or fallback to a
/// larger tier. The exact source text and syntax/owner boundaries remain
/// binding. A larger table may have a strictly tighter work/site horizon.
pub fn lower_source_with_tier(source: &str, tier: HeapMapTier) -> Result<Graph, ProjectionError> {
    let main = parse_legacy_main(source)?;
    lower_legacy_main(source, tier, main)
}

fn lower_legacy_main(
    source: &str,
    tier: HeapMapTier,
    main: rable_syntax::Function,
) -> Result<Graph, ProjectionError> {
    lower_legacy_draft(source, ProjectionEnvelope::exact(tier), main)?.seal(tier)
}

fn parse_legacy_main(source: &str) -> Result<rable_syntax::Function, ProjectionError> {
    parse_closed_main(
        source,
        |ty| *ty == Type::U64,
        "expected verified no-argument u64 main with exact Alloc effect and one finite contract",
    )
}

fn parse_closed_main(
    source: &str,
    allowed_ret: impl FnOnce(&Type) -> bool,
    main_error: &'static str,
) -> Result<rable_syntax::Function, ProjectionError> {
    if source.len() > MAX_SOURCE_BYTES {
        return Err(ProjectionError::Bounds);
    }
    let raw = rable_syntax::parse_project_module(source).map_err(ProjectionError::Syntax)?;
    let raw = raw.into_parts();
    if !raw.structs.is_empty()
        || !raw.enums.is_empty()
        || !raw.constants.is_empty()
        || !raw.modules.is_empty()
        || !raw.imports.is_empty()
        || !raw.public.is_empty()
        || !raw.methods.is_empty()
        || raw.method_calls
        || raw.traits.pending_span().is_some()
        || raw.functions.len() != 1
    {
        return reject(
            Span::default(),
            "expected standalone one-function map source",
        );
    }
    let main = raw
        .functions
        .into_iter()
        .next()
        .expect("exactly one function");
    if main.name != "main"
        || !main.verified
        || !main.params.is_empty()
        || main.is_generic()
        || !allowed_ret(&main.ret)
        || main.effects != [Effect::Alloc]
        || !main.requires.is_empty()
        || main.ensures.len() != 1
        || main.decreases.is_some()
    {
        return reject(main.span, main_error);
    }
    Ok(main)
}

fn lower_legacy_draft(
    source: &str,
    envelope: ProjectionEnvelope,
    main: rable_syntax::Function,
) -> Result<LegacyDraft, ProjectionError> {
    // Single-parse typed classification can admit other scalar return
    // types at parse time. This legacy projection always requires u64.
    if main.ret != Type::U64 {
        return reject(main.span, "expected exact u64 legacy map return type");
    }
    let mut allowed = BTreeSet::new();
    return_contract(&main.ensures[0], &mut allowed)?;
    let mut lower = Lower {
        envelope,
        ..Lower::default()
    };
    let mut ret = None;
    for (index, stmt) in main.body.iter().enumerate() {
        match &stmt.kind {
            StmtKind::Let {
                name,
                ty: Some(ty),
                mutable,
                value,
            } => {
                lower.fresh_name(name, stmt.span)?;
                if map_type(ty) && *mutable {
                    lower.let_owner(name, value, stmt.span)?;
                } else if let Some(kind) = result_kind(ty) {
                    if *mutable {
                        return reject(stmt.span, "mutable result not admitted");
                    }
                    lower.let_result(name, kind, value, stmt.span)?;
                } else {
                    return reject(stmt.span, "unsupported owner or result type");
                }
            }
            StmtKind::Expr(expr) => {
                let ExprKind::Call(call, args) = &expr.kind else {
                    return reject(stmt.span, "expected direct map drop");
                };
                match (call.as_str(), args.as_slice()) {
                    ("map_drop", [owner]) => {
                        let owner = lower.take_owner(owner)?;
                        lower.add_site(stmt.span, Operation::Drop { owner })?;
                    }
                    _ => return reject(stmt.span, "unsupported statement intrinsic"),
                }
            }
            StmtKind::Return(Some(value)) if index + 1 == main.body.len() => {
                if !lower.live.is_empty() {
                    return Err(ProjectionError::Ownership { span: stmt.span });
                }
                ret = Some(lower.return_value(value)?);
            }
            _ => return reject(stmt.span, "unsupported statement or early return"),
        }
    }
    let Some(return_value) = ret else {
        return reject(main.span, "missing final return");
    };
    if lower.owners == 0 {
        return reject(main.span, "expected at least one map owner");
    }
    Ok(LegacyDraft {
        source: source.to_owned(),
        sites: lower.sites,
        owner_count: lower.owners,
        result_kinds: lower.kinds,
        return_value,
        allowed_returns: allowed.into_iter().collect(),
        positive_reserve_sites: lower.positive_reserve_sites,
    })
}

/// A source-selected layout is structural evidence only. This wrapper has
/// no raw graph constructor, proof/emitter authority or fallback conversion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClassifiedHeapMap {
    inner: ClassifiedGraph,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum ClassifiedGraph {
    Legacy(Graph),
    Typed(TypedGraph),
}

impl ClassifiedHeapMap {
    pub fn legacy(&self) -> Option<&Graph> {
        match &self.inner {
            ClassifiedGraph::Legacy(graph) => Some(graph),
            ClassifiedGraph::Typed(_) => None,
        }
    }

    pub fn typed(&self) -> Option<&TypedGraph> {
        match &self.inner {
            ClassifiedGraph::Legacy(_) => None,
            ClassifiedGraph::Typed(graph) => Some(graph),
        }
    }
}

/// Source admission classifier. Parse exactly one envelope, classify
/// all declared owner/result types before selecting a projection, and consume
/// that same parsed function once. No syntax rewriting or retry after error.
/// A non-u64/u64 map or a parameterized put/lookup result requests the typed
/// dialect. Unparameterized put/lookup results request legacy, and mixing
/// those two conventions is rejected even for a different owner. Untyped
/// reserve results are common to both. The old all-u64/u64 no-parameter
/// spelling remains legacy; literals or comments cannot select a dialect.
/// This structural token alone grants neither proof nor native build authority.
pub fn classify_heap_map_source(source: &str) -> Result<ClassifiedHeapMap, ProjectionError> {
    let main = parse_closed_main(
        source,
        |ty| crate::typed_map_scalar::ScalarKind::from_syntax(ty).is_ok(),
        "expected verified no-argument scalar main with exact Alloc effect and one finite contract",
    )?;
    let mut typed_requested = false;
    let mut legacy_result = None;
    for stmt in &main.body {
        let StmtKind::Let {
            ty: Some(Type::Named(name, args)),
            ..
        } = &stmt.kind
        else {
            continue;
        };
        match (name.as_str(), args.as_slice()) {
            ("HashMap", [Type::U64, Type::U64]) => {}
            ("HashMap", _) => typed_requested = true,
            ("MapPutResult" | "MapLookupResult", []) => legacy_result = Some(stmt.span),
            ("MapPutResult" | "MapLookupResult", _) => typed_requested = true,
            _ => {}
        }
    }
    let inner = if typed_requested {
        if let Some(span) = legacy_result {
            return reject(span, "mixed legacy and typed map result declarations");
        }
        ClassifiedGraph::Typed(typed::lower_typed_main(source, main)?)
    } else {
        ClassifiedGraph::Legacy(lower_legacy_minimum_main(
            source,
            main,
            LEGACY_MINIMUM_HORIZON,
        )?)
    };
    Ok(ClassifiedHeapMap { inner })
}

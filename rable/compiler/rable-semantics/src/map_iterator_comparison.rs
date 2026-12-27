//! Independent exact comparison for the private borrowed typed-map iterator.
//! The wire run must be authenticated by the dedicated iterator decoder of
//! the retained ELF. No raw-map admission or target execution is granted.
use crate::{
    heap_map_reference::{Event, SLOT_BYTES},
    map_iterator_footprint::{
        self as reference, CollectionType, Completion, CursorState, Evaluation, IteratorResult,
        Outcome, Scalar, ScalarKind,
    },
    resource_reference::ReserveResponse,
    typed_map_reference::Snapshot,
};
use rable_mir::heap_map_graph::{
    self as graph, MapIteratorGraph, MapIteratorOperation as G, MapIteratorResultKind,
    Operation as Op, TypedResultKind,
};
use rable_x86_model::{
    HeapMapEvent as E, HeapMapIteratorCursor, HeapMapIteratorModelRun,
    HeapMapIteratorOperation as I, HeapMapIteratorOperationObservation, HeapMapIteratorPlan,
    HeapMapIteratorScalarKind, HeapMapMapping, HeapMapOperation as M, HeapMapTableState,
};
use std::collections::BTreeMap;

const ROWS: usize = 16;
const ROW_BYTES: u16 = 32;
const STACK_TOP: u64 = 0x0000_7fff_0000_0000;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mismatch {
    Catalog,
    Source,
    Reference,
    StepCount,
    Site,
    Kind,
    Arguments,
    Result,
    Owner,
    Mapping,
    Event,
    Descriptor,
    Cursor,
    Revision,
    Sidecar,
    Completion,
    Allocation,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ComparisonError {
    pub site: usize,
    pub mismatch: Mismatch,
}
fn fail(site: usize, mismatch: Mismatch) -> ComparisonError {
    ComparisonError { site, mismatch }
}
fn slot(n: usize) -> Result<u16, Mismatch> {
    u16::try_from(n).map_err(|_| Mismatch::Catalog)
}
fn kind(k: ScalarKind) -> HeapMapIteratorScalarKind {
    match k {
        ScalarKind::Bool => HeapMapIteratorScalarKind::Bool,
        ScalarKind::U8 => HeapMapIteratorScalarKind::U8,
        ScalarKind::I16 => HeapMapIteratorScalarKind::I16,
        ScalarKind::U64 => HeapMapIteratorScalarKind::U64,
    }
}
fn types(c: CollectionType) -> Result<(ScalarKind, ScalarKind), Mismatch> {
    match c {
        CollectionType::Map { key, value } => Ok((key, value)),
        _ => Err(Mismatch::Catalog),
    }
}
fn word(s: Scalar) -> Result<u64, Mismatch> {
    s.kind().encode(s).map_err(|_| Mismatch::Result)
}
fn result_slot(g: &MapIteratorGraph, dest: usize) -> Result<u16, Mismatch> {
    slot(g.owner_types().len() + g.cursors().len() + 3 * dest)
}
fn cursor_slot(g: &MapIteratorGraph, id: usize) -> Result<u16, Mismatch> {
    if id >= g.cursors().len() {
        return Err(Mismatch::Catalog);
    }
    slot(g.owner_types().len() + id)
}
type MapShape = (M, usize, Option<usize>, Option<(usize, TypedResultKind)>);
fn map_shape(g: &MapIteratorGraph, op: Op) -> Result<MapShape, Mismatch> {
    Ok(match op {
        Op::Empty { owner } => (M::Create, owner, None, None),
        Op::Drop { owner } => (M::Drop, owner, None, None),
        Op::Move { source, dest } => (M::Move, source, Some(dest), None),
        Op::Reserve { owner, dest, .. } => (
            M::Reserve,
            owner,
            None,
            Some((dest, TypedResultKind::Reserve)),
        ),
        Op::Put { owner, dest, .. } => (
            M::Put,
            owner,
            None,
            Some((
                dest,
                TypedResultKind::Put(
                    types(*g.owner_types().get(owner).ok_or(Mismatch::Catalog)?)?.1,
                ),
            )),
        ),
        Op::Get { owner, dest, .. } | Op::Remove { owner, dest, .. } => {
            let m = if matches!(op, Op::Get { .. }) {
                M::Get
            } else {
                M::Remove
            };
            (
                m,
                owner,
                None,
                Some((
                    dest,
                    TypedResultKind::Lookup(
                        types(*g.owner_types().get(owner).ok_or(Mismatch::Catalog)?)?.1,
                    ),
                )),
            )
        }
    })
}

/// Require exact logical catalog roles independently of the emitter's
/// plan. The decoder additionally authenticates each offset/marker and
/// actual frame cell read/write against the retained image.
pub fn compare_iterator_catalog(
    g: &MapIteratorGraph,
    p: &HeapMapIteratorPlan,
) -> Result<(), ComparisonError> {
    let check = || -> Result<(), Mismatch> {
        let n = g.owner_types().len();
        let c = g.cursors().len();
        let marker = result_slot(g, g.result_types().len())?;
        if g.tier() != graph::HeapMapTier::Slots8
            || n == 0
            || c == 0
            || p.sites.len() != g.sites().len()
            || p.owner_slots != (0..n).map(slot).collect::<Result<Vec<_>, _>>()?
            || p.cursor_slots != (n..n + c).map(slot).collect::<Result<Vec<_>, _>>()?
            || p.owner_types
                != g.owner_types()
                    .iter()
                    .map(|&x| types(x).map(|(k, v)| (kind(k), kind(v))))
                    .collect::<Result<Vec<_>, _>>()?
            || p.marker_slot != marker
            || p.slot_words != marker + 1
            || p.slot_words > 256
            || p.frame_size == 0
            || p.frame_size > 4096
            || !p.frame_size.is_multiple_of(16)
            || !p.slot_offset.is_multiple_of(8)
            || u64::from(p.slot_offset) + 8 * u64::from(p.slot_words) > u64::from(p.frame_size)
        {
            return Err(Mismatch::Catalog);
        }
        Ok(())
    };
    check().map_err(|m| fail(0, m))?;
    let mut previous_end = 0;
    for (i, (s, a)) in g.sites().iter().zip(&p.sites).enumerate() {
        let check = || -> Result<(), Mismatch> {
            if s.span.start >= s.span.end
                || s.span.end > g.source().len()
                || !g.source().is_char_boundary(s.span.start)
                || !g.source().is_char_boundary(s.span.end)
            {
                return Err(Mismatch::Source);
            }
            let (op, owner, cursor, dest, status, key, value) = match s.operation {
                G::Map(m) => {
                    let (op, o, d, r) = map_shape(g, m)?;
                    let (status, value) = if let Some((id, r)) = r {
                        if g.result_types().get(id) != Some(&MapIteratorResultKind::Map(r)) {
                            return Err(Mismatch::Catalog);
                        }
                        let base = result_slot(g, id)?;
                        (
                            Some(base),
                            (!matches!(r, TypedResultKind::Reserve)).then_some(base + 2),
                        )
                    } else {
                        (None, None)
                    };
                    (
                        I::Map(op),
                        Some(slot(o)?),
                        None,
                        d.map(slot).transpose()?,
                        status,
                        None,
                        value,
                    )
                }
                G::Begin { owner, cursor } => {
                    let w = g.cursors().get(cursor).ok_or(Mismatch::Catalog)?;
                    if w.owner != owner || types(g.owner_types()[owner])? != (w.key, w.value) {
                        return Err(Mismatch::Catalog);
                    }
                    (
                        I::Begin,
                        Some(slot(owner)?),
                        Some(cursor_slot(g, cursor)?),
                        None,
                        None,
                        None,
                        None,
                    )
                }
                G::Next { cursor, dest } => {
                    let w = g.cursors().get(cursor).ok_or(Mismatch::Catalog)?;
                    if g.result_types().get(dest)
                        != Some(&MapIteratorResultKind::Next {
                            key: w.key,
                            value: w.value,
                        })
                    {
                        return Err(Mismatch::Catalog);
                    }
                    let b = result_slot(g, dest)?;
                    (
                        I::Next,
                        None,
                        Some(cursor_slot(g, cursor)?),
                        None,
                        Some(b),
                        Some(b + 1),
                        Some(b + 2),
                    )
                }
                G::End { cursor } => (
                    I::End,
                    None,
                    Some(cursor_slot(g, cursor)?),
                    None,
                    None,
                    None,
                    None,
                ),
            };
            if (
                a.operation,
                a.owner,
                a.cursor,
                a.dest,
                a.status,
                a.key,
                a.value,
            ) != (op, owner, cursor, dest, status, key, value)
                || a.marker.value != slot(i + 1)?
                || a.offset < previous_end
                || a.marker.start <= a.offset
                || a.marker.end <= a.marker.start
            {
                return Err(Mismatch::Catalog);
            }
            Ok(())
        };
        check().map_err(|m| fail(i, m))?;
        previous_end = a.marker.end;
    }
    Ok(())
}

#[derive(Default)]
struct Bindings {
    owners: BTreeMap<u64, u64>,
    backings: BTreeMap<u64, (u64, u64)>,
    rows: [Option<u64>; ROWS],
    last_owner: u64,
    last_cursor: u64,
}
fn identity(s: &Snapshot, owner: usize) -> Result<u64, Mismatch> {
    s.owners
        .iter()
        .find(|x| x.place == owner)
        .map(|x| x.identity)
        .ok_or(Mismatch::Owner)
}
fn row_for(rows: &[Option<u64>; ROWS], id: u64) -> Result<usize, Mismatch> {
    rows.iter()
        .position(|&x| x == Some(id))
        .ok_or(Mismatch::Descriptor)
}
struct ObservedState<'a> {
    owners: &'a [(u16, u64)],
    tables: &'a [HeapMapTableState],
    maps: &'a [HeapMapMapping],
    cursor: Option<&'a HeapMapIteratorCursor>,
    revisions: &'a [u64; ROWS],
}
impl Bindings {
    fn token(&self, s: &Snapshot, owner: usize) -> Result<u64, Mismatch> {
        self.owners
            .get(&identity(s, owner)?)
            .copied()
            .ok_or(Mismatch::Owner)
    }
    fn base(&self, id: u64) -> Result<(u64, u64), Mismatch> {
        self.backings.get(&id).copied().ok_or(Mismatch::Mapping)
    }
    fn state(
        &self,
        s: &Snapshot,
        c: Option<CursorState>,
        actual: ObservedState<'_>,
    ) -> Result<(), Mismatch> {
        let ObservedState {
            owners,
            tables,
            maps,
            cursor,
            revisions,
        } = actual;
        let mut wanted_owners = Vec::new();
        let mut wanted_tables = Vec::new();
        let mut wanted_revisions = [0; ROWS];
        for o in &s.owners {
            let token = self.token(s, o.place)?;
            wanted_owners.push((slot(o.place)?, token));
            let (base, bytes) = o
                .backing
                .map(|x| self.base(x))
                .transpose()?
                .unwrap_or((0, 0));
            if bytes != o.slots.len() as u64 * SLOT_BYTES {
                return Err(Mismatch::Mapping);
            }
            wanted_tables.push(HeapMapTableState {
                token,
                base,
                capacity_bytes: bytes,
                initialized_bytes: bytes,
            });
            wanted_revisions[row_for(&self.rows, o.identity)?] = o.revision;
        }
        wanted_owners.sort_unstable();
        let mut actual_owners = owners.to_vec();
        actual_owners.sort_unstable();
        if wanted_owners != actual_owners {
            return Err(Mismatch::Owner);
        }
        wanted_tables.sort_by_key(|t| t.token);
        let mut actual_tables = tables.to_vec();
        actual_tables.sort_by_key(|t| t.token);
        if wanted_tables != actual_tables {
            return Err(Mismatch::Mapping);
        }
        if wanted_revisions != *revisions {
            return Err(Mismatch::Revision);
        }
        let mut wanted_maps = reference::mappings(s)
            .map_err(|_| Mismatch::Mapping)?
            .into_iter()
            .map(|m| {
                Ok(HeapMapMapping {
                    base: self.base(m.backing)?.0,
                    bytes: m.bytes,
                })
            })
            .collect::<Result<Vec<_>, Mismatch>>()?;
        wanted_maps.sort_by_key(|m| m.base);
        let mut actual_maps = maps.to_vec();
        actual_maps.sort_by_key(|m| m.base);
        if actual_maps != wanted_maps {
            return Err(Mismatch::Mapping);
        }
        let expected_cursor = if let Some(v) = c {
            let (base, capacity_bytes) = v
                .backing
                .map(|x| self.base(x))
                .transpose()?
                .unwrap_or((0, 0));
            if capacity_bytes != v.capacity as u64 * SLOT_BYTES
                || v.loan.checked_add(1) != Some(self.last_cursor)
            {
                return Err(Mismatch::Cursor);
            }
            Some(HeapMapIteratorCursor {
                token: self.last_cursor,
                owner: self.token(s, v.owner)?,
                base,
                capacity_bytes,
                revision: v.revision,
                position: v.position as u64,
            })
        } else {
            None
        };
        if expected_cursor.as_ref() != cursor {
            return Err(Mismatch::Cursor);
        }
        Ok(())
    }
    fn events(&mut self, expected: &[Event], actual: &[E]) -> Result<(), Mismatch> {
        let mut pos = 0;
        for &e in expected {
            match e {
                Event::Allocate { bytes, backing } => {
                    let Some(E::Allocate { bytes: b, base }) = actual.get(pos) else {
                        return Err(Mismatch::Event);
                    };
                    if *b != bytes {
                        return Err(Mismatch::Event);
                    }
                    match (backing, *base) {
                        (None, None) => {}
                        (Some(id), Some(base)) => {
                            let end = base.checked_add(bytes).ok_or(Mismatch::Mapping)?;
                            if base == 0
                                || !base.is_multiple_of(8)
                                || bytes == 0
                                || self.backings.contains_key(&id)
                                || self
                                    .backings
                                    .values()
                                    .any(|&(b, n)| base < b + n && b < end)
                            {
                                return Err(Mismatch::Mapping);
                            }
                            self.backings.insert(id, (base, bytes));
                        }
                        _ => return Err(Mismatch::Event),
                    }
                    pos += 1;
                }
                Event::Release { backing, bytes } => {
                    let (base, extent) = self.base(backing)?;
                    if bytes != extent || actual.get(pos) != Some(&E::Release { base, bytes }) {
                        return Err(Mismatch::Event);
                    }
                    pos += 1;
                }
                Event::Lane {
                    backing,
                    offset,
                    value,
                    write,
                } => {
                    let (base, len) = self.base(backing)?;
                    if !offset.is_multiple_of(8) || offset.checked_add(8).is_none_or(|x| x > len) {
                        return Err(Mismatch::Event);
                    }
                    for (i, byte) in value.to_le_bytes().into_iter().enumerate() {
                        let address = base.checked_add(offset + i as u64).ok_or(Mismatch::Event)?;
                        if actual.get(pos)
                            != Some(&E::Access {
                                address,
                                byte,
                                write,
                            })
                        {
                            return Err(Mismatch::Event);
                        }
                        pos += 1;
                    }
                }
            }
        }
        if pos != actual.len() {
            return Err(Mismatch::Event);
        }
        Ok(())
    }
}
fn bytes(offset: u16) -> impl Iterator<Item = u16> {
    offset..offset + 8
}
fn sidecar(offsets: &[u16]) -> Vec<u16> {
    offsets.iter().copied().flat_map(bytes).collect()
}
fn map_args(b: &Bindings, s: &Snapshot, o: Op) -> Result<[u64; 4], Mismatch> {
    Ok(match o {
        Op::Empty { .. } => [0; 4],
        Op::Reserve { owner, target, .. } => [b.token(s, owner)?, target, 0, 0],
        Op::Put {
            owner, key, value, ..
        } => [b.token(s, owner)?, key, value, 0],
        Op::Get { owner, key, .. } | Op::Remove { owner, key, .. } => {
            [b.token(s, owner)?, key, 0, 0]
        }
        Op::Drop { owner } => [b.token(s, owner)?, 0, 0, 0],
        Op::Move { source, .. } => [b.token(s, source)?, 0, 0, 0],
    })
}
fn result_words(result: IteratorResult) -> Result<[u64; 3], Mismatch> {
    Ok(match result {
        IteratorResult::Map(r) => [r.status, r.value.map(word).transpose()?.unwrap_or(0), 0],
        IteratorResult::Next {
            present,
            key,
            value,
        } => [u64::from(present), word(key)?, word(value)?],
    })
}
fn check_step(
    b: &mut Bindings,
    w: &reference::Step,
    a: &HeapMapIteratorOperationObservation,
    plan: &HeapMapIteratorPlan,
    i: usize,
) -> Result<(), Mismatch> {
    let site = &plan.sites[i];
    if usize::try_from(a.site).ok() != Some(i) || a.offset != site.offset {
        return Err(Mismatch::Site);
    }
    if a.kind != site.operation {
        return Err(Mismatch::Kind);
    }
    b.state(
        &w.before,
        w.cursor_before,
        ObservedState {
            owners: &a.owners_before,
            tables: &a.table_before,
            maps: &a.before,
            cursor: a.cursor_before.as_ref(),
            revisions: &a.revisions_before,
        },
    )?;
    let args = match w.operation {
        G::Map(op) => map_args(b, &w.before, op)?,
        G::Begin { owner, .. } => [b.token(&w.before, owner)?, 0, 0, 0],
        G::Next { .. } => [
            b.last_cursor,
            STACK_TOP - 16 - u64::from(plan.frame_size)
                + u64::from(plan.slot_offset)
                + 8 * u64::from(site.key.ok_or(Mismatch::Catalog)?),
            0,
            0,
        ],
        G::End { .. } => [b.last_cursor, 0, 0, 0],
    };
    if args != a.args {
        return Err(Mismatch::Arguments);
    }
    let mut descriptor = Vec::new();
    let mut writes = Vec::new();
    let result = match (w.operation, w.outcome) {
        (G::Map(Op::Empty { .. }), Outcome::Created { identity }) => {
            // Actual token frontier starts one and never reuses a retired token.
            let token = b.last_owner.checked_add(1).ok_or(Mismatch::Owner)?;
            if b.owners.insert(identity, token).is_some() {
                return Err(Mismatch::Owner);
            }
            b.last_owner = token;
            let row = b
                .rows
                .iter()
                .position(Option::is_none)
                .ok_or(Mismatch::Descriptor)?;
            b.rows[row] = Some(identity);
            let base = slot(row)? * ROW_BYTES;
            descriptor.extend(base..base + ROW_BYTES);
            descriptor.extend(512..520);
            [token, 0, 0]
        }
        (G::Map(Op::Drop { owner }), Outcome::Dropped) => {
            let id = identity(&w.before, owner)?;
            let row = row_for(&b.rows, id)?;
            if b.owners.remove(&id) != Some(args[0]) {
                return Err(Mismatch::Owner);
            }
            b.rows[row] = None;
            let base = slot(row)? * ROW_BYTES;
            descriptor.extend(base..base + ROW_BYTES);
            writes.extend(bytes(slot(row)? * 8));
            [0; 3]
        }
        (G::Map(Op::Move { .. }), Outcome::Moved) => [args[0], 0, 0],
        (
            G::Map(op),
            Outcome::Result {
                result: IteratorResult::Map(r),
                ..
            },
        ) => {
            let revision_owner = match op {
                Op::Reserve { owner, .. } if r.status == 1 => Some(owner),
                Op::Put { owner, .. } if matches!(r.status, 0 | 1) => Some(owner),
                Op::Remove { owner, .. } if r.status == 1 => Some(owner),
                _ => None,
            };
            if let Some(owner) = revision_owner {
                let row = row_for(&b.rows, identity(&w.before, owner)?)?;
                writes.extend(bytes(slot(row)? * 8));
                if matches!(op, Op::Reserve { .. }) {
                    let base = slot(row)? * ROW_BYTES;
                    descriptor.extend(base + 8..base + ROW_BYTES);
                }
            }
            result_words(IteratorResult::Map(r))?
        }
        (G::Begin { cursor, .. }, Outcome::Began { cursor: c, loan }) if cursor == c => {
            let token = b.last_cursor.checked_add(1).ok_or(Mismatch::Cursor)?;
            if loan.checked_add(1) != Some(token) {
                return Err(Mismatch::Cursor);
            }
            b.last_cursor = token;
            writes = sidecar(&[144, 152, 160, 168, 176, 136, 128]);
            [token, 0, 0]
        }
        (
            G::Next { cursor, .. },
            Outcome::Result {
                result: result @ IteratorResult::Next { .. },
                ..
            },
        ) => {
            let before = w.cursor_before.ok_or(Mismatch::Cursor)?;
            let after = w.cursor_after.ok_or(Mismatch::Cursor)?;
            if before.cursor != cursor || after.cursor != cursor || after.position < before.position
            {
                return Err(Mismatch::Cursor);
            }
            if after.position != before.position {
                writes.extend(bytes(176));
            }
            result_words(result)?
        }
        (G::End { cursor }, Outcome::Ended { cursor: c, loan }) if cursor == c => {
            if loan.checked_add(1) != Some(b.last_cursor) {
                return Err(Mismatch::Cursor);
            }
            writes = sidecar(&[136, 144, 152, 160, 168, 176]);
            [0; 3]
        }
        _ => return Err(Mismatch::Reference),
    };
    if a.result != result {
        return Err(Mismatch::Result);
    }
    if a.descriptor_writes != descriptor {
        return Err(Mismatch::Descriptor);
    }
    if a.sidecar_writes != writes {
        return Err(Mismatch::Sidecar);
    }
    b.events(&w.events, &a.events)?;
    b.state(
        &w.after,
        w.cursor_after,
        ObservedState {
            owners: &a.owners_after,
            tables: &a.table_after,
            maps: &a.after,
            cursor: a.cursor_after.as_ref(),
            revisions: &a.revisions_after,
        },
    )
}

fn records(
    expected: &Evaluation,
    plan: &HeapMapIteratorPlan,
    actual: &[HeapMapIteratorOperationObservation],
) -> Result<Bindings, ComparisonError> {
    if expected.steps.len() != actual.len() {
        return Err(fail(
            expected.steps.len().min(actual.len()),
            Mismatch::StepCount,
        ));
    }
    let mut b = Bindings::default();
    for (i, (w, a)) in expected.steps.iter().zip(actual).enumerate() {
        check_step(&mut b, w, a, plan, i).map_err(|m| fail(i, m))?;
    }
    Ok(b)
}

/// Exact source/response-bound independent reference replay and actual
/// decoded comparison. An incomplete history cannot become a denial or a
/// fabricated cleanup. The caller additionally binds the proof, bytes,
/// catalog and exhaustive response schedule to the retained image.
pub fn compare_iterator_machine(
    graph: &MapIteratorGraph,
    responses: &[ReserveResponse],
    expected: &Evaluation,
    proof_return: Option<Scalar>,
    plan: &HeapMapIteratorPlan,
    actual: &HeapMapIteratorModelRun,
) -> Result<(), ComparisonError> {
    compare_iterator_catalog(graph, plan)?;
    let independent =
        reference::evaluate(graph, responses).map_err(|_| fail(0, Mismatch::Reference))?;
    if &independent != expected {
        return Err(fail(0, Mismatch::Reference));
    }
    let i = expected.steps.len();
    let fail = |m| fail(i, m);
    match actual {
        HeapMapIteratorModelRun::Complete(a) => {
            let b = records(expected, plan, &a.operations)?;
            let Completion::Returned(value) = expected.completion else {
                return Err(fail(Mismatch::Completion));
            };
            let code = graph
                .return_kind()
                .encode(value)
                .map_err(|_| fail(Mismatch::Result))?;
            if proof_return != Some(value)
                || !graph.allowed_returns().contains(&code)
                || a.elf.exit_arg != code
                || a.elf.exit != code as u8
                || i != graph.sites().len()
                || expected.final_cursor.is_some()
                || !expected.final_state.owners.is_empty()
                || !expected.final_state.loans.is_empty()
                || !b.owners.is_empty()
                || b.rows.iter().any(Option::is_some)
            {
                return Err(fail(Mismatch::Completion));
            }
            if a.allocations_consumed != expected.allocations_consumed
                || a.unused_allocations != expected.unused_allocations
            {
                return Err(fail(Mismatch::Allocation));
            }
        }
        HeapMapIteratorModelRun::MissingResponse(a) => {
            let b = records(expected, plan, &a.operations)?;
            let Completion::MissingResponse {
                site,
                owner,
                target,
            } = expected.completion
            else {
                return Err(fail(Mismatch::Completion));
            };
            if proof_return.is_some()
                || site != i
                || usize::try_from(a.site).ok() != Some(i)
                || a.offset != plan.sites.get(i).ok_or(fail(Mismatch::Site))?.offset
                || !matches!(graph.sites().get(i).map(|s|s.operation),Some(G::Map(Op::Reserve{owner:o,target:t,..})) if (o,t)==(owner,target))
            {
                return Err(fail(Mismatch::Completion));
            }
            if a.args
                != [
                    b.token(&expected.final_state, owner).map_err(fail)?,
                    target,
                    0,
                    0,
                ]
                || a.requested_bytes != target * SLOT_BYTES
            {
                return Err(fail(Mismatch::Arguments));
            }
            if a.allocations_consumed != expected.allocations_consumed
                || expected.unused_allocations != 0
            {
                return Err(fail(Mismatch::Allocation));
            }
            b.state(
                &expected.final_state,
                expected.final_cursor,
                ObservedState {
                    owners: &a.owners,
                    tables: &a.tables,
                    maps: &a.mappings,
                    cursor: a.cursor.as_ref(),
                    revisions: &a.revisions,
                },
            )
            .map_err(fail)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ReserveResponse::{Available, Denied};
    use rable_mir::heap_map_graph::lower_map_iterator_source;
    use rable_x86_model::{
        ElfObservation, HeapMapIteratorMissingResponse, HeapMapIteratorObservation,
        HeapMapIteratorSite, HeapMapMarker,
    };

    const SOURCE: &str = r#"
#[verified] fn main()->i16 effects [Alloc] ensures {result==cast::<i16>(0) || result==cast::<i16>(-1)} {
    let mut m:HashMap<u8,i16> = map_empty();
    let mut p:HashMap<bool,u64> = map_empty();
    let g:MapReserveResult = map_try_reserve(&mut m,2);
    let r:MapPutResult<i16> = map_put(&mut m,cast::<u8>(1),cast::<i16>(-1));
    let mut c:MapCursor<u8,i16> = map_iter_begin(&m);
    let n:MapIterResult<u8,i16> = map_iter_next(&mut c);
    let h:MapReserveResult = map_try_reserve(&mut p,2);
    let e:MapIterResult<u8,i16> = map_iter_next(&mut c);
    let f:MapIterResult<u8,i16> = map_iter_next(&mut c);
    map_iter_end(c);
    map_drop(m);
    map_drop(p);
    return n.value;
}
"#;
    fn plan() -> HeapMapIteratorPlan {
        // The layout is a fixed fixture, not derived from the comparator.
        let roles = [
            (I::Map(M::Create), Some(0), None, None, None, None),
            (I::Map(M::Create), Some(1), None, None, None, None),
            (I::Map(M::Reserve), Some(0), None, Some(3), None, None),
            (I::Map(M::Put), Some(0), None, Some(6), None, Some(8)),
            (I::Begin, Some(0), Some(2), None, None, None),
            (I::Next, None, Some(2), Some(9), Some(10), Some(11)),
            (I::Map(M::Reserve), Some(1), None, Some(12), None, None),
            (I::Next, None, Some(2), Some(15), Some(16), Some(17)),
            (I::Next, None, Some(2), Some(18), Some(19), Some(20)),
            (I::End, None, Some(2), None, None, None),
            (I::Map(M::Drop), Some(0), None, None, None, None),
            (I::Map(M::Drop), Some(1), None, None, None, None),
        ];
        HeapMapIteratorPlan {
            frame_size: 176,
            slot_offset: 0,
            slot_words: 22,
            owner_slots: vec![0, 1],
            cursor_slots: vec![2],
            owner_types: vec![
                (
                    HeapMapIteratorScalarKind::U8,
                    HeapMapIteratorScalarKind::I16,
                ),
                (
                    HeapMapIteratorScalarKind::Bool,
                    HeapMapIteratorScalarKind::U64,
                ),
            ],
            marker_slot: 21,
            sites: roles
                .into_iter()
                .enumerate()
                .map(|(i, (operation, owner, cursor, status, key, value))| {
                    let offset = 10 + 20 * i as u32;
                    HeapMapIteratorSite {
                        offset,
                        operation,
                        owner,
                        cursor,
                        dest: None,
                        status,
                        key,
                        value,
                        marker: HeapMapMarker {
                            start: offset + 6,
                            end: offset + 10,
                            value: i as u16 + 1,
                        },
                    }
                })
                .collect(),
        }
    }
    fn base(backing: u64) -> u64 {
        0x10000 + 4096 * backing
    }
    struct Wire {
        owners: Vec<(u16, u64)>,
        tables: Vec<HeapMapTableState>,
        maps: Vec<HeapMapMapping>,
        cursor: Option<HeapMapIteratorCursor>,
        revisions: [u64; ROWS],
    }
    // Synthetic observations exercise rejection only; these are not actual
    // decoded-machine evidence. Fixed fixture owns descriptor rows 0 and 1.
    fn wire(s: &Snapshot, c: Option<CursorState>) -> Wire {
        let mut revisions = [0; ROWS];
        let owners = s
            .owners
            .iter()
            .map(|o| (o.place as u16, o.identity + 1))
            .collect();
        let tables = s
            .owners
            .iter()
            .map(|o| {
                revisions[o.identity as usize] = o.revision;
                let cap = o.slots.len() as u64 * 24;
                HeapMapTableState {
                    token: o.identity + 1,
                    base: o.backing.map(base).unwrap_or(0),
                    capacity_bytes: cap,
                    initialized_bytes: cap,
                }
            })
            .collect();
        let maps = reference::mappings(s)
            .unwrap()
            .into_iter()
            .map(|m| HeapMapMapping {
                base: base(m.backing),
                bytes: m.bytes,
            })
            .collect();
        let cursor = c.map(|c| HeapMapIteratorCursor {
            token: c.loan + 1,
            owner: c.identity + 1,
            base: c.backing.map(base).unwrap_or(0),
            capacity_bytes: c.capacity as u64 * 24,
            revision: c.revision,
            position: c.position as u64,
        });
        Wire {
            owners,
            tables,
            maps,
            cursor,
            revisions,
        }
    }
    fn wire_events(e: &[Event]) -> Vec<E> {
        e.iter()
            .flat_map(|e| match *e {
                Event::Allocate { bytes, backing } => vec![E::Allocate {
                    bytes,
                    base: backing.map(base),
                }],
                Event::Release { bytes, backing } => vec![E::Release {
                    bytes,
                    base: base(backing),
                }],
                Event::Lane {
                    backing,
                    offset,
                    value,
                    write,
                } => value
                    .to_le_bytes()
                    .iter()
                    .enumerate()
                    .map(|(i, &byte)| E::Access {
                        address: base(backing) + offset + i as u64,
                        byte,
                        write,
                    })
                    .collect(),
            })
            .collect()
    }
    fn synthetic(
        ev: &Evaluation,
        p: &HeapMapIteratorPlan,
        choices: &[ReserveResponse],
    ) -> HeapMapIteratorModelRun {
        let mapped = choices.first() == Some(&Available);
        let peer = choices.get(1) == Some(&Available);
        let m_status = if mapped { 1 } else { 2 };
        let p_status = if peer { 1 } else { 2 };
        let ptr = |s: u64| STACK_TOP - 16 - 176 + 8 * s;
        let mut ops = Vec::new();
        for (i, s) in ev.steps.iter().enumerate() {
            let w = wire(&s.before, s.cursor_before);
            let v = wire(&s.after, s.cursor_after);
            let (args, result, descriptor_writes, sidecar_writes) = match i {
                0 => ([0; 4], [1, 0, 0], (0..32).chain(512..520).collect(), vec![]),
                1 => (
                    [0; 4],
                    [2, 0, 0],
                    (32..64).chain(512..520).collect(),
                    vec![],
                ),
                2 => (
                    [1, 2, 0, 0],
                    [m_status, 0, 0],
                    if mapped { (8..32).collect() } else { vec![] },
                    if mapped { (0..8).collect() } else { vec![] },
                ),
                3 => (
                    [1, 1, 65_535, 0],
                    [if mapped { 0 } else { 2 }, 0, 0],
                    vec![],
                    if mapped { (0..8).collect() } else { vec![] },
                ),
                4 => (
                    [1, 0, 0, 0],
                    [1, 0, 0],
                    vec![],
                    [144, 152, 160, 168, 176, 136, 128]
                        .into_iter()
                        .flat_map(|x| x..x + 8)
                        .collect(),
                ),
                5 => (
                    [1, ptr(10), 0, 0],
                    if mapped { [1, 1, 65_535] } else { [0; 3] },
                    vec![],
                    if mapped { (176..184).collect() } else { vec![] },
                ),
                6 => (
                    [2, 2, 0, 0],
                    [p_status, 0, 0],
                    if peer { (40..64).collect() } else { vec![] },
                    if peer { (8..16).collect() } else { vec![] },
                ),
                7 => ([1, ptr(16), 0, 0], [0; 3], vec![], vec![]),
                8 => ([1, ptr(19), 0, 0], [0; 3], vec![], vec![]),
                9 => ([1, 0, 0, 0], [0; 3], vec![], (136..184).collect()),
                10 => ([1, 0, 0, 0], [0; 3], (0..32).collect(), (0..8).collect()),
                11 => ([2, 0, 0, 0], [0; 3], (32..64).collect(), (8..16).collect()),
                _ => panic!("fixture changed"),
            };
            ops.push(HeapMapIteratorOperationObservation {
                site: i as u32,
                offset: p.sites[i].offset,
                kind: p.sites[i].operation,
                args,
                result,
                before: w.maps,
                after: v.maps,
                events: wire_events(&s.events),
                owners_before: w.owners,
                owners_after: v.owners,
                table_before: w.tables,
                table_after: v.tables,
                descriptor_writes,
                cursor_before: w.cursor,
                cursor_after: v.cursor,
                revisions_before: w.revisions,
                revisions_after: v.revisions,
                sidecar_writes,
            });
        }
        match ev.completion {
            Completion::Returned(_) => {
                HeapMapIteratorModelRun::Complete(HeapMapIteratorObservation {
                    elf: ElfObservation {
                        exit: if mapped { 255 } else { 0 },
                        exit_arg: if mapped { 65_535 } else { 0 },
                        instructions: 1000,
                    },
                    operations: ops,
                    allocations_consumed: ev.allocations_consumed,
                    unused_allocations: ev.unused_allocations,
                })
            }
            Completion::MissingResponse {
                site,
                owner,
                target,
            } => {
                let w = wire(&ev.final_state, ev.final_cursor);
                HeapMapIteratorModelRun::MissingResponse(Box::new(HeapMapIteratorMissingResponse {
                    site: site as u32,
                    offset: p.sites[site].offset,
                    args: [owner as u64 + 1, target, 0, 0],
                    operations: ops,
                    allocations_consumed: ev.allocations_consumed,
                    requested_bytes: target * 24,
                    owners: w.owners,
                    tables: w.tables,
                    mappings: w.maps,
                    cursor: w.cursor,
                    revisions: w.revisions,
                }))
            }
        }
    }
    fn proof(ev: &Evaluation) -> Option<Scalar> {
        match ev.completion {
            Completion::Returned(v) => Some(v),
            Completion::MissingResponse { .. } => None,
        }
    }
    #[test]
    fn exact_synthetic_all_full_and_short_rows_and_typed_full_exit() {
        let g = lower_map_iterator_source(SOURCE).unwrap();
        let p = plan();
        for choices in [
            &[][..],
            &[Available],
            &[Denied],
            &[Available, Available],
            &[Available, Denied],
            &[Denied, Available],
            &[Denied, Denied],
        ] {
            let ev = reference::evaluate(&g, choices).unwrap();
            let a = synthetic(&ev, &p, choices);
            compare_iterator_machine(&g, choices, &ev, proof(&ev), &p, &a).unwrap();
        }
    }
    #[test]
    fn rejects_cursor_position_stale_bytes_output_roles_heap_side_effect_and_exit_tampering() {
        let g = lower_map_iterator_source(SOURCE).unwrap();
        let p = plan();
        let choices = [Available, Available];
        let ev = reference::evaluate(&g, &choices).unwrap();
        let HeapMapIteratorModelRun::Complete(a) = synthetic(&ev, &p, &choices) else {
            panic!("complete")
        };
        let reject = |m: HeapMapIteratorObservation, site, mismatch| {
            assert_eq!(
                compare_iterator_machine(
                    &g,
                    &choices,
                    &ev,
                    proof(&ev),
                    &p,
                    &HeapMapIteratorModelRun::Complete(m)
                ),
                Err(fail(site, mismatch))
            );
        };
        let mut m = a.clone();
        m.operations[5].cursor_after.as_mut().unwrap().position = 1;
        reject(m, 5, Mismatch::Cursor);
        let mut m = a.clone();
        m.operations[5].revisions_before[0] = 1;
        reject(m, 5, Mismatch::Revision);
        let mut m = a.clone();
        m.operations[5].args[1] += 8;
        reject(m, 5, Mismatch::Arguments);
        let mut m = a.clone();
        m.operations[5].result[2] = u64::MAX;
        reject(m, 5, Mismatch::Result);
        let mut m = a.clone();
        m.operations[5].events.push(E::Access {
            address: 0x10000,
            byte: 0,
            write: true,
        });
        reject(m, 5, Mismatch::Event);
        let mut m = a.clone();
        m.operations[7].sidecar_writes.push(176);
        reject(m, 7, Mismatch::Sidecar);
        let mut m = a.clone();
        m.operations[7].before[0].bytes[8] = 255;
        reject(m, 7, Mismatch::Mapping);
        let mut m = a.clone();
        m.operations[4].sidecar_writes.swap(0, 8);
        reject(m, 4, Mismatch::Sidecar);
        let mut m = a.clone();
        m.operations[5].offset += 1;
        reject(m, 5, Mismatch::Site);
        let mut m = a.clone();
        m.elf.exit_arg = 255;
        reject(m, 12, Mismatch::Completion);
        let mut wrong = p.clone();
        wrong.sites[5].key = Some(11);
        assert!(compare_iterator_catalog(&g, &wrong).is_err());
        let mut wrong = p.clone();
        wrong.owner_types[0].1 = HeapMapIteratorScalarKind::U64;
        assert!(compare_iterator_catalog(&g, &wrong).is_err());
        let mut forged = ev.clone();
        forged.steps[5].cursor_after.as_mut().unwrap().position = 1;
        assert_eq!(
            compare_iterator_machine(
                &g,
                &choices,
                &forged,
                proof(&ev),
                &p,
                &HeapMapIteratorModelRun::Complete(a)
            ),
            Err(fail(0, Mismatch::Reference))
        );
    }
    #[test]
    fn rejects_missing_response_with_live_cursor_changed_or_fabricated_cleanup() {
        let g = lower_map_iterator_source(SOURCE).unwrap();
        let p = plan();
        let choices = [Available];
        let ev = reference::evaluate(&g, &choices).unwrap();
        let HeapMapIteratorModelRun::MissingResponse(a) = synthetic(&ev, &p, &choices) else {
            panic!("missing")
        };
        assert_eq!(a.site, 6);
        assert_eq!(a.cursor.as_ref().unwrap().position, 2);
        let reject = |m: Box<HeapMapIteratorMissingResponse>, mismatch| {
            assert_eq!(
                compare_iterator_machine(
                    &g,
                    &choices,
                    &ev,
                    None,
                    &p,
                    &HeapMapIteratorModelRun::MissingResponse(m)
                ),
                Err(fail(6, mismatch))
            )
        };
        let mut m = a.clone();
        m.cursor = None;
        reject(m, Mismatch::Cursor);
        let mut m = a.clone();
        m.revisions[0] = 0;
        reject(m, Mismatch::Revision);
        let mut m = a.clone();
        m.requested_bytes += 24;
        reject(m, Mismatch::Arguments);
        let mut m = a.clone();
        m.owners.clear();
        reject(m, Mismatch::Owner);
        let mut m = a.clone();
        m.allocations_consumed = 2;
        reject(m, Mismatch::Allocation);
        let mut m = a;
        m.offset += 1;
        reject(m, Mismatch::Completion);
    }
}

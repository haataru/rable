//! Separate dynamic fixed-array Copy planner. Every dynamic index is an
//! exact initialized original i64/u64 local, with its adjacent original
//! Bounds check. Finite, typed arms avoid raw machine address arithmetic.
use super::*;

#[derive(Debug)]
pub(in super::super) struct DynamicAccess<'p> {
    pub(in super::super) array: Region<'p>,
    pub(in super::super) index: &'p Expr,
    pub(in super::super) index_local: usize,
    pub(in super::super) index_kind: WordKind,
    pub(in super::super) guard: GuardSite,
    pub(in super::super) predicate: &'p Expr,
    pub(in super::super) length: usize,
    pub(in super::super) stride: usize,
    pub(in super::super) suffix: Vec<usize>,
    pub(in super::super) shape: CopyShape<'p>,
    /// One exact typed source Region per actual valid integer index, in
    /// ascending order. A later emitter must guard full index and select
    /// ONLY that arm. No fallback, wrapping, pointer, or out-of-range arm.
    pub(in super::super) arms: Vec<Region<'p>>,
}
#[derive(Debug)]
pub(in super::super) enum DynamicStep<'p> {
    Static(CopyStep<'p>),
    /// One selected complete value is copied to disjoint stage, then the
    /// exact static destination is committed. Never write directly from
    /// the dynamic arm even if source/destination share the root.
    Read {
        destination: Region<'p>,
        access: DynamicAccess<'p>,
    },
    /// Fill the entire disjoint RHS stage in original MIR order BEFORE
    /// reading/selecting the destination index and committing one arm.
    Write {
        destination: DynamicAccess<'p>,
        value: Stage<'p>,
    },
}
#[derive(Debug)]
pub(in super::super) struct DynamicBlock<'p> {
    pub(in super::super) steps: Vec<DynamicStep<'p>>,
    pub(in super::super) tail: CopyTail<'p>,
}
#[derive(Debug)]
pub(in super::super) struct DynamicPlan<'p> {
    pub(in super::super) proof: &'p VerifiedProgram,
    pub(in super::super) frame: CopyFrame<'p>,
    pub(in super::super) entry: BlockId,
    pub(in super::super) blocks: Vec<DynamicBlock<'p>>,
    pub(in super::super) stage_words: usize,
    pub(in super::super) scalar_words: usize,
}

fn bounds_predicate(index: &Expr, length: usize) -> Expr {
    let lit = |n| Expr {
        ty: index.ty.clone(),
        kind: ExprKind::Int(n),
    };
    bool_binary(
        BinOp::And,
        bool_binary(BinOp::Ge, index.clone(), lit(0)),
        bool_binary(BinOp::Lt, index.clone(), lit(length as i128)),
    )
}

fn access<'p>(
    p: &mut Planner<'p>,
    array: Region<'p>,
    index: &'p Expr,
    suffix: Vec<usize>,
    guard: Option<Adjacent<'p>>,
) -> Result<DynamicAccess<'p>, String> {
    let Ty::Array(_, length) = array.shape.ty() else {
        return Err(error("dynamic index base lacks exact array type"));
    };
    let length = *length;
    if !(1..=32).contains(&length) || suffix.len() > MAX_DEPTH {
        return Err(error("unsupported dynamic array extent or suffix depth"));
    }
    let ExprKind::Local(index_local) = index.kind else {
        return Err(error("dynamic index must be exact materialized local"));
    };
    if !matches!(index.ty, Ty::I64 | Ty::U64)
        || p.source.locals.get(index_local).map(|local| &local.ty) != Some(&index.ty)
    {
        return Err(error("dynamic index local identity/type differs"));
    }
    let index_kind =
        WordKind::from_ty(&index.ty).map_err(|_| error("invalid dynamic index word"))?;
    let check = guard.ok_or_else(|| error("dynamic index lacks adjacent source Bounds check"))?;
    if check.site.kind != CheckKind::Bounds || *check.predicate != bounds_predicate(index, length) {
        return Err(error("dynamic index exact Bounds predicate differs"));
    }
    let stride = array.shape.element(0)?.shape.word_count();
    if stride == 0 || length.checked_mul(stride) != Some(array.shape.word_count()) {
        return Err(error(
            "dynamic array has unsupported or inconsistent stride",
        ));
    }
    let mut arms = Vec::new();
    for i in 0..length {
        p.budget(suffix.len())?;
        let mut selected = array.element(i)?;
        for &field in &suffix {
            selected = selected.field(field)?;
        }
        arms.push(selected);
    }
    let shape = arms[0].shape.clone();
    p.stage_words = p.stage_words.max(shape.word_count());
    Ok(DynamicAccess {
        array,
        index,
        index_local,
        index_kind,
        guard: check.site,
        predicate: check.predicate,
        length,
        stride,
        suffix,
        shape,
        arms,
    })
}

// Only a single dynamic index in a projection over a materialized ordinary
// local-root base, followed by static fields. Runtime MIR materializes each
// index in its own statement, so more than one in this expression is outside
// the initial scope rather than sharing a check or skipping evaluation.
fn read_access<'p>(
    p: &mut Planner<'p>,
    value: &'p Expr,
    guard: Option<Adjacent<'p>>,
) -> Result<Option<DynamicAccess<'p>>, String> {
    let mut e = value;
    let mut suffix = Vec::new();
    while let ExprKind::Field(base, index) = &e.kind {
        if suffix.len() >= MAX_DEPTH {
            return Err(error("dynamic projection depth"));
        }
        let shape = CopyShape::new(&base.ty)?;
        if shape.field(*index)?.shape.ty() != &e.ty {
            return Err(error("dynamic suffix field type differs"));
        }
        suffix.push(*index);
        e = base;
    }
    let ExprKind::Index(base, index) = &e.kind else {
        return Ok(None);
    };
    if !matches!(index.kind, ExprKind::Local(_)) {
        return Ok(None);
    }
    suffix.reverse();
    let array = p.projection(base, 0, &mut None, &mut vec![])?;
    if array.shape.element(0)?.shape.ty() != &e.ty {
        return Err(error("selected element nominal type differs"));
    }
    let a = access(p, array, index, suffix, guard)?;
    if a.shape.ty() != &value.ty {
        return Err(error("selected read type differs"));
    }
    Ok(Some(a))
}
fn write_access<'p>(
    p: &mut Planner<'p>,
    place: &'p Place,
    guard: Option<Adjacent<'p>>,
) -> Result<Option<DynamicAccess<'p>>, String> {
    let (array, index) = match place {
        Place::Index { local, index } if matches!(index.kind, ExprKind::Local(_)) => {
            (p.local(*local)?, index)
        }
        Place::FieldIndex { local, path, index } if matches!(index.kind, ExprKind::Local(_)) => {
            (p.field_path(*local, path)?, index)
        }
        _ => return Ok(None),
    };
    if !p.source.locals[array.local].mutable {
        return Err(error("dynamic store needs exact mutable owning local"));
    }
    Ok(Some(access(p, array, index, vec![], guard)?))
}

fn same_region(a: &Region<'_>, b: &Region<'_>) -> bool {
    a.local == b.local
        && a.first_word == b.first_word
        && a.path == b.path
        && a.whole == b.whole
        && a.shape.ty() == b.shape.ty()
        && a.shape.lanes() == b.shape.lanes()
}
fn same_access(a: &DynamicAccess<'_>, b: &DynamicAccess<'_>) -> bool {
    same_region(&a.array, &b.array)
        && std::ptr::eq(a.index, b.index)
        && a.index_local == b.index_local
        && a.index_kind == b.index_kind
        && a.guard == b.guard
        && std::ptr::eq(a.predicate, b.predicate)
        && a.length == b.length
        && a.stride == b.stride
        && a.suffix == b.suffix
        && a.shape.ty() == b.shape.ty()
        && a.arms.len() == b.arms.len()
        && a.arms.iter().zip(&b.arms).all(|(a, b)| same_region(a, b))
}

fn assignment<'p>(
    p: &mut Planner<'p>,
    place: &'p Place,
    value: &'p Expr,
    adjacent: Option<Adjacent<'p>>,
    dead: bool,
) -> Result<DynamicStep<'p>, String> {
    if let Some(destination) = write_access(p, place, adjacent)? {
        if dead {
            return Err(error("dead dynamic store is outside initial route"));
        }
        let value = p.value(value, None)?;
        if value.shape.ty() != destination.shape.ty() {
            return Err(error("dynamic store nominal type differs"));
        }
        return Ok(DynamicStep::Write { destination, value });
    }
    if let Some(access) = read_access(p, value, adjacent)? {
        if dead {
            return Err(error("dead dynamic read is outside initial route"));
        }
        let (destination, bound) = p.place(place, &mut None)?;
        if bound.is_some() || destination.shape.ty() != access.shape.ty() {
            return Err(error(
                "dynamic read needs independently materialized matching destination",
            ));
        }
        return Ok(DynamicStep::Read {
            destination,
            access,
        });
    }
    let mut guard = adjacent;
    let (destination, destination_bound) = p.place(place, &mut guard)?;
    let value = p.value(value, guard)?;
    if destination.shape.ty() != value.shape.ty() {
        return Err(error("static assignment nominal type differs"));
    }
    Ok(DynamicStep::Static(CopyStep::Assign {
        destination,
        value,
        destination_bound,
    }))
}

fn rebind(plan: &DynamicPlan<'_>) -> Result<(), String> {
    let source = &plan.proof.program().functions[0];
    if !std::ptr::eq(plan.frame.source(), source)
        || source.entry != plan.entry
        || source.blocks.len() != plan.blocks.len()
        || plan.stage_words.checked_add(plan.scalar_words) != Some(plan.frame.scratch_words())
    {
        return Err(error("dynamic plan not exact source/frame"));
    }
    let mut p = Planner {
        source,
        locals: CopyFrame::from_proof(plan.proof, 0, 0)?,
        stage_words: 0,
        scalar_words: 0,
        nodes: 0,
    };
    let check_guard = |guards: Vec<GuardSite>, adjacent: Option<GuardSite>| {
        if guards.len() > 1 || guards.first().is_some_and(|g| Some(*g) != adjacent) {
            Err(error("static operation detached source guard"))
        } else {
            Ok(())
        }
    };
    for (id, (src, block)) in source.blocks.iter().zip(&plan.blocks).enumerate() {
        if plan.proof.block_unreachable("main", id) {
            if !block.steps.is_empty() || !matches!(block.tail, CopyTail::Trap) {
                return Err(error("dead source block not exact trap"));
            }
            continue;
        }
        if src.statements.len() != block.steps.len() {
            return Err(error("dynamic statement count differs"));
        }
        let mut adjacent = None;
        for (index, (statement, step)) in src.statements.iter().zip(&block.steps).enumerate() {
            match (statement, step) {
                (
                    Statement::Check {
                        id: check,
                        kind,
                        predicate,
                        ..
                    },
                    DynamicStep::Static(CopyStep::Check(site)),
                ) if site.id == *check
                    && site.kind == *kind
                    && site.block == id
                    && site.statement == index
                    && plan.proof.check_proved("main", *check) =>
                {
                    adjacent = Some(Adjacent {
                        site: *site,
                        predicate,
                    })
                }
                (
                    Statement::Assign { place, value },
                    DynamicStep::Read {
                        destination,
                        access: a,
                    },
                ) => {
                    let expected = read_access(&mut p, value, adjacent.take())?
                        .ok_or_else(|| error("source dynamic read absent"))?;
                    let (dest, guard) = p.place(place, &mut None)?;
                    if guard.is_some()
                        || !same_access(a, &expected)
                        || !same_region(destination, &dest)
                    {
                        return Err(error("dynamic read/source arm identity differs"));
                    }
                }
                (
                    Statement::Assign { place, value },
                    DynamicStep::Write {
                        destination: a,
                        value: stage,
                    },
                ) => {
                    let expected = write_access(&mut p, place, adjacent.take())?
                        .ok_or_else(|| error("source dynamic write absent"))?;
                    if !same_access(a, &expected)
                        || stage.shape.ty() != &value.ty
                        || !guard_sites(stage).is_empty()
                    {
                        return Err(error("dynamic write/source arm or stage identity differs"));
                    }
                }
                (
                    Statement::Assign { place, value },
                    DynamicStep::Static(CopyStep::Assign {
                        destination,
                        value: stage,
                        destination_bound,
                    }),
                ) => {
                    let mut guard = adjacent.take();
                    let original_site = guard.map(|g| g.site);
                    let (dest, bound) = p.place(place, &mut guard)?;
                    if !same_region(&dest, destination)
                        || &bound != destination_bound
                        || stage.shape.ty() != &value.ty
                    {
                        return Err(error("static source assignment identity differs"));
                    }
                    let mut sites = guard_sites(stage);
                    if let Some(site) = destination_bound {
                        sites.push(*site);
                    }
                    check_guard(sites, original_site)?;
                }
                _ => return Err(error("dynamic source statement differs")),
            }
        }
        match (&src.terminator, &block.tail) {
            (Terminator::Goto(to), CopyTail::Jump(actual)) if to == actual => {}
            (
                Terminator::Branch {
                    then_block,
                    else_block,
                    ..
                },
                CopyTail::Branch { condition, yes, no },
            ) if then_block == yes && else_block == no => {
                check_guard(guard_sites(condition), adjacent.map(|g| g.site))?
            }
            (Terminator::Return(original), CopyTail::Return(value))
                if &original.ty == value.shape.ty() =>
            {
                check_guard(guard_sites(value), adjacent.map(|g| g.site))?
            }
            _ => return Err(error("dynamic source terminator differs")),
        }
    }
    Ok(())
}

fn initialized_access(
    plan: &DynamicPlan<'_>,
    a: &DynamicAccess<'_>,
    state: &BTreeSet<usize>,
) -> Result<(), String> {
    if !state.contains(&a.index_local) || !state.contains(&a.array.local) {
        return Err(error("dynamic index or complete owner not initialized"));
    }
    rebind_region(&plan.frame, &a.array)?;
    if WordKind::from_ty(plan.frame.local(a.index_local)?.shape().ty()).ok() != Some(a.index_kind)
        || a.shape.word_count() > plan.stage_words
        || a.arms.len() != a.length
    {
        return Err(error("dynamic access geometry differs"));
    }
    for arm in &a.arms {
        rebind_region(&plan.frame, arm)?;
        if arm.shape.ty() != a.shape.ty() || arm.local != a.array.local {
            return Err(error("dynamic arm nominal/owner identity differs"));
        }
    }
    Ok(())
}
fn commit(
    plan: &DynamicPlan<'_>,
    destination: &Region<'_>,
    shape: &CopyShape<'_>,
    state: &mut BTreeSet<usize>,
) -> Result<(), String> {
    rebind_region(&plan.frame, destination)?;
    if destination.shape.ty() != shape.ty() {
        return Err(error("dynamic commit nominal type differs"));
    }
    if destination.whole {
        state.insert(destination.local);
    } else if !state.contains(&destination.local) {
        return Err(error("partial dynamic commit before initialized root"));
    }
    Ok(())
}
fn validate_flow_dynamic(plan: &DynamicPlan<'_>) -> Result<(), String> {
    let n = plan.blocks.len();
    let mut incoming = vec![0usize; n];
    for block in &plan.blocks {
        for to in edges(&block.tail) {
            if to >= n {
                return Err(error("invalid dynamic CFG target"));
            }
            if !matches!(plan.blocks[to].tail, CopyTail::Trap) {
                incoming[to] += 1;
            }
        }
    }
    if incoming[plan.entry] != 0 || matches!(plan.blocks[plan.entry].tail, CopyTail::Trap) {
        return Err(error("invalid dynamic entry"));
    }
    let validate = |stage: &Stage<'_>, state: &BTreeSet<usize>| {
        validate_stage_banks(
            &plan.frame,
            plan.stage_words,
            plan.scalar_words,
            stage,
            state,
        )
    };
    let mut queue = VecDeque::from([plan.entry]);
    let mut states = vec![None; n];
    states[plan.entry] = Some(BTreeSet::new());
    let mut visited = 0;
    while let Some(id) = queue.pop_front() {
        let mut state = states[id]
            .take()
            .ok_or_else(|| error("missing dynamic initialization state"))?;
        let block = &plan.blocks[id];
        visited += 1;
        for step in &block.steps {
            match step {
                DynamicStep::Static(CopyStep::Check(_)) => {}
                DynamicStep::Static(CopyStep::Assign {
                    destination, value, ..
                }) => {
                    validate(value, &state)?;
                    commit(plan, destination, &value.shape, &mut state)?;
                }
                DynamicStep::Read {
                    destination,
                    access: a,
                } => {
                    initialized_access(plan, a, &state)?;
                    commit(plan, destination, &a.shape, &mut state)?;
                }
                DynamicStep::Write {
                    destination: a,
                    value,
                } => {
                    validate(value, &state)?;
                    initialized_access(plan, a, &state)?;
                    if value.shape.ty() != a.shape.ty() {
                        return Err(error("write stage nominal shape differs"));
                    }
                }
            }
        }
        match &block.tail {
            CopyTail::Return(value) => {
                validate(value, &state)?;
                if WordKind::from_ty(value.shape.ty()).ok() != Some(plan.frame.result()) {
                    return Err(error("dynamic plan return type differs"));
                }
            }
            CopyTail::Branch { condition, .. } => {
                validate(condition, &state)?;
                if condition.shape.ty() != &Ty::Bool {
                    return Err(error("dynamic plan condition type differs"));
                }
            }
            CopyTail::Jump(_) => {}
            CopyTail::Trap => return Err(error("dead block in live dynamic flow")),
        }
        for to in edges(&block.tail) {
            if matches!(plan.blocks[to].tail, CopyTail::Trap) {
                continue;
            }
            if let Some(s) = &mut states[to] {
                s.retain(|local| state.contains(local));
            } else {
                states[to] = Some(state.clone());
            }
            incoming[to] = incoming[to]
                .checked_sub(1)
                .ok_or_else(|| error("invalid dynamic predecessor"))?;
            if incoming[to] == 0 {
                queue.push_back(to);
            }
        }
    }
    if visited
        != plan
            .blocks
            .iter()
            .filter(|b| !matches!(b.tail, CopyTail::Trap))
            .count()
    {
        return Err(error("cyclic or disconnected live dynamic CFG"));
    }
    Ok(())
}

/// Separate exact-proof route. Existing `plan_copy` rejects dynamic indices
/// as before. No arbitrary target/image, machine emission, or public gate.
pub(in super::super) fn plan_dynamic_copy(
    proof: &VerifiedProgram,
) -> Result<DynamicPlan<'_>, String> {
    let [source] = proof.program().functions.as_slice() else {
        return Err(error("closed single main required"));
    };
    if source.blocks.len() > MAX_BLOCKS {
        return Err(error("dynamic CFG budget"));
    }
    let mut p = Planner {
        source,
        locals: CopyFrame::from_proof(proof, 0, 0)?,
        stage_words: 0,
        scalar_words: 0,
        nodes: 0,
    };
    let mut blocks = Vec::new();
    let mut ids = BTreeSet::new();
    let mut dynamic_sites = 0;
    for (id, block) in source.blocks.iter().enumerate() {
        let dead = proof.block_unreachable("main", id);
        let mut steps = Vec::new();
        let mut adjacent = None;
        for (index, statement) in block.statements.iter().enumerate() {
            p.budget(0)?;
            match statement {
                Statement::Call { .. } => return Err(error("calls outside dynamic Copy route")),
                Statement::Check {
                    id: check,
                    kind,
                    predicate,
                    ..
                } => {
                    if !ids.insert(*check)
                        || (!dead && !proof.check_proved("main", *check))
                        || predicate.ty != Ty::Bool
                    {
                        return Err(error("dynamic source check not proved"));
                    }
                    let site = GuardSite {
                        block: id,
                        statement: index,
                        id: *check,
                        kind: *kind,
                    };
                    adjacent = Some(Adjacent { site, predicate });
                    if !dead {
                        steps.push(DynamicStep::Static(CopyStep::Check(site)));
                    }
                }
                Statement::Assign { place, value } => {
                    let step = assignment(&mut p, place, value, adjacent.take(), dead)?;
                    if !dead {
                        if !matches!(step, DynamicStep::Static(_)) {
                            dynamic_sites += 1;
                        }
                        steps.push(step);
                    }
                }
            }
        }
        let tail = match &block.terminator {
            Terminator::Goto(to) if *to < source.blocks.len() => CopyTail::Jump(*to),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } if *then_block < source.blocks.len() && *else_block < source.blocks.len() => {
                CopyTail::Branch {
                    condition: p.value(condition, adjacent.take())?,
                    yes: *then_block,
                    no: *else_block,
                }
            }
            Terminator::Return(value) => CopyTail::Return(p.value(value, adjacent.take())?),
            Terminator::Unreachable if dead => CopyTail::Trap,
            _ => return Err(error("unsupported dynamic source terminator")),
        };
        blocks.push(DynamicBlock {
            steps,
            tail: if dead { CopyTail::Trap } else { tail },
        });
    }
    if dynamic_sites == 0 {
        return Err(error("no live original dynamic index"));
    }
    let frame = CopyFrame::from_proof(
        proof,
        0,
        p.stage_words
            .checked_add(p.scalar_words)
            .ok_or_else(|| error("dynamic scratch extent overflow"))?,
    )?;
    let plan = DynamicPlan {
        proof,
        frame,
        entry: source.entry,
        blocks,
        stage_words: p.stage_words,
        scalar_words: p.scalar_words,
    };
    rebind(&plan)?;
    validate_flow_dynamic(&plan)?;
    Ok(plan)
}

#[cfg(test)]
mod tests {
    use super::*;

    const COPY_ALIAS: &str = "#[verified] #[total] fn main()->u16 ensures{result==42}{let mut a:[u16;3]=[7,9,42];let i:u64=1;let j:u64=2;a[i]=a[j];return a[i];}";
    const RECORD_ARRAY: &str = "struct Cell{x:u16,valid:bool} struct State{cells:[Cell;2],tag:u8} #[verified] #[total] fn main()->u16 ensures{result==42}{let mut s:State=new State{cells:[new Cell{x:7,valid:false},new Cell{x:42,valid:true}],tag:1};let i:i64=0;let j:i64=1;s.cells[i]=s.cells[j];return s.cells[i].x;}";
    fn verify(source: &str) -> Result<VerifiedProgram, String> {
        let ast = rable_syntax::parse(source).map_err(|why| format!("{why:?}"))?;
        let mir = rable_mir::lower(&ast).map_err(|why| format!("{why:?}"))?;
        rable_logic::verify(&mir)
            .verified
            .ok_or_else(|| "original proof absent".into())
    }
    fn accesses<'a, 'p>(plan: &'a DynamicPlan<'p>) -> Vec<&'a DynamicAccess<'p>> {
        plan.blocks
            .iter()
            .flat_map(|b| &b.steps)
            .filter_map(|s| match s {
                DynamicStep::Read { access, .. }
                | DynamicStep::Write {
                    destination: access,
                    ..
                } => Some(access),
                _ => None,
            })
            .collect()
    }
    fn check_arms(plan: &DynamicPlan<'_>, a: &DynamicAccess<'_>) {
        let source = &plan.proof.program().functions[0];
        assert_eq!(source.locals[a.index_local].ty, a.index.ty);
        assert_eq!(a.guard.kind, CheckKind::Bounds);
        assert!(plan.proof.check_proved("main", a.guard.id));
        let Statement::Check { predicate, .. } =
            &source.blocks[a.guard.block].statements[a.guard.statement]
        else {
            panic!("wrong guard source")
        };
        assert!(std::ptr::eq(a.predicate, predicate));
        assert_eq!(*a.predicate, bounds_predicate(a.index, a.length));
        assert_eq!(a.arms.len(), a.length);
        assert_eq!(a.array.shape.word_count(), a.length * a.stride);
        for (i, arm) in a.arms.iter().enumerate() {
            assert_eq!(arm.local, a.array.local);
            let mut path = a.array.path.clone();
            path.push(ProjectionStep::Element(i));
            path.extend(a.suffix.iter().copied().map(ProjectionStep::Field));
            assert_eq!(arm.path, path);
            assert!(arm.first_word >= a.array.first_word + i * a.stride);
            assert!(
                arm.first_word + arm.shape.word_count() <= a.array.first_word + (i + 1) * a.stride
            );
            assert!(arm.first_word + arm.shape.word_count() <= plan.frame.local_words());
            assert_eq!(arm.shape.ty(), a.shape.ty());
        }
    }
    #[test]
    fn dynamic_same_root_read_then_write_has_complete_staged_value_and_all_arms() {
        let proof = verify(COPY_ALIAS).unwrap();
        assert!(plan_copy(&proof).is_err());
        let plan = plan_dynamic_copy(&proof).unwrap();
        assert_eq!(plan.stage_words, 3);
        let all = accesses(&plan);
        assert_eq!(all.len(), 3);
        for a in all {
            assert_eq!(a.stride, 1);
            assert_eq!(a.length, 3);
            assert_eq!(a.index.ty, Ty::U64);
            check_arms(&plan, a);
        }
        let kinds: Vec<_> = plan
            .blocks
            .iter()
            .flat_map(|b| &b.steps)
            .filter_map(|s| match s {
                DynamicStep::Read { .. } => Some('r'),
                DynamicStep::Write { value, .. } => {
                    assert_eq!(value.shape.word_count(), 1);
                    Some('w')
                }
                _ => None,
            })
            .collect();
        assert_eq!(kinds, ['r', 'w', 'r']);
    }
    #[test]
    fn signed_nested_record_arrays_have_exact_nominal_stride_and_relative_paths() {
        let proof = verify(RECORD_ARRAY).unwrap();
        assert!(plan_copy(&proof).is_err());
        let plan = plan_dynamic_copy(&proof).unwrap();
        assert_eq!(plan.stage_words, 5);
        for a in accesses(&plan) {
            assert_eq!(a.length, 2);
            assert_eq!(a.stride, 2);
            assert_eq!(a.index.ty, Ty::I64);
            assert_eq!(a.array.path, [ProjectionStep::Field(0)]);
            check_arms(&plan, a);
        }
    }
    #[test]
    fn changed_index_guard_and_same_layout_wrong_arm_are_rejected() {
        let proof = verify(COPY_ALIAS).unwrap();
        let mut plan = plan_dynamic_copy(&proof).unwrap();
        let a = plan
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.steps)
            .find_map(|s| match s {
                DynamicStep::Read { access, .. } => Some(access),
                _ => None,
            })
            .unwrap();
        a.guard.statement += 1;
        assert!(rebind(&plan).is_err());
        let mut plan = plan_dynamic_copy(&proof).unwrap();
        let a = plan
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.steps)
            .find_map(|s| match s {
                DynamicStep::Read { access, .. } => Some(access),
                _ => None,
            })
            .unwrap();
        a.arms.swap(0, 1);
        assert!(rebind(&plan).is_err());
        let mut plan = plan_dynamic_copy(&proof).unwrap();
        let a = plan
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.steps)
            .find_map(|s| match s {
                DynamicStep::Read { access, .. } => Some(access),
                _ => None,
            })
            .unwrap();
        a.index_local = usize::MAX;
        assert!(rebind(&plan).is_err());
    }
    #[test]
    fn dynamic_read_needs_both_index_and_complete_array_initialized() {
        let proof = verify(COPY_ALIAS).unwrap();
        for root in [true, false] {
            let mut plan = plan_dynamic_copy(&proof).unwrap();
            let id = if root {
                accesses(&plan)[0].array.local
            } else {
                accesses(&plan)[0].index_local
            };
            for b in &mut plan.blocks {
                b.steps.retain(|s|!matches!(s,DynamicStep::Static(CopyStep::Assign{destination,..}) if destination.local==id));
            }
            assert!(validate_flow_dynamic(&plan).is_err());
        }
    }
    #[test]
    fn already_proved_other_check_kind_does_not_authorize_dynamic_index() {
        let proof = verify(COPY_ALIAS).unwrap();
        let mut original = proof.program().clone();
        let check = original.functions[0]
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.statements)
            .find(|s| {
                matches!(
                    s,
                    Statement::Check {
                        kind: CheckKind::Bounds,
                        ..
                    }
                )
            })
            .unwrap();
        let Statement::Check { kind, .. } = check else {
            unreachable!()
        };
        *kind = CheckKind::Assertion;
        if let Some(reproved) = rable_logic::verify(&original).verified {
            assert!(plan_dynamic_copy(&reproved).is_err());
        }
        assert!(plan_dynamic_copy(&proof).is_ok());
    }
    #[test]
    fn fixed_route_unchanged_and_negative_index_not_proved() {
        let proof=verify("#[verified] #[total] fn main()->u8 ensures{result==42}{let a:[u8;2]=[7,42];return a[1];}").unwrap();
        assert!(plan_copy(&proof).is_ok());
        assert!(plan_dynamic_copy(&proof).is_err());
        assert!(verify("#[verified] #[total] fn main()->u8 ensures{result==42}{let a:[u8;2]=[7,42];let i:i64=-1;return a[i];}").is_err());
    }
}

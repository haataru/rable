//! Selected original ordinary Copy call body plan. Reuses the existing
//! shape/stage/scalar planner and exact call ABI. Only actual checked line
//! callback authority, no fabricated parameterless Program or erased requires.
use super::*;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
pub(in super::super) mod fold;
#[cfg(any(test, feature = "own-o0-stream-report-model"))]
pub(in super::super) mod stream;
use crate::o0::{
    copy_abi::SelectedLocals,
    copy_call_abi::{ReturnKind, SiteResult},
};
#[cfg(any(test, feature = "own-o0-line-report-model"))]
use crate::o0::{copy_call_abi::SelectedCallAbi, line_callback_plan as line};
use std::collections::BTreeMap;

type R<T> = Result<T, String>;
#[derive(Debug)]
pub(in super::super) enum Value<'p> {
    Staged {
        original: &'p Expr,
        stage: Stage<'p>,
    },
    /// A projected scalar widening, e.g. the ORIGINAL generated report
    /// selector's cast<u64>(reply.status). Exact full-word representation is
    /// already canonical for both kinds; no fake local or expression rewrite.
    WidenProjection {
        original: &'p Expr,
        from: Region<'p>,
        source_kind: WordKind,
        target_kind: WordKind,
        shape: CopyShape<'p>,
        bounds: Vec<GuardSite>,
    },
}
impl<'p> Value<'p> {
    pub(in super::super) fn original(&self) -> &'p Expr {
        match self {
            Self::Staged { original, .. } | Self::WidenProjection { original, .. } => original,
        }
    }
    pub(in super::super) fn shape(&self) -> &CopyShape<'p> {
        match self {
            Self::Staged { stage, .. } => &stage.shape,
            Self::WidenProjection { shape, .. } => shape,
        }
    }
    fn guards(&self) -> Vec<GuardSite> {
        match self {
            Self::Staged { stage, .. } => guard_sites(stage),
            Self::WidenProjection { bounds, .. } => bounds.clone(),
        }
    }
}
fn total_widen(source: WordKind, target: WordKind) -> R<()> {
    let (a, b) = source
        .bounds()
        .map_err(|why| error(&format!("projected source bounds: {why:?}")))?;
    let (c, d) = target
        .bounds()
        .map_err(|why| error(&format!("projected target bounds: {why:?}")))?;
    if a < c || b > d {
        return Err(error("projected cast is not an exact total widening"));
    }
    for value in [a, b] {
        let bits = source
            .encode(MathValue::Integer(value))
            .map_err(|why| error(&format!("projected source encoding: {why:?}")))?;
        if source.checked_cast(bits, target).ok() != Some(bits) {
            return Err(error("projected widening changes canonical full word"));
        }
    }
    Ok(())
}
fn value<'p>(
    p: &mut Planner<'p, SelectedLocals<'p>>,
    e: &'p Expr,
    mut adjacent: Option<Adjacent<'p>>,
) -> R<Value<'p>> {
    if let ExprKind::Cast(operand) = &e.kind
        && matches!(operand.kind, ExprKind::Field(..) | ExprKind::Index(..))
    {
        p.budget(0)?;
        let source_kind = WordKind::from_ty(&operand.ty)
            .map_err(|_| error("projected source type not a scalar"))?;
        let target_kind =
            WordKind::from_ty(&e.ty).map_err(|_| error("projected target type not a scalar"))?;
        total_widen(source_kind, target_kind)?;
        let mut bounds = vec![];
        let from = p.projection(operand, 1, &mut adjacent, &mut bounds)?;
        let shape = CopyShape::new(&e.ty)?;
        if from.shape.lanes() != [source_kind] || shape.lanes() != [target_kind] {
            return Err(error("projected widening exact lane type differs"));
        }
        p.stage_words = p.stage_words.max(1);
        return Ok(Value::WidenProjection {
            original: e,
            from,
            source_kind,
            target_kind,
            shape,
            bounds,
        });
    }
    Ok(Value::Staged {
        original: e,
        stage: p.value(e, adjacent)?,
    })
}
#[derive(Debug)]
pub(in super::super) enum Step<'p> {
    Check {
        site: GuardSite,
        predicate: &'p Expr,
    },
    Assign {
        destination: Region<'p>,
        value: Value<'p>,
        destination_bound: Option<GuardSite>,
    },
    Call {
        ordinal: usize,
        callee: usize,
        destination: Region<'p>,
        actuals: Vec<Value<'p>>,
    },
}
#[derive(Debug)]
pub(in super::super) enum Tail<'p> {
    Jump(usize),
    Branch {
        condition: Value<'p>,
        yes: usize,
        no: usize,
    },
    Return(Value<'p>),
    Trap,
}
fn successors(t: &Tail<'_>) -> Vec<usize> {
    match t {
        Tail::Jump(n) => vec![*n],
        Tail::Branch { yes, no, .. } if yes == no => vec![*yes],
        Tail::Branch { yes, no, .. } => vec![*yes, *no],
        _ => vec![],
    }
}
#[derive(Debug)]
pub(in super::super) struct Block<'p> {
    pub(in super::super) steps: Vec<Step<'p>>,
    pub(in super::super) tail: Tail<'p>,
}
#[derive(Debug)]
pub(in super::super) struct Body<'p> {
    pub(in super::super) id: usize,
    pub(in super::super) source: &'p Function,
    pub(in super::super) locals: SelectedLocals<'p>,
    pub(in super::super) stage_words: usize,
    pub(in super::super) scalar_words: usize,
    pub(in super::super) blocks: Vec<Block<'p>>,
}
impl Body<'_> {
    fn scratch_words(&self) -> R<usize> {
        self.stage_words
            .checked_add(self.scalar_words)
            .ok_or_else(|| error("selected stage/scratch extent overflow"))
    }
}
#[cfg(any(test, feature = "own-o0-line-report-model"))]
#[derive(Debug)]
pub(in super::super) struct SelectedBodyPlan<'p> {
    pub(in super::super) selected: line::Plan<'p>,
    pub(in super::super) bodies: BTreeMap<usize, Body<'p>>,
    pub(in super::super) abi: SelectedCallAbi<'p>,
}
#[cfg(any(test, feature = "own-o0-line-report-model"))]
fn contract_scratch(frame: &line::Frame<'_>) -> R<usize> {
    fn need(p: &line::Predicate) -> usize {
        match p {
            line::Predicate::Compare { lhs, rhs, .. } => 1.max(need(lhs)).max(1 + need(rhs)),
            line::Predicate::And(a, b) | line::Predicate::Or(a, b) => need(a).max(need(b)),
            line::Predicate::Not(a) => need(a),
            _ => 0,
        }
    }
    frame
        .contracts
        .iter()
        .map(|c| {
            c.predicate
                .as_ref()
                .map(need)
                .ok_or_else(|| error("selected missing original contract predicate"))
        })
        .try_fold(0, |n, v| v.map(|v| n.max(v)))
}
/// Exact original source identities only; this carries no admission or
/// callback/entry authority. Both callers derive it from their own sealed
/// proof and independently check the final ABI against the original body.
#[derive(Clone, Copy)]
struct OriginalCall<'p> {
    caller: usize,
    block: usize,
    statement: usize,
    callee: usize,
    destination: usize,
    arguments: &'p [Expr],
    target: &'p Function,
    live: bool,
}
#[cfg(any(test, feature = "own-o0-line-report-model"))]
fn selected_calls<'p>(original: &line::Plan<'p>) -> R<Vec<OriginalCall<'p>>> {
    original
        .calls
        .iter()
        .map(|c| {
            let target = original
                .frames
                .get(&c.callee)
                .ok_or_else(|| error("selected call target absent"))?
                .source;
            if !std::ptr::eq(
                target,
                original
                    .ordinary
                    .program()
                    .functions
                    .get(c.callee)
                    .ok_or_else(|| error("selected original callee ID absent"))?,
            ) {
                return Err(error("selected exact callee identity differs"));
            }
            Ok(OriginalCall {
                caller: c.caller,
                block: c.block,
                statement: c.statement,
                callee: c.callee,
                destination: c.destination,
                arguments: c.arguments,
                target,
                live: c.live,
            })
        })
        .collect()
}
#[cfg(any(test, feature = "own-o0-line-report-model"))]
fn plan_body<'p>(original: &line::Plan<'p>, id: usize) -> R<Body<'p>> {
    let frame = original
        .frames
        .get(&id)
        .ok_or_else(|| error("selected source frame absent"))?;
    let source = frame.source;
    if frame.id != id
        || frame.cyclic
        || source.blocks.len() > MAX_BLOCKS
        || !std::ptr::eq(
            source,
            original
                .ordinary
                .program()
                .functions
                .get(id)
                .ok_or_else(|| error("selected function ID absent"))?,
        )
    {
        return Err(error("selected acyclic original frame differs"));
    }
    plan_original_body(
        original.ordinary,
        id,
        source,
        &selected_calls(original)?,
        contract_scratch(frame)?,
    )
}
fn plan_original_body<'p>(
    proof: &'p VerifiedProgram,
    id: usize,
    source: &'p Function,
    calls: &[OriginalCall<'p>],
    contract_words: usize,
) -> R<Body<'p>> {
    if !std::ptr::eq(
        source,
        proof
            .program()
            .functions
            .get(id)
            .ok_or_else(|| error("original Copy function ID absent"))?,
    ) || source.blocks.len() > MAX_BLOCKS
    {
        return Err(error("original Copy frame identity or extent differs"));
    }
    let mut p = Planner {
        source,
        locals: SelectedLocals::new(source)?,
        stage_words: 0,
        scalar_words: 0,
        nodes: 0,
    };
    let mut blocks = Vec::new();
    let mut checks = BTreeSet::new();
    for (bid, block) in source.blocks.iter().enumerate() {
        let dead = proof.block_unreachable(&source.name, bid);
        let mut steps = Vec::new();
        let mut adjacent = None;
        for (index, statement) in block.statements.iter().enumerate() {
            p.budget(0)?;
            match statement {
                Statement::Check {
                    id: check,
                    kind,
                    predicate,
                    ..
                } => {
                    if !checks.insert(*check)
                        || predicate.ty != Ty::Bool
                        || (!dead && !proof.check_proved(&source.name, *check))
                    {
                        return Err(error("selected original Check not exact proved"));
                    }
                    let site = GuardSite {
                        block: bid,
                        statement: index,
                        id: *check,
                        kind: *kind,
                    };
                    adjacent = Some(Adjacent { site, predicate });
                    if !dead {
                        steps.push(Step::Check { site, predicate });
                    }
                }
                Statement::Assign { place, value: e } => {
                    let mut guard = adjacent.take();
                    let (destination, destination_bound) = p.place(place, &mut guard)?;
                    let v = value(&mut p, e, guard)?;
                    if destination.shape.ty() != v.shape().ty() {
                        return Err(error("selected exact assignment nominal type differs"));
                    }
                    if !dead {
                        steps.push(Step::Assign {
                            destination,
                            value: v,
                            destination_bound,
                        });
                    }
                }
                Statement::Call {
                    function,
                    args,
                    dest,
                } => {
                    let mut candidates = calls
                        .iter()
                        .enumerate()
                        .filter(|(_, c)| (c.caller, c.block, c.statement) == (id, bid, index));
                    let (ordinal, c) = candidates
                        .next()
                        .ok_or_else(|| error("selected original stored call absent"))?;
                    if candidates.next().is_some()
                        || c.live == dead
                        || c.destination != *dest
                        || !std::ptr::eq(c.arguments, args.as_slice())
                    {
                        return Err(error("selected stored call exact source identity differs"));
                    }
                    let target = c.target;
                    if target.name != *function || target.params.len() != args.len() {
                        return Err(error("selected exact call target or arity differs"));
                    }
                    let destination = p.local(*dest)?;
                    if destination.shape.ty() != &target.ret {
                        return Err(error("selected call result nominal type differs"));
                    }
                    // Ordinary MIR materializes guarded actual expressions.
                    // This first call route does not guess which argument an
                    // adjacent check applies to; inline guard-dependent args
                    // fail closed until their exact sites are supported.
                    adjacent.take();
                    let actuals = args
                        .iter()
                        .zip(&target.params)
                        .map(|(arg, &formal)| {
                            let v = value(&mut p, arg, None)?;
                            if target
                                .locals
                                .get(formal)
                                .is_none_or(|l| l.ty != *v.shape().ty() || l.mutable)
                            {
                                return Err(error("selected actual/formal nominal type differs"));
                            }
                            Ok(v)
                        })
                        .collect::<R<Vec<_>>>()?;
                    if !dead {
                        steps.push(Step::Call {
                            ordinal,
                            callee: c.callee,
                            destination,
                            actuals,
                        });
                    }
                }
            }
        }
        let tail = match &block.terminator {
            Terminator::Goto(to) if *to < source.blocks.len() => Tail::Jump(*to),
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } if *then_block < source.blocks.len() && *else_block < source.blocks.len() => {
                let v = value(&mut p, condition, adjacent.take())?;
                if v.shape().ty() != &Ty::Bool {
                    return Err(error("selected branch not Bool"));
                }
                Tail::Branch {
                    condition: v,
                    yes: *then_block,
                    no: *else_block,
                }
            }
            Terminator::Return(e) => {
                let v = value(&mut p, e, adjacent.take())?;
                if v.shape().ty() != &source.ret {
                    return Err(error("selected exact return nominal shape differs"));
                }
                Tail::Return(v)
            }
            Terminator::Unreachable if dead => Tail::Trap,
            _ => return Err(error("selected original terminator unsupported")),
        };
        blocks.push(Block {
            steps,
            tail: if dead { Tail::Trap } else { tail },
        });
    }
    Ok(Body {
        id,
        source,
        locals: p.locals,
        stage_words: p.stage_words,
        scalar_words: p.scalar_words.max(contract_words),
        blocks,
    })
}
fn logical_root<'p>(body: &Body<'p>, id: usize) -> R<Region<'p>> {
    let r = body.locals.local(id)?;
    Ok(Region {
        local: id,
        first_word: r.first_word(),
        shape: r.shape().clone(),
        path: vec![],
        whole: true,
    })
}
fn literal_index(index: &Expr) -> R<usize> {
    if !matches!(index.ty, Ty::I64 | Ty::U64) {
        return Err(error("selected index original kind differs"));
    }
    let ExprKind::Int(n) = index.kind else {
        return Err(error("selected dynamic index outside first body route"));
    };
    usize::try_from(n).map_err(|_| error("selected index negative or exceeds range"))
}
fn original_projection<'p>(body: &Body<'p>, e: &Expr, depth: usize) -> R<Region<'p>> {
    if depth > MAX_DEPTH {
        return Err(error("selected original projection depth"));
    }
    let region = match &e.kind {
        ExprKind::Local(id) => logical_root(body, *id)?,
        ExprKind::Field(base, index) => {
            original_projection(body, base, depth + 1)?.field(*index)?
        }
        ExprKind::Index(base, index) => {
            original_projection(body, base, depth + 1)?.element(literal_index(index)?)?
        }
        _ => return Err(error("selected original projection lacks exact local root")),
    };
    if region.shape.ty() != &e.ty {
        return Err(error("selected original projection type differs"));
    }
    Ok(region)
}
fn original_place<'p>(body: &Body<'p>, place: &Place) -> R<Region<'p>> {
    let field_path = |local, path: &[usize]| -> R<Region<'p>> {
        let mut r = logical_root(body, local)?;
        for &field in path {
            r = r.field(field)?;
        }
        Ok(r)
    };
    match place {
        Place::Local(local) => logical_root(body, *local),
        Place::Field { local, path } => field_path(*local, path),
        Place::Index { local, index } => logical_root(body, *local)?.element(literal_index(index)?),
        Place::FieldIndex { local, path, index } => {
            field_path(*local, path)?.element(literal_index(index)?)
        }
        _ => Err(error(
            "selected original indirect place outside first route",
        )),
    }
}
fn same_region(a: &Region<'_>, b: &Region<'_>) -> bool {
    a.local == b.local
        && a.path == b.path
        && a.first_word == b.first_word
        && a.whole == b.whole
        && a.shape.ty() == b.shape.ty()
        && a.shape.lanes() == b.shape.lanes()
}
fn check_value(body: &Body<'_>, v: &Value<'_>, initialized: &BTreeSet<usize>) -> R<()> {
    if v.shape().ty() != &v.original().ty {
        return Err(error("selected value original type differs"));
    }
    match v {
        Value::Staged { stage, .. } => validate_stage_banks(
            &body.locals,
            body.stage_words,
            body.scalar_words,
            stage,
            initialized,
        ),
        Value::WidenProjection {
            original,
            from,
            source_kind,
            target_kind,
            shape,
            ..
        } => {
            let ExprKind::Cast(operand) = &original.kind else {
                return Err(error("selected widening original not cast"));
            };
            total_widen(*source_kind, *target_kind)?;
            if !initialized.contains(&from.local)
                || from.shape.ty() != &operand.ty
                || from.shape.lanes() != [*source_kind]
                || shape.lanes() != [*target_kind]
                || body.stage_words < 1
            {
                return Err(error(
                    "selected widening uninitialized root or shape differs",
                ));
            }
            if !same_region(&original_projection(body, operand, 0)?, from) {
                return Err(error(
                    "selected widening actual original projection differs",
                ));
            }
            rebind_region(&body.locals, from)
        }
    }
}
fn check_guards(guards: Vec<GuardSite>, adjacent: Option<GuardSite>) -> R<()> {
    if guards.len() > 1 || guards.first().is_some_and(|g| Some(*g) != adjacent) {
        return Err(error("selected exact adjacent guard differs"));
    }
    Ok(())
}
#[cfg(any(test, feature = "own-o0-line-report-model"))]
fn check_flow(original: &line::Plan<'_>, body: &Body<'_>) -> R<()> {
    check_original_flow(original.ordinary, &selected_calls(original)?, body)
}
fn check_original_flow(
    proof: &VerifiedProgram,
    calls: &[OriginalCall<'_>],
    body: &Body<'_>,
) -> R<()> {
    let source = body.source;
    let n = body.blocks.len();
    let mut incoming = vec![0usize; n];
    for block in &body.blocks {
        for to in successors(&block.tail) {
            if !matches!(body.blocks[to].tail, Tail::Trap) {
                incoming[to] += 1;
            }
        }
    }
    if incoming[source.entry] != 0 || matches!(body.blocks[source.entry].tail, Tail::Trap) {
        return Err(error("selected invalid entry"));
    }
    let mut states = vec![None; n];
    let mut first = BTreeSet::new();
    for &id in &source.params {
        if source.locals.get(id).is_none_or(|l| l.mutable) || !first.insert(id) {
            return Err(error("selected immutable formal root differs"));
        }
    }
    states[source.entry] = Some(first);
    let mut queue = VecDeque::from([source.entry]);
    let mut visited = 0;
    while let Some(bid) = queue.pop_front() {
        let mut state = states[bid]
            .take()
            .ok_or_else(|| error("selected missing incoming initialization"))?;
        let b = &body.blocks[bid];
        let src = &source.blocks[bid];
        visited += 1;
        if b.steps.len() != src.statements.len() {
            return Err(error("selected stored statement inventory differs"));
        }
        let mut adjacent = None;
        for (index, (step, statement)) in b.steps.iter().zip(&src.statements).enumerate() {
            match (step, statement) {
                (
                    Step::Check { site, predicate },
                    Statement::Check {
                        id,
                        kind,
                        predicate: e,
                        ..
                    },
                ) if site.block == bid
                    && site.statement == index
                    && site.id == *id
                    && site.kind == *kind
                    && std::ptr::eq(*predicate, e)
                    && proof.check_proved(&source.name, *id) =>
                {
                    adjacent = Some(*site);
                }
                (
                    Step::Assign {
                        destination,
                        value,
                        destination_bound,
                    },
                    Statement::Assign {
                        place, value: e, ..
                    },
                ) if std::ptr::eq(value.original(), e) => {
                    check_value(body, value, &state)?;
                    rebind_region(&body.locals, destination)?;
                    if !same_region(&original_place(body, place)?, destination) {
                        return Err(error(
                            "selected exact original assignment destination differs",
                        ));
                    }
                    let mut guards = value.guards();
                    if let Some(g) = destination_bound {
                        guards.push(*g);
                    }
                    check_guards(guards, adjacent.take())?;
                    if destination.shape.ty() != value.shape().ty() {
                        return Err(error("selected assignment type differs"));
                    }
                    if destination.whole {
                        state.insert(destination.local);
                    } else if !state.contains(&destination.local) {
                        return Err(error(
                            "selected partial write before whole root initialized",
                        ));
                    }
                }
                (
                    Step::Call {
                        ordinal,
                        callee,
                        destination,
                        actuals,
                    },
                    Statement::Call { args, dest, .. },
                ) => {
                    let c = calls
                        .get(*ordinal)
                        .ok_or_else(|| error("selected call ordinal absent"))?;
                    if (c.caller, c.block, c.statement, c.callee, c.destination)
                        != (body.id, bid, index, *callee, *dest)
                        || !c.live
                        || actuals.len() != args.len()
                        || destination.local != *dest
                        || !destination.whole
                    {
                        return Err(error("selected exact call identity differs during flow"));
                    }
                    rebind_region(&body.locals, destination)?;
                    // Validate all actuals against PRE-call state before the
                    // original destination becomes initialized by return.
                    for (a, e) in actuals.iter().zip(args) {
                        if !std::ptr::eq(a.original(), e) || !a.guards().is_empty() {
                            return Err(error("selected exact inline call arg/guard differs"));
                        }
                        check_value(body, a, &state)?;
                    }
                    adjacent.take();
                    state.insert(*dest);
                }
                _ => return Err(error("selected source/step rebind differs")),
            }
        }
        match (&b.tail, &src.terminator) {
            (Tail::Jump(to), Terminator::Goto(old)) if to == old => {}
            (
                Tail::Branch { condition, yes, no },
                Terminator::Branch {
                    condition: e,
                    then_block,
                    else_block,
                },
            ) if yes == then_block && no == else_block && std::ptr::eq(condition.original(), e) => {
                check_value(body, condition, &state)?;
                check_guards(condition.guards(), adjacent.take())?;
            }
            (Tail::Return(v), Terminator::Return(e)) if std::ptr::eq(v.original(), e) => {
                check_value(body, v, &state)?;
                check_guards(v.guards(), adjacent.take())?;
                if v.shape().ty() != &source.ret {
                    return Err(error("selected return type differs"));
                }
            }
            _ => return Err(error("selected live terminator rebind differs")),
        }
        for to in successors(&b.tail) {
            if matches!(body.blocks[to].tail, Tail::Trap) {
                continue;
            }
            if let Some(s) = &mut states[to] {
                s.retain(|local| state.contains(local));
            } else {
                states[to] = Some(state.clone());
            }
            incoming[to] = incoming[to]
                .checked_sub(1)
                .ok_or_else(|| error("selected predecessor count"))?;
            if incoming[to] == 0 {
                queue.push_back(to);
            }
        }
    }
    if visited
        != body
            .blocks
            .iter()
            .filter(|b| !matches!(b.tail, Tail::Trap))
            .count()
    {
        return Err(error("selected cyclic/disconnected live CFG"));
    }
    for (id, b) in body.blocks.iter().enumerate() {
        if matches!(b.tail, Tail::Trap)
            && (!b.steps.is_empty() || !proof.block_unreachable(&source.name, id))
        {
            return Err(error("selected trap not exact proof-dead block"));
        }
    }
    Ok(())
}
fn check_body_abi(
    id: usize,
    body: &Body<'_>,
    frame: &crate::o0::copy_call_abi::CopyCallFrame<'_>,
    sites: &[crate::o0::copy_call_abi::CallSite<'_>],
    live: impl Fn(&crate::o0::copy_call_abi::CallSite<'_>) -> bool,
) -> R<()> {
    if !std::ptr::eq(frame.source(), body.source) {
        return Err(error("selected ABI original function differs"));
    }
    for local in 0..body.source.locals.len() {
        let logical = body.locals.local(local)?;
        let bank = frame.local_bank(local)?;
        let nominal = frame.local_shape(local)?;
        if bank.first() != logical.first_word()
            || bank.count() != logical.shape().word_count()
            || nominal.ty() != logical.shape().ty()
            || nominal.lanes() != logical.shape().lanes()
        {
            return Err(error("selected ABI exact logical root geometry differs"));
        }
    }
    for i in 0..body.scratch_words()? {
        if frame.scratch(i)?.displacement() != -8 * ((body.locals.words() + i + 1) as i32) {
            return Err(error("selected ABI stage/evaluation bank differs"));
        }
    }
    match frame.result_kind() {
        ReturnKind::Scalar(kind) if WordKind::from_ty(&body.source.ret).ok() == Some(*kind) => {}
        ReturnKind::Hidden(shape) if shape.ty() == &body.source.ret => {}
        _ => return Err(error("selected result ABI differs")),
    }
    for (bid, b) in body.blocks.iter().enumerate() {
        for (index, step) in b.steps.iter().enumerate() {
            if let Step::Call {
                ordinal,
                callee,
                destination,
                actuals,
            } = step
            {
                let site = sites
                    .get(*ordinal)
                    .ok_or_else(|| error("selected ABI call site absent"))?;
                if (
                    site.caller,
                    site.block,
                    site.statement,
                    site.callee,
                    site.destination,
                ) != (id, bid, index, *callee, destination.local)
                    || !live(site)
                    || site.arguments.len() != actuals.len()
                {
                    return Err(error("selected body/ABI site identity differs"));
                }
                for (a, b) in actuals.iter().zip(&site.arguments) {
                    if !std::ptr::eq(a.original(), b.actual)
                        || a.shape().ty() != b.shape.ty()
                        || a.shape().lanes() != b.shape.lanes()
                    {
                        return Err(error("selected argument stage/ABI nominal shape differs"));
                    }
                }
                match &site.result {
                    SiteResult::Scalar { kind, .. }
                        if WordKind::from_ty(destination.shape.ty()).ok() == Some(*kind) => {}
                    SiteResult::Hidden(h)
                        if h.shape.ty() == destination.shape.ty()
                            && h.shape.word_count() == destination.shape.word_count() => {}
                    _ => return Err(error("selected call result destination ABI differs")),
                }
            }
        }
    }
    Ok(())
}

#[cfg(any(test, feature = "own-o0-line-report-model"))]
pub(in super::super) fn plan_selected(source: line::Source<'_>) -> R<SelectedBodyPlan<'_>> {
    let selected = line::prepare(source)?;
    let mut bodies = BTreeMap::new();
    let mut scratch = BTreeMap::new();
    for &id in selected.frames.keys() {
        let body = plan_body(&selected, id)?;
        check_flow(&selected, &body)?;
        scratch.insert(id, body.scratch_words()?);
        bodies.insert(id, body);
    }
    let abi = SelectedCallAbi::from_line(source, &scratch)?;
    if !std::ptr::eq(abi.proof(), selected.ordinary)
        || abi.entry() != selected.selected
        || !abi.frames().keys().eq(bodies.keys())
    {
        return Err(error("selected body/ABI original graph identity differs"));
    }
    for (&id, body) in &bodies {
        let frame = abi
            .frame(id)
            .ok_or_else(|| error("selected ABI frame absent"))?;
        check_body_abi(id, body, frame, abi.sites(), |site| abi.live(site))?;
    }
    Ok(SelectedBodyPlan {
        selected,
        bodies,
        abi,
    })
}

#[cfg(any(test, feature = "own-o0-experimental"))]
pub(in super::super) mod ordinary;

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::RawModuleUnit;
    fn unit(s: &str) -> Vec<RawModuleUnit> {
        vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(s).unwrap(),
        }]
    }
    const REPORT: &str = include_str!("../../../../../examples/line-report/raw_echo.rb");
    const EXIT: &str = r#"#[verified] fn main()->u64 effects[Io] ensures{result<=255}{let mut lo:u64=0;let mut hi:u64=0;let mut used:u64=0;let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);return used;}"#;
    fn report() -> rable_logic::LineReportStatusProof {
        rable_logic::prove_line_report_status(
            rable_logic::verify_pure_line_output(
                &rable_mir::pure_line_output::lower_project(unit(REPORT)).unwrap(),
            )
            .unwrap(),
        )
        .unwrap()
    }
    #[test]
    fn exact_original_raw_echo_selected_body_hidden_return_and_field_cast() {
        let source = report();
        let plan = plan_selected(line::Source::Report(&source)).unwrap();
        assert!(std::ptr::eq(
            plan.selected.ordinary,
            source.checked_ordinary().unwrap()
        ));
        assert_eq!(plan.abi.entry(), plan.selected.selected);
        assert_eq!(plan.bodies[&plan.selected.selected].source.params.len(), 6);
        assert!(plan.abi.depth() >= 3);
        assert!(plan.abi.chain_bytes() <= 32 * 1024);
        let s = plan
            .abi
            .sites()
            .iter()
            .find(|s| matches!(s.result, SiteResult::Hidden(_)))
            .unwrap();
        assert!(plan.abi.live(s));
        assert_eq!(s.wire_words, 5);
        assert_eq!(s.arguments.len(), 4);
        let SiteResult::Hidden(hidden) = &s.result else {
            panic!("actual aggregate result")
        };
        assert_eq!(hidden.shape.word_count(), 4);
        assert_eq!(hidden.buffer.len(), 4);
        assert_eq!(hidden.capture.len(), 4);
        assert_eq!(hidden.destination.len(), 4);
        assert!(
            hidden
                .buffer
                .windows(2)
                .all(|p| p[1].displacement() - p[0].displacement() == 8)
        );
        assert!(matches!(
            plan.abi.frame(s.callee).unwrap().result_kind(),
            ReturnKind::Hidden(_)
        ));
        assert!(!plan.selected.frames[&s.callee].contracts.is_empty());
        let body = &plan.bodies[&s.caller];
        let casts = body
            .blocks
            .iter()
            .filter_map(|b| {
                if let Tail::Return(Value::WidenProjection {
                    original,
                    from,
                    source_kind,
                    target_kind,
                    ..
                }) = &b.tail
                {
                    Some((original, from, *source_kind, *target_kind))
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        assert_eq!(casts.len(), 1);
        let (original, from, source_kind, target_kind) = casts[0];
        assert!(matches!(original.kind, ExprKind::Cast(_)));
        assert_eq!(from.path, [ProjectionStep::Field(3)]);
        assert_eq!(source_kind, WordKind::from_ty(&Ty::U8).unwrap());
        assert_eq!(target_kind, WordKind::from_ty(&Ty::U64).unwrap());
        assert_eq!(body.source.name, "__rable_module_line_output_field");
        assert!(
            body.blocks
                .iter()
                .any(|b| matches!(&b.tail, Tail::Return(Value::Staged { .. })))
        );
    }
    #[test]
    fn original_line_exit_scalar_helpers_use_same_selected_body_plan() {
        let source = rable_logic::prove_line_exit(
            rable_logic::verify_pure_line_io(
                &rable_mir::pure_line_io::lower_project(unit(EXIT)).unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
        let plan = plan_selected(line::Source::Exit(&source)).unwrap();
        assert_eq!(plan.bodies[&plan.selected.selected].source.params.len(), 5);
        assert!(
            plan.abi
                .sites()
                .iter()
                .all(|s| matches!(s.result, SiteResult::Scalar { .. }))
        );
        assert!(
            plan.selected
                .frames
                .values()
                .any(|f| !f.contracts.is_empty())
        );
    }
    #[test]
    fn selected_wrong_argument_order_and_narrowing_refused() {
        let source = report();
        let mut plan = plan_selected(line::Source::Report(&source)).unwrap();
        let s = plan
            .abi
            .sites()
            .iter()
            .find(|s| matches!(s.result, SiteResult::Hidden(_)))
            .unwrap();
        let body = plan.bodies.get_mut(&s.caller).unwrap();
        let Step::Call { actuals, .. } = &mut body.blocks[s.block].steps[s.statement] else {
            panic!("original live call")
        };
        actuals.swap(0, 1);
        assert!(check_flow(&plan.selected, body).is_err());
        assert!(
            total_widen(
                WordKind::from_ty(&Ty::U64).unwrap(),
                WordKind::from_ty(&Ty::U8).unwrap()
            )
            .is_err()
        );
        assert!(
            SelectedCallAbi::from_line(line::Source::Report(&source), &BTreeMap::new()).is_err()
        );
    }
}

//! Separate source-only natural-loop CFG admission for the future private
//! O0 width route. Uses the sealed original total verification and exact
//! source cutpoints; it does not introduce a termination proof, numerical
//! trip count, new resource limit, emitter, or public machine gate.
use super::width_lower::{Action, Step, Tail, WidthPlan, actions, draft_width_plan};
use super::word_width::WordKind;
use rable_logic::VerifiedProgram;
use rable_mir::{BlockId, Expr, Terminator, Ty};
use std::collections::{BTreeSet, VecDeque};

type Set = BTreeSet<usize>;
type Edge = (BlockId, BlockId);

fn error(why: &str) -> String {
    format!("private ranked loop plan: {why}")
}

#[derive(Debug)]
pub(super) struct RankedHeader<'p> {
    pub(super) block: BlockId,
    pub(super) invariants: &'p [Expr],
    pub(super) measure: &'p Expr,
    pub(super) dead: bool,
    /// Exact graph edges returning to this header (source block IDs).
    /// Empty is allowed for a zero-iteration or terminating-body source
    /// loop. A dead header never produces or acquires new proof evidence.
    pub(super) backedges: Vec<BlockId>,
}

#[derive(Debug)]
pub(super) struct LoopPlan<'p> {
    width: WidthPlan<'p>,
    pub(super) headers: Vec<RankedHeader<'p>>,
    pub(super) initialized_on_entry: Vec<Option<Set>>,
}
impl<'p> LoopPlan<'p> {
    pub(super) fn width(&self) -> &WidthPlan<'p> {
        &self.width
    }
}

struct Graph {
    entry: BlockId,
    live: Set,
    succ: Vec<Vec<BlockId>>,
    pred: Vec<Vec<BlockId>>,
}

fn targets(t: &Tail) -> Vec<BlockId> {
    match t {
        Tail::Jump(to) => vec![*to],
        Tail::Branch { yes, no, .. } if yes == no => vec![*yes],
        Tail::Branch { yes, no, .. } => vec![*yes, *no],
        Tail::Return(_) | Tail::Trap => vec![],
    }
}

fn graph(width: &WidthPlan<'_>) -> Result<Graph, String> {
    let [source] = width.proof.program().functions.as_slice() else {
        return Err(error("exact width source graph required"));
    };
    let n = width.blocks.len();
    if n == 0
        || n > 256
        || source.blocks.len() != n
        || source.entry != width.entry
        || width.entry >= n
    {
        return Err(error("source CFG extent differs"));
    }
    let mut live = Set::new();
    for (id, b) in width.blocks.iter().enumerate() {
        let dead = width.proof.block_unreachable(&source.name, id);
        if matches!(b.tail, Tail::Trap) != dead {
            return Err(error("trap not exactly proof-dead source block"));
        }
        if !dead {
            match (&source.blocks[id].terminator, &b.tail) {
                (Terminator::Goto(to), Tail::Jump(actual)) if to == actual => {}
                (
                    Terminator::Branch {
                        condition,
                        then_block,
                        else_block,
                    },
                    Tail::Branch { yes, no, .. },
                ) if condition.ty == Ty::Bool && then_block == yes && else_block == no => {}
                (Terminator::Return(value), Tail::Return(_)) if value.ty == source.ret => {}
                _ => {
                    return Err(error(
                        "planned live CFG edge/terminator differs from original source",
                    ));
                }
            }
            live.insert(id);
        }
    }
    if !live.contains(&width.entry) {
        return Err(error("closed entry cannot be proof-dead"));
    }
    let mut succ = vec![vec![]; n];
    let mut pred = vec![vec![]; n];
    for &from in &live {
        for to in targets(&width.blocks[from].tail) {
            if to >= n {
                return Err(error("source edge outside CFG"));
            }
            if live.contains(&to) {
                succ[from].push(to);
                pred[to].push(from);
            }
        }
    }
    if !pred[width.entry].is_empty() {
        return Err(error(
            "root entry has predecessor; natural source loops need an entry preheader",
        ));
    }
    let g = Graph {
        entry: width.entry,
        live,
        succ,
        pred,
    };
    let mut reached = Set::new();
    let mut todo = vec![g.entry];
    while let Some(node) = todo.pop() {
        if reached.insert(node) {
            todo.extend(&g.succ[node]);
        }
    }
    if reached != g.live {
        return Err(error("disconnected non-dead blocks"));
    }
    Ok(g)
}

/// Worklist greatest fixed point from TOP for every non-entry block.
/// Both dominators and definite initialization are must analyses: meet
/// ALL live predecessor states, never union them. Transfer may add a
/// bounded local generation set. Monotonic shrinking prevents cycling
/// solver state on source backedges.
fn must(g: &Graph, top: &Set, seed: &Set, generated: &[Set]) -> Result<Vec<Option<Set>>, String> {
    let n = g.succ.len();
    if generated.len() != n || !seed.is_subset(top) || generated.iter().any(|x| !x.is_subset(top)) {
        return Err(error("must-flow domain differs"));
    }
    let bound = g
        .live
        .len()
        .checked_mul(top.len() + 1)
        .and_then(|n| n.checked_mul(3))
        .ok_or_else(|| error("must-flow budget arithmetic"))?;
    let mut entry = vec![None; n];
    let mut exit = vec![None; n];
    let mut work = VecDeque::new();
    let mut queued = vec![false; n];
    for &b in &g.live {
        let initial = if b == g.entry {
            seed.clone()
        } else {
            top.clone()
        };
        let mut out = initial.clone();
        out.extend(&generated[b]);
        entry[b] = Some(initial);
        exit[b] = Some(out);
        work.push_back(b);
        queued[b] = true;
    }
    let mut steps = 0usize;
    while let Some(b) = work.pop_front() {
        queued[b] = false;
        steps = steps
            .checked_add(1)
            .ok_or_else(|| error("must-flow iteration overflow"))?;
        if steps > bound {
            return Err(error("must-flow fixed point budget (inconclusive)"));
        }
        let next = if b == g.entry {
            seed.clone()
        } else {
            let mut predecessors = g.pred[b].iter();
            let first = *predecessors
                .next()
                .ok_or_else(|| error("live non-entry lacks predecessor"))?;
            let mut next = exit[first]
                .as_ref()
                .ok_or_else(|| error("predecessor state absent"))?
                .clone();
            for &p in predecessors {
                let other = exit[p]
                    .as_ref()
                    .ok_or_else(|| error("predecessor state absent"))?;
                next.retain(|v| other.contains(v));
            }
            next
        };
        let old = entry[b]
            .as_ref()
            .ok_or_else(|| error("entry state absent"))?;
        if !next.is_subset(old) {
            return Err(error("must-flow nonmonotone entry update"));
        }
        let mut out = next.clone();
        out.extend(&generated[b]);
        let old_out = exit[b].as_ref().ok_or_else(|| error("exit state absent"))?;
        if !out.is_subset(old_out) {
            return Err(error("must-flow nonmonotone transfer"));
        }
        let changed = &out != old_out;
        entry[b] = Some(next);
        exit[b] = Some(out);
        if changed {
            for &to in &g.succ[b] {
                if !queued[to] {
                    work.push_back(to);
                    queued[to] = true;
                }
            }
        }
    }
    Ok(entry)
}

fn natural_edges(g: &Graph) -> Result<BTreeSet<Edge>, String> {
    // Dominator transfer is meet(predecessor dominators) plus node itself.
    let generated = (0..g.succ.len())
        .map(|b| {
            if g.live.contains(&b) {
                Set::from([b])
            } else {
                Set::new()
            }
        })
        .collect::<Vec<_>>();
    let incoming = must(g, &g.live, &Set::new(), &generated)?;
    let mut dom = vec![None; g.succ.len()];
    for &b in &g.live {
        let mut set = incoming[b]
            .as_ref()
            .ok_or_else(|| error("dominator meet absent"))?
            .clone();
        set.insert(b);
        dom[b] = Some(set);
    }
    let mut backedges = BTreeSet::new();
    for &u in &g.live {
        for &v in &g.succ[u] {
            if dom[u].as_ref().is_some_and(|set| set.contains(&v)) {
                backedges.insert((u, v));
            }
        }
    }
    // Removing only those natural backedges must make the remaining
    // graph acyclic. Irreducible loops, side entrance cycles or unclassified
    // cycles are not admitted by a blanket "total" flag.
    let mut incoming = vec![0usize; g.succ.len()];
    for &u in &g.live {
        for &v in &g.succ[u] {
            if !backedges.contains(&(u, v)) {
                incoming[v] += 1;
            }
        }
    }
    let mut queue = g
        .live
        .iter()
        .copied()
        .filter(|b| incoming[*b] == 0)
        .collect::<VecDeque<_>>();
    let mut visited = 0;
    while let Some(u) = queue.pop_front() {
        visited += 1;
        for &v in &g.succ[u] {
            if backedges.contains(&(u, v)) {
                continue;
            }
            incoming[v] = incoming[v]
                .checked_sub(1)
                .ok_or_else(|| error("invalid natural edge"))?;
            if incoming[v] == 0 {
                queue.push_back(v);
            }
        }
    }
    if visited != g.live.len() {
        return Err(error("cycle remains after natural-backedge removal"));
    }
    Ok(backedges)
}

fn rankings<'p>(
    width: &WidthPlan<'p>,
    backedges: &BTreeSet<Edge>,
) -> Result<Vec<RankedHeader<'p>>, String> {
    let [source] = width.proof.program().functions.as_slice() else {
        return Err(error("source body absent"));
    };
    if !source.total || !source.verified {
        return Err(error("loop profile requires verified total source"));
    }
    let mut headers = vec![];
    for (id, b) in source.blocks.iter().enumerate() {
        let returning = backedges
            .iter()
            .filter_map(|(from, to)| (*to == id).then_some(*from))
            .collect::<Vec<_>>();
        let Some(measure) = &b.decreases else {
            if !returning.is_empty() {
                return Err(error("natural backedge lacks original decreases cutpoint"));
            }
            continue;
        };
        // Conservatively require explicit/generated Boolean invariant facts
        // in this first loop route. The existing proof engine established
        // them and the actual mathematical decreases at a backedge.
        // Never evaluate or reinterpret a ghost rank as a native word.
        if !measure.ty.is_integer()
            || b.invariants.is_empty()
            || b.invariants.iter().any(|i| i.ty != Ty::Bool)
        {
            return Err(error(
                "ranked header lacks exact integer measure and Boolean invariants",
            ));
        }
        let dead = width.proof.block_unreachable(&source.name, id);
        if dead && !returning.is_empty() {
            return Err(error("proof-dead header acquired live backedge"));
        }
        headers.push(RankedHeader {
            block: id,
            invariants: &b.invariants,
            measure,
            dead,
            backedges: returning,
        });
    }
    if headers.is_empty() {
        return Err(error("no original ranked loop header in source"));
    }
    Ok(headers)
}

fn definite_init(width: &WidthPlan<'_>, g: &Graph) -> Result<Vec<Option<Set>>, String> {
    let top = (0..width.locals.len()).collect::<Set>();
    let mut generated = vec![Set::new(); width.blocks.len()];
    for &id in &g.live {
        for step in &width.blocks[id].steps {
            if let Step::Assign(ops) = step {
                for action in ops {
                    if let Action::Store { local, .. } = action {
                        if *local >= width.locals.len() {
                            return Err(error("store role outside source frame"));
                        }
                        generated[id].insert(*local);
                    }
                }
            }
        }
    }
    // Entry is parameterless main. Starting TOP elsewhere and intersecting
    // ALL predecessors including backedges avoids treating a value first
    // stored in a prior loop iteration as initialized on first iteration.
    let initialized = must(g, &top, &Set::new(), &generated)?;
    for &id in &g.live {
        let mut state = initialized[id]
            .as_ref()
            .ok_or_else(|| error("missing converged block state"))?
            .clone();
        for step in &width.blocks[id].steps {
            if let Step::Assign(ops) = step {
                actions(width, ops, &mut state)?;
            }
        }
        let mut expected = initialized[id].as_ref().unwrap().clone();
        expected.extend(&generated[id]);
        if state != expected {
            return Err(error("typed block transfer differs from fixed point"));
        }
        match &width.blocks[id].tail {
            Tail::Return(ops) => {
                if actions(width, ops, &mut state)? != width.result {
                    return Err(error("return type differs"));
                }
            }
            Tail::Branch { condition, .. } => {
                if actions(width, condition, &mut state)? != WordKind::Bool {
                    return Err(error("condition type differs"));
                }
            }
            Tail::Jump(_) => {}
            Tail::Trap => return Err(error("live block cannot be trap")),
        }
        if state != expected {
            return Err(error("terminator illegally writes source local"));
        }
    }
    Ok(initialized)
}

/// Exact private width-source loop plan. No host execution and no numeric
/// trip count inferred from a mathematical totality proof. The separate
/// future same-image observer must retain the existing MIR and machine
/// fuel caps and reject either step-limit outcome as inconclusive.
pub(super) fn plan_loop_width(proof: &VerifiedProgram) -> Result<LoopPlan<'_>, String> {
    let width = draft_width_plan(proof)?;
    let g = graph(&width)?;
    let backs = natural_edges(&g)?;
    let headers = rankings(&width, &backs)?;
    let initialized_on_entry = definite_init(&width, &g)?;
    Ok(LoopPlan {
        width,
        headers,
        initialized_on_entry,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn verify(source: &str) -> Result<VerifiedProgram, String> {
        let parsed = rable_syntax::parse(source).map_err(|e| format!("{e:?}"))?;
        let mir = rable_mir::lower(&parsed).map_err(|e| format!("{e:?}"))?;
        rable_logic::verify(&mir)
            .verified
            .ok_or_else(|| "original proof unavailable".into())
    }
    fn small_graph(succ: Vec<Vec<usize>>) -> Graph {
        let n = succ.len();
        let mut pred = vec![vec![]; n];
        for (u, targets) in succ.iter().enumerate() {
            for &v in targets {
                pred[v].push(u);
            }
        }
        Graph {
            entry: 0,
            live: (0..n).collect(),
            succ,
            pred,
        }
    }
    #[test]
    fn must_init_intersects_preheader_and_backedge_first_iteration() {
        let g = small_graph(vec![vec![1], vec![2, 3], vec![1], vec![]]);
        let top = Set::from([0, 1]);
        let generation = vec![Set::from([0]), Set::new(), Set::from([1]), Set::new()];
        let in_states = must(&g, &top, &Set::new(), &generation).unwrap();
        assert_eq!(in_states[1], Some(Set::from([0])));
        assert_eq!(in_states[2], Some(Set::from([0])));
        assert_eq!(in_states[3], Some(Set::from([0])));
        assert_eq!(natural_edges(&g).unwrap(), BTreeSet::from([(2, 1)]));
    }
    #[test]
    fn side_entrance_irreducible_cycle_is_not_natural() {
        let g = small_graph(vec![vec![1, 2], vec![2], vec![1, 3], vec![]]);
        assert!(natural_edges(&g).is_err());
    }
    #[test]
    fn verified_while_and_signed_for_keep_exact_ranked_source_headers() {
        let fixtures = [
            "#[verified] #[total] fn main()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return x;}",
            "#[verified] #[total] fn main()->i8 ensures{result==42}{for i:i8 in -2..2 {if i==0 {continue;} if i==1 {break;} let k:i8=i;}return 42;}",
        ];
        for source in fixtures {
            let proof = verify(source).unwrap();
            let loop_plan = plan_loop_width(&proof).unwrap();
            assert!(std::ptr::eq(loop_plan.width().proof, &proof));
            assert_eq!(loop_plan.headers.len(), 1);
            let header = &loop_plan.headers[0];
            assert!(!header.dead);
            assert!(!header.backedges.is_empty());
            let exact = &proof.program().functions[0].blocks[header.block];
            assert!(std::ptr::eq(
                header.measure,
                exact.decreases.as_ref().unwrap()
            ));
            assert!(std::ptr::eq(header.invariants, exact.invariants.as_slice()));
            assert!(loop_plan.initialized_on_entry[header.block].is_some());
            // Existing width admission remains acyclic.
            assert!(super::super::width_lower::plan_width(&proof).is_err());
        }
    }
    #[test]
    fn reversed_range_has_no_fabricated_live_cycle() {
        let proof=verify("#[verified] #[total] fn main()->u64 ensures{result==42}{for i:i8 in 2..-2 {let k:i8=i;}return 42;}").unwrap();
        let p = plan_loop_width(&proof).unwrap();
        assert_eq!(p.headers.len(), 1);
        assert!(p.headers[0].dead);
        assert!(p.headers[0].backedges.is_empty());
        assert!(p.initialized_on_entry[p.headers[0].block].is_none());
    }
    #[test]
    fn removing_first_iteration_initializer_is_rejected_by_fixed_point() {
        let proof=verify("#[verified] #[total] fn main()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return x;}").unwrap();
        let mut width = draft_width_plan(&proof).unwrap();
        let source = &proof.program().functions[0];
        let x = source.locals.iter().position(|l| l.name == "x").unwrap();
        let mut removed = false;
        for step in &mut width.blocks[width.entry].steps {
            if let Step::Assign(ops) = step {
                let before = ops.len();
                ops.retain(|a| !matches!(a,Action::Store{local,..}if *local==x));
                removed |= ops.len() != before;
            }
        }
        assert!(removed);
        let g = graph(&width).unwrap();
        assert!(definite_init(&width, &g).is_err());
    }
    #[test]
    fn totality_never_becomes_numeric_execution_fuel() {
        let proof=verify("#[verified] #[total] fn main()->u64 ensures{result==0}{let mut x:u64=1000000;while x>0 invariant{x<=1000000} decreases{x}{x=x-1;}return x;}").unwrap();
        assert!(plan_loop_width(&proof).is_ok());
        assert_eq!(
            rable_semantics::execute(proof.program(), "main", &[], 10),
            rable_semantics::Outcome::StepLimit
        );
        let bad = "#[verified] #[total] fn main()->u64 ensures{result==0}{let mut x:u64=3;while x>0 invariant{x<=3} decreases{x}{x=x;}return x;}";
        assert!(verify(bad).is_err());
    }
    #[test]
    fn nested_and_unsigned_range_headers_keep_separate_initialization_and_ranking() {
        let nested = "#[verified] #[total] fn main()->u64 ensures{result==2}{let mut outer:u64=0;while outer<2 invariant{outer<=2} decreases{2-outer}{let mut inner:u64=0;while inner<2 invariant{inner<=2} decreases{2-inner}{inner=inner+1;}outer=outer+1;}return outer;}";
        let proof = verify(nested).unwrap();
        let p = plan_loop_width(&proof).unwrap();
        assert_eq!(p.headers.len(), 2);
        assert!(p.headers.iter().all(|h| !h.dead && !h.backedges.is_empty()));
        let f = &proof.program().functions[0];
        let inner = f.locals.iter().position(|l| l.name == "inner").unwrap();
        let outer = f.locals.iter().position(|l| l.name == "outer").unwrap();
        assert!(p.headers.iter().any(|h| {
            !p.initialized_on_entry[h.block]
                .as_ref()
                .unwrap()
                .contains(&inner)
        }));
        assert!(p.headers.iter().any(|h| {
            p.initialized_on_entry[h.block]
                .as_ref()
                .unwrap()
                .contains(&inner)
        }));
        assert!(p.headers.iter().all(|h| {
            p.initialized_on_entry[h.block]
                .as_ref()
                .unwrap()
                .contains(&outer)
        }));
        let unsigned=verify("#[verified] #[total] fn main()->u8 ensures{result==42}{for i:u8 in 0..4 {let n:u8=i;}return 42;}").unwrap();
        let p = plan_loop_width(&unsigned).unwrap();
        assert_eq!(p.headers.len(), 1);
        assert!(!p.headers[0].backedges.is_empty());
    }
    #[test]
    fn zero_iteration_while_has_header_but_no_live_backedge() {
        let p=verify("#[verified] #[total] fn main()->u64 ensures{result==42}{while false invariant{true} decreases{0}{let impossible:u64=1;}return 42;}").unwrap();
        let loop_plan = plan_loop_width(&p).unwrap();
        assert_eq!(loop_plan.headers.len(), 1);
        assert!(!loop_plan.headers[0].dead);
        assert!(loop_plan.headers[0].backedges.is_empty());
    }
    #[test]
    fn changed_planned_branch_target_cannot_rebind_to_original_proof() {
        let proof=verify("#[verified] #[total] fn main()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{x=x+1;}return x;}").unwrap();
        let mut width = draft_width_plan(&proof).unwrap();
        let tail = width
            .blocks
            .iter_mut()
            .find_map(|b| match &mut b.tail {
                Tail::Branch { yes, no, .. } if yes != no => Some((yes, no)),
                _ => None,
            })
            .unwrap();
        std::mem::swap(tail.0, tail.1);
        assert!(graph(&width).is_err());
    }
}

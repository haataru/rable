//! Separate original-source rank chronology for conditional Copy closures.
//! No machine instruction, object/host operation or proof token. A caller in
//! codegen must bind the supplied scope to the actual original scoped proof.
use super::{
    selected_copy_trace::{self, Event},
    *,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum EdgeKind {
    Jump,
    BranchTrue,
    BranchFalse,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct SourceEdge {
    pub from: usize,
    pub to: usize,
    pub kind: EdgeKind,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FunctionScope {
    pub function: usize,
    pub dead_blocks: Vec<usize>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Graph {
    pub function: usize,
    pub entry: usize,
    pub live: BTreeSet<usize>,
    /// Original live-to-live edges; both branch choices remain distinct.
    pub edges: BTreeSet<SourceEdge>,
    pub backedges: BTreeSet<(usize, usize)>,
    pub ranked_headers: BTreeSet<usize>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EdgeVisit {
    pub source_event: usize,
    pub activation: usize,
    pub function: usize,
    pub edge: SourceEdge,
    pub backedge: bool,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RankVisit {
    pub source_event: usize,
    pub activation: usize,
    pub function: usize,
    pub header: usize,
    /// Exact mathematical integer, not a finite machine word.
    pub rank: BigInt,
    /// Index into edges for the actual incoming transition, if any.
    pub incoming: Option<usize>,
    /// Index into ranks for the preceding header visit on a backedge only.
    pub previous: Option<usize>,
}
#[derive(Debug, Eq, PartialEq)]
pub struct RankedTrace {
    pub returned: Value,
    pub events: Vec<Event>,
    pub edges: Vec<EdgeVisit>,
    pub ranks: Vec<RankVisit>,
    pub fuel_remaining: u64,
}
fn outgoing(from: usize, term: &Terminator) -> Vec<SourceEdge> {
    match term {
        Terminator::Goto(to) => vec![SourceEdge {
            from,
            to: *to,
            kind: EdgeKind::Jump,
        }],
        Terminator::Branch {
            then_block,
            else_block,
            ..
        } => vec![
            SourceEdge {
                from,
                to: *then_block,
                kind: EdgeKind::BranchTrue,
            },
            SourceEdge {
                from,
                to: *else_block,
                kind: EdgeKind::BranchFalse,
            },
        ],
        Terminator::Return(_) | Terminator::Unreachable => vec![],
    }
}
/// Independent dominance calculation: remove one candidate header and search
/// actual original live graph reachability. If the predecessor is no longer
/// reachable, this target dominates it. Not the lowering's flow algorithm.
fn reach(entry: usize, succ: &[BTreeSet<usize>], without: Option<usize>) -> BTreeSet<usize> {
    let mut reached = BTreeSet::new();
    let mut pending = vec![entry];
    while let Some(node) = pending.pop() {
        if Some(node) != without && reached.insert(node) {
            pending.extend(&succ[node]);
        }
    }
    reached
}
fn graph(f: &Function, scope: &FunctionScope) -> Result<Graph> {
    let n = f.blocks.len();
    let dead = scope.dead_blocks.iter().copied().collect::<BTreeSet<_>>();
    if !f.total
        || !f.verified
        || n == 0
        || n > 256
        || f.entry >= n
        || dead.len() != scope.dead_blocks.len()
        || dead.iter().any(|b| *b >= n)
    {
        return trap("conditional rank original graph extent/proof scope");
    }
    let live = (0..n)
        .filter(|b| !dead.contains(b))
        .collect::<BTreeSet<_>>();
    if !live.contains(&f.entry) {
        return trap("conditional rank dead original entry");
    }
    let mut succ = vec![BTreeSet::new(); n];
    let mut edges = BTreeSet::new();
    for &from in &live {
        let term = &f.blocks[from].terminator;
        if matches!(term, Terminator::Unreachable) {
            return trap("conditional rank reachable trap");
        }
        for edge in outgoing(from, term) {
            if edge.to >= n {
                return trap("conditional rank original edge outside graph");
            }
            if live.contains(&edge.to) {
                if edge.to == f.entry {
                    return trap("conditional rank original entry has predecessor");
                }
                succ[from].insert(edge.to);
                edges.insert(edge);
            }
        }
    }
    if reach(f.entry, &succ, None) != live {
        return trap("conditional rank disconnected live graph");
    }
    let mut backedges = BTreeSet::new();
    for &to in &live {
        let without = reach(f.entry, &succ, Some(to));
        for edge in edges
            .iter()
            .filter(|e| e.to == to && !without.contains(&e.from))
        {
            backedges.insert((edge.from, edge.to));
        }
    }
    let mut indegree = vec![0usize; n];
    for &from in &live {
        for &to in &succ[from] {
            if !backedges.contains(&(from, to)) {
                indegree[to] += 1;
            }
        }
    }
    let mut ready = VecDeque::from_iter(live.iter().copied().filter(|b| indegree[*b] == 0));
    let mut seen = 0;
    while let Some(from) = ready.pop_front() {
        seen += 1;
        for &to in &succ[from] {
            if !backedges.contains(&(from, to)) {
                indegree[to] -= 1;
                if indegree[to] == 0 {
                    ready.push_back(to);
                }
            }
        }
    }
    if seen != live.len() {
        return trap("conditional rank irreducible original cycle");
    }
    let mut ranks = BTreeSet::new();
    for &header in &live {
        let b = &f.blocks[header];
        if let Some(rank) = &b.decreases {
            if !rank.ty.is_integer()
                || b.invariants.is_empty()
                || b.invariants.iter().any(|p| p.ty != Ty::Bool)
            {
                return trap("conditional rank original header measure/invariants");
            }
            ranks.insert(header);
        }
    }
    if backedges.iter().any(|(_, to)| !ranks.contains(to)) {
        return trap("conditional rank original cycle lacks measure");
    }
    Ok(Graph {
        function: scope.function,
        entry: f.entry,
        live,
        edges,
        backedges,
        ranked_headers: ranks,
    })
}
/// Original source-only diagnostic scope. Dead blocks and function IDs must
/// originate in the caller's sealed scoped proof. This type is not proof
/// admission or executable authority.
#[derive(Debug)]
pub struct RankedCopyScope<'p> {
    program: &'p Program,
    graphs: BTreeMap<usize, Graph>,
}
impl<'p> RankedCopyScope<'p> {
    pub fn new(program: &'p Program, scope: &[FunctionScope]) -> std::result::Result<Self, String> {
        Self::prepare(program, scope)
            .map_err(|why| format!("conditional original rank scope: {why:?}"))
    }
    fn prepare(program: &'p Program, scope: &[FunctionScope]) -> Result<Self> {
        if program.functions.len() > 64 || scope.is_empty() || scope.len() > 64 {
            return Err(Stop::Limit);
        }
        let mut graphs = BTreeMap::new();
        for s in scope {
            let f = program.functions.get(s.function).ok_or(Stop::Limit)?;
            if graphs.insert(s.function, graph(f, s)?).is_some() {
                return trap("duplicate conditional rank function");
            }
        }
        let names = program
            .functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), i))
            .collect::<BTreeMap<_, _>>();
        if names.len() != program.functions.len() {
            return trap("duplicate conditional rank source name");
        }
        for (&id, g) in &graphs {
            let f = &program.functions[id];
            for &b in &g.live {
                for s in &f.blocks[b].statements {
                    if let Statement::Call { function, .. } = s
                        && names
                            .get(function.as_str())
                            .is_none_or(|id| !graphs.contains_key(id))
                    {
                        return trap("conditional rank original live call outside scope");
                    }
                }
            }
        }
        Ok(Self { program, graphs })
    }
    pub fn graphs(&self) -> &BTreeMap<usize, Graph> {
        &self.graphs
    }
    pub fn trace(
        &self,
        entry: usize,
        args: &[Value],
        fuel: u64,
    ) -> std::result::Result<RankedTrace, String> {
        self.run(entry, args, fuel)
            .map_err(|why| format!("conditional original rank trace: {why:?}"))
    }
    fn run(&self, entry: usize, args: &[Value], mut fuel: u64) -> Result<RankedTrace> {
        if !self.graphs.contains_key(&entry) {
            return trap("conditional rank entry outside scope");
        }
        let (returned, events) = selected_copy_trace::run_with_budget(
            self.program,
            &self.program.functions[entry].name,
            args,
            &mut fuel,
        )?;
        let (edges, ranks) = self.review(entry, args, &returned, &events, &mut fuel)?;
        Ok(RankedTrace {
            returned,
            events,
            edges,
            ranks,
            fuel_remaining: fuel,
        })
    }
    fn review(
        &self,
        entry: usize,
        args: &[Value],
        returned: &Value,
        events: &[Event],
        fuel: &mut u64,
    ) -> Result<(Vec<EdgeVisit>, Vec<RankVisit>)> {
        if events.len() > 16_384 || *fuel > 100_000 {
            return Err(Stop::Limit);
        }
        let mut active: Vec<Active> = vec![];
        let mut edges = vec![];
        let mut ranks: Vec<RankVisit> = vec![];
        let mut root_return = None;
        let mut next = 0;
        for (index, event) in events.iter().enumerate() {
            *fuel = fuel.checked_sub(1).ok_or(Stop::Limit)?;
            if let Event::Enter {
                id,
                function,
                args: actual,
            } = event
            {
                if root_return.is_some()
                    || *id != next
                    || active.len() >= 8
                    || !self.graphs.contains_key(function)
                {
                    return trap("conditional rank activation identity");
                }
                if let Some(parent) = active.last_mut() {
                    let pending = parent.pending.as_mut().ok_or_else(|| {
                        Stop::Trap("conditional rank unexpected nested entry".into())
                    })?;
                    if pending.entered
                        || pending.callee != *function
                        || pending.arguments.as_slice() != actual.as_slice()
                    {
                        return trap("conditional rank nested call/entry differs");
                    }
                    pending.entered = true;
                } else if next != 0 || *function != entry || actual.as_slice() != args {
                    return trap("conditional rank exact root invocation differs");
                }
                let f = &self.program.functions[*function];
                let entry_values = original_args(f, actual)?;
                active.push(Active {
                    id: *id,
                    function: *function,
                    entry_values,
                    requires: 0,
                    block: None,
                    statement: 0,
                    branch: None,
                    pending: None,
                    previous: BTreeMap::new(),
                });
                next += 1;
                continue;
            }
            let a = active
                .last_mut()
                .ok_or_else(|| Stop::Trap("conditional rank event without activation".into()))?;
            let f = &self.program.functions[a.function];
            let g = &self.graphs[&a.function];
            match event {
                Event::Enter { .. } => unreachable!(),
                Event::Requires { id, index: clause } => {
                    if *id != a.id
                        || a.block.is_some()
                        || *clause != a.requires
                        || *clause >= f.requires.len()
                    {
                        return trap("conditional rank original requires chronology");
                    }
                    a.requires += 1;
                }
                Event::Block { id, block, locals } => {
                    if *id != a.id
                        || a.pending.is_some()
                        || a.requires != f.requires.len()
                        || !g.live.contains(block)
                    {
                        return trap("conditional rank actual source block outside scope");
                    }
                    let mut incoming = None;
                    let mut was_back = false;
                    if let Some(from) = a.block {
                        let origin = &f.blocks[from];
                        if a.statement != origin.statements.len() {
                            return trap("conditional rank incomplete previous source block");
                        }
                        let kind = match (&origin.terminator, a.branch) {
                            (Terminator::Goto(to), None) if *to == *block => EdgeKind::Jump,
                            (Terminator::Branch { then_block, .. }, Some(true))
                                if *then_block == *block =>
                            {
                                EdgeKind::BranchTrue
                            }
                            (Terminator::Branch { else_block, .. }, Some(false))
                                if *else_block == *block =>
                            {
                                EdgeKind::BranchFalse
                            }
                            _ => {
                                return trap(
                                    "conditional rank original branch/goto successor differs",
                                );
                            }
                        };
                        let edge = SourceEdge {
                            from,
                            to: *block,
                            kind,
                        };
                        if !g.edges.contains(&edge) {
                            return trap("conditional rank actual edge outside live graph");
                        }
                        was_back = g.backedges.contains(&(from, *block));
                        incoming = Some(edges.len());
                        edges.push(EdgeVisit {
                            source_event: index,
                            activation: a.id,
                            function: a.function,
                            edge,
                            backedge: was_back,
                        });
                    } else if *block != g.entry {
                        return trap("conditional rank first original block differs");
                    }
                    a.block = Some(*block);
                    a.statement = 0;
                    a.branch = None;
                    let b = &f.blocks[*block];
                    if let Some(measure) = &b.decreases {
                        if !g.ranked_headers.contains(block) {
                            return trap("conditional rank visited unbound header");
                        }
                        // Reconstruct from the actual original source snapshot,
                        // preserve initial formals for old(..), and evaluate in Z.
                        let slots = original_locals(f, locals)?;
                        let mut frame = Frame {
                            f,
                            slots,
                            entry: a.entry_values.clone(),
                            result: None,
                            fuel: &mut *fuel,
                        };
                        for e in &b.invariants {
                            frame.check(e, "conditional original rank invariant false")?;
                        }
                        let rank = frame.eval(measure, Mode::Spec)?.int()?;
                        let previous = if was_back {
                            let old = *a.previous.get(block).ok_or_else(|| {
                                Stop::Trap("conditional rank backedge without header visit".into())
                            })?;
                            let prior = &ranks[old];
                            // The original proof requires nonnegative endpoints
                            // only on a real backedge; a zero-trip header may
                            // have a negative mathematical measure.
                            if prior.activation != a.id
                                || prior.function != a.function
                                || prior.header != *block
                                || prior.rank < BigInt::zero()
                                || rank < BigInt::zero()
                                || rank >= prior.rank
                            {
                                return trap(
                                    "conditional original rank did not strictly decrease on backedge",
                                );
                            }
                            Some(old)
                        } else {
                            None
                        };
                        a.previous.insert(*block, ranks.len());
                        ranks.push(RankVisit {
                            source_event: index,
                            activation: a.id,
                            function: a.function,
                            header: *block,
                            rank,
                            incoming,
                            previous,
                        });
                    } else if was_back {
                        return trap("conditional rank backedge to unranked header");
                    }
                }
                Event::Check {
                    id,
                    block,
                    statement,
                } => {
                    let s = a.statement(f, *id, *block, *statement)?;
                    if !matches!(s, Statement::Check { .. }) {
                        return trap("conditional rank original check site");
                    }
                    a.statement += 1;
                }
                Event::Assign {
                    id,
                    block,
                    statement,
                    ..
                } => {
                    let s = a.statement(f, *id, *block, *statement)?;
                    if !matches!(s, Statement::Assign { .. }) {
                        return trap("conditional rank original assignment site");
                    }
                    a.statement += 1;
                }
                Event::Call {
                    id,
                    block,
                    statement,
                    callee,
                    args,
                    ..
                } => {
                    let s = a.statement(f, *id, *block, *statement)?;
                    let Statement::Call { function, .. } = s else {
                        return trap("conditional rank original call site");
                    };
                    if !self.graphs.contains_key(callee)
                        || self.program.functions[*callee].name != *function
                    {
                        return trap("conditional rank original call target differs");
                    }
                    a.pending = Some(Pending {
                        callee: *callee,
                        arguments: args.clone(),
                        entered: false,
                        returned: None,
                    });
                }
                Event::Destination {
                    id,
                    block,
                    statement,
                    value,
                    ..
                } => {
                    if *id != a.id || a.block != Some(*block) || a.statement != *statement {
                        return trap("conditional rank original destination site");
                    }
                    let pending = a.pending.take().ok_or_else(|| {
                        Stop::Trap("conditional rank destination without call".into())
                    })?;
                    if !pending.entered || pending.returned.as_ref() != Some(value) {
                        return trap("conditional rank original destination result differs");
                    }
                    a.statement += 1;
                }
                Event::Branch { id, block, value } => {
                    if *id != a.id
                        || a.block != Some(*block)
                        || a.pending.is_some()
                        || a.branch.is_some()
                        || a.statement != f.blocks[*block].statements.len()
                        || !matches!(f.blocks[*block].terminator, Terminator::Branch { .. })
                    {
                        return trap("conditional rank original branch site");
                    }
                    a.branch = Some(*value);
                }
                Event::Return {
                    id, block, value, ..
                } => {
                    if *id != a.id
                        || a.block != Some(*block)
                        || a.pending.is_some()
                        || a.branch.is_some()
                        || a.statement != f.blocks[*block].statements.len()
                        || !matches!(f.blocks[*block].terminator, Terminator::Return(_))
                    {
                        return trap("conditional rank original return site");
                    }
                    Data::import(value, &f.ret)?;
                    let finished = active.pop().ok_or(Stop::Limit)?;
                    if let Some(parent) = active.last_mut() {
                        let pending = parent.pending.as_mut().ok_or_else(|| {
                            Stop::Trap("conditional rank return without pending call".into())
                        })?;
                        if !pending.entered
                            || pending.callee != finished.function
                            || pending.returned.is_some()
                        {
                            return trap("conditional rank nested return differs");
                        }
                        pending.returned = Some(value.clone());
                    } else if root_return.replace(value.clone()).is_some()
                        || finished.function != entry
                    {
                        return trap("conditional rank duplicate or detached root return");
                    }
                }
            }
        }
        if !active.is_empty() || root_return.as_ref() != Some(returned) {
            return trap("conditional rank incomplete original trace");
        }
        Ok((edges, ranks))
    }
}
struct Pending {
    callee: usize,
    arguments: Vec<Value>,
    entered: bool,
    returned: Option<Value>,
}
struct Active {
    id: usize,
    function: usize,
    entry_values: Vec<Option<Data>>,
    requires: usize,
    block: Option<usize>,
    statement: usize,
    branch: Option<bool>,
    pending: Option<Pending>,
    previous: BTreeMap<usize, usize>,
}
impl Active {
    fn statement<'a>(
        &self,
        f: &'a Function,
        id: usize,
        block: usize,
        statement: usize,
    ) -> Result<&'a Statement> {
        if id != self.id
            || self.block != Some(block)
            || self.statement != statement
            || self.pending.is_some()
            || self.branch.is_some()
        {
            return trap("conditional rank original statement chronology");
        }
        f.blocks
            .get(block)
            .and_then(|b| b.statements.get(statement))
            .ok_or(Stop::Limit)
    }
}
fn original_args(f: &Function, args: &[Value]) -> Result<Vec<Option<Data>>> {
    if f.params.len() != args.len() {
        return trap("conditional rank original argument count");
    }
    let mut entry = vec![None; f.locals.len()];
    for (&id, value) in f.params.iter().zip(args) {
        let local = f.locals.get(id).ok_or(Stop::Limit)?;
        let home = entry.get_mut(id).ok_or(Stop::Limit)?;
        if home.is_some() {
            return trap("conditional rank duplicate original formal");
        }
        *home = Some(Data::import(value, &local.ty)?);
    }
    Ok(entry)
}
fn original_locals(f: &Function, locals: &[Option<Value>]) -> Result<Vec<Option<Data>>> {
    if f.locals.len() != locals.len() {
        return trap("conditional rank original local snapshot extent");
    }
    locals
        .iter()
        .zip(&f.locals)
        .map(|(value, local)| {
            value
                .as_ref()
                .map(|v| Data::import(v, &local.ty))
                .transpose()
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    fn scope(p: &Program) -> Vec<FunctionScope> {
        p.functions
            .iter()
            .enumerate()
            .map(|(function, f)| {
                // Syntactically unreachable blocks only in this source-only
                // diagnostic. Codegen's real scope must use its sealed proof.
                let mut succ = vec![BTreeSet::new(); f.blocks.len()];
                for (from, b) in f.blocks.iter().enumerate() {
                    succ[from].extend(outgoing(from, &b.terminator).iter().map(|e| e.to));
                }
                let live = reach(f.entry, &succ, None);
                FunctionScope {
                    function,
                    dead_blocks: (0..f.blocks.len()).filter(|b| !live.contains(b)).collect(),
                }
            })
            .collect()
    }
    #[test]
    fn rank_witness_uses_mathematical_decrease_and_rejects_non_decreasing_original_source() {
        let good=rable_mir::lower(&rable_syntax::parse(
            "#[verified] #[total] fn main(n:u64)->u64 requires{n<=8}{let mut x:u64=n;while x>0 invariant{x<=8} decreases{x}{x=x-1;} return x;}"
        ).unwrap()).unwrap();
        let a = RankedCopyScope::new(&good, &scope(&good)).unwrap();
        let t = a.trace(0, &[Value::U64(3)], 100_000).unwrap();
        assert_eq!(t.returned, Value::U64(0));
        assert_eq!(
            t.ranks.iter().map(|r| r.rank.clone()).collect::<Vec<_>>(),
            [3, 2, 1, 0]
                .into_iter()
                .map(BigInt::from)
                .collect::<Vec<_>>()
        );
        assert_eq!(t.ranks.iter().filter(|r| r.previous.is_some()).count(), 3);
        assert_eq!(t.edges.iter().filter(|e| e.backedge).count(), 3);
        assert!(a.trace(0, &[Value::U64(3)], 1).is_err());
        let bad=rable_mir::lower(&rable_syntax::parse(
            "#[verified] #[total] fn main(n:u64)->u64 requires{n<=8}{let mut x:u64=n;while x>0 invariant{x<=8} decreases{8-x}{x=x-1;} return x;}"
        ).unwrap()).unwrap();
        // Existing trace completes this original source without a mathematical
        // rank check. The separate diagnostic must not invent a proof.
        assert_eq!(
            selected_copy_trace::run(&bad, "main", &[Value::U64(3)], 100_000)
                .unwrap()
                .0,
            Value::U64(0)
        );
        let b = RankedCopyScope::new(&bad, &scope(&bad)).unwrap();
        assert!(
            b.trace(0, &[Value::U64(3)], 100_000)
                .unwrap_err()
                .contains("did not strictly decrease")
        );
    }
}

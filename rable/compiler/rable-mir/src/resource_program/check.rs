use super::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type R<T> = Result<T, Issue>;
type Checked<T> = Result<T, Diagnostic>;
fn diag(
    function: Option<usize>,
    block: Option<BlockId>,
    op: Option<usize>,
    issue: Issue,
) -> Diagnostic {
    Diagnostic {
        function,
        block,
        op,
        issue,
    }
}
fn require(ok: bool, issue: Issue) -> R<()> {
    if ok { Ok(()) } else { Err(issue) }
}
/// Read-only call packet catalog. The canonical mixed graph contributes
/// only a scalar signature for an ordinary pure function, never a body.
struct CallSignature<'a> {
    name: &'a str,
    params: &'a [ResourceParam],
    result: ResultMode,
    return_origin: Option<ReturnOrigin>,
}
trait Catalog {
    fn len(&self) -> usize;
    fn entry(&self) -> usize;
    fn body(&self, id: usize) -> Option<&ResourceFunction>;
    fn signature(&self, id: usize) -> Option<CallSignature<'_>>;
}
fn signature(f: &ResourceFunction) -> CallSignature<'_> {
    CallSignature {
        name: &f.name,
        params: &f.params,
        result: f.result,
        return_origin: f.return_origin,
    }
}
impl Catalog for ResourceProgram {
    fn len(&self) -> usize {
        self.functions.len()
    }
    fn entry(&self) -> usize {
        self.entry
    }
    fn body(&self, id: usize) -> Option<&ResourceFunction> {
        self.functions.get(id)
    }
    fn signature(&self, id: usize) -> Option<CallSignature<'_>> {
        self.body(id).map(signature)
    }
}
impl Catalog for CanonicalResourceBodies {
    fn len(&self) -> usize {
        self.len()
    }
    fn entry(&self) -> usize {
        self.entry()
    }
    fn body(&self, id: usize) -> Option<&ResourceFunction> {
        self.body(id)
    }
    fn signature(&self, id: usize) -> Option<CallSignature<'_>> {
        Some(match self.functions.get(id)? {
            CanonicalBody::Resource(f) => signature(f),
            CanonicalBody::Pure(f) => CallSignature {
                name: &f.name,
                params: &f.params,
                result: f.result,
                return_origin: None,
            },
        })
    }
}
impl ResourceFunction {
    fn local(&self, id: LocalId) -> R<ResourceLocal> {
        self.locals.get(id).copied().ok_or(Issue::InvalidLocal)
    }
    fn scalar(&self, id: LocalId) -> R<ScalarType> {
        match self.local(id)?.kind {
            LocalKind::Scalar(t) => Ok(t),
            _ => Err(Issue::WrongType),
        }
    }
    fn operand(&self, value: Operand) -> R<ScalarType> {
        Ok(match value {
            Operand::Local(id) => self.scalar(id)?,
            Operand::U8(_) => ScalarType::U8,
            Operand::U64(_) => ScalarType::U64,
            Operand::Bool(_) => ScalarType::Bool,
        })
    }
    fn expect(&self, id: LocalId, kind: LocalKind) -> R<()> {
        require(self.local(id)?.kind == kind, Issue::WrongType)
    }
    fn scalar_operand(&self, value: Operand, ty: ScalarType) -> R<()> {
        require(self.operand(value)? == ty, Issue::WrongType)
    }
    fn resource_access(&self, id: LocalId, mutation: bool) -> R<()> {
        let local = self.local(id)?;
        require(
            match local.kind {
                LocalKind::Owner => !mutation || local.mutable,
                LocalKind::Shared => !mutation,
                LocalKind::Exclusive => true,
                LocalKind::Scalar(_) => false,
            },
            Issue::InvalidBorrow,
        )
    }
    fn parameter(&self, id: LocalId) -> R<ParamMode> {
        self.params
            .iter()
            .find(|p| p.local == id)
            .map(|p| p.mode)
            .ok_or(Issue::InvalidContract)
    }
    fn snapshot(&self, owner: Snapshot, post: bool) -> R<()> {
        match owner {
            Snapshot::Current(id) => require(
                match self.parameter(id)? {
                    ParamMode::Take => !post,
                    ParamMode::Share | ParamMode::Mut => true,
                    ParamMode::Scalar(_) => false,
                },
                Issue::InvalidContract,
            ),
            Snapshot::Old(id) => require(
                post && !matches!(self.parameter(id)?, ParamMode::Scalar(_)),
                Issue::InvalidContract,
            ),
            Snapshot::Result => require(
                post && self.result == ResultMode::Owner,
                Issue::InvalidContract,
            ),
        }
    }
    fn contract(
        &self,
        e: &ContractExpr,
        post: bool,
        scope: &mut BTreeSet<usize>,
        seen: &mut BTreeSet<usize>,
        steps: &mut usize,
        depth: usize,
    ) -> R<()> {
        *steps += 1;
        require(*steps <= MAX_OPS && depth <= 64, Issue::Limit)?;
        use ContractKind as C;
        use ScalarType as T;
        let ty = match &e.kind {
            C::U8(_) => T::U8,
            C::U64(_) => T::U64,
            C::Bool(_) => T::Bool,
            C::Scalar(id) | C::OldScalar(id) => {
                require(
                    !matches!(e.kind, C::OldScalar(_)) || post,
                    Issue::InvalidContract,
                )?;
                let ParamMode::Scalar(t) = self.parameter(*id)? else {
                    return Err(Issue::InvalidContract);
                };
                t
            }
            C::ResultScalar => {
                require(post, Issue::InvalidContract)?;
                let ResultMode::Scalar(t) = self.result else {
                    return Err(Issue::InvalidContract);
                };
                t
            }
            C::Binder(id) => {
                require(scope.contains(id), Issue::InvalidContract)?;
                T::U64
            }
            C::Len(owner) | C::Cap(owner) => {
                self.snapshot(*owner, post)?;
                T::U64
            }
            C::At { owner, index } => {
                self.snapshot(*owner, post)?;
                self.contract(index, post, scope, seen, steps, depth + 1)?;
                require(index.ty == T::U64, Issue::InvalidContract)?;
                T::U8
            }
            C::Binary { op, left, right } => {
                self.contract(left, post, scope, seen, steps, depth + 1)?;
                self.contract(right, post, scope, seen, steps, depth + 1)?;
                binary_type(*op, left.ty, right.ty).ok_or(Issue::InvalidContract)?
            }
            C::Not(value) => {
                self.contract(value, post, scope, seen, steps, depth + 1)?;
                require(value.ty == T::Bool, Issue::InvalidContract)?;
                T::Bool
            }
            C::Forall {
                binder,
                lo,
                hi,
                body,
            } => {
                self.contract(lo, post, scope, seen, steps, depth + 1)?;
                self.contract(hi, post, scope, seen, steps, depth + 1)?;
                require(
                    lo.ty == T::U64
                        && hi.ty == T::U64
                        && seen.insert(*binder)
                        && scope.insert(*binder),
                    Issue::InvalidContract,
                )?;
                self.contract(body, post, scope, seen, steps, depth + 1)?;
                scope.remove(binder);
                require(body.ty == T::Bool, Issue::InvalidContract)?;
                T::Bool
            }
        };
        require(e.ty == ty, Issue::InvalidContract)
    }
    fn check_op(&self, p: &impl Catalog, op: &ResourceOp) -> R<Option<LocalId>> {
        use LocalKind as L;
        use ScalarType as T;
        let written = match op {
            ResourceOp::Assign { dest, value } => {
                self.expect(*dest, L::Scalar(self.operand(*value)?))?;
                Some(*dest)
            }
            ResourceOp::Binary {
                dest,
                op,
                left,
                right,
            } => {
                let ty = binary_type(*op, self.operand(*left)?, self.operand(*right)?)
                    .ok_or(Issue::UnsupportedOperation)?;
                self.expect(*dest, L::Scalar(ty))?;
                Some(*dest)
            }
            ResourceOp::Not { dest, value } => {
                self.scalar_operand(*value, T::Bool)?;
                self.expect(*dest, L::Scalar(T::Bool))?;
                Some(*dest)
            }
            ResourceOp::Empty { owner } => {
                self.expect(*owner, L::Owner)?;
                Some(*owner)
            }
            ResourceOp::Move { source, dest } => {
                self.expect(*source, L::Owner)?;
                self.expect(*dest, L::Owner)?;
                require(source != dest, Issue::Alias)?;
                Some(*dest)
            }
            ResourceOp::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                self.resource_access(*owner, true)?;
                self.scalar_operand(*capacity, T::U64)?;
                self.expect(*success, L::Scalar(T::Bool))?;
                Some(*success)
            }
            ResourceOp::Push {
                owner,
                byte,
                success,
            } => {
                self.resource_access(*owner, true)?;
                self.scalar_operand(*byte, T::U8)?;
                self.expect(*success, L::Scalar(T::Bool))?;
                Some(*success)
            }
            ResourceOp::Len { owner, dest } => {
                self.resource_access(*owner, false)?;
                self.expect(*dest, L::Scalar(T::U64))?;
                Some(*dest)
            }
            ResourceOp::At { owner, index, dest } => {
                self.resource_access(*owner, false)?;
                self.scalar_operand(*index, T::U64)?;
                self.expect(*dest, L::Scalar(T::U8))?;
                Some(*dest)
            }
            ResourceOp::Drop { owner } => {
                self.expect(*owner, L::Owner)?;
                None
            }
            ResourceOp::Call { callee, args, dest } => {
                let f = p.signature(*callee).ok_or(Issue::InvalidFunction)?;
                require(args.len() == f.params.len(), Issue::InvalidParameter)?;
                let mut origins = BTreeMap::<LocalId, bool>::new();
                for (arg, param) in args.iter().zip(f.params) {
                    let exclusive = match (arg, param.mode) {
                        (CallArg::Scalar(o), ParamMode::Scalar(t)) => {
                            self.scalar_operand(*o, t)?;
                            continue;
                        }
                        (CallArg::Take(id), ParamMode::Take)
                        | (CallArg::Mut(id), ParamMode::Mut) => {
                            self.expect(*id, L::Owner)?;
                            if matches!(arg, CallArg::Mut(_)) {
                                require(self.local(*id)?.mutable, Issue::InvalidBorrow)?;
                            }
                            (*id, true)
                        }
                        (CallArg::Share(id), ParamMode::Share) => {
                            self.expect(*id, L::Owner)?;
                            (*id, false)
                        }
                        _ => return Err(Issue::WrongType),
                    };
                    let (id, unique) = exclusive;
                    if let Some(old) = origins.insert(id, unique) {
                        require(!old && !unique, Issue::Alias)?;
                    }
                }
                match (*dest, f.result) {
                    (CallDest::Unit, ResultMode::Unit) => None,
                    (CallDest::Scalar(id), ResultMode::Scalar(t)) => {
                        self.expect(id, L::Scalar(t))?;
                        Some(id)
                    }
                    (CallDest::Owner(id), ResultMode::Owner) => {
                        self.expect(id, L::Owner)?;
                        Some(id)
                    }
                    _ => return Err(Issue::InvalidReturn),
                }
            }
        };
        Ok(written)
    }
    fn check_exit(&self, exit: ResourceExit) -> R<()> {
        match exit {
            ResourceExit::Goto(_) => Ok(()),
            ResourceExit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                self.scalar_operand(condition, ScalarType::Bool)?;
                require(then_block != else_block, Issue::InvalidSuccessor)
            }
            ResourceExit::ReturnUnit => {
                require(self.result == ResultMode::Unit, Issue::InvalidReturn)
            }
            ResourceExit::ReturnScalar(value) => require(
                self.result == ResultMode::Scalar(self.operand(value)?),
                Issue::InvalidReturn,
            ),
            ResourceExit::ReturnOwner(id) => {
                require(self.result == ResultMode::Owner, Issue::InvalidReturn)?;
                self.expect(id, LocalKind::Owner)
            }
        }
    }
}
fn successors(exit: ResourceExit) -> [Option<BlockId>; 2] {
    match exit {
        ResourceExit::Goto(to) => [Some(to), None],
        ResourceExit::Branch {
            then_block,
            else_block,
            ..
        } => [Some(then_block), Some(else_block)],
        ResourceExit::ReturnUnit | ResourceExit::ReturnScalar(_) | ResourceExit::ReturnOwner(_) => {
            [None, None]
        }
    }
}
fn preflight(p: &impl Catalog, id: usize) -> Checked<Vec<BlockId>> {
    let f = p
        .body(id)
        .ok_or_else(|| diag(Some(id), None, None, Issue::InvalidFunction))?;
    let setup = |issue| diag(Some(id), None, None, issue);
    require(
        !f.name.is_empty()
            && f.params.len() <= MAX_PARAMS
            && f.locals.len() <= MAX_LOCALS
            && f.blocks.len() <= MAX_BLOCKS,
        Issue::Limit,
    )
    .map_err(setup)?;
    require(f.entry < f.blocks.len(), Issue::InvalidEntry).map_err(setup)?;
    let mut defs = BTreeSet::new();
    for param in &f.params {
        let local = f.local(param.local).map_err(setup)?;
        require(
            local.kind == param.mode.kind() && !local.mutable && defs.insert(param.local),
            Issue::InvalidParameter,
        )
        .map_err(setup)?;
    }
    for (i, l) in f.locals.iter().enumerate() {
        if matches!(l.kind, LocalKind::Shared | LocalKind::Exclusive) && !defs.contains(&i) {
            return Err(setup(Issue::InvalidParameter));
        }
    }
    match (f.result, f.return_origin) {
        (ResultMode::Owner, Some(ReturnOrigin::Fresh)) => (),
        (ResultMode::Owner, Some(ReturnOrigin::TransferParam(param))) => {
            require(
                f.params
                    .iter()
                    .any(|p| p.local == param && p.mode == ParamMode::Take),
                Issue::InvalidOrigin,
            )
            .map_err(setup)?;
        }
        (ResultMode::Unit | ResultMode::Scalar(_), None) => (),
        _ => return Err(setup(Issue::InvalidOrigin)),
    }
    let mut steps = 0;
    for (post, clauses) in [(false, &f.requires), (true, &f.ensures)] {
        for e in clauses {
            require(e.ty == ScalarType::Bool, Issue::InvalidContract).map_err(setup)?;
            f.contract(
                e,
                post,
                &mut BTreeSet::new(),
                &mut BTreeSet::new(),
                &mut steps,
                0,
            )
            .map_err(setup)?;
        }
    }
    let n = f.blocks.len();
    let mut indegree = vec![0usize; n];
    let mut count = 0usize;
    for (block, b) in f.blocks.iter().enumerate() {
        count = count
            .checked_add(b.ops.len())
            .ok_or_else(|| setup(Issue::Limit))?;
        require(count <= MAX_OPS, Issue::Limit).map_err(setup)?;
        for (index, op) in b.ops.iter().enumerate() {
            let at = |issue| diag(Some(id), Some(block), Some(index), issue);
            if let Some(dest) = f.check_op(p, op).map_err(at)? {
                let local = f.local(dest).map_err(at)?;
                // No owner re-initialization, immutable assignment, or writes
                // to borrowed descriptors. Mutable scalar temporaries may
                // have multiple definitions in disjoint branches.
                if local.kind == LocalKind::Owner || !local.mutable {
                    require(defs.insert(dest), Issue::DuplicateInitialization).map_err(at)?;
                }
            }
        }
        f.check_exit(b.exit)
            .map_err(|issue| diag(Some(id), Some(block), None, issue))?;
        for next in successors(b.exit).into_iter().flatten() {
            if next >= n {
                return Err(diag(Some(id), Some(block), None, Issue::InvalidSuccessor));
            }
            indegree[next] += 1;
        }
    }
    let mut ready: VecDeque<_> = (0..n).filter(|&b| indegree[b] == 0).collect();
    let mut order = Vec::with_capacity(n);
    while let Some(b) = ready.pop_front() {
        order.push(b);
        for next in successors(f.blocks[b].exit).into_iter().flatten() {
            indegree[next] -= 1;
            if indegree[next] == 0 {
                ready.push_back(next);
            }
        }
    }
    require(order.len() == n, Issue::Cycle).map_err(setup)?;
    Ok(order)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Origin {
    Param(LocalId),
    Fresh { block: BlockId, op: usize },
}
#[derive(Clone, Debug)]
struct Flow {
    owners: BTreeMap<LocalId, Origin>,
    scalars: BTreeSet<LocalId>,
}
impl Flow {
    fn read(&self, operand: Operand) -> R<()> {
        if let Operand::Local(id) = operand {
            require(self.scalars.contains(&id), Issue::UninitializedScalar)?;
        }
        Ok(())
    }
    fn origin(&self, owner: LocalId) -> R<Origin> {
        self.owners.get(&owner).copied().ok_or(Issue::OwnerNotLive)
    }
    fn live_access(&self, f: &ResourceFunction, id: LocalId) -> R<()> {
        if f.local(id)?.kind == LocalKind::Owner {
            self.origin(id)?;
        }
        Ok(())
    }
    fn take(&mut self, owner: LocalId) -> R<Origin> {
        self.owners.remove(&owner).ok_or(Issue::OwnerNotLive)
    }
    fn put(&mut self, id: LocalId, origin: Origin) -> R<()> {
        require(
            !self.owners.contains_key(&id) && !self.owners.values().any(|&v| v == origin),
            Issue::Alias,
        )?;
        self.owners.insert(id, origin);
        Ok(())
    }
    fn merge(&mut self, other: Self) -> R<()> {
        require(self.owners == other.owners, Issue::OwnerJoin)?;
        self.scalars.retain(|id| other.scalars.contains(id));
        Ok(())
    }
    fn apply(
        &mut self,
        p: &impl Catalog,
        f: &ResourceFunction,
        op: &ResourceOp,
        origin: Origin,
        bounds: &[Option<ResourceBounds>],
        peak: &mut usize,
    ) -> R<()> {
        match *op {
            ResourceOp::Assign { dest, value } | ResourceOp::Not { dest, value } => {
                self.read(value)?;
                self.scalars.insert(dest);
            }
            ResourceOp::Binary {
                dest, left, right, ..
            } => {
                self.read(left)?;
                self.read(right)?;
                self.scalars.insert(dest);
            }
            ResourceOp::Empty { owner } => self.put(owner, origin)?,
            ResourceOp::Move { source, dest } => {
                let moved = self.take(source)?;
                self.put(dest, moved)?;
            }
            ResourceOp::ReserveTo {
                owner,
                capacity,
                success,
            } => {
                self.live_access(f, owner)?;
                self.read(capacity)?;
                self.scalars.insert(success);
            }
            ResourceOp::Push {
                owner,
                byte,
                success,
            } => {
                self.live_access(f, owner)?;
                self.read(byte)?;
                self.scalars.insert(success);
            }
            ResourceOp::Len { owner, dest } => {
                self.live_access(f, owner)?;
                self.scalars.insert(dest);
            }
            ResourceOp::At { owner, index, dest } => {
                self.live_access(f, owner)?;
                self.read(index)?;
                self.scalars.insert(dest);
            }
            ResourceOp::Drop { owner } => {
                self.take(owner)?;
            }
            ResourceOp::Call {
                callee,
                ref args,
                dest,
            } => {
                let callee_f = p.signature(callee).ok_or(Issue::InvalidFunction)?;
                let demand = bounds[callee].ok_or(Issue::Cycle)?;
                let mut taken = BTreeMap::new();
                for (&arg, param) in args.iter().zip(callee_f.params) {
                    match arg {
                        CallArg::Scalar(o) => self.read(o)?,
                        CallArg::Take(id) => {
                            taken.insert(param.local, self.take(id)?);
                        }
                        CallArg::Share(id) | CallArg::Mut(id) => {
                            self.origin(id)?;
                        }
                    }
                }
                // Caller-owned retained objects (including loaned objects) stay
                // live while the callee runs; taken objects are counted in its
                // demand exactly once, not as retained caller objects.
                *peak = (*peak).max(
                    self.owners
                        .len()
                        .checked_add(demand.peak_owners)
                        .ok_or(Issue::Limit)?,
                );
                match dest {
                    CallDest::Unit => (),
                    CallDest::Scalar(id) => {
                        self.scalars.insert(id);
                    }
                    CallDest::Owner(id) => {
                        let returned = match callee_f.return_origin.ok_or(Issue::InvalidOrigin)? {
                            ReturnOrigin::Fresh => origin,
                            ReturnOrigin::TransferParam(formal) => {
                                *taken.get(&formal).ok_or(Issue::InvalidOrigin)?
                            }
                        };
                        self.put(id, returned)?;
                    }
                }
            }
        }
        *peak = (*peak).max(self.owners.len());
        require(*peak <= MAX_LIVE_OWNERS, Issue::ResourcePeak)
    }
    fn return_check(&self, f: &ResourceFunction, exit: ResourceExit) -> R<()> {
        match exit {
            ResourceExit::ReturnUnit => require(self.owners.is_empty(), Issue::OutstandingOwner),
            ResourceExit::ReturnScalar(value) => {
                self.read(value)?;
                require(self.owners.is_empty(), Issue::OutstandingOwner)
            }
            ResourceExit::ReturnOwner(id) => {
                let origin = self.origin(id)?;
                require(self.owners.len() == 1, Issue::OutstandingOwner)?;
                require(
                    match f.return_origin {
                        Some(ReturnOrigin::Fresh) => matches!(origin, Origin::Fresh { .. }),
                        Some(ReturnOrigin::TransferParam(param)) => origin == Origin::Param(param),
                        None => false,
                    },
                    Issue::InvalidOrigin,
                )
            }
            ResourceExit::Branch { condition, .. } => self.read(condition),
            ResourceExit::Goto(_) => Ok(()),
        }
    }
}
fn check_flow(
    p: &impl Catalog,
    id: usize,
    order: &[BlockId],
    bounds: &[Option<ResourceBounds>],
) -> Checked<ResourceBounds> {
    let f = p
        .body(id)
        .ok_or_else(|| diag(Some(id), None, None, Issue::InvalidFunction))?;
    let setup = |issue| diag(Some(id), None, None, issue);
    let mut work = f.blocks.len();
    let mut depth = 1usize;
    for b in &f.blocks {
        work = work
            .checked_add(b.ops.len())
            .ok_or_else(|| setup(Issue::Limit))?;
        for op in &b.ops {
            if let ResourceOp::Call { callee, .. } = op {
                let bound = bounds[*callee].ok_or_else(|| setup(Issue::Cycle))?;
                depth = depth.max(1 + bound.depth);
                work = work
                    .checked_add(bound.work)
                    .ok_or_else(|| setup(Issue::Limit))?;
            }
        }
    }
    require(depth <= MAX_DEPTH && work <= MAX_WORK, Issue::Limit).map_err(setup)?;
    let mut entry = Flow {
        owners: BTreeMap::new(),
        scalars: BTreeSet::new(),
    };
    for param in &f.params {
        match param.mode {
            ParamMode::Scalar(_) => {
                entry.scalars.insert(param.local);
            }
            ParamMode::Take => {
                entry.owners.insert(param.local, Origin::Param(param.local));
            }
            _ => (),
        }
    }
    let mut peak = entry.owners.len();
    require(peak <= MAX_LIVE_OWNERS, Issue::ResourcePeak).map_err(setup)?;
    let mut incoming = vec![None; f.blocks.len()];
    incoming[f.entry] = Some(entry);
    for &block in order {
        let Some(mut flow) = incoming[block].take() else {
            continue;
        };
        let b = &f.blocks[block];
        for (index, op) in b.ops.iter().enumerate() {
            flow.apply(
                p,
                f,
                op,
                Origin::Fresh { block, op: index },
                bounds,
                &mut peak,
            )
            .map_err(|issue| diag(Some(id), Some(block), Some(index), issue))?;
        }
        flow.return_check(f, b.exit)
            .map_err(|issue| diag(Some(id), Some(block), None, issue))?;
        for next in successors(b.exit).into_iter().flatten() {
            match &mut incoming[next] {
                Some(prev) => prev
                    .merge(flow.clone())
                    .map_err(|issue| diag(Some(id), Some(block), None, issue))?,
                empty @ None => *empty = Some(flow.clone()),
            }
        }
    }
    Ok(ResourceBounds {
        peak_owners: peak,
        depth,
        work,
    })
}

/// Checks the actual typed graph, signatures, contract shapes and linear
/// ownership flow (including ordinary owner transfer across calls). Resource
/// capacities, indexing, numeric overflow, allocation-response contracts and
/// other logical obligations still require independent proof.
pub fn check(p: &ResourceProgram) -> Checked<CheckedResources> {
    Ok(CheckedResources {
        functions: check_catalog(p)?
            .into_iter()
            .map(|b| b.expect("legacy catalog contains only resource bodies"))
            .collect(),
    })
}

/// Check resource-only ownership shape through exact scalar boundary
/// signatures. Pure body work/termination/contracts are not checked here,
/// so no legacy CheckedResources or aggregate execution bound is returned.
pub(super) fn check_canonical(p: &CanonicalResourceBodies) -> Checked<()> {
    check_catalog(p).map(|_| ())
}

fn check_catalog(p: &impl Catalog) -> Checked<Vec<Option<ResourceBounds>>> {
    let setup = |issue| diag(None, None, None, issue);
    require(p.len() > 0 && p.len() <= MAX_FUNCTIONS, Issue::Limit).map_err(setup)?;
    let entry = p
        .body(p.entry())
        .ok_or_else(|| setup(Issue::InvalidEntry))?;
    require(
        entry.name == "main" && entry.params.is_empty() && entry.result != ResultMode::Owner,
        Issue::InvalidEntry,
    )
    .map_err(setup)?;
    let mut names = BTreeSet::new();
    let mut orders = Vec::new();
    for id in 0..p.len() {
        let f = p
            .signature(id)
            .ok_or_else(|| setup(Issue::InvalidFunction))?;
        require(names.insert(f.name), Issue::InvalidFunction).map_err(setup)?;
        if p.body(id).is_some() {
            orders.push(Some(preflight(p, id)?));
        } else {
            // Pure calls may neither consume nor lend an owner; ordinary
            // body validation is a separate canonical MIR obligation.
            require(
                f.return_origin.is_none()
                    && matches!(f.result, ResultMode::Scalar(_))
                    && f.params.len() <= MAX_PARAMS
                    && f.params.iter().enumerate().all(|(i, param)| {
                        param.local == i && matches!(param.mode, ParamMode::Scalar(_))
                    }),
                Issue::InvalidParameter,
            )
            .map_err(setup)?;
            orders.push(None);
        }
    }
    // Postorder by actual resource call edges, including statically present
    // unreachable calls. Pure signatures are leaves of the ownership graph,
    // not synthetic resource functions.
    fn visit(p: &impl Catalog, id: usize, state: &mut [u8], order: &mut Vec<usize>) -> R<()> {
        match state.get(id).copied().ok_or(Issue::InvalidFunction)? {
            1 => return Err(Issue::Cycle),
            2 => return Ok(()),
            _ => (),
        }
        state[id] = 1;
        if let Some(body) = p.body(id) {
            for op in body.blocks.iter().flat_map(|b| &b.ops) {
                if let ResourceOp::Call { callee, .. } = op {
                    visit(p, *callee, state, order)?;
                }
            }
        }
        state[id] = 2;
        order.push(id);
        Ok(())
    }
    let mut state = vec![0; p.len()];
    let mut order = Vec::new();
    for id in 0..p.len() {
        visit(p, id, &mut state, &mut order).map_err(setup)?;
    }
    let mut bounds = vec![None; p.len()];
    for id in order {
        bounds[id] = Some(if let Some(order) = &orders[id] {
            check_flow(p, id, order, &bounds)?
        } else {
            // Only abstract resource demand: no owner transfer, no resource
            // frame, no resource instructions. Actual ordinary compute
            // cost and call depth are not included or exposed by this gate.
            ResourceBounds {
                peak_owners: 0,
                depth: 0,
                work: 0,
            }
        });
    }
    Ok(bounds)
}

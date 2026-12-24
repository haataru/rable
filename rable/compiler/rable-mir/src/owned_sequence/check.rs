use super::*;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type R<T> = Result<T, Issue>;
type Checked<T> = Result<T, Diagnostic>;
fn require(ok: bool, issue: Issue) -> R<()> {
    if ok { Ok(()) } else { Err(issue) }
}
fn diag(block: Option<BlockId>, op: Option<usize>, issue: Issue) -> Diagnostic {
    Diagnostic { block, op, issue }
}

struct Frame<'a> {
    shapes: &'a [Ty],
    locals: &'a [LocalDecl],
    entry: BlockId,
    blocks: &'a [Block],
    result: Option<ShapeId>,
    params: &'a [LocalId],
}

impl<'a> Frame<'a> {
    fn single(p: &'a SequenceProgram) -> Self {
        Self {
            shapes: &p.shapes,
            locals: &p.locals,
            entry: p.entry,
            blocks: &p.blocks,
            result: p.result,
            params: &[],
        }
    }

    fn function(shapes: &'a [Ty], f: &'a SequenceFunction) -> Self {
        Self {
            shapes,
            locals: &f.locals,
            entry: f.entry,
            blocks: &f.blocks,
            result: f.result,
            params: &f.params,
        }
    }

    fn ty(&self, id: ShapeId) -> R<&Ty> {
        self.shapes.get(id).ok_or(Issue::InvalidShape)
    }
    fn local(&self, id: LocalId) -> R<LocalDecl> {
        self.locals.get(id).copied().ok_or(Issue::InvalidLocal)
    }
    fn copy_shape(&self, id: LocalId) -> R<ShapeId> {
        match self.local(id)?.kind {
            LocalKind::Value(s) => Ok(s),
            _ => Err(Issue::WrongType),
        }
    }
    fn owner_shape(&self, id: LocalId, write: bool) -> R<ShapeId> {
        let local = self.local(id)?;
        match local.kind {
            LocalKind::Owner(s) => {
                require(!write || local.mutable, Issue::ImmutableOwner)?;
                Ok(s)
            }
            _ => Err(Issue::WrongType),
        }
    }
    fn operand_shape(&self, o: &Operand, metadata: &mut usize) -> R<ShapeId> {
        match o {
            Operand::Local(id) => self.copy_shape(*id),
            Operand::Literal { shape, value } => {
                shape::validate_checked_value(self.ty(*shape)?, value, metadata)?;
                Ok(*shape)
            }
        }
    }
    fn operand_type(&self, o: &Operand, ty: &Ty, metadata: &mut usize) -> R<()> {
        require(
            self.ty(self.operand_shape(o, metadata)?)? == ty,
            Issue::WrongType,
        )
    }
    fn scalar_dest(&self, id: LocalId, ty: &Ty) -> R<()> {
        require(self.ty(self.copy_shape(id)?)? == ty, Issue::WrongType)
    }
    fn check_op(
        &self,
        op: &Op,
        metadata: &mut usize,
        module: Option<&SequenceModule>,
    ) -> R<Option<LocalId>> {
        let written = match op {
            Op::Copy { dest, value } => {
                require(
                    self.copy_shape(*dest)? == self.operand_shape(value, metadata)?,
                    Issue::WrongType,
                )?;
                Some(*dest)
            }
            Op::Empty { owner } => {
                self.owner_shape(*owner, false)?;
                Some(*owner)
            }
            Op::ReserveTo {
                owner,
                target,
                success,
            } => {
                self.owner_shape(*owner, true)?;
                self.operand_type(target, &Ty::U64, metadata)?;
                self.scalar_dest(*success, &Ty::Bool)?;
                Some(*success)
            }
            Op::Push {
                owner,
                value,
                success,
            } => {
                require(
                    self.owner_shape(*owner, true)? == self.operand_shape(value, metadata)?,
                    Issue::WrongType,
                )?;
                self.scalar_dest(*success, &Ty::Bool)?;
                Some(*success)
            }
            Op::At { owner, index, dest } => {
                require(
                    self.owner_shape(*owner, false)? == self.copy_shape(*dest)?,
                    Issue::WrongType,
                )?;
                self.operand_type(index, &Ty::U64, metadata)?;
                Some(*dest)
            }
            Op::Len { owner, dest } => {
                self.owner_shape(*owner, false)?;
                self.scalar_dest(*dest, &Ty::U64)?;
                Some(*dest)
            }
            Op::Move { source, dest } => {
                require(source != dest, Issue::Alias)?;
                require(
                    self.owner_shape(*source, false)? == self.owner_shape(*dest, false)?,
                    Issue::WrongType,
                )?;
                Some(*dest)
            }
            Op::Drop { owner } => {
                self.owner_shape(*owner, false)?;
                None
            }
            Op::Call { callee, args, dest } => {
                let module = module.ok_or(Issue::UnsupportedCall)?;
                let target = module
                    .functions
                    .get(*callee)
                    .ok_or(Issue::InvalidFunction)?;
                require(*callee != module.entry, Issue::InvalidFunction)?;
                require(args.len() == target.params.len(), Issue::InvalidParameter)?;
                shape::charge(metadata, args.len())?;
                let formal = Frame::function(self.shapes, target);
                for (arg, param) in args.iter().zip(&target.params) {
                    require(
                        self.operand_shape(arg, metadata)? == formal.copy_shape(*param)?,
                        Issue::WrongType,
                    )?;
                }
                let actual = dest.map(|id| self.copy_shape(id)).transpose()?;
                require(actual == target.result, Issue::InvalidReturn)?;
                *dest
            }
        };
        Ok(written)
    }
    fn conditional_dest(&self, owner: LocalId, dest: LocalId) -> R<ShapeId> {
        let element = self.owner_shape(owner, true)?;
        require(
            self.copy_shape(dest)? == element && !self.local(dest)?.mutable,
            Issue::WrongType,
        )?;
        Ok(element)
    }
    fn check_exit(&self, exit: &Exit, metadata: &mut usize) -> R<Option<LocalId>> {
        match exit {
            Exit::Goto(_) => Ok(None),
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => {
                self.operand_type(condition, &Ty::Bool, metadata)?;
                require(then_block != else_block, Issue::InvalidSuccessor)?;
                Ok(None)
            }
            Exit::TryPop {
                owner,
                dest,
                some_block,
                none_block,
            } => {
                self.conditional_dest(*owner, *dest)?;
                require(some_block != none_block, Issue::InvalidSuccessor)?;
                Ok(Some(*dest))
            }
            Exit::TryReplace {
                owner,
                index,
                value,
                dest,
                some_block,
                none_block,
            } => {
                let element = self.conditional_dest(*owner, *dest)?;
                self.operand_type(index, &Ty::U64, metadata)?;
                require(
                    element == self.operand_shape(value, metadata)?,
                    Issue::WrongType,
                )?;
                require(some_block != none_block, Issue::InvalidSuccessor)?;
                Ok(Some(*dest))
            }
            Exit::Return(value) => {
                let result = value
                    .as_ref()
                    .map(|o| self.operand_shape(o, metadata))
                    .transpose()?;
                require(result == self.result, Issue::InvalidReturn)?;
                Ok(None)
            }
        }
    }
}

fn successors(exit: &Exit) -> [Option<BlockId>; 2] {
    match *exit {
        Exit::Goto(b) => [Some(b), None],
        Exit::Branch {
            then_block,
            else_block,
            ..
        } => [Some(then_block), Some(else_block)],
        Exit::TryPop {
            some_block,
            none_block,
            ..
        }
        | Exit::TryReplace {
            some_block,
            none_block,
            ..
        } => [Some(some_block), Some(none_block)],
        Exit::Return(_) => [None, None],
    }
}

/// Check the entire static graph, including unreachable instructions and
/// cycles. Flow analysis below starts from the actual entry, following both
/// edges of every branch, never discharging dynamic value conditions.
fn preflight(
    p: &Frame<'_>,
    metadata: &mut usize,
    module: Option<&SequenceModule>,
) -> Checked<(Vec<BlockId>, usize)> {
    let setup = |issue| diag(None, None, issue);
    require(p.entry < p.blocks.len(), Issue::InvalidEntry).map_err(setup)?;
    for local in p.locals {
        let id = match local.kind {
            LocalKind::Value(id) | LocalKind::Owner(id) => id,
        };
        p.ty(id).map_err(setup)?;
    }
    if let Some(id) = p.result {
        p.ty(id).map_err(setup)?;
    }
    let n = p.blocks.len();
    let mut defs = BTreeSet::new();
    for &param in p.params {
        let local = p.local(param).map_err(setup)?;
        require(
            !local.mutable && matches!(local.kind, LocalKind::Value(_)),
            Issue::InvalidParameter,
        )
        .map_err(setup)?;
        require(defs.insert(param), Issue::InvalidParameter).map_err(setup)?;
    }
    let mut indegree = vec![0usize; n];
    let mut count = 0usize;
    for (block, b) in p.blocks.iter().enumerate() {
        count = count
            .checked_add(b.ops.len())
            .ok_or_else(|| setup(Issue::Limit))?;
        require(count <= MAX_OPS, Issue::Limit).map_err(setup)?;
        for (index, op) in b.ops.iter().enumerate() {
            let at = |issue| diag(Some(block), Some(index), issue);
            shape::charge(metadata, 1).map_err(at)?;
            if let Some(dest) = p.check_op(op, metadata, module).map_err(at)? {
                let local = p.local(dest).map_err(at)?;
                // A static owner declaration has precisely one producer;
                // mutable copy slots may be assigned along ordinary paths.
                if matches!(local.kind, LocalKind::Owner(_)) || !local.mutable {
                    require(defs.insert(dest), Issue::DuplicateInitialization).map_err(at)?;
                }
            }
        }
        let at = |issue| diag(Some(block), None, issue);
        shape::charge(metadata, 1).map_err(at)?;
        if let Some(dest) = p.check_exit(&b.exit, metadata).map_err(at)? {
            // A conditional payload has one unique static producer, even
            // if the Some edge never executes on an admitted path.
            require(defs.insert(dest), Issue::DuplicateInitialization).map_err(at)?;
        }
        for next in successors(&b.exit).into_iter().flatten() {
            if next >= n {
                return Err(at(Issue::InvalidSuccessor));
            }
            indegree[next] += 1;
        }
    }
    let mut ready: VecDeque<_> = (0..n).filter(|&b| indegree[b] == 0).collect();
    let mut order = Vec::with_capacity(n);
    while let Some(b) = ready.pop_front() {
        order.push(b);
        for next in successors(&p.blocks[b].exit).into_iter().flatten() {
            indegree[next] -= 1;
            if indegree[next] == 0 {
                ready.push_back(next);
            }
        }
    }
    require(order.len() == n, Issue::Cycle).map_err(setup)?;
    Ok((order, count + n))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Origin {
    block: BlockId,
    op: usize,
}
#[derive(Clone, Debug, Default)]
struct Flow {
    owners: BTreeMap<LocalId, Origin>,
    values: BTreeSet<LocalId>,
}
impl Flow {
    fn read(&self, o: &Operand) -> R<()> {
        if let Operand::Local(id) = o {
            require(self.values.contains(id), Issue::UninitializedValue)?;
        }
        Ok(())
    }
    fn owner(&self, id: LocalId) -> R<Origin> {
        self.owners.get(&id).copied().ok_or(Issue::OwnerNotLive)
    }
    fn put(&mut self, id: LocalId, origin: Origin) -> R<()> {
        require(
            !self.owners.contains_key(&id) && !self.owners.values().any(|&v| v == origin),
            Issue::Alias,
        )?;
        self.owners.insert(id, origin);
        Ok(())
    }
    fn take(&mut self, id: LocalId) -> R<Origin> {
        self.owners.remove(&id).ok_or(Issue::OwnerNotLive)
    }
    fn apply(&mut self, op: &Op, origin: Origin) -> R<()> {
        match op {
            Op::Copy { dest, value } => {
                self.read(value)?;
                self.values.insert(*dest);
            }
            Op::Empty { owner } => self.put(*owner, origin)?,
            Op::ReserveTo {
                owner,
                target,
                success,
            } => {
                self.owner(*owner)?;
                self.read(target)?;
                self.values.insert(*success);
            }
            Op::Push {
                owner,
                value,
                success,
            } => {
                self.owner(*owner)?;
                self.read(value)?;
                self.values.insert(*success);
            }
            Op::At { owner, index, dest } => {
                self.owner(*owner)?;
                self.read(index)?;
                self.values.insert(*dest);
            }
            Op::Len { owner, dest } => {
                self.owner(*owner)?;
                self.values.insert(*dest);
            }
            Op::Move { source, dest } => {
                let moved = self.take(*source)?;
                self.put(*dest, moved)?;
            }
            Op::Drop { owner } => {
                self.take(*owner)?;
            }
            Op::Call { args, dest, .. } => {
                // Capture all actuals before writing the ordinary result.
                for arg in args {
                    self.read(arg)?;
                }
                if let Some(dest) = dest {
                    self.values.insert(*dest);
                }
            }
        }
        Ok(())
    }
    fn measure(
        &self,
        p: &Frame<'_>,
        shapes: &[ElementShape],
        peak: &mut usize,
        cells: &mut usize,
        extra: (usize, usize),
    ) -> R<()> {
        let count = self.owners.len().checked_add(extra.0).ok_or(Issue::Limit)?;
        require(count <= MAX_LIVE_OWNERS, Issue::ResourcePeak)?;
        let total = self.owners.keys().try_fold(extra.1, |sum, id| {
            let shape = p.owner_shape(*id, false)?;
            let s = shapes.get(shape).ok_or(Issue::InvalidShape)?;
            let cost = s.cost.checked_mul(s.cap as usize).ok_or(Issue::Limit)?;
            sum.checked_add(cost).ok_or(Issue::Limit)
        })?;
        require(total <= MAX_LIVE_CELLS, Issue::ResourcePeak)?;
        *peak = (*peak).max(count);
        *cells = (*cells).max(total);
        Ok(())
    }
    fn merge(&mut self, other: Self) -> R<()> {
        require(self.owners == other.owners, Issue::OwnerJoin)?;
        self.values.retain(|id| other.values.contains(id));
        Ok(())
    }
}

pub fn check(p: &SequenceProgram) -> Checked<CheckedSequence> {
    let setup = |issue| diag(None, None, issue);
    require(
        p.shapes.len() <= MAX_SHAPES
            && p.locals.len() <= MAX_LOCALS
            && p.blocks.len() <= MAX_BLOCKS,
        Issue::Limit,
    )
    .map_err(setup)?;
    let mut metadata = MAX_WORK;
    let shapes = check_shapes(&p.shapes, &mut metadata).map_err(setup)?;
    let frame = Frame::single(p);
    let (order, work) = preflight(&frame, &mut metadata, None)?;
    check_flow(&frame, &shapes, order, work, None)
}

// Validate before comparing any recursive type trees. Keep the whole
// table's nominal definitions coherent and exact, not size-equivalent.
fn check_shapes(types: &[Ty], metadata: &mut usize) -> R<Vec<ElementShape>> {
    require(types.len() <= MAX_SHAPES, Issue::Limit)?;
    let mut shapes = Vec::with_capacity(types.len());
    let mut nominals = BTreeMap::new();
    for (i, ty) in types.iter().enumerate() {
        let checked = shape(ty)?;
        shape::inspect_type(ty, &mut nominals, metadata)?;
        require(!types[..i].contains(ty), Issue::DuplicateShape)?;
        shapes.push(checked);
    }
    Ok(shapes)
}

fn check_flow(
    p: &Frame<'_>,
    shapes: &[ElementShape],
    order: Vec<BlockId>,
    work: usize,
    callees: Option<&[Option<CheckedSequence>]>,
) -> Checked<CheckedSequence> {
    let mut peak = 0usize;
    let mut cells = 0usize;
    let mut incoming = vec![None; p.blocks.len()];
    incoming[p.entry] = Some(Flow {
        owners: BTreeMap::new(),
        values: p.params.iter().copied().collect(),
    });
    for block in order {
        let Some(mut flow) = incoming[block].take() else {
            continue;
        };
        let b = &p.blocks[block];
        for (index, op) in b.ops.iter().enumerate() {
            let at = |issue| diag(Some(block), Some(index), issue);
            // The caller's live owners survive the entire callee activation.
            let extra = if let Op::Call { callee, .. } = op {
                let summary = callees
                    .and_then(|checked| checked.get(*callee))
                    .and_then(Option::as_ref)
                    .ok_or_else(|| at(Issue::UnsupportedCall))?;
                (summary.peak_owners, summary.peak_cells)
            } else {
                (0, 0)
            };
            flow.apply(op, Origin { block, op: index }).map_err(at)?;
            flow.measure(p, shapes, &mut peak, &mut cells, extra)
                .map_err(at)?;
        }
        let at = |issue| diag(Some(block), None, issue);
        let payload = match &b.exit {
            Exit::Goto(_) => None,
            Exit::Branch { condition, .. } => {
                flow.read(condition).map_err(at)?;
                None
            }
            Exit::TryPop {
                owner,
                dest,
                some_block,
                ..
            } => {
                flow.owner(*owner).map_err(at)?;
                require(!flow.values.contains(dest), Issue::DuplicateInitialization).map_err(at)?;
                Some((*some_block, *dest))
            }
            Exit::TryReplace {
                owner,
                index,
                value,
                dest,
                some_block,
                ..
            } => {
                flow.owner(*owner).map_err(at)?;
                flow.read(index).map_err(at)?;
                flow.read(value).map_err(at)?;
                require(!flow.values.contains(dest), Issue::DuplicateInitialization).map_err(at)?;
                Some((*some_block, *dest))
            }
            Exit::Return(value) => {
                if let Some(o) = value {
                    flow.read(o).map_err(at)?;
                }
                require(flow.owners.is_empty(), Issue::OutstandingOwner).map_err(at)?;
                None
            }
        };
        for next in successors(&b.exit).into_iter().flatten() {
            let mut outgoing = flow.clone();
            if let Some((some_block, dest)) = payload
                && some_block == next
            {
                outgoing.values.insert(dest);
            }
            match &mut incoming[next] {
                Some(prev) => prev.merge(outgoing).map_err(at)?,
                empty @ None => *empty = Some(outgoing),
            }
        }
    }
    Ok(CheckedSequence {
        shapes: shapes.to_vec(),
        peak_owners: peak,
        peak_cells: cells,
        work,
    })
}

fn module_diag(function: Option<FunctionId>, d: Diagnostic) -> ModuleDiagnostic {
    ModuleDiagnostic {
        function,
        block: d.block,
        op: d.op,
        issue: d.issue,
    }
}

fn module_issue(function: Option<FunctionId>, issue: Issue) -> ModuleDiagnostic {
    module_diag(function, diag(None, None, issue))
}

type ModuleChecked<T> = Result<T, ModuleDiagnostic>;

fn check_relation(f: &SequenceFunction, p: &Frame<'_>, metadata: &mut usize) -> R<()> {
    require(
        !f.returns.is_empty() && f.returns.len() <= MAX_RETURNS,
        Issue::InvalidRelation,
    )?;
    shape::charge(metadata, f.returns.len())?;
    if let Some(result) = f.result {
        let ty = p.ty(result)?;
        for alt in &f.returns {
            match alt {
                ReturnAlternative::Literal(value) => {
                    shape::validate_checked_value(ty, value, metadata)?;
                }
                ReturnAlternative::Param(param) => {
                    require(
                        p.params.contains(param) && p.copy_shape(*param)? == result,
                        Issue::InvalidRelation,
                    )?;
                }
                ReturnAlternative::Unit => return Err(Issue::InvalidRelation),
            }
        }
    } else {
        require(
            f.returns.as_slice() == [ReturnAlternative::Unit],
            Issue::InvalidRelation,
        )?;
    }
    Ok(())
}

fn function_name(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && bytes.all(|c| c.is_ascii_alphanumeric() || c == b'_')
}

// Static calls in all blocks contribute to both the effect set and the
// nonrecursive graph. Do not ignore a dead call's type or graph edge.
fn call_edges(module: &SequenceModule, f: &SequenceFunction) -> R<BTreeSet<FunctionId>> {
    let mut edges = BTreeSet::new();
    let mut alloc = false;
    for block in &f.blocks {
        for op in &block.ops {
            match op {
                Op::Copy { .. } => {}
                Op::Call { callee, .. } => {
                    let target = module
                        .functions
                        .get(*callee)
                        .ok_or(Issue::InvalidFunction)?;
                    alloc |= target.effects.as_slice() == [Effect::Alloc];
                    edges.insert(*callee);
                }
                _ => alloc = true,
            }
        }
        alloc |= matches!(block.exit, Exit::TryPop { .. } | Exit::TryReplace { .. });
    }
    let expected: &[Effect] = if alloc { &[Effect::Alloc] } else { &[] };
    require(f.effects == expected, Issue::InvalidEffect)?;
    Ok(edges)
}

pub fn check_module(module: &SequenceModule) -> ModuleChecked<CheckedSequenceModule> {
    let setup = |issue| module_issue(None, issue);
    let count = module.functions.len();
    require(count <= MAX_FUNCTIONS, Issue::Limit).map_err(setup)?;
    require(module.entry < count, Issue::InvalidEntry).map_err(setup)?;

    // Before visiting variable-size metadata, check aggregate static caps.
    let mut locals = 0usize;
    let mut blocks = 0usize;
    let mut ops = 0usize;
    for (id, f) in module.functions.iter().enumerate() {
        let at = |issue| module_issue(Some(id), issue);
        locals = locals
            .checked_add(f.locals.len())
            .ok_or_else(|| at(Issue::Limit))?;
        blocks = blocks
            .checked_add(f.blocks.len())
            .ok_or_else(|| at(Issue::Limit))?;
        require(
            locals <= MAX_LOCALS && blocks <= MAX_BLOCKS && f.params.len() <= MAX_PARAMS,
            Issue::Limit,
        )
        .map_err(at)?;
        for block in &f.blocks {
            ops = ops
                .checked_add(block.ops.len())
                .ok_or_else(|| at(Issue::Limit))?;
            require(ops <= MAX_OPS, Issue::Limit).map_err(at)?;
        }
    }

    let mut metadata = MAX_WORK;
    let shapes = check_shapes(&module.shapes, &mut metadata).map_err(setup)?;
    let mut names = BTreeSet::new();
    for (id, f) in module.functions.iter().enumerate() {
        let at = |issue| module_issue(Some(id), issue);
        require(
            f.name.len() <= MAX_NAME_BYTES && function_name(&f.name) && names.insert(&f.name),
            Issue::InvalidFunction,
        )
        .map_err(at)?;
        shape::charge(&mut metadata, f.name.len()).map_err(at)?;
        shape::charge(&mut metadata, f.locals.len()).map_err(at)?;
        shape::charge(&mut metadata, f.params.len()).map_err(at)?;
        require(
            f.effects.is_empty() || f.effects == [Effect::Alloc],
            Issue::InvalidEffect,
        )
        .map_err(at)?;
        let frame = Frame::function(&module.shapes, f);
        // Prevalidate formal signatures used by all callers.
        let mut params = BTreeSet::new();
        for &param in &f.params {
            let decl = frame.local(param).map_err(at)?;
            require(
                !decl.mutable && matches!(decl.kind, LocalKind::Value(_)) && params.insert(param),
                Issue::InvalidParameter,
            )
            .map_err(at)?;
        }
        check_relation(f, &frame, &mut metadata).map_err(at)?;
    }

    let entry = &module.functions[module.entry];
    let entry_site = |issue| module_issue(Some(module.entry), issue);
    require(
        entry.name == "main" && entry.params.is_empty(),
        Issue::InvalidEntry,
    )
    .map_err(entry_site)?;
    require(entry.effects == [Effect::Alloc], Issue::InvalidEffect).map_err(entry_site)?;

    let mut frames = Vec::with_capacity(count);
    let mut edges = Vec::with_capacity(count);
    let mut work = 0usize;
    for (id, f) in module.functions.iter().enumerate() {
        let frame = Frame::function(&module.shapes, f);
        let (order, local_work) =
            preflight(&frame, &mut metadata, Some(module)).map_err(|d| module_diag(Some(id), d))?;
        work = work
            .checked_add(local_work)
            .ok_or_else(|| setup(Issue::Limit))?;
        require(work <= MAX_WORK, Issue::Limit).map_err(setup)?;
        let calls = call_edges(module, f).map_err(|issue| module_issue(Some(id), issue))?;
        edges.push(calls);
        frames.push(Some((order, local_work)));
    }

    // Process leaves first, then callers. A bounded deterministic search
    // also rejects a disconnected recursive component, even if main never
    // invokes any of its functions.
    let mut checked: Vec<Option<CheckedSequence>> = vec![None; count];
    let mut depths = vec![0usize; count];
    let mut stack_locals = vec![0usize; count];
    for _ in 0..count {
        let id = (0..count)
            .find(|&id| {
                checked[id].is_none() && edges[id].iter().all(|&callee| checked[callee].is_some())
            })
            .ok_or_else(|| setup(Issue::CallCycle))?;
        let at = |issue| module_issue(Some(id), issue);
        let child_depth = edges[id]
            .iter()
            .map(|&callee| depths[callee])
            .max()
            .unwrap_or(0);
        depths[id] = child_depth.checked_add(1).ok_or_else(|| at(Issue::Limit))?;
        require(depths[id] <= MAX_CALL_DEPTH, Issue::CallDepth).map_err(at)?;
        let child_locals = edges[id]
            .iter()
            .map(|&callee| stack_locals[callee])
            .max()
            .unwrap_or(0);
        stack_locals[id] = module.functions[id]
            .locals
            .len()
            .checked_add(child_locals)
            .ok_or_else(|| at(Issue::Limit))?;
        require(stack_locals[id] <= MAX_LOCALS, Issue::Limit).map_err(at)?;

        let frame = Frame::function(&module.shapes, &module.functions[id]);
        let (order, local_work) = frames[id]
            .take()
            .ok_or_else(|| at(Issue::InvalidFunction))?;
        let bounds = check_flow(&frame, &shapes, order, local_work, Some(&checked))
            .map_err(|d| module_diag(Some(id), d))?;
        checked[id] = Some(bounds);
    }

    let functions: Vec<CheckedSequence> = checked
        .into_iter()
        .collect::<Option<_>>()
        .ok_or_else(|| setup(Issue::InvalidFunction))?;
    let peak_owners = functions.iter().map(|f| f.peak_owners).max().unwrap_or(0);
    let peak_cells = functions.iter().map(|f| f.peak_cells).max().unwrap_or(0);
    Ok(CheckedSequenceModule {
        shapes,
        functions,
        peak_owners,
        peak_cells,
        peak_locals: stack_locals.into_iter().max().unwrap_or(0),
        call_depth: depths.into_iter().max().unwrap_or(0),
        work,
    })
}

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

impl SequenceProgram {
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
    fn check_op(&self, op: &Op, metadata: &mut usize) -> R<Option<LocalId>> {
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
fn preflight(p: &SequenceProgram, metadata: &mut usize) -> Checked<(Vec<BlockId>, usize)> {
    let setup = |issue| diag(None, None, issue);
    require(p.entry < p.blocks.len(), Issue::InvalidEntry).map_err(setup)?;
    for local in &p.locals {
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
            if let Some(dest) = p.check_op(op, metadata).map_err(at)? {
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
        }
        Ok(())
    }
    fn measure(
        &self,
        p: &SequenceProgram,
        shapes: &[ElementShape],
        peak: &mut usize,
        cells: &mut usize,
    ) -> R<()> {
        let count = self.owners.len();
        require(count <= MAX_LIVE_OWNERS, Issue::ResourcePeak)?;
        let total = self.owners.keys().try_fold(0usize, |sum, id| {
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
    // Validate before comparing any recursive type trees. Keep the whole
    // table's nominal definitions coherent and exact, not size-equivalent.
    let mut metadata = MAX_WORK;
    let mut shapes = Vec::with_capacity(p.shapes.len());
    let mut nominals = BTreeMap::new();
    for (i, ty) in p.shapes.iter().enumerate() {
        let checked = shape(ty).map_err(setup)?;
        shape::inspect_type(ty, &mut nominals, &mut metadata).map_err(setup)?;
        require(!p.shapes[..i].contains(ty), Issue::DuplicateShape).map_err(setup)?;
        shapes.push(checked);
    }
    let (order, work) = preflight(p, &mut metadata)?;
    let mut peak = 0usize;
    let mut cells = 0usize;
    let mut incoming = vec![None; p.blocks.len()];
    incoming[p.entry] = Some(Flow::default());
    for block in order {
        let Some(mut flow) = incoming[block].take() else {
            continue;
        };
        let b = &p.blocks[block];
        for (index, op) in b.ops.iter().enumerate() {
            let at = |issue| diag(Some(block), Some(index), issue);
            flow.apply(op, Origin { block, op: index }).map_err(at)?;
            flow.measure(p, &shapes, &mut peak, &mut cells)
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
        shapes,
        peak_owners: peak,
        peak_cells: cells,
        work,
    })
}

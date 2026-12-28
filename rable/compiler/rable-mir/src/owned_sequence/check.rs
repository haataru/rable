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

// Shared structural resource flow. A canonical ordinary target has only a
// Copy signature and never a SequenceFunction or invented return relation.
#[derive(Clone, Copy)]
enum ModuleView<'a> {
    Standalone(&'a SequenceModule),
    Canonical(&'a CanonicalSequenceBodies),
}
impl<'a> ModuleView<'a> {
    fn len(self) -> usize {
        match self {
            Self::Standalone(m) => m.functions.len(),
            Self::Canonical(m) => m.len(),
        }
    }
    fn entry(self) -> FunctionId {
        match self {
            Self::Standalone(m) => m.entry,
            Self::Canonical(m) => m.entry(),
        }
    }
    fn shapes(self) -> &'a [Ty] {
        match self {
            Self::Standalone(m) => &m.shapes,
            Self::Canonical(m) => m.shapes(),
        }
    }
    fn body(self, id: FunctionId) -> Option<&'a SequenceFunction> {
        match self {
            Self::Standalone(m) => m.functions.get(id),
            Self::Canonical(m) => m.body(id),
        }
    }
    fn pure(self, id: FunctionId) -> Option<&'a SequencePureSignature> {
        match self {
            Self::Standalone(_) => None,
            Self::Canonical(m) => m.pure_signature(id),
        }
    }
    fn typed(self) -> impl Iterator<Item = (FunctionId, &'a SequenceFunction)> {
        (0..self.len()).filter_map(move |id| self.body(id).map(|body| (id, body)))
    }
}

struct Frame<'a> {
    shapes: &'a [Ty],
    locals: &'a [LocalDecl],
    entry: BlockId,
    blocks: &'a [Block],
    result: FunctionResult,
    origin: Option<OwnerOrigin>,
    params: &'a [LocalId],
}

impl<'a> Frame<'a> {
    fn single(p: &'a SequenceProgram) -> Self {
        Self {
            shapes: &p.shapes,
            locals: &p.locals,
            entry: p.entry,
            blocks: &p.blocks,
            result: FunctionResult::from_copy(p.result),
            origin: None,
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
            origin: match &f.returns {
                ReturnRelation::Owner(relation) => Some(relation.origin),
                _ => None,
            },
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
    fn owner_type(&self, id: LocalId, write: bool) -> R<OwnerType> {
        let local = self.local(id)?;
        match local.kind {
            LocalKind::Owner(s) => {
                require(!write || local.mutable, Issue::ImmutableOwner)?;
                Ok(s)
            }
            _ => Err(Issue::WrongType),
        }
    }
    fn vector_shape(&self, id: LocalId, write: bool) -> R<ShapeId> {
        let owner = self.owner_type(id, write)?;
        require(owner.flavor == OwnerFlavor::Vector, Issue::UnsupportedText)?;
        Ok(owner.shape)
    }
    fn text_shape(&self, id: LocalId) -> R<ShapeId> {
        let owner = self.owner_type(id, false)?;
        require(
            owner.flavor == OwnerFlavor::Utf8Text && self.ty(owner.shape)? == &Ty::U8,
            Issue::WrongType,
        )?;
        Ok(owner.shape)
    }
    /// Vector primitives may use a loan with the exact vector permission.
    /// Text is never admitted through this raw-storage path.
    fn storage_shape(&self, id: LocalId, write: bool) -> R<ShapeId> {
        let local = self.local(id)?;
        match local.kind {
            LocalKind::Shared(shape) if !write => Ok(shape),
            LocalKind::Shared(_) => Err(Issue::UnsupportedLoan),
            LocalKind::Exclusive(shape) => Ok(shape),
            _ => self.vector_shape(id, write),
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
        module: Option<ModuleView<'_>>,
    ) -> R<Option<LocalId>> {
        let written = match op {
            Op::Copy { dest, value } => {
                require(
                    self.copy_shape(*dest)? == self.operand_shape(value, metadata)?,
                    Issue::WrongType,
                )?;
                Some(*dest)
            }
            Op::Project {
                source,
                field,
                dest,
            } => {
                let Ty::Record { fields, .. } = self.ty(self.copy_shape(*source)?)? else {
                    return Err(Issue::WrongType);
                };
                let (_, expected) = fields.get(*field).ok_or(Issue::InvalidField)?;
                require(
                    self.ty(self.copy_shape(*dest)?)? == expected,
                    Issue::WrongType,
                )?;
                Some(*dest)
            }
            Op::Empty { owner } => {
                self.vector_shape(*owner, false)?;
                Some(*owner)
            }
            Op::ReserveTo {
                owner,
                target,
                success,
            } => {
                self.storage_shape(*owner, true)?;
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
                    self.storage_shape(*owner, true)? == self.operand_shape(value, metadata)?,
                    Issue::WrongType,
                )?;
                self.scalar_dest(*success, &Ty::Bool)?;
                Some(*success)
            }
            Op::At { owner, index, dest } => {
                require(
                    self.storage_shape(*owner, false)? == self.copy_shape(*dest)?,
                    Issue::WrongType,
                )?;
                self.operand_type(index, &Ty::U64, metadata)?;
                Some(*dest)
            }
            Op::Len { owner, dest } => {
                self.storage_shape(*owner, false)?;
                self.scalar_dest(*dest, &Ty::U64)?;
                Some(*dest)
            }
            Op::TextLen { owner, dest } => {
                self.text_shape(*owner)?;
                self.scalar_dest(*dest, &Ty::U64)?;
                Some(*dest)
            }
            Op::TextAt { owner, index, dest } => {
                require(
                    self.text_shape(*owner)? == self.copy_shape(*dest)?,
                    Issue::WrongType,
                )?;
                self.operand_type(index, &Ty::U64, metadata)?;
                Some(*dest)
            }
            Op::TextAppend { dst, src, success } => {
                require(dst != src, Issue::Alias)?;
                self.owner_type(*dst, true)?;
                require(
                    self.text_shape(*dst)? == self.text_shape(*src)?,
                    Issue::WrongType,
                )?;
                self.scalar_dest(*success, &Ty::Bool)?;
                Some(*success)
            }
            Op::IntoBytes { source, dest } => {
                require(source != dest, Issue::Alias)?;
                require(
                    self.text_shape(*source)? == self.vector_shape(*dest, false)?,
                    Issue::WrongType,
                )?;
                Some(*dest)
            }
            Op::Move { source, dest } => {
                require(source != dest, Issue::Alias)?;
                require(
                    self.owner_type(*source, false)? == self.owner_type(*dest, false)?,
                    Issue::WrongType,
                )?;
                Some(*dest)
            }
            Op::Drop { owner } => {
                self.owner_type(*owner, false)?;
                None
            }
            Op::Call { callee, args, dest } => {
                let module = module.ok_or(Issue::UnsupportedCall)?;
                require(*callee != module.entry(), Issue::InvalidFunction)?;
                if let Some(signature) = module.pure(*callee) {
                    require(
                        args.len() == signature.params.len(),
                        Issue::InvalidParameter,
                    )?;
                    shape::charge(metadata, args.len())?;
                    for (arg, &param) in args.iter().zip(&signature.params) {
                        let CallArg::Copy(operand) = arg else {
                            return Err(Issue::WrongType);
                        };
                        require(
                            self.operand_shape(operand, metadata)? == param,
                            Issue::WrongType,
                        )?;
                    }
                    let CallDest::Copy(id) = *dest else {
                        return Err(Issue::InvalidReturn);
                    };
                    require(self.copy_shape(id)? == signature.result, Issue::WrongType)?;
                    return Ok(Some(id));
                }
                let target = module.body(*callee).ok_or(Issue::InvalidFunction)?;
                require(args.len() == target.params.len(), Issue::InvalidParameter)?;
                shape::charge(metadata, args.len())?;
                let formal = Frame::function(self.shapes, target);
                let mut resources = BTreeSet::new();
                for (arg, param) in args.iter().zip(&target.params) {
                    match arg {
                        CallArg::Copy(operand) => require(
                            self.operand_shape(operand, metadata)? == formal.copy_shape(*param)?,
                            Issue::WrongType,
                        )?,
                        CallArg::Take(id) => {
                            require(resources.insert(*id), Issue::Alias)?;
                            require(
                                self.owner_type(*id, false)? == formal.owner_type(*param, false)?,
                                Issue::WrongType,
                            )?;
                        }
                        CallArg::Share(id) | CallArg::Mut(id) => {
                            require(resources.insert(*id), Issue::Alias)?;
                            let mode = if matches!(arg, CallArg::Mut(_)) {
                                LoanMode::Exclusive
                            } else {
                                LoanMode::Shared
                            };
                            // Owner-only lookup rejects forwarding/reborrowing
                            // a formal. Exclusive actuals must be mutable.
                            let shape = self.vector_shape(*id, mode == LoanMode::Exclusive)?;
                            require(
                                formal.local(*param)?.kind.loan() == Some((mode, shape)),
                                Issue::WrongType,
                            )?;
                        }
                    }
                }
                let (actual, written) = match *dest {
                    CallDest::Unit => (FunctionResult::Unit, None),
                    CallDest::Copy(id) => (FunctionResult::Copy(self.copy_shape(id)?), Some(id)),
                    CallDest::Owner(id) => {
                        require(!resources.contains(&id), Issue::Alias)?;
                        (FunctionResult::Owner(self.owner_type(id, false)?), Some(id))
                    }
                };
                require(actual == target.result, Issue::InvalidReturn)?;
                written
            }
        };
        Ok(written)
    }
    fn conditional_dest(&self, owner: LocalId, dest: LocalId) -> R<ShapeId> {
        let element = self.vector_shape(owner, true)?;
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
            Exit::TryFromUtf8 {
                source,
                ok_dest,
                err_dest,
                ok_block,
                err_block,
            } => {
                require(
                    source != ok_dest && source != err_dest && ok_dest != err_dest,
                    Issue::Alias,
                )?;
                let shape = self.vector_shape(*source, false)?;
                require(self.ty(shape)? == &Ty::U8, Issue::WrongType)?;
                require(
                    self.text_shape(*ok_dest)? == shape
                        && self.vector_shape(*err_dest, false)? == shape,
                    Issue::WrongType,
                )?;
                require(
                    !self.local(*ok_dest)?.mutable && !self.local(*err_dest)?.mutable,
                    Issue::WrongType,
                )?;
                require(ok_block != err_block, Issue::InvalidSuccessor)?;
                Ok(Some(*ok_dest))
            }
            Exit::Return(value) => {
                let result = value
                    .as_ref()
                    .map(|o| self.operand_shape(o, metadata))
                    .transpose()?;
                require(
                    FunctionResult::from_copy(result) == self.result,
                    Issue::InvalidReturn,
                )?;
                Ok(None)
            }
            Exit::ReturnOwner(id) => {
                require(self.origin.is_some(), Issue::UnsupportedOwnerTransfer)?;
                require(
                    FunctionResult::Owner(self.owner_type(*id, false)?) == self.result,
                    Issue::InvalidReturn,
                )?;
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
        Exit::TryFromUtf8 {
            ok_block,
            err_block,
            ..
        } => [Some(ok_block), Some(err_block)],
        Exit::Return(_) | Exit::ReturnOwner(_) => [None, None],
    }
}

/// Check the entire static graph, including unreachable instructions and
/// cycles. Flow analysis below starts from the actual entry, following both
/// edges of every branch, never discharging dynamic value conditions.
fn preflight(
    p: &Frame<'_>,
    metadata: &mut usize,
    module: Option<ModuleView<'_>>,
) -> Checked<(Vec<BlockId>, usize)> {
    let setup = |issue| diag(None, None, issue);
    require(p.entry < p.blocks.len(), Issue::InvalidEntry).map_err(setup)?;
    for (id, local) in p.locals.iter().enumerate() {
        let ty = p.ty(local.kind.shape()).map_err(setup)?;
        if let Some(owner) = local.kind.owner_type()
            && owner.flavor == OwnerFlavor::Utf8Text
        {
            require(module.is_some() && ty == &Ty::U8, Issue::UnsupportedText).map_err(setup)?;
        }
        if local.kind.loan().is_some() {
            require(
                module.is_some() && p.params.contains(&id) && !local.mutable,
                Issue::UnsupportedLoan,
            )
            .map_err(setup)?;
        }
    }
    match p.result {
        FunctionResult::Copy(id) => {
            p.ty(id).map_err(setup)?;
        }
        FunctionResult::Owner(owner) => {
            let ty = p.ty(owner.shape).map_err(setup)?;
            require(
                owner.flavor == OwnerFlavor::Vector || (module.is_some() && ty == &Ty::U8),
                Issue::UnsupportedText,
            )
            .map_err(setup)?;
        }
        FunctionResult::Unit => {}
    }
    let n = p.blocks.len();
    let mut defs = BTreeSet::new();
    for &param in p.params {
        let local = p.local(param).map_err(setup)?;
        require(!local.mutable, Issue::InvalidParameter).map_err(setup)?;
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
        if let Exit::TryFromUtf8 { err_dest, .. } = b.exit {
            // Both result roles have exactly one producer even on a dead edge.
            require(defs.insert(err_dest), Issue::DuplicateInitialization).map_err(at)?;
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
enum Origin {
    Param(LocalId),
    Created { block: BlockId, op: usize },
}
#[derive(Clone, Debug, Default)]
struct Flow {
    owners: BTreeMap<LocalId, Origin>,
    /// Fixed exact formal loan roles. They never enter the owning map,
    /// cannot be taken and cannot be introduced by a local operation.
    loans: BTreeMap<LocalId, (LoanMode, ShapeId)>,
    values: BTreeSet<LocalId>,
}
struct CallPacket {
    taken: Vec<Option<Origin>>,
    lent: Vec<(LocalId, Origin)>,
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
    fn storage(&self, id: LocalId, write: bool) -> R<()> {
        if let Some((mode, _)) = self.loans.get(&id) {
            require(
                !write || *mode == LoanMode::Exclusive,
                Issue::UnsupportedLoan,
            )
        } else {
            self.owner(id).map(|_| ())
        }
    }
    fn put(&mut self, id: LocalId, origin: Origin) -> R<()> {
        require(
            !self.loans.contains_key(&id)
                && !self.owners.contains_key(&id)
                && !self.owners.values().any(|&v| v == origin),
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
            Op::Project { source, dest, .. } => {
                self.read(&Operand::Local(*source))?;
                self.values.insert(*dest);
            }
            Op::Empty { owner } => self.put(*owner, origin)?,
            Op::ReserveTo {
                owner,
                target,
                success,
            } => {
                self.storage(*owner, true)?;
                self.read(target)?;
                self.values.insert(*success);
            }
            Op::Push {
                owner,
                value,
                success,
            } => {
                self.storage(*owner, true)?;
                self.read(value)?;
                self.values.insert(*success);
            }
            Op::At { owner, index, dest } | Op::TextAt { owner, index, dest } => {
                self.storage(*owner, false)?;
                self.read(index)?;
                self.values.insert(*dest);
            }
            Op::Len { owner, dest } | Op::TextLen { owner, dest } => {
                self.storage(*owner, false)?;
                self.values.insert(*dest);
            }
            Op::TextAppend { dst, src, success } => {
                require(dst != src, Issue::Alias)?;
                self.storage(*dst, true)?;
                self.storage(*src, false)?;
                self.values.insert(*success);
            }
            Op::Move { source, dest } | Op::IntoBytes { source, dest } => {
                let moved = self.take(*source)?;
                self.put(*dest, moved)?;
            }
            Op::Drop { owner } => {
                self.take(*owner)?;
            }
            Op::Call { .. } => return Err(Issue::UnsupportedCall),
        }
        Ok(())
    }
    fn take_call_args(&mut self, args: &[CallArg]) -> R<CallPacket> {
        let mut packet = CallPacket {
            taken: Vec::with_capacity(args.len()),
            lent: Vec::new(),
        };
        let mut resources = BTreeSet::new();
        // Validate the entire packet before moving or suspending any
        // live owner. Loans cannot be forwarded from formal storage.
        for arg in args {
            packet.taken.push(match arg {
                CallArg::Copy(value) => {
                    self.read(value)?;
                    None
                }
                CallArg::Take(owner) => {
                    require(resources.insert(*owner), Issue::Alias)?;
                    Some(self.owner(*owner)?)
                }
                CallArg::Share(owner) | CallArg::Mut(owner) => {
                    require(resources.insert(*owner), Issue::Alias)?;
                    packet.lent.push((*owner, self.owner(*owner)?));
                    None
                }
            });
        }
        // Remove the lent origins only for the callee peak measurement.
        // They are not consumed as Take arguments; normal return must
        // restore the same origin at the same caller local.
        for owner in resources {
            self.take(owner)?;
        }
        Ok(packet)
    }
    fn return_from_call(
        &mut self,
        target: &SequenceFunction,
        packet: &CallPacket,
        dest: CallDest,
        created: Origin,
    ) -> R<()> {
        for &(local, origin) in &packet.lent {
            self.put(local, origin)?;
        }
        match dest {
            CallDest::Unit => {}
            CallDest::Copy(id) => {
                self.values.insert(id);
            }
            CallDest::Owner(id) => {
                let ReturnRelation::Owner(rel) = &target.returns else {
                    return Err(Issue::InvalidRelation);
                };
                let origin = match rel.origin {
                    OwnerOrigin::Fresh => created,
                    OwnerOrigin::TransferParam(param) => {
                        let pos = target
                            .params
                            .iter()
                            .position(|&id| id == param)
                            .ok_or(Issue::InvalidOrigin)?;
                        packet
                            .taken
                            .get(pos)
                            .copied()
                            .flatten()
                            .ok_or(Issue::InvalidOrigin)?
                    }
                };
                self.put(id, origin)?;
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
        let count = self
            .owners
            .len()
            .checked_add(self.loans.len())
            .and_then(|n| n.checked_add(extra.0))
            .ok_or(Issue::Limit)?;
        require(count <= MAX_LIVE_OWNERS, Issue::ResourcePeak)?;
        let total = self
            .owners
            .keys()
            .chain(self.loans.keys())
            .try_fold(extra.1, |sum, id| {
                let kind = p.local(*id)?.kind.storage_type().ok_or(Issue::WrongType)?;
                let s = shapes.get(kind.shape).ok_or(Issue::InvalidShape)?;
                let cost = s.cost.checked_mul(s.cap as usize).ok_or(Issue::Limit)?;
                sum.checked_add(cost).ok_or(Issue::Limit)
            })?;
        require(total <= MAX_LIVE_CELLS, Issue::ResourcePeak)?;
        *peak = (*peak).max(count);
        *cells = (*cells).max(total);
        Ok(())
    }
    /// Fixed loan formals are never consumed, absent or replaced at a
    /// return. Independently check the complete formal role set before
    /// the suspended caller's descriptors can be restored.
    fn check_return_loans(&self, p: &Frame<'_>) -> R<()> {
        let expected = p
            .params
            .iter()
            .filter_map(|&id| p.locals[id].kind.loan().map(|mode_shape| (id, mode_shape)))
            .collect::<BTreeMap<_, _>>();
        require(self.loans == expected, Issue::UnsupportedLoan)
    }
    fn merge(&mut self, other: Self) -> R<()> {
        require(
            self.owners == other.owners && self.loans == other.loans,
            Issue::OwnerJoin,
        )?;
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
    check_flow(&frame, &shapes, order, work, None, None)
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
    module: Option<ModuleView<'_>>,
) -> Checked<CheckedSequence> {
    let mut peak = 0usize;
    let mut cells = 0usize;
    let mut incoming = vec![None; p.blocks.len()];
    let mut entry = Flow::default();
    for &param in p.params {
        match p
            .local(param)
            .map_err(|issue| diag(None, None, issue))?
            .kind
        {
            LocalKind::Value(_) => {
                entry.values.insert(param);
            }
            LocalKind::Owner(_) => entry
                .put(param, Origin::Param(param))
                .map_err(|issue| diag(None, None, issue))?,
            kind @ (LocalKind::Shared(_) | LocalKind::Exclusive(_)) => {
                let mode_shape = kind
                    .loan()
                    .ok_or_else(|| diag(None, None, Issue::UnsupportedLoan))?;
                require(
                    entry.loans.insert(param, mode_shape).is_none(),
                    Issue::Alias,
                )
                .map_err(|issue| diag(None, None, issue))?;
            }
        }
    }
    entry
        .measure(p, shapes, &mut peak, &mut cells, (0, 0))
        .map_err(|issue| diag(Some(p.entry), None, issue))?;
    incoming[p.entry] = Some(entry);
    for block in order {
        let Some(mut flow) = incoming[block].take() else {
            continue;
        };
        let b = &p.blocks[block];
        for (index, op) in b.ops.iter().enumerate() {
            let at = |issue| diag(Some(block), Some(index), issue);
            let created = Origin::Created { block, op: index };
            if let Op::Call { callee, args, dest } = op {
                // No owner transfer, suspension or fake pure summary. The
                // structural check above established only copy scalar roles.
                if module.and_then(|m| m.pure(*callee)).is_some() {
                    for arg in args {
                        let CallArg::Copy(operand) = arg else {
                            return Err(at(Issue::WrongType));
                        };
                        flow.read(operand).map_err(at)?;
                    }
                    let CallDest::Copy(id) = *dest else {
                        return Err(at(Issue::InvalidReturn));
                    };
                    flow.values.insert(id);
                    flow.measure(p, shapes, &mut peak, &mut cells, (0, 0))
                        .map_err(at)?;
                    continue;
                }
                let summary = callees
                    .and_then(|checked| checked.get(*callee))
                    .and_then(Option::as_ref)
                    .ok_or_else(|| at(Issue::UnsupportedCall))?;
                let target = module
                    .and_then(|m| m.body(*callee))
                    .ok_or_else(|| at(Issue::UnsupportedCall))?;
                // Count caller prestate, then suspended nonpassed owners
                // and formal loans plus the callee peak (which includes
                // its taken and lent parameters), then caller poststate
                // after exact restoration. Each backing owner counts once.
                flow.measure(p, shapes, &mut peak, &mut cells, (0, 0))
                    .map_err(at)?;
                let packet = flow.take_call_args(args).map_err(at)?;
                flow.measure(
                    p,
                    shapes,
                    &mut peak,
                    &mut cells,
                    (summary.peak_owners, summary.peak_cells),
                )
                .map_err(at)?;
                flow.return_from_call(target, &packet, *dest, created)
                    .map_err(at)?;
            } else {
                flow.apply(op, created).map_err(at)?;
            }
            flow.measure(p, shapes, &mut peak, &mut cells, (0, 0))
                .map_err(at)?;
        }
        let at = |issue| diag(Some(block), None, issue);
        // The text conversion never mints a second owner. Both possible
        // edges transfer one actual origin to their exclusive result slot.
        let mut conversion = None;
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
            Exit::TryFromUtf8 {
                source,
                ok_dest,
                err_dest,
                ok_block,
                err_block,
            } => {
                require(
                    !flow.owners.contains_key(ok_dest) && !flow.owners.contains_key(err_dest),
                    Issue::DuplicateInitialization,
                )
                .map_err(at)?;
                let origin = flow.take(*source).map_err(at)?;
                conversion = Some((origin, *ok_block, *ok_dest, *err_block, *err_dest));
                None
            }
            Exit::Return(value) => {
                if let Some(o) = value {
                    flow.read(o).map_err(at)?;
                }
                require(flow.owners.is_empty(), Issue::OutstandingOwner).map_err(at)?;
                flow.check_return_loans(p).map_err(at)?;
                None
            }
            Exit::ReturnOwner(id) => {
                let actual = flow.take(*id).map_err(at)?;
                let matches = match (p.origin, actual) {
                    (Some(OwnerOrigin::Fresh), Origin::Created { .. }) => true,
                    (Some(OwnerOrigin::TransferParam(expected)), Origin::Param(actual)) => {
                        expected == actual
                    }
                    _ => false,
                };
                require(matches, Issue::InvalidOrigin).map_err(at)?;
                require(flow.owners.is_empty(), Issue::OutstandingOwner).map_err(at)?;
                flow.check_return_loans(p).map_err(at)?;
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
            if let Some((origin, ok_block, ok_dest, err_block, err_dest)) = conversion {
                let dest = if next == ok_block {
                    ok_dest
                } else if next == err_block {
                    err_dest
                } else {
                    return Err(at(Issue::InvalidSuccessor));
                };
                outgoing.put(dest, origin).map_err(at)?;
                outgoing
                    .measure(p, shapes, &mut peak, &mut cells, (0, 0))
                    .map_err(at)?;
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

fn check_copy_term(term: &CopyTerm, p: &Frame<'_>, result: ShapeId, metadata: &mut usize) -> R<()> {
    shape::charge(metadata, 1)?;
    match term {
        CopyTerm::Literal(value) => shape::validate_checked_value(p.ty(result)?, value, metadata),
        CopyTerm::Param(param) => require(
            p.params.contains(param) && p.copy_shape(*param)? == result,
            Issue::InvalidRelation,
        ),
    }
}

fn check_owner_param(p: &Frame<'_>, param: LocalId, result: OwnerType) -> R<()> {
    require(
        p.params.contains(&param) && p.owner_type(param, false)? == result,
        Issue::InvalidRelation,
    )
}

fn check_owner_relation(
    relation: &OwnerRelation,
    p: &Frame<'_>,
    result: OwnerType,
    shapes: &[ElementShape],
    metadata: &mut usize,
) -> R<()> {
    if let OwnerOrigin::TransferParam(param) = relation.origin {
        check_owner_param(p, param, result)?;
    }
    let limit = shapes.get(result.shape).ok_or(Issue::InvalidShape)?.cap;
    require(
        !relation.states.is_empty() && relation.states.len() <= MAX_RETURNS,
        Issue::InvalidRelation,
    )?;
    shape::charge(metadata, relation.states.len())?;
    for state in &relation.states {
        let cap = match state.capacity {
            CapacityTerm::Literal(cap) => {
                require(cap <= limit, Issue::InvalidRelation)?;
                cap
            }
            CapacityTerm::OldCapacity(param) => {
                check_owner_param(p, param, result)?;
                limit
            }
        };
        match &state.prefix {
            PrefixTerm::Literal(values) => {
                require(values.len() as u64 <= cap, Issue::InvalidRelation)?;
                for value in values {
                    check_copy_term(value, p, result.shape, metadata)?;
                }
            }
            PrefixTerm::OldPrefix(param) => check_owner_param(p, *param, result)?,
            PrefixTerm::Append { owner_param, value } => {
                check_owner_param(p, *owner_param, result)?;
                check_copy_term(value, p, result.shape, metadata)?;
            }
        }
    }
    Ok(())
}

fn check_relation(
    f: &SequenceFunction,
    p: &Frame<'_>,
    shapes: &[ElementShape],
    metadata: &mut usize,
) -> R<()> {
    match (f.result, &f.returns) {
        (FunctionResult::Unit, ReturnRelation::Unit) => Ok(()),
        (FunctionResult::Copy(result), ReturnRelation::Copy(alternatives)) => {
            require(
                !alternatives.is_empty() && alternatives.len() <= MAX_RETURNS,
                Issue::InvalidRelation,
            )?;
            shape::charge(metadata, alternatives.len())?;
            let ty = p.ty(result)?;
            for alt in alternatives {
                match alt {
                    ReturnAlternative::Literal(value) => {
                        shape::validate_checked_value(ty, value, metadata)?
                    }
                    ReturnAlternative::Param(param) => require(
                        p.params.contains(param) && p.copy_shape(*param)? == result,
                        Issue::InvalidRelation,
                    )?,
                }
            }
            Ok(())
        }
        (FunctionResult::Owner(result), ReturnRelation::Owner(relation)) => {
            check_owner_relation(relation, p, result, shapes, metadata)
        }
        _ => Err(Issue::InvalidRelation),
    }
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
fn call_edges(module: ModuleView<'_>, f: &SequenceFunction) -> R<BTreeSet<FunctionId>> {
    let mut edges = BTreeSet::new();
    let mut alloc = matches!(f.result, FunctionResult::Owner(_))
        || f.params.iter().any(|&p| {
            matches!(f.locals[p].kind, LocalKind::Owner(_)) || f.locals[p].kind.loan().is_some()
        });
    for block in &f.blocks {
        for op in &block.ops {
            match op {
                Op::Copy { .. } | Op::Project { .. } => {}
                Op::Call { callee, .. } => {
                    if module.pure(*callee).is_none() {
                        let target = module.body(*callee).ok_or(Issue::InvalidFunction)?;
                        alloc |= target.effects.as_slice() == [Effect::Alloc];
                        edges.insert(*callee);
                    }
                }
                _ => alloc = true,
            }
        }
        alloc |= matches!(
            block.exit,
            Exit::TryPop { .. }
                | Exit::TryReplace { .. }
                | Exit::TryFromUtf8 { .. }
                | Exit::ReturnOwner(_)
        );
    }
    let expected: &[Effect] = if alloc { &[Effect::Alloc] } else { &[] };
    require(f.effects == expected, Issue::InvalidEffect)?;
    Ok(edges)
}

fn check_module_view(module: ModuleView<'_>) -> ModuleChecked<CheckedCanonicalSequenceBodies> {
    let setup = |issue| module_issue(None, issue);
    let count = module.len();
    require(count <= MAX_FUNCTIONS, Issue::Limit).map_err(setup)?;
    require(module.entry() < count, Issue::InvalidEntry).map_err(setup)?;

    // Before visiting variable-size metadata, check aggregate static caps.
    let mut locals = 0usize;
    let mut blocks = 0usize;
    let mut ops = 0usize;
    for (id, f) in module.typed() {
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
    let shapes = check_shapes(module.shapes(), &mut metadata).map_err(setup)?;
    let mut names = BTreeSet::new();
    for id in 0..count {
        if let Some(pure) = module.pure(id) {
            let at = |issue| module_issue(Some(id), issue);
            let scalar = |id| matches!(module.shapes().get(id), Some(Ty::U8 | Ty::U64 | Ty::Bool));
            require(
                pure.name.len() <= MAX_NAME_BYTES
                    && function_name(&pure.name)
                    && names.insert(&pure.name),
                Issue::InvalidFunction,
            )
            .map_err(at)?;
            require(
                pure.params.len() <= MAX_PARAMS
                    && pure.params.iter().all(|&id| scalar(id))
                    && scalar(pure.result),
                Issue::WrongType,
            )
            .map_err(at)?;
            shape::charge(&mut metadata, pure.name.len()).map_err(at)?;
            shape::charge(&mut metadata, pure.params.len()).map_err(at)?;
        } else {
            require(module.body(id).is_some(), Issue::InvalidFunction).map_err(setup)?;
        }
    }
    for (id, f) in module.typed() {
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
        let frame = Frame::function(module.shapes(), f);
        // Prevalidate formal signatures used by all callers.
        let mut params = BTreeSet::new();
        for &param in &f.params {
            let decl = frame.local(param).map_err(at)?;
            require(
                !decl.mutable && params.insert(param),
                Issue::InvalidParameter,
            )
            .map_err(at)?;
        }
        check_relation(f, &frame, &shapes, &mut metadata).map_err(at)?;
    }

    let entry = module
        .body(module.entry())
        .ok_or_else(|| setup(Issue::InvalidEntry))?;
    let entry_site = |issue| module_issue(Some(module.entry()), issue);
    require(
        entry.name == "main"
            && entry.params.is_empty()
            && !matches!(entry.result, FunctionResult::Owner(_)),
        Issue::InvalidEntry,
    )
    .map_err(entry_site)?;
    require(entry.effects == [Effect::Alloc], Issue::InvalidEffect).map_err(entry_site)?;

    let mut frames = vec![None; count];
    let mut edges = vec![BTreeSet::new(); count];
    let mut work = 0usize;
    for (id, f) in module.typed() {
        let frame = Frame::function(module.shapes(), f);
        let (order, local_work) =
            preflight(&frame, &mut metadata, Some(module)).map_err(|d| module_diag(Some(id), d))?;
        work = work
            .checked_add(local_work)
            .ok_or_else(|| setup(Issue::Limit))?;
        require(work <= MAX_WORK, Issue::Limit).map_err(setup)?;
        let calls = call_edges(module, f).map_err(|issue| module_issue(Some(id), issue))?;
        edges[id] = calls;
        frames[id] = Some((order, local_work));
    }

    // Process leaves first, then callers. A bounded deterministic search
    // also rejects a disconnected recursive component, even if main never
    // invokes any of its functions.
    let mut checked: Vec<Option<CheckedSequence>> = vec![None; count];
    let mut depths = vec![0usize; count];
    let mut stack_locals = vec![0usize; count];
    for _ in 0..module.typed().count() {
        let id = (0..count)
            .find(|&id| {
                frames[id].is_some()
                    && checked[id].is_none()
                    && edges[id].iter().all(|&callee| checked[callee].is_some())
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
        let body = module.body(id).ok_or_else(|| at(Issue::InvalidFunction))?;
        stack_locals[id] = body
            .locals
            .len()
            .checked_add(child_locals)
            .ok_or_else(|| at(Issue::Limit))?;
        require(stack_locals[id] <= MAX_LOCALS, Issue::Limit).map_err(at)?;

        let frame = Frame::function(module.shapes(), body);
        let (order, local_work) = frames[id]
            .take()
            .ok_or_else(|| at(Issue::InvalidFunction))?;
        let bounds = check_flow(
            &frame,
            &shapes,
            order,
            local_work,
            Some(&checked),
            Some(module),
        )
        .map_err(|d| module_diag(Some(id), d))?;
        checked[id] = Some(bounds);
    }

    let peak_owners = checked
        .iter()
        .flatten()
        .map(|f| f.peak_owners)
        .max()
        .unwrap_or(0);
    let peak_cells = checked
        .iter()
        .flatten()
        .map(|f| f.peak_cells)
        .max()
        .unwrap_or(0);
    Ok(CheckedCanonicalSequenceBodies {
        shapes,
        functions: checked,
        peak_owners,
        peak_cells,
        peak_sequence_locals: stack_locals.into_iter().max().unwrap_or(0),
        sequence_call_depth: depths.into_iter().max().unwrap_or(0),
        sequence_work: work,
    })
}

pub(crate) fn check_canonical_bodies(
    module: &CanonicalSequenceBodies,
) -> ModuleChecked<CheckedCanonicalSequenceBodies> {
    check_module_view(ModuleView::Canonical(module))
}

pub fn check_module(module: &SequenceModule) -> ModuleChecked<CheckedSequenceModule> {
    let checked = check_module_view(ModuleView::Standalone(module))?;
    let functions = checked
        .functions
        .into_iter()
        .collect::<Option<_>>()
        .ok_or_else(|| module_issue(None, Issue::InvalidFunction))?;
    Ok(CheckedSequenceModule {
        shapes: checked.shapes,
        functions,
        peak_owners: checked.peak_owners,
        peak_cells: checked.peak_cells,
        peak_locals: checked.peak_sequence_locals,
        call_depth: checked.sequence_call_depth,
        work: checked.sequence_work,
    })
}

/** Compatibility gate for consumers which have not implemented owner transfer.
 * Local owner operations still work exactly as in the copy-helper profile.
 */
pub fn check_copy_module(module: &SequenceModule) -> ModuleChecked<CheckedSequenceModule> {
    let checked = check_module(module)?;
    for (id, f) in module.functions.iter().enumerate() {
        if f.locals.iter().any(|local| {
            local
                .kind
                .owner_type()
                .is_some_and(|o| o.flavor == OwnerFlavor::Utf8Text)
        }) {
            return Err(module_issue(Some(id), Issue::UnsupportedText));
        }
        if f.locals.iter().any(|local| local.kind.loan().is_some())
            || f.blocks.iter().flat_map(|b| &b.ops).any(|op| matches!(op,
                Op::Call { args, .. } if args.iter().any(|arg| matches!(arg, CallArg::Share(_) | CallArg::Mut(_)))))
        {
            return Err(module_issue(Some(id), Issue::UnsupportedLoan));
        }
        if matches!(f.result, FunctionResult::Owner(_))
            || f.params
                .iter()
                .any(|&p| matches!(f.locals[p].kind, LocalKind::Owner(_)))
        {
            return Err(module_issue(Some(id), Issue::UnsupportedOwnerTransfer));
        }
    }
    Ok(checked)
}

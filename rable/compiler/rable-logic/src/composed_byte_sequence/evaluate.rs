//! Frame-aware mathematical byte evaluator. A live owner cell is never
//! cloned into a callee: snapshots record the transfer, while the actual
//! keyed storage moves exactly once. No reference interpreter is consulted
//! to choose branches, allocation responses or values.
use super::*;
use crate::native_sequence_transactions::ByteLoanBinding;

#[derive(Clone, Debug)]
struct Continuation {
    caller: SequenceModuleSite,
    dest: CallDest,
}
struct Frame {
    function: FunctionId,
    activation: usize,
    block: BlockId,
    op: usize,
    copies: Vec<Option<PackedSequenceCopy>>,
    caller: Option<Continuation>,
    arguments: Vec<TypedByteOwnerSnapshot>,
    frontier: u64,
    scoped_arguments: Vec<ScopedByteArgument>,
    loans: Vec<ByteLoanBinding>,
}
struct Machine<'p, 'g, 'r> {
    graph: &'p PreparedComposedCore<'g>,
    storage: ByteOwnerStorage<'p, Layouts<'g>>,
    frames: Vec<Frame>,
    next_activation: usize,
    responses: &'r [R],
    consumed: usize,
    remaining: usize,
    steps: Vec<ComposedByteStep>,
}
impl Machine<'_, '_, '_> {
    fn current(&self) -> Result<&Frame> {
        self.frames.last().ok_or(Error::Invariant)
    }
    fn current_mut(&mut self) -> Result<&mut Frame> {
        self.frames.last_mut().ok_or(Error::Invariant)
    }
    fn where_at(&self, op: Option<usize>) -> Result<SequenceModuleSite> {
        let f = self.current()?;
        Ok(SequenceModuleSite {
            function: f.function,
            activation: f.activation,
            site: SequenceSite { block: f.block, op },
        })
    }
    fn place(&self, local: LocalId) -> Result<ByteOwnerPlace> {
        let f = self.current()?;
        Ok(ByteOwnerPlace {
            function: f.function,
            activation: f.activation,
            local,
        })
    }
    fn charge(&mut self, n: usize) -> Result<()> {
        self.remaining = self.remaining.checked_sub(n.max(1)).ok_or(Error::Limit)?;
        Ok(())
    }
    fn declaration(&self, local: LocalId) -> Result<ir::LocalDecl> {
        self.graph
            .layouts
            .module()
            .functions
            .get(self.current()?.function)
            .and_then(|f| f.locals.get(local))
            .copied()
            .ok_or(Error::WrongRole)
    }
    fn copy_shape(&self, local: LocalId) -> Result<ShapeId> {
        match self.declaration(local)?.kind {
            LocalKind::Value(shape) => Ok(shape),
            _ => Err(Error::WrongRole),
        }
    }
    fn operand(&mut self, operand: &ByteSequenceOperand) -> Result<PackedSequenceCopy> {
        let value = match operand {
            ByteSequenceOperand::Local(local) => self
                .current()?
                .copies
                .get(*local)
                .and_then(Option::as_ref)
                .ok_or(Error::Uninitialized)?
                .clone(),
            ByteSequenceOperand::Literal(value) => value.clone(),
        };
        self.charge(value.bytes.len())?;
        Ok(value)
    }
    fn write(&mut self, local: LocalId, value: PackedSequenceCopy) -> Result<()> {
        if self.copy_shape(local)? != value.shape {
            return Err(Error::WrongType);
        }
        if !self.declaration(local)?.mutable
            && self
                .current()?
                .copies
                .get(local)
                .ok_or(Error::WrongRole)?
                .is_some()
        {
            return Err(Error::Occupied);
        }
        self.graph
            .layout(value.shape)
            .ok_or(Error::WrongType)?
            .decode_copy_bytes(&value.bytes)
            .ok_or(Error::WrongType)?;
        self.charge(value.bytes.len())?;
        *self
            .current_mut()?
            .copies
            .get_mut(local)
            .ok_or(Error::WrongRole)? = Some(value);
        Ok(())
    }
    fn write_scalar(&mut self, local: LocalId, ty: Ty, bytes: Vec<u8>) -> Result<()> {
        let shape = self.copy_shape(local)?;
        if self.graph.layout(shape).ok_or(Error::WrongType)?.ty() != &ty {
            return Err(Error::WrongType);
        }
        self.write(local, PackedSequenceCopy { shape, bytes })
    }
    fn number(&mut self, operand: &ByteSequenceOperand) -> Result<u64> {
        let value = self.operand(operand)?;
        if self.graph.layout(value.shape).ok_or(Error::WrongType)?.ty() != &Ty::U64 {
            return Err(Error::WrongType);
        }
        Ok(u64::from_le_bytes(
            value
                .bytes
                .as_slice()
                .try_into()
                .map_err(|_| Error::WrongType)?,
        ))
    }
    fn boolean(&mut self, operand: &ByteSequenceOperand) -> Result<bool> {
        let value = self.operand(operand)?;
        if self.graph.layout(value.shape).ok_or(Error::WrongType)?.ty() != &Ty::Bool {
            return Err(Error::WrongType);
        }
        match value.bytes.as_slice() {
            [0] => Ok(false),
            [1] => Ok(true),
            _ => Err(Error::WrongType),
        }
    }
    fn execute(&mut self, instruction: &ByteSequenceInstruction) -> Result<ByteSequenceEvent> {
        use ByteSequenceEvent as E;
        use ByteSequenceInstruction as I;
        self.charge(1)?;
        Ok(match *instruction {
            I::Copy { dest, ref value } => {
                let value = self.operand(value)?;
                self.write(dest, value.clone())?;
                E::Copy { dest, value }
            }
            I::Project {
                source,
                field,
                dest,
                start,
                end,
            } => {
                let source_value = self.operand(&ByteSequenceOperand::Local(source))?;
                let value = PackedSequenceCopy {
                    shape: self.copy_shape(dest)?,
                    bytes: source_value
                        .bytes
                        .get(start..end)
                        .ok_or(Error::Invariant)?
                        .to_vec(),
                };
                self.write(dest, value.clone())?;
                E::Project {
                    source,
                    field,
                    dest,
                    value,
                }
            }
            I::Empty { owner } => {
                let place = self.place(owner)?;
                self.storage.create(place)?;
                E::Empty { owner }
            }
            I::Reserve {
                owner,
                ref target,
                success,
            } => {
                let target = self.number(target)?;
                let response = self.responses.get(self.consumed).copied();
                let place = self.place(owner)?;
                let result = self.storage.reserve_to(place, target, response)?;
                if result.consumed {
                    self.consumed += 1;
                }
                self.write_scalar(success, Ty::Bool, vec![u8::from(result.success)])?;
                E::Reserve {
                    owner,
                    target,
                    response: if result.consumed { response } else { None },
                    success: result.success,
                }
            }
            I::Push {
                owner,
                ref value,
                success,
            } => {
                let value = self.operand(value)?;
                let place = self.place(owner)?;
                let result = self.storage.push_packed(place, value.shape, &value.bytes)?;
                self.write_scalar(success, Ty::Bool, vec![u8::from(result)])?;
                E::Push {
                    owner,
                    value,
                    success: result,
                }
            }
            I::At {
                owner,
                ref index,
                dest,
            } => {
                let index = self.number(index)?;
                let place = self.place(owner)?;
                let (shape, bytes) = self.storage.read_packed(place, index)?;
                let value = PackedSequenceCopy { shape, bytes };
                self.write(dest, value.clone())?;
                E::At {
                    owner,
                    index,
                    dest,
                    value,
                }
            }
            I::Len { owner, dest } => {
                let length = self.storage.len(self.place(owner)?)?;
                self.write_scalar(dest, Ty::U64, length.to_le_bytes().to_vec())?;
                E::Len {
                    owner,
                    dest,
                    length,
                }
            }
            I::Move { source, dest } => {
                let from = self.place(source)?;
                let to = self.place(dest)?;
                self.storage.transfer(from, to)?;
                let identity = self.storage.snapshot(to)?.identity;
                E::Move {
                    source,
                    dest,
                    identity,
                }
            }
            I::Drop { owner } => {
                let place = self.place(owner)?;
                if self.storage.snapshot(place)?.flavor != OwnerFlavor::Vector {
                    return Err(Error::WrongRole);
                }
                E::Drop {
                    retired: self.storage.retire(place)?.legacy_vector(),
                }
            }
        })
    }

    fn mutate(&mut self, exit: &ByteMutationExit) -> Result<(BlockId, ComposedByteEvent)> {
        if !self.graph.layouts.allows_mutation() {
            return Err(Error::WrongRole);
        }
        let (owner, dest, some_block, none_block, replacement) = match exit {
            ByteMutationExit::TryPop {
                owner,
                dest,
                some_block,
                none_block,
            } => (*owner, *dest, *some_block, *none_block, None),
            ByteMutationExit::TryReplace {
                owner,
                index,
                value,
                dest,
                some_block,
                none_block,
            } => (
                *owner,
                *dest,
                *some_block,
                *none_block,
                Some((self.number(index)?, self.operand(value)?)),
            ),
            ByteMutationExit::Ordinary(_) => return Err(Error::Invariant),
        };
        let decl = self.declaration(owner)?;
        let LocalKind::Owner(owner_type) = decl.kind else {
            return Err(Error::WrongRole);
        };
        let shape = owner_type.shape;
        if owner_type.flavor != OwnerFlavor::Vector
            || !decl.mutable
            || self.declaration(dest)?.mutable
            || self.copy_shape(dest)? != shape
        {
            return Err(Error::WrongRole);
        }
        if self
            .current()?
            .copies
            .get(dest)
            .ok_or(Error::WrongRole)?
            .is_some()
        {
            return Err(Error::Occupied);
        }
        let layout = self.graph.layout(shape).ok_or(Error::WrongType)?;
        let width = usize::try_from(layout.stride()).map_err(|_| Error::Limit)?;
        if let Some((_, value)) = &replacement
            && (value.shape != shape || layout.decode_copy_bytes(&value.bytes).is_none())
        {
            return Err(Error::WrongType);
        }
        let place = self.place(owner)?;
        let len = self.storage.len(place)?;
        let some = replacement
            .as_ref()
            .map_or(len != 0, |(index, _)| *index < len);
        let old_width = if some { width } else { 0 };
        let removed = if replacement.is_none() { old_width } else { 0 };
        let live_work = self
            .live()
            .iter()
            .try_fold(1usize, |n, o| n.checked_add(o.owner.initialized.len() + 1))
            .ok_or(Error::Limit)?;
        let event_work = replacement
            .as_ref()
            .map_or(0, |(_, v)| v.bytes.len())
            .checked_add(old_width)
            .and_then(|n| n.checked_add(1))
            .ok_or(Error::Limit)?;
        let trace_work = live_work
            .checked_sub(removed)
            .and_then(|n| n.checked_add(event_work))
            .ok_or(Error::Limit)?;
        if !self.storage.well_formed()
            || self.steps.len() >= self.graph.trace_bound
            || self.remaining
                < trace_work
                    .checked_add(old_width.max(1))
                    .ok_or(Error::Limit)?
        {
            return Err(Error::Limit);
        }
        // Validate the fresh destination and its byte/trace work before the
        // keyed storage transaction. Its checked nominal old value is then
        // written to the current frame only; suspended owner cells are untouched.
        self.charge(old_width.max(1))?;
        let event = match replacement {
            Some((index, value)) => {
                let old = self
                    .storage
                    .replace_packed(place, index, shape, &value.bytes)?
                    .map(|bytes| PackedSequenceCopy { shape, bytes });
                if old.is_some() != some {
                    return Err(Error::Invariant);
                }
                if let Some(value) = &old {
                    self.current_mut()?.copies[dest] = Some(value.clone());
                }
                ByteMutationEvent::TryReplace {
                    owner,
                    index,
                    value,
                    dest,
                    old,
                }
            }
            None => {
                let old = self
                    .storage
                    .pop_packed(place, shape)?
                    .map(|bytes| PackedSequenceCopy { shape, bytes });
                if old.is_some() != some {
                    return Err(Error::Invariant);
                }
                if let Some(value) = &old {
                    self.current_mut()?.copies[dest] = Some(value.clone());
                }
                ByteMutationEvent::TryPop { owner, dest, old }
            }
        };
        Ok((
            if some { some_block } else { none_block },
            ComposedByteEvent::Mutation(event),
        ))
    }

    fn preflight_conversion_trace(&self, before: &TypedByteOwnerSnapshot) -> Result<()> {
        if !self.graph.layouts.allows_text()
            || !self.storage.well_formed()
            || self.steps.len() >= self.graph.trace_bound
        {
            return Err(Error::Invariant);
        }
        let live = self
            .live()
            .iter()
            .try_fold(1usize, |sum, item| {
                sum.checked_add(item.owner.initialized.len() + 1)
            })
            .ok_or(Error::Limit)?;
        // A retag doesn't change total initialized extent or owner count.
        let needed = live
            .checked_add(before.initialized.len() * 2 + 2)
            .and_then(|n| n.checked_add(1))
            .ok_or(Error::Limit)?;
        if self.remaining < needed {
            return Err(Error::Limit);
        }
        Ok(())
    }
    fn conversion_event(
        &self,
        source: LocalId,
        before: TypedByteOwnerSnapshot,
        dest: LocalId,
        kind: TextConversionKind,
        frontier: u64,
        consumed: usize,
    ) -> Result<ComposedByteEvent> {
        let after = self.storage.snapshot(self.place(dest)?)?;
        let expected = match kind {
            TextConversionKind::IntoBytes => (OwnerFlavor::Utf8Text, OwnerFlavor::Vector),
            TextConversionKind::Utf8Ok => (OwnerFlavor::Vector, OwnerFlavor::Utf8Text),
            TextConversionKind::Utf8Err => (OwnerFlavor::Vector, OwnerFlavor::Vector),
        };
        if before.identity != after.identity
            || before.shape != after.shape
            || before.byte_capacity != after.byte_capacity
            || before.initialized != after.initialized
            || (before.flavor, after.flavor) != expected
            || self.storage.snapshot(self.place(source)?).is_ok()
            || self.storage.identity_frontier() != frontier
            || self.consumed != consumed
        {
            return Err(Error::Invariant);
        }
        Ok(ComposedByteEvent::TextConversion {
            source,
            before,
            dest,
            after,
            kind,
        })
    }
    fn convert_into_bytes(&mut self, source: LocalId, dest: LocalId) -> Result<ComposedByteEvent> {
        let from = self.place(source)?;
        let to = self.place(dest)?;
        let before = self.storage.snapshot(from)?;
        self.preflight_conversion_trace(&before)?;
        let frontier = self.storage.identity_frontier();
        let consumed = self.consumed;
        self.storage.convert_into_bytes(from, to)?;
        self.conversion_event(
            source,
            before,
            dest,
            TextConversionKind::IntoBytes,
            frontier,
            consumed,
        )
    }
    fn try_from_utf8(
        &mut self,
        source: LocalId,
        ok_dest: LocalId,
        err_dest: LocalId,
    ) -> Result<(bool, ComposedByteEvent)> {
        let from = self.place(source)?;
        let ok = self.place(ok_dest)?;
        let err = self.place(err_dest)?;
        let before = self.storage.snapshot(from)?;
        self.preflight_conversion_trace(&before)?;
        let frontier = self.storage.identity_frontier();
        let consumed = self.consumed;
        let valid = self.storage.try_from_utf8(from, ok, err)?;
        let (dest, other, kind) = if valid {
            (ok_dest, err, TextConversionKind::Utf8Ok)
        } else {
            (err_dest, ok, TextConversionKind::Utf8Err)
        };
        if !self.storage.fresh(other) {
            return Err(Error::Invariant);
        }
        Ok((
            valid,
            self.conversion_event(source, before, dest, kind, frontier, consumed)?,
        ))
    }
    fn execute_text(&mut self, op: &ComposedByteInstruction) -> Result<ComposedByteEvent> {
        if !self.graph.layouts.allows_text() {
            return Err(Error::OutsideProfile);
        }
        match op {
            ComposedByteInstruction::TextLen { owner, dest } => {
                let length = self.storage.text_len(self.place(*owner)?)?;
                self.write_scalar(*dest, Ty::U64, length.to_le_bytes().to_vec())?;
                Ok(ComposedByteEvent::TextLen {
                    owner: *owner,
                    dest: *dest,
                    length,
                })
            }
            ComposedByteInstruction::TextAt { owner, index, dest } => {
                let index = self.number(index)?;
                let (shape, bytes) = self.storage.text_read_packed(self.place(*owner)?, index)?;
                let value = PackedSequenceCopy { shape, bytes };
                self.write(*dest, value.clone())?;
                Ok(ComposedByteEvent::TextAt {
                    owner: *owner,
                    index,
                    dest: *dest,
                    value,
                })
            }
            ComposedByteInstruction::TextAppend { dst, src, success } => {
                let dst_place = self.place(*dst)?;
                let src_place = self.place(*src)?;
                let before = self.storage.snapshot(dst_place)?;
                let response = self.responses.get(self.consumed).copied();
                let result = self.storage.append_text(dst_place, src_place, response)?;
                if result.response_consumed {
                    self.consumed += 1;
                }
                let accepted = result.outcome == crate::TextAppendOutcome::Appended;
                self.write_scalar(*success, Ty::Bool, vec![u8::from(accepted)])?;
                Ok(ComposedByteEvent::TextAppend {
                    dst: *dst,
                    src: *src,
                    before,
                    source: result.source,
                    after: result.destination,
                    response: if result.response_consumed {
                        response
                    } else {
                        None
                    },
                    success: accepted,
                })
            }
            ComposedByteInstruction::IntoBytes { source, dest } => {
                self.convert_into_bytes(*source, *dest)
            }
            ComposedByteInstruction::TextMove { source, dest } => {
                let from = self.place(*source)?;
                let to = self.place(*dest)?;
                if self.storage.snapshot(from)?.flavor != OwnerFlavor::Utf8Text {
                    return Err(Error::WrongRole);
                }
                self.storage.transfer(from, to)?;
                let identity = self.storage.snapshot(to)?.identity;
                Ok(ComposedByteEvent::Operation(ByteSequenceEvent::Move {
                    source: *source,
                    dest: *dest,
                    identity,
                }))
            }
            ComposedByteInstruction::TextDrop { owner } => {
                let place = self.place(*owner)?;
                if self.storage.snapshot(place)?.flavor != OwnerFlavor::Utf8Text {
                    return Err(Error::WrongRole);
                }
                let retired = self.storage.retire(place)?;
                Ok(ComposedByteEvent::TextDrop { retired })
            }
            _ => Err(Error::WrongRole),
        }
    }

    fn live(&self) -> Vec<ComposedByteOwner> {
        self.storage
            .snapshots()
            .into_iter()
            .map(|(place, owner)| ComposedByteOwner {
                function: place.function,
                activation: place.activation,
                owner,
            })
            .collect()
    }
    fn vacant(&self, place: ByteOwnerPlace) -> bool {
        self.storage.fresh(place)
    }
    fn observe(&mut self, site: SequenceModuleSite, event: ComposedByteEvent) -> Result<()> {
        if !self.storage.well_formed()
            || self.frames.is_empty()
            || self.frames.len() > ir::MAX_CALL_DEPTH
            || self.steps.len() >= self.graph.trace_bound
        {
            return Err(Error::Invariant);
        }
        // Activation identities are monotonic and bound to exactly one
        // immutable source function for the entire stack lifetime. Every
        // actual storage role must belong to one uniquely matching frame.
        let mut activations = BTreeSet::new();
        let mut functions = BTreeSet::new();
        let mut frame_bytes = 0usize;
        for (index, frame) in self.frames.iter().enumerate() {
            if frame.activation >= self.next_activation
                || !activations.insert(frame.activation)
                || !functions.insert(frame.function)
                || (index == 0
                    && (frame.activation != 0
                        || frame.function != self.graph.entry()
                        || frame.caller.is_some()))
                || (index > 0
                    && frame.caller.as_ref().is_none_or(|c| {
                        c.caller.activation != self.frames[index - 1].activation
                            || c.caller.function != self.frames[index - 1].function
                    }))
            {
                return Err(Error::Invariant);
            }
            if index > 0 {
                let parent = &self.frames[index - 1];
                let call = frame.caller.as_ref().ok_or(Error::Invariant)?;
                let call_op = parent.op.checked_sub(1).ok_or(Error::Invariant)?;
                if parent.block != call.caller.site.block
                    || call.caller.site.op != Some(call_op)
                    || !match self
                        .graph
                        .frames
                        .get(parent.function)
                        .and_then(|f| f.blocks.get(parent.block))
                        .and_then(|b| b.instructions.get(call_op))
                    {
                        Some(ComposedByteInstruction::OwnerCall { callee, dest, .. }) => {
                            *callee == frame.function && CallDest::Owner(*dest) == call.dest
                        }
                        Some(ComposedByteInstruction::ScopedCall { callee, dest, .. }) => {
                            self.graph.layouts.allows_loans()
                                && *callee == frame.function
                                && *dest == call.dest
                        }
                        _ => false,
                    }
                {
                    return Err(Error::Invariant);
                }
            }
            let shape = self
                .graph
                .frames
                .get(frame.function)
                .ok_or(Error::Invariant)?;
            frame_bytes = frame_bytes
                .checked_add(shape.frame_bytes)
                .ok_or(Error::Limit)?;
        }
        if self.graph.layouts.allows_loans() {
            let frame_loans = self
                .frames
                .iter()
                .flat_map(|f| f.loans.iter())
                .collect::<Vec<_>>();
            if self.storage.loan_bindings().count() != frame_loans.len()
                || self
                    .storage
                    .loan_bindings()
                    .any(|b| !frame_loans.contains(&b))
                || frame_loans.iter().any(|b| {
                    !self.frames.iter().any(|f| {
                        f.activation == b.lender.activation && f.function == b.lender.function
                    }) || !self.frames.iter().any(|f| {
                        f.activation == b.holder.activation && f.function == b.holder.function
                    })
                })
            {
                return Err(Error::Invariant);
            }
        }
        if frame_bytes > MAX_FRAME_BYTES {
            return Err(Error::OutsideProfile);
        }
        let active = self.current()?;
        let loan_start = if let ComposedByteEvent::LoanStart { binding, .. } = &event {
            if !self.graph.layouts.allows_loans()
                || active.caller.as_ref().map(|c| c.caller) != Some(site)
                || !active.loans.iter().any(|b| loan_binding(b) == *binding)
            {
                return Err(Error::Invariant);
            }
            true
        } else {
            false
        };
        let expected_op = match &event {
            ComposedByteEvent::Resume { .. }
            | ComposedByteEvent::ScopedResume { .. }
            | ComposedByteEvent::LoanEnd { .. } => {
                Some(active.op.checked_sub(1).ok_or(Error::Invariant)?)
            }
            ComposedByteEvent::Operation(_)
            | ComposedByteEvent::Call { .. }
            | ComposedByteEvent::ScopedCall { .. }
            | ComposedByteEvent::TextLen { .. }
            | ComposedByteEvent::TextAt { .. }
            | ComposedByteEvent::TextAppend { .. }
            | ComposedByteEvent::TextDrop { .. } => Some(active.op),
            ComposedByteEvent::TextConversion {
                kind: TextConversionKind::IntoBytes,
                ..
            } => Some(active.op),
            ComposedByteEvent::TextConversion { .. } => None,
            ComposedByteEvent::Enter { .. }
            | ComposedByteEvent::Return { .. }
            | ComposedByteEvent::ScopedEnter { .. }
            | ComposedByteEvent::ScopedReturn { .. }
            | ComposedByteEvent::LoanStart { .. }
            | ComposedByteEvent::Mutation(_) => None,
        };
        if !loan_start
            && (site.function != active.function
                || site.activation != active.activation
                || site.site.block != active.block
                || site.site.op != expected_op)
        {
            return Err(Error::Invariant);
        }
        let live = self.live();
        if let ComposedByteEvent::LoanEnd { binding, after } = &event
            && (!self.graph.layouts.allows_loans()
                || (binding.lender.function, binding.lender.activation)
                    != (active.function, active.activation)
                || live.iter().any(|o| {
                    (o.function, o.activation, o.owner.local)
                        == (
                            binding.holder.function,
                            binding.holder.activation,
                            binding.holder.local,
                        )
                })
                || !live.iter().any(|o| {
                    (o.function, o.activation)
                        == (binding.lender.function, binding.lender.activation)
                        && o.owner == *after
                })
                || after.identity != binding.identity
                || after.local != binding.lender.local)
        {
            return Err(Error::Invariant);
        }
        let mut work = 1usize;
        for item in &live {
            if item.owner.byte_capacity > MAX_BYTE_CAPACITY
                || !self
                    .frames
                    .iter()
                    .any(|f| f.function == item.function && f.activation == item.activation)
            {
                return Err(Error::Invariant);
            }
            work = work
                .checked_add(item.owner.initialized.len() + 1)
                .ok_or(Error::Limit)?;
        }
        let event_bytes = match &event {
            ComposedByteEvent::ScopedEnter { arguments, .. }
            | ComposedByteEvent::ScopedCall { arguments, .. } => scoped_arg_work(arguments),
            ComposedByteEvent::ScopedReturn {
                arguments, value, ..
            } => scoped_arg_work(arguments) + return_work(value),
            ComposedByteEvent::ScopedResume { value, .. } => return_work(value),
            ComposedByteEvent::LoanStart { before, .. } => before.initialized.len() + 1,
            ComposedByteEvent::LoanEnd { after, .. } => after.initialized.len() + 1,

            ComposedByteEvent::Enter { arguments, .. }
            | ComposedByteEvent::Call { arguments, .. } => {
                arguments.iter().map(|a| a.initialized.len() + 1).sum()
            }
            ComposedByteEvent::Return {
                arguments, value, ..
            } => {
                arguments
                    .iter()
                    .map(|a| a.initialized.len() + 1)
                    .sum::<usize>()
                    + match value {
                        ComposedByteReturn::Unit => return Err(Error::WrongRole),
                        ComposedByteReturn::Copy(v) => v.bytes.len(),
                        ComposedByteReturn::Owner(o) => o.initialized.len() + 1,
                    }
            }
            ComposedByteEvent::Resume { owner, .. } => owner.initialized.len() + 1,
            ComposedByteEvent::TextLen { .. } => 1,
            ComposedByteEvent::TextAt { value, .. } => value.bytes.len(),
            ComposedByteEvent::TextAppend {
                before,
                source,
                after,
                ..
            } => before.initialized.len() + source.initialized.len() + after.initialized.len() + 3,
            ComposedByteEvent::TextDrop { retired } => retired.initialized.len() + 1,
            ComposedByteEvent::TextConversion { before, after, .. } => {
                before.initialized.len() + after.initialized.len() + 2
            }
            ComposedByteEvent::Mutation(event) => match event {
                ByteMutationEvent::TryPop { old, .. } => {
                    1 + old.as_ref().map_or(0, |v| v.bytes.len())
                }
                ByteMutationEvent::TryReplace { value, old, .. } => {
                    1 + value.bytes.len() + old.as_ref().map_or(0, |v| v.bytes.len())
                }
                ByteMutationEvent::Ordinary(_) => return Err(Error::Invariant),
            },
            ComposedByteEvent::Operation(op) => match op {
                ByteSequenceEvent::Copy { value, .. }
                | ByteSequenceEvent::Project { value, .. }
                | ByteSequenceEvent::Push { value, .. }
                | ByteSequenceEvent::At { value, .. }
                | ByteSequenceEvent::Return(value) => value.bytes.len(),
                ByteSequenceEvent::Drop { retired } => retired.initialized.len(),
                _ => 1,
            },
        };
        self.charge(work.checked_add(event_bytes).ok_or(Error::Limit)?)?;
        self.steps.push(ComposedByteStep { site, event, live });
        Ok(())
    }
    fn enter(
        &mut self,
        function: FunctionId,
        activation: usize,
        caller: Option<Continuation>,
        arguments: Vec<TypedByteOwnerSnapshot>,
        frontier: u64,
    ) -> Result<()> {
        let graph = self.graph;
        let f = graph
            .layouts
            .module()
            .functions
            .get(function)
            .ok_or(Error::WrongRole)?;
        let caller_site = caller.as_ref().map(|c| c.caller);
        self.charge(f.locals.len() + arguments.len() + 1)?;
        self.frames.push(Frame {
            function,
            activation,
            block: f.entry,
            op: 0,
            copies: vec![None; f.locals.len()],
            caller,
            arguments: arguments.clone(),
            frontier,
            scoped_arguments: Vec::new(),
            loans: Vec::new(),
        });
        if self.graph.layouts.allows_loans() {
            if caller_site.is_some() || !arguments.is_empty() {
                return Err(Error::Invariant);
            }
            return self.observe(
                self.where_at(None)?,
                ComposedByteEvent::ScopedEnter {
                    caller: None,
                    arguments: Vec::new(),
                },
            );
        }
        self.observe(
            self.where_at(None)?,
            ComposedByteEvent::Enter {
                caller: caller_site,
                arguments,
            },
        )
    }
    fn call(
        &mut self,
        site: SequenceModuleSite,
        callee: FunctionId,
        take: Option<LocalId>,
        dest: LocalId,
    ) -> Result<()> {
        let f = self
            .graph
            .layouts
            .module()
            .functions
            .get(callee)
            .ok_or(Error::WrongRole)?;
        if self.frames.len() >= ir::MAX_CALL_DEPTH
            || self.frames.iter().any(|frame| frame.function == callee)
        {
            return Err(Error::OutsideProfile);
        }
        let dest_place = self.place(dest)?;
        if !self.vacant(dest_place) {
            return Err(Error::Occupied);
        }
        let owner = self
            .declaration(dest)?
            .kind
            .owner_type()
            .ok_or(Error::WrongRole)?;
        if f.result != FunctionResult::Owner(owner) {
            return Err(Error::WrongType);
        }
        let activation = self.next_activation;
        self.next_activation = activation.checked_add(1).ok_or(Error::Limit)?;
        let mut arguments = Vec::new();
        let movement = match (take, f.params.as_slice()) {
            (None, []) => None,
            (Some(source), [param]) if source != dest => {
                let from = self.place(source)?;
                let snapshot = self.storage.snapshot(from)?;
                let to = ByteOwnerPlace {
                    function: callee,
                    activation,
                    local: *param,
                };
                if owner_type(f, *param) != Some(snapshot.owner_type()) || !self.vacant(to) {
                    return Err(Error::WrongType);
                }
                arguments.push(snapshot);
                Some((from, to))
            }
            _ => return Err(Error::WrongRole),
        };
        let frontier = self.storage.identity_frontier();
        // Call observes the caller's actual owner before take, Enter observes
        // the same identity in the callee role after the transfer.
        self.observe(
            site,
            ComposedByteEvent::Call {
                callee,
                callee_activation: activation,
                arguments: arguments.clone(),
                dest,
            },
        )?;
        let next_op = self.current()?.op.checked_add(1).ok_or(Error::Limit)?;
        self.current_mut()?.op = next_op;
        if let Some((from, to)) = movement {
            self.storage.transfer(from, to)?;
        }
        self.enter(
            callee,
            activation,
            Some(Continuation {
                caller: site,
                dest: CallDest::Owner(dest),
            }),
            arguments,
            frontier,
        )
    }
    fn return_owner(&mut self, site: SequenceModuleSite, local: LocalId) -> Result<()> {
        let current = self.current()?;
        let f = &self.graph.layouts.module().functions[current.function];
        let continuation = current.caller.clone().ok_or(Error::WrongRole)?;
        let CallDest::Owner(dest) = continuation.dest else {
            return Err(Error::WrongRole);
        };
        let activation = current.activation;
        let arguments = current.arguments.clone();
        let frontier = current.frontier;
        let from = self.place(local)?;
        let returned = self.storage.snapshot(from)?;
        if f.result != FunctionResult::Owner(returned.owner_type())
            || self
                .storage
                .snapshots()
                .iter()
                .filter(|(p, _)| p.activation == activation)
                .count()
                != 1
        {
            return Err(Error::Invariant);
        }
        let ReturnRelation::Owner(relation) = &f.returns else {
            return Err(Error::WrongRole);
        };
        match (relation.origin, arguments.as_slice()) {
            (OwnerOrigin::Fresh, []) if returned.identity >= frontier => (),
            (OwnerOrigin::TransferParam(param), [entry])
                if f.params == [param]
                    && returned.identity == entry.identity
                    && returned.owner_type() == entry.owner_type() => {}
            _ => return Err(Error::Invariant),
        }
        let parent = self
            .frames
            .get(self.frames.len().checked_sub(2).ok_or(Error::Invariant)?)
            .ok_or(Error::Invariant)?;
        if parent.function != continuation.caller.function
            || parent.activation != continuation.caller.activation
        {
            return Err(Error::Invariant);
        }
        let to = ByteOwnerPlace {
            function: parent.function,
            activation: parent.activation,
            local: dest,
        };
        if !self.vacant(to)
            || owner_type(
                &self.graph.layouts.module().functions[parent.function],
                to.local,
            ) != Some(returned.owner_type())
        {
            return Err(Error::WrongRole);
        }
        self.observe(
            site,
            ComposedByteEvent::Return {
                caller: Some(continuation.caller),
                arguments,
                value: ComposedByteReturn::Owner(returned.clone()),
            },
        )?;
        self.storage.transfer(from, to)?;
        self.frames.pop().ok_or(Error::Invariant)?;
        let accepted = self.storage.snapshot(to)?;
        if accepted.identity != returned.identity
            || accepted.owner_type() != returned.owner_type()
            || accepted.byte_capacity != returned.byte_capacity
            || accepted.initialized != returned.initialized
        {
            return Err(Error::Invariant);
        }
        self.observe(
            continuation.caller,
            ComposedByteEvent::Resume {
                callee_activation: activation,
                dest,
                owner: accepted,
            },
        )
    }
    fn scoped_call(
        &mut self,
        site: SequenceModuleSite,
        callee: FunctionId,
        args: &[ScopedByteCallArg],
        dest: CallDest,
    ) -> Result<()> {
        if !self.graph.layouts.allows_loans()
            || self.frames.len() >= ir::MAX_CALL_DEPTH
            || self.frames.iter().any(|f| f.function == callee)
        {
            return Err(Error::OutsideProfile);
        }
        let graph = self.graph;
        let f = graph
            .layouts
            .module()
            .functions
            .get(callee)
            .ok_or(Error::WrongRole)?;
        if args.len() != f.params.len() {
            return Err(Error::WrongType);
        }
        match (dest, f.result) {
            (CallDest::Unit, FunctionResult::Unit) => (),
            (CallDest::Copy(id), FunctionResult::Copy(shape))
                if self.copy_shape(id)? == shape
                    && (self.declaration(id)?.mutable || self.current()?.copies[id].is_none()) => {}
            (CallDest::Owner(id), FunctionResult::Owner(role))
                if self.declaration(id)?.kind.owner_type() == Some(role)
                    && self.vacant(self.place(id)?) => {}
            _ => return Err(Error::WrongRole),
        }
        let activation = self.next_activation;
        let next = activation.checked_add(1).ok_or(Error::Limit)?;
        let frontier = self.storage.identity_frontier();
        let mut arguments = Vec::new();
        let mut moves = Vec::new();
        let mut copies = vec![None; f.locals.len()];
        for (arg, &param) in args.iter().zip(&f.params) {
            let formal = f.locals.get(param).ok_or(Error::WrongRole)?;
            let to = ByteOwnerPlace {
                function: callee,
                activation,
                local: param,
            };
            match arg {
                ScopedByteCallArg::Copy(operand) => {
                    let value = self.operand(operand)?;
                    if formal.kind != LocalKind::Value(value.shape) || formal.mutable {
                        return Err(Error::WrongType);
                    }
                    graph
                        .layout(value.shape)
                        .ok_or(Error::WrongType)?
                        .decode_copy_bytes(&value.bytes)
                        .ok_or(Error::WrongType)?;
                    if copies[param].replace(value.clone()).is_some() {
                        return Err(Error::Occupied);
                    }
                    arguments.push(ScopedByteArgument::Copy(value));
                }
                ScopedByteCallArg::Take(id)
                | ScopedByteCallArg::Share(id)
                | ScopedByteCallArg::Mut(id) => {
                    let from = self.place(*id)?;
                    let snapshot = self.storage.snapshot(from)?;
                    if self.declaration(*id)?.kind.owner_type() != Some(snapshot.owner_type())
                        || snapshot.flavor != OwnerFlavor::Vector
                    {
                        return Err(Error::WrongRole);
                    }
                    let (mode, actual) = match arg {
                        ScopedByteCallArg::Take(_) => (None, ScopedByteArgument::Take(snapshot)),
                        ScopedByteCallArg::Share(_) => {
                            (Some(LoanMode::Shared), ScopedByteArgument::Share(snapshot))
                        }
                        ScopedByteCallArg::Mut(_) => {
                            (Some(LoanMode::Exclusive), ScopedByteArgument::Mut(snapshot))
                        }
                        _ => return Err(Error::WrongRole),
                    };
                    moves.push((from, to, mode));
                    arguments.push(actual);
                }
            }
        }
        // All prospective observations fit the unchanged total budget before
        // moving any owner. A conservative explicit upper bound covers all
        // live descriptors and all argument snapshots.
        let need = (arguments.len() + 2)
            .checked_mul(1 + ir::MAX_LIVE_OWNERS * 65 + scoped_arg_work(&arguments))
            .and_then(|n| n.checked_add(f.locals.len() + 1))
            .ok_or(Error::Limit)?;
        if self.remaining < need
            || self
                .steps
                .len()
                .checked_add(arguments.len() + 2)
                .is_none_or(|n| n > graph.trace_bound)
        {
            return Err(Error::Limit);
        }
        self.observe(
            site,
            ComposedByteEvent::ScopedCall {
                callee,
                callee_activation: activation,
                arguments: arguments.clone(),
                dest,
            },
        )?;
        let op = self.current()?.op.checked_add(1).ok_or(Error::Limit)?;
        let loans = self.storage.begin_packet(&moves)?;
        self.next_activation = next;
        self.current_mut()?.op = op;
        self.charge(f.locals.len() + 1)?;
        self.frames.push(Frame {
            function: callee,
            activation,
            block: f.entry,
            op: 0,
            copies,
            caller: Some(Continuation { caller: site, dest }),
            arguments: Vec::new(),
            frontier,
            scoped_arguments: arguments.clone(),
            loans: loans.clone(),
        });
        for binding in &loans {
            self.observe(
                site,
                ComposedByteEvent::LoanStart {
                    binding: loan_binding(binding),
                    before: binding.before.clone(),
                },
            )?;
        }
        self.observe(
            self.where_at(None)?,
            ComposedByteEvent::ScopedEnter {
                caller: Some(site),
                arguments,
            },
        )
    }
    fn scoped_return(
        &mut self,
        site: SequenceModuleSite,
        owner: Option<LocalId>,
        copy: Option<PackedSequenceCopy>,
    ) -> Result<()> {
        let graph = self.graph;
        if !graph.layouts.allows_loans() {
            return Err(Error::OutsideProfile);
        }
        let current = self.current()?;
        let f = &graph.layouts.module().functions[current.function];
        let caller = current.caller.clone().ok_or(Error::WrongRole)?;
        let activation = current.activation;
        let args = current.scoped_arguments.clone();
        let loans = current.loans.clone();
        let parent = self
            .frames
            .get(self.frames.len().checked_sub(2).ok_or(Error::Invariant)?)
            .ok_or(Error::Invariant)?;
        if (parent.function, parent.activation)
            != (caller.caller.function, caller.caller.activation)
        {
            return Err(Error::Invariant);
        }
        let parent_function = &graph.layouts.module().functions[parent.function];
        let mut returned = None;
        let mut copy_dest = None;
        let value = match (f.result, caller.dest, owner, copy) {
            (FunctionResult::Unit, CallDest::Unit, None, None) => ComposedByteReturn::Unit,
            (FunctionResult::Copy(shape), CallDest::Copy(dest), None, Some(v))
                if v.shape == shape =>
            {
                let decl = parent_function.locals.get(dest).ok_or(Error::WrongRole)?;
                if decl.kind != LocalKind::Value(shape)
                    || (!decl.mutable && parent.copies[dest].is_some())
                {
                    return Err(Error::WrongRole);
                }
                graph
                    .layout(shape)
                    .ok_or(Error::WrongType)?
                    .decode_copy_bytes(&v.bytes)
                    .ok_or(Error::WrongType)?;
                copy_dest = Some((dest, v.clone()));
                ComposedByteReturn::Copy(v)
            }
            (FunctionResult::Owner(ty), CallDest::Owner(dest), Some(local), None) => {
                let from = self.place(local)?;
                let packet = self.storage.snapshot(from)?;
                if self.declaration(local)?.kind.owner_type() != Some(ty)
                    || packet.owner_type() != ty
                {
                    return Err(Error::WrongRole);
                }
                let ReturnRelation::Owner(rel) = &f.returns else {
                    return Err(Error::WrongRole);
                };
                match rel.origin {
                    OwnerOrigin::Fresh if packet.identity >= current.frontier => (),
                    OwnerOrigin::TransferParam(param) => {
                        let index = f
                            .params
                            .iter()
                            .position(|p| *p == param)
                            .ok_or(Error::WrongRole)?;
                        if !matches!(args.get(index),Some(ScopedByteArgument::Take(old)) if old.identity==packet.identity && old.owner_type()==packet.owner_type())
                        {
                            return Err(Error::Invariant);
                        }
                    }
                    _ => return Err(Error::Invariant),
                }
                let to = ByteOwnerPlace {
                    function: parent.function,
                    activation: parent.activation,
                    local: dest,
                };
                if owner_type(parent_function, dest) != Some(ty) || !self.vacant(to) {
                    return Err(Error::WrongRole);
                }
                returned = Some((from, to));
                ComposedByteReturn::Owner(packet)
            }
            _ => return Err(Error::WrongType),
        };
        let need = (loans.len() + 2)
            .checked_mul(
                1 + ir::MAX_LIVE_OWNERS * 65 + scoped_arg_work(&args) + return_work(&value),
            )
            .and_then(|n| n.checked_add(return_work(&value)))
            .ok_or(Error::Limit)?;
        if self.remaining < need
            || self
                .steps
                .len()
                .checked_add(loans.len() + 2)
                .is_none_or(|n| n > graph.trace_bound)
        {
            return Err(Error::Limit);
        }
        self.observe(
            site,
            ComposedByteEvent::ScopedReturn {
                caller: Some(caller.caller),
                arguments: args,
                value: value.clone(),
            },
        )?;
        let after = self.storage.end_packet(activation, &loans, returned)?;
        self.frames.pop().ok_or(Error::Invariant)?;
        if let Some((dest, v)) = copy_dest {
            self.write(dest, v)?;
        }
        let value = if let Some((_, to)) = returned {
            let actual = self.storage.snapshot(to)?;
            let ComposedByteReturn::Owner(mut expected) = value else {
                return Err(Error::Invariant);
            };
            expected.local = to.local;
            if actual != expected {
                return Err(Error::Invariant);
            }
            ComposedByteReturn::Owner(actual)
        } else {
            value
        };
        for (binding, snapshot) in loans.iter().zip(after) {
            self.observe(
                caller.caller,
                ComposedByteEvent::LoanEnd {
                    binding: loan_binding(binding),
                    after: snapshot,
                },
            )?;
        }
        self.observe(
            caller.caller,
            ComposedByteEvent::ScopedResume {
                callee_activation: activation,
                dest: caller.dest,
                value,
            },
        )
    }
    fn run(&mut self) -> ComposedByteCompletion {
        let entry = self.graph.entry();
        let entry_site = site(entry, self.graph.frames[entry].entry, None);
        if let Err(error) = self.enter(entry, 0, None, Vec::new(), 0) {
            return ComposedByteCompletion::Stopped {
                site: entry_site,
                error,
            };
        }
        loop {
            let frame = match self.current() {
                Ok(f) => f,
                Err(error) => {
                    return ComposedByteCompletion::Stopped {
                        site: entry_site,
                        error,
                    };
                }
            };
            let (function, block, index) = (frame.function, frame.block, frame.op);
            let graph = self.graph;
            let Some(current) = graph.frames.get(function).and_then(|f| f.blocks.get(block)) else {
                return ComposedByteCompletion::Stopped {
                    site: site(function, block, None),
                    error: Error::Invariant,
                };
            };
            let at = self
                .where_at((index < current.instructions.len()).then_some(index))
                .unwrap_or(entry_site);
            let next = if let Some(op) = current.instructions.get(index) {
                match op {
                    ComposedByteInstruction::Local(op) => self
                        .execute(op)
                        .and_then(|event| self.observe(at, ComposedByteEvent::Operation(event)))
                        .and_then(|_| {
                            self.current_mut()?.op = index.checked_add(1).ok_or(Error::Limit)?;
                            Ok(None)
                        }),
                    ComposedByteInstruction::ScopedCall { callee, args, dest } => {
                        self.scoped_call(at, *callee, args, *dest).map(|_| None)
                    }
                    ComposedByteInstruction::OwnerCall { callee, take, dest } => {
                        self.call(at, *callee, *take, *dest).map(|_| None)
                    }
                    op => self
                        .execute_text(op)
                        .and_then(|event| self.observe(at, event))
                        .and_then(|_| {
                            self.current_mut()?.op = index.checked_add(1).ok_or(Error::Limit)?;
                            Ok(None)
                        }),
                }
            } else if index != current.instructions.len() {
                Err(Error::Invariant)
            } else {
                match &current.exit {
                    ComposedByteExit::Goto(next) => self.current_mut().map(|f| {
                        f.block = *next;
                        f.op = 0;
                        None
                    }),
                    ComposedByteExit::Branch {
                        condition,
                        then_block,
                        else_block,
                    } => self.boolean(condition).and_then(|take| {
                        self.current_mut().map(|f| {
                            f.block = if take { *then_block } else { *else_block };
                            f.op = 0;
                            None
                        })
                    }),
                    ComposedByteExit::TryFromUtf8 {
                        source,
                        ok_dest,
                        err_dest,
                        ok_block,
                        err_block,
                    } => (|| {
                        let (valid, event) = self.try_from_utf8(*source, *ok_dest, *err_dest)?;
                        self.observe(at, event)?;
                        let frame = self.current_mut()?;
                        frame.block = if valid { *ok_block } else { *err_block };
                        frame.op = 0;
                        Ok(None)
                    })(),
                    ComposedByteExit::ReturnUnit => {
                        self.scoped_return(at, None, None).map(|_| None)
                    }
                    ComposedByteExit::ReturnOwner(local) if graph.layouts.allows_loans() => {
                        self.scoped_return(at, Some(*local), None).map(|_| None)
                    }
                    ComposedByteExit::Mutation(exit) => (|| {
                        let (next, event) = self.mutate(exit)?;
                        self.observe(at, event)?;
                        self.current_mut()?.block = next;
                        self.current_mut()?.op = 0;
                        Ok(None)
                    })(),
                    ComposedByteExit::ReturnOwner(local) => {
                        self.return_owner(at, *local).map(|_| None)
                    }
                    ComposedByteExit::ReturnScalar(operand)
                        if graph.layouts.allows_loans() && function != entry =>
                    {
                        (|| {
                            let value = self.operand(operand)?;
                            self.scoped_return(at, None, Some(value)).map(|_| None)
                        })()
                    }
                    ComposedByteExit::ReturnScalar(operand) => (|| {
                        if self.frames.len() != 1 || function != entry || !self.live().is_empty() {
                            return Err(Error::Invariant);
                        }
                        let value = self.operand(operand)?;
                        if self.graph.layout(value.shape).ok_or(Error::WrongType)?.ty() != &Ty::U8 {
                            return Err(Error::WrongType);
                        }
                        let [result] = value.bytes.as_slice() else {
                            return Err(Error::WrongType);
                        };
                        let result = *result;
                        let value = ComposedByteReturn::Copy(value);
                        let event = if graph.layouts.allows_loans() {
                            ComposedByteEvent::ScopedReturn {
                                caller: None,
                                arguments: Vec::new(),
                                value,
                            }
                        } else {
                            ComposedByteEvent::Return {
                                caller: None,
                                arguments: Vec::new(),
                                value,
                            }
                        };
                        self.observe(at, event)?;
                        Ok(Some(result))
                    })(),
                }
            };
            if let Err(error) = self.charge(1) {
                return ComposedByteCompletion::Stopped { site: at, error };
            }
            match next {
                Ok(None) => (),
                Ok(Some(status)) => return ComposedByteCompletion::Returned(status),
                Err(error) => return ComposedByteCompletion::Stopped { site: at, error },
            }
        }
    }
}

fn loan_binding(b: &ByteLoanBinding) -> LoanBinding {
    let place = |p: ByteOwnerPlace| LoanPlace {
        function: p.function,
        activation: p.activation,
        local: p.local,
    };
    LoanBinding {
        lender: place(b.lender),
        holder: place(b.holder),
        mode: b.mode,
        shape: b.before.shape,
        identity: b.before.identity,
    }
}
fn scoped_arg_work(args: &[ScopedByteArgument]) -> usize {
    args.iter()
        .map(|a| match a {
            ScopedByteArgument::Copy(v) => v.bytes.len() + 1,
            ScopedByteArgument::Take(s)
            | ScopedByteArgument::Share(s)
            | ScopedByteArgument::Mut(s) => s.initialized.len() + 1,
        })
        .sum()
}
fn return_work(value: &ComposedByteReturn) -> usize {
    match value {
        ComposedByteReturn::Unit => 1,
        ComposedByteReturn::Copy(v) => v.bytes.len() + 1,
        ComposedByteReturn::Owner(s) => s.initialized.len() + 1,
    }
}
pub(super) fn run(graph: &PreparedComposedCore<'_>, responses: &[R]) -> ComposedByteReport {
    let mut machine = Machine {
        graph,
        storage: ByteOwnerStorage::new(&graph.layouts),
        frames: Vec::new(),
        next_activation: 1,
        responses,
        consumed: 0,
        remaining: MAX_TRACE_BYTE_WORK,
        steps: Vec::new(),
    };
    let completion = machine.run();
    let live = machine.live();
    ComposedByteReport {
        completion,
        steps: machine.steps,
        live,
        responses_consumed: machine.consumed,
        unused_responses: responses.len().saturating_sub(machine.consumed),
    }
}

//! Closed, proof-bound structural byte plan and independent mathematical
//! execution. No native instructions, host calls, or executable admission.
use crate::{
    PreparedNativeSequence, SequenceByteError as Error, SequenceByteSnapshot,
    SequenceByteTransactions, SequenceSite,
};
use rable_mir::owned_sequence::{self as ir, Exit, LocalKind, Op, Operand, ShapeId};
use rable_mir::{BlockId, LocalId, Ty};
use rable_semantics::resource_reference::ReserveResponse;

const MAX_TRACE_BYTE_WORK: usize = 1_048_576;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedSequenceCopy {
    pub shape: ShapeId,
    pub bytes: Vec<u8>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ByteSequenceOperand {
    Local(LocalId),
    Literal(PackedSequenceCopy),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ByteSequenceInstruction {
    Copy {
        dest: LocalId,
        value: ByteSequenceOperand,
    },
    Project {
        source: LocalId,
        field: usize,
        dest: LocalId,
        start: usize,
        end: usize,
    },
    Empty {
        owner: LocalId,
    },
    Reserve {
        owner: LocalId,
        target: ByteSequenceOperand,
        success: LocalId,
    },
    Push {
        owner: LocalId,
        value: ByteSequenceOperand,
        success: LocalId,
    },
    At {
        owner: LocalId,
        index: ByteSequenceOperand,
        dest: LocalId,
    },
    Len {
        owner: LocalId,
        dest: LocalId,
    },
    Move {
        source: LocalId,
        dest: LocalId,
    },
    Drop {
        owner: LocalId,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ByteSequenceExit {
    Goto(BlockId),
    Branch {
        condition: ByteSequenceOperand,
        then_block: BlockId,
        else_block: BlockId,
    },
    Return(ByteSequenceOperand),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ByteSequenceBlock {
    pub instructions: Vec<ByteSequenceInstruction>,
    pub exit: ByteSequenceExit,
}

/// No constructor takes external instructions or a supplied proof result.
/// Block and instruction indices retain exact source sites, including dead
/// blocks (which are checked but never made reachable by the evaluator).
#[derive(Debug)]
pub struct PreparedByteSequenceGraph<'a> {
    prepared: &'a PreparedNativeSequence<'a>,
    blocks: Vec<ByteSequenceBlock>,
    entry: BlockId,
}

impl PreparedByteSequenceGraph<'_> {
    pub fn prepared(&self) -> &PreparedNativeSequence<'_> {
        self.prepared
    }
    pub fn blocks(&self) -> &[ByteSequenceBlock] {
        &self.blocks
    }
    pub fn entry(&self) -> BlockId {
        self.entry
    }
}

type R<T> = Result<T, Error>;

pub fn lower_byte_sequence_graph<'a>(
    prepared: &'a PreparedNativeSequence<'a>,
) -> R<PreparedByteSequenceGraph<'a>> {
    let main = &prepared.verified_module().module().functions[0];
    let operand = |operand: &Operand| -> R<ByteSequenceOperand> {
        Ok(match operand {
            Operand::Local(local) => ByteSequenceOperand::Local(*local),
            Operand::Literal { shape, value } => ByteSequenceOperand::Literal(PackedSequenceCopy {
                shape: *shape,
                bytes: prepared
                    .layout(*shape)
                    .ok_or(Error::WrongType)?
                    .encode_copy_bytes(value)
                    .ok_or(Error::WrongType)?,
            }),
        })
    };
    let mut blocks = Vec::with_capacity(main.blocks.len());
    for block in &main.blocks {
        let mut instructions = Vec::with_capacity(block.ops.len());
        for op in &block.ops {
            instructions.push(match *op {
                Op::Copy { dest, ref value } => ByteSequenceInstruction::Copy {
                    dest,
                    value: operand(value)?,
                },
                Op::Project {
                    source,
                    field,
                    dest,
                } => {
                    let LocalKind::Value(shape) =
                        main.locals.get(source).ok_or(Error::WrongRole)?.kind
                    else {
                        return Err(Error::WrongRole);
                    };
                    let LocalKind::Value(target) =
                        main.locals.get(dest).ok_or(Error::WrongRole)?.kind
                    else {
                        return Err(Error::WrongRole);
                    };
                    let layout = prepared.layout(shape).ok_or(Error::WrongType)?;
                    let leaf = layout
                        .leaves()
                        .get(field)
                        .filter(|leaf| leaf.field() == Some(field))
                        .ok_or(Error::WrongType)?;
                    if prepared.layout(target).ok_or(Error::WrongType)?.ty() != leaf.ty() {
                        return Err(Error::WrongType);
                    }
                    let end = leaf
                        .offset()
                        .checked_add(leaf.width())
                        .ok_or(Error::Limit)?;
                    if end > layout.stride() {
                        return Err(Error::Invariant);
                    }
                    ByteSequenceInstruction::Project {
                        source,
                        field,
                        dest,
                        start: leaf.offset() as usize,
                        end: end as usize,
                    }
                }
                Op::Empty { owner } => ByteSequenceInstruction::Empty { owner },
                Op::ReserveTo {
                    owner,
                    ref target,
                    success,
                } => ByteSequenceInstruction::Reserve {
                    owner,
                    target: operand(target)?,
                    success,
                },
                Op::Push {
                    owner,
                    ref value,
                    success,
                } => ByteSequenceInstruction::Push {
                    owner,
                    value: operand(value)?,
                    success,
                },
                Op::At {
                    owner,
                    ref index,
                    dest,
                } => ByteSequenceInstruction::At {
                    owner,
                    index: operand(index)?,
                    dest,
                },
                Op::Len { owner, dest } => ByteSequenceInstruction::Len { owner, dest },
                Op::Move { source, dest } => ByteSequenceInstruction::Move { source, dest },
                Op::Drop { owner } => ByteSequenceInstruction::Drop { owner },
                Op::Call { .. } => return Err(Error::WrongRole),
            });
        }
        let exit = match &block.exit {
            Exit::Goto(next) => ByteSequenceExit::Goto(*next),
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => ByteSequenceExit::Branch {
                condition: operand(condition)?,
                then_block: *then_block,
                else_block: *else_block,
            },
            Exit::Return(Some(value)) => ByteSequenceExit::Return(operand(value)?),
            Exit::Return(None)
            | Exit::ReturnOwner(_)
            | Exit::TryPop { .. }
            | Exit::TryReplace { .. } => return Err(Error::WrongRole),
        };
        blocks.push(ByteSequenceBlock { instructions, exit });
    }
    Ok(PreparedByteSequenceGraph {
        prepared,
        blocks,
        entry: main.entry,
    })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ByteSequenceEvent {
    Copy {
        dest: LocalId,
        value: PackedSequenceCopy,
    },
    Project {
        source: LocalId,
        field: usize,
        dest: LocalId,
        value: PackedSequenceCopy,
    },
    Empty {
        owner: LocalId,
    },
    Reserve {
        owner: LocalId,
        target: u64,
        response: Option<ReserveResponse>,
        success: bool,
    },
    Push {
        owner: LocalId,
        value: PackedSequenceCopy,
        success: bool,
    },
    At {
        owner: LocalId,
        index: u64,
        dest: LocalId,
        value: PackedSequenceCopy,
    },
    Len {
        owner: LocalId,
        dest: LocalId,
        length: u64,
    },
    Move {
        source: LocalId,
        dest: LocalId,
        identity: u64,
    },
    Drop {
        retired: SequenceByteSnapshot,
    },
    Return(PackedSequenceCopy),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ByteSequenceStep {
    pub site: SequenceSite,
    pub event: ByteSequenceEvent,
    pub live: Vec<SequenceByteSnapshot>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ByteSequenceCompletion {
    Returned(u8),
    /// MissingResponse is incomplete, not denial. Every other error is
    /// non-admission; none is silently interpreted as an ordinary result.
    Stopped {
        site: SequenceSite,
        error: Error,
    },
}

#[derive(Debug, Eq, PartialEq)]
pub struct ByteSequenceReport {
    pub completion: ByteSequenceCompletion,
    pub steps: Vec<ByteSequenceStep>,
    pub live: Vec<SequenceByteSnapshot>,
    pub responses_consumed: usize,
    pub unused_responses: usize,
}

struct Machine<'a> {
    graph: &'a PreparedByteSequenceGraph<'a>,
    storage: SequenceByteTransactions<'a>,
    copies: Vec<Option<PackedSequenceCopy>>,
    responses: &'a [ReserveResponse],
    consumed: usize,
    remaining: usize,
    steps: Vec<ByteSequenceStep>,
}

impl Machine<'_> {
    fn charge(&mut self, n: usize) -> R<()> {
        self.remaining = self.remaining.checked_sub(n.max(1)).ok_or(Error::Limit)?;
        Ok(())
    }
    fn declaration(&self, local: LocalId) -> R<ir::LocalDecl> {
        self.graph.prepared.verified_module().module().functions[0]
            .locals
            .get(local)
            .copied()
            .ok_or(Error::WrongRole)
    }
    fn copy_shape(&self, local: LocalId) -> R<ShapeId> {
        match self.declaration(local)?.kind {
            LocalKind::Value(shape) => Ok(shape),
            _ => Err(Error::WrongRole),
        }
    }
    fn operand(&mut self, operand: &ByteSequenceOperand) -> R<PackedSequenceCopy> {
        let value = match operand {
            ByteSequenceOperand::Local(local) => self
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
    fn write(&mut self, local: LocalId, value: PackedSequenceCopy) -> R<()> {
        if self.copy_shape(local)? != value.shape {
            return Err(Error::WrongType);
        }
        if !self.declaration(local)?.mutable && self.copies[local].is_some() {
            return Err(Error::Occupied);
        }
        self.graph
            .prepared
            .layout(value.shape)
            .ok_or(Error::WrongType)?
            .decode_copy_bytes(&value.bytes)
            .ok_or(Error::WrongType)?;
        self.charge(value.bytes.len())?;
        self.copies[local] = Some(value);
        Ok(())
    }
    fn write_scalar(&mut self, local: LocalId, ty: Ty, bytes: Vec<u8>) -> R<()> {
        let shape = self.copy_shape(local)?;
        if self
            .graph
            .prepared
            .layout(shape)
            .ok_or(Error::WrongType)?
            .ty()
            != &ty
        {
            return Err(Error::WrongType);
        }
        self.write(local, PackedSequenceCopy { shape, bytes })
    }
    fn number(&mut self, operand: &ByteSequenceOperand) -> R<u64> {
        let value = self.operand(operand)?;
        if self
            .graph
            .prepared
            .layout(value.shape)
            .ok_or(Error::WrongType)?
            .ty()
            != &Ty::U64
        {
            return Err(Error::WrongType);
        }
        Ok(u64::from_le_bytes(
            value.bytes.try_into().map_err(|_| Error::WrongType)?,
        ))
    }
    fn boolean(&mut self, operand: &ByteSequenceOperand) -> R<bool> {
        let value = self.operand(operand)?;
        if self
            .graph
            .prepared
            .layout(value.shape)
            .ok_or(Error::WrongType)?
            .ty()
            != &Ty::Bool
        {
            return Err(Error::WrongType);
        }
        match value.bytes.as_slice() {
            [0] => Ok(false),
            [1] => Ok(true),
            _ => Err(Error::WrongType),
        }
    }
    fn execute(&mut self, instruction: &ByteSequenceInstruction) -> R<ByteSequenceEvent> {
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
                self.storage.create(owner)?;
                E::Empty { owner }
            }
            I::Reserve {
                owner,
                ref target,
                success,
            } => {
                let target = self.number(target)?;
                let response = self.responses.get(self.consumed).copied();
                let result = self.storage.reserve_to(owner, target, response)?;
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
                let result = self.storage.push_packed(owner, value.shape, &value.bytes)?;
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
                let (shape, bytes) = self.storage.read_packed(owner, index)?;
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
                let length = self.storage.len(owner)?;
                self.write_scalar(dest, Ty::U64, length.to_le_bytes().to_vec())?;
                E::Len {
                    owner,
                    dest,
                    length,
                }
            }
            I::Move { source, dest } => {
                self.storage.transfer(source, dest)?;
                let identity = self
                    .storage
                    .snapshots()
                    .iter()
                    .find(|s| s.local == dest)
                    .ok_or(Error::Invariant)?
                    .identity;
                E::Move {
                    source,
                    dest,
                    identity,
                }
            }
            I::Drop { owner } => E::Drop {
                retired: self.storage.retire(owner)?,
            },
        })
    }
    fn observe(&mut self, site: SequenceSite, event: ByteSequenceEvent) -> R<()> {
        if !self.storage.well_formed() {
            return Err(Error::Invariant);
        }
        let live = self.storage.snapshots();
        let bytes = live.iter().map(|s| s.initialized.len() + 1).sum::<usize>();
        let event_bytes = match &event {
            ByteSequenceEvent::Copy { value, .. }
            | ByteSequenceEvent::Project { value, .. }
            | ByteSequenceEvent::Push { value, .. }
            | ByteSequenceEvent::At { value, .. }
            | ByteSequenceEvent::Return(value) => value.bytes.len(),
            ByteSequenceEvent::Drop { retired } => retired.initialized.len(),
            _ => 1,
        };
        self.charge(bytes + event_bytes + 1)?;
        self.steps.push(ByteSequenceStep { site, event, live });
        Ok(())
    }

    fn run(&mut self) -> ByteSequenceCompletion {
        let graph = self.graph;
        let mut block = graph.entry;
        loop {
            let site = SequenceSite { block, op: None };
            let stopped = |site, error| ByteSequenceCompletion::Stopped { site, error };
            if let Err(error) = self.charge(1) {
                return stopped(site, error);
            }
            let Some(current) = graph.blocks.get(block) else {
                return stopped(site, Error::Invariant);
            };
            // Graph storage is immutable and independent of copy/owner state.
            for (op, instruction) in current.instructions.iter().enumerate() {
                let site = SequenceSite {
                    block,
                    op: Some(op),
                };
                if let Err(error) = self
                    .execute(instruction)
                    .and_then(|event| self.observe(site, event))
                {
                    return stopped(site, error);
                }
            }
            match &current.exit {
                ByteSequenceExit::Goto(next) => block = *next,
                ByteSequenceExit::Branch {
                    condition,
                    then_block,
                    else_block,
                } => match self.boolean(condition) {
                    Ok(true) => block = *then_block,
                    Ok(false) => block = *else_block,
                    Err(error) => return stopped(site, error),
                },
                ByteSequenceExit::Return(operand) => {
                    let result = (|| {
                        if !self.storage.snapshots().is_empty() {
                            return Err(Error::Invariant);
                        }
                        let value = self.operand(operand)?;
                        if self
                            .graph
                            .prepared
                            .layout(value.shape)
                            .ok_or(Error::WrongType)?
                            .ty()
                            != &Ty::U8
                        {
                            return Err(Error::WrongType);
                        }
                        let [result] = value.bytes.as_slice() else {
                            return Err(Error::WrongType);
                        };
                        let result = *result;
                        self.observe(site, ByteSequenceEvent::Return(value))?;
                        Ok(result)
                    })();
                    return match result {
                        Ok(value) => ByteSequenceCompletion::Returned(value),
                        Err(error) => stopped(site, error),
                    };
                }
            }
        }
    }
}

/// Execute only the sealed mathematical graph. Explicit responses describe
/// allocator choices, not physical allocation observations. No source
/// interpreter or proof's recorded outcomes are used by this machine.
pub fn evaluate_byte_sequence_graph(
    graph: &PreparedByteSequenceGraph<'_>,
    responses: &[ReserveResponse],
) -> ByteSequenceReport {
    let mut machine = Machine {
        graph,
        storage: SequenceByteTransactions::new(graph.prepared),
        copies: vec![
            None;
            graph.prepared.verified_module().module().functions[0]
                .locals
                .len()
        ],
        responses,
        consumed: 0,
        remaining: MAX_TRACE_BYTE_WORK,
        steps: vec![],
    };
    let completion = if responses.len() > ir::MAX_OPS {
        ByteSequenceCompletion::Stopped {
            site: SequenceSite {
                block: graph.entry,
                op: None,
            },
            error: Error::Limit,
        }
    } else {
        machine.run()
    };
    ByteSequenceReport {
        completion,
        steps: machine.steps,
        live: machine.storage.snapshots(),
        responses_consumed: machine.consumed,
        unused_responses: responses.len() - machine.consumed,
    }
}

//! Preparation of one closed resource plan for a future private native consumer.
//!
//! This is NOT executable admission. It binds the existing proof and exact
//! typed role plan, fixes the supported storage ABI profile, and derives a
//! deterministic block schedule. There is no host or native operation here.
use crate::VerifiedResourceExecutionPlan;
use rable_mir::resource_execution::{self as ex, Exit, FramePlan, Instruction};
use rable_mir::{BinOp, BlockId, resource_program as rp};
use std::collections::BTreeSet;

// Keep this first representation profile fixed even if the abstract resource
// model later grows. The abstract proof's capacity assumption is global, not
// carried as an independently selectable per-program field.
const CAPACITY_LIMIT: u64 = 64;
const OWNER_LIMIT: usize = 4;
const FUNCTION_LIMIT: usize = 64;
const PARAM_LIMIT: usize = 8;
const DEPTH_LIMIT: usize = 8;
const LOCAL_LIMIT: usize = 256;
const BLOCK_LIMIT: usize = 256;
const OP_LIMIT: usize = 4096;
const WORK_LIMIT: usize = 65_536;

/// The exact operations needed by the first storage profile, not a symbol
/// resolver or arbitrary import list. Create means a fresh *empty* logical
/// owner (no positive allocation), not an implicit reserve.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ClosedResourcePrimitive {
    NewEmpty,
    Capacity,
    Grow,
    Push,
    Len,
    Read,
    Release,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClosedResourcePlanError {
    UnsupportedProfile,
    EntryPreconditions,
    FrameLimit { function: usize },
    UnsupportedInstruction { function: usize, block: BlockId },
    InvalidSchedule { function: usize },
}

/// Immutable preparation evidence tied to the exact previously checked
/// `VerifiedResourceProgram` through its canonical role plan. No constructor
/// accepts arbitrary frames, primitive selections or an externally supplied
/// schedule. The underlying ownership and contract proof remains authoritative.
#[derive(Debug)]
pub struct PreparedClosedResourcePlan<'proof> {
    verified: VerifiedResourceExecutionPlan<'proof>,
    schedules: Vec<Vec<BlockId>>,
    primitives: BTreeSet<ClosedResourcePrimitive>,
}
impl<'proof> PreparedClosedResourcePlan<'proof> {
    pub fn verified_plan(&self) -> &VerifiedResourceExecutionPlan<'proof> {
        &self.verified
    }

    /// Deterministic topological order of structurally possible blocks from
    /// this function's entry. BOTH branch successors are included. Blocks
    /// outside this order have only structural checks, not an execution
    /// proof; a future consumer must not make them executable.
    pub fn frame_schedule(&self, function: usize) -> Option<&[BlockId]> {
        self.schedules.get(function).map(Vec::as_slice)
    }

    /// Union of semantic storage primitive needs over the scheduled blocks
    /// of every frame (including independently proved but unused functions).
    /// This is not a native import authorization; future representation
    /// checks may use additional operations only from the fixed storage ABI.
    pub fn required_primitives(&self) -> &BTreeSet<ClosedResourcePrimitive> {
        &self.primitives
    }

    pub fn capacity_limit(&self) -> u64 {
        CAPACITY_LIMIT
    }

    pub fn owner_limit(&self) -> usize {
        OWNER_LIMIT
    }
}

fn successors(exit: &Exit) -> [Option<BlockId>; 2] {
    match exit {
        Exit::Goto(next) => [Some(*next), None],
        Exit::Branch {
            then_block,
            else_block,
            ..
        } => [Some(*then_block), Some(*else_block)],
        Exit::Close(_) => [None, None],
    }
}

fn schedule(frame: &FramePlan) -> Option<Vec<BlockId>> {
    let mut incoming = vec![0usize; frame.blocks.len()];
    let mut reachable = vec![false; frame.blocks.len()];
    *reachable.get_mut(frame.entry)? = true;
    for block in &frame.blocks {
        for next in successors(&block.exit).into_iter().flatten() {
            let count = incoming.get_mut(next)?;
            *count = count.checked_add(1)?;
        }
    }
    // Visit every stored node for acyclicity (including structurally dead
    // components) but retain only the canonical entry-reachable schedule.
    let mut ready: BTreeSet<_> = incoming
        .iter()
        .enumerate()
        .filter_map(|(id, count)| (*count == 0).then_some(id))
        .collect();
    let mut ordered = Vec::new();
    let mut visited = 0;
    while let Some(id) = ready.pop_first() {
        visited += 1;
        if reachable[id] {
            ordered.push(id);
        }
        for next in successors(&frame.blocks[id].exit).into_iter().flatten() {
            if reachable[id] {
                reachable[next] = true;
            }
            incoming[next] = incoming[next].checked_sub(1)?;
            if incoming[next] == 0 {
                ready.insert(next);
            }
        }
    }
    (visited == frame.blocks.len() && ordered.first() == Some(&frame.entry)).then_some(ordered)
}

fn supported_type(ty: rp::ScalarType) -> bool {
    matches!(
        ty,
        rp::ScalarType::U8 | rp::ScalarType::U64 | rp::ScalarType::Bool
    )
}

fn supported_frame(frame: &FramePlan) -> bool {
    // Explicit exhaustive role/return checks: if an abstract variant is
    // added later, this profile must consciously decide whether to support it.
    frame.slots.iter().all(|slot| match slot {
        ex::FrameSlot::Scalar { ty, .. } => supported_type(*ty),
        ex::FrameSlot::Owner { .. } | ex::FrameSlot::Shared(_) | ex::FrameSlot::Exclusive(_) => {
            true
        }
    }) && frame.params.iter().all(|param| match param {
        ex::Parameter::Scalar { ty, .. } => supported_type(*ty),
        ex::Parameter::Take(_) | ex::Parameter::Share(_) | ex::Parameter::Mut(_) => true,
    }) && match frame.result {
        rp::ResultMode::Unit | rp::ResultMode::Owner => true,
        rp::ResultMode::Scalar(ty) => supported_type(ty),
    }
}

fn primitives_for(op: &Instruction) -> Option<&'static [ClosedResourcePrimitive]> {
    use ClosedResourcePrimitive as P;
    Some(match op {
        Instruction::Copy { .. }
        | Instruction::Not { .. }
        | Instruction::Transfer { .. }
        | Instruction::Call(_) => &[],
        Instruction::Binary { op, .. } => match op {
            BinOp::Add
            | BinOp::Sub
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::And
            | BinOp::Or => &[],
            BinOp::Mul
            | BinOp::Div
            | BinOp::Rem
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Shl
            | BinOp::Shr => return None,
        },
        Instruction::Create { .. } => &[P::NewEmpty],
        Instruction::ReserveTo { .. } => &[P::Capacity, P::Grow],
        Instruction::Push { .. } => &[P::Push],
        Instruction::Len { .. } => &[P::Len],
        Instruction::At { .. } => &[P::Read],
        Instruction::Retire { .. } => &[P::Release],
    })
}

/// Prepare the exact sealed plan, without admitting anything to execution.
/// The bound plan was re-derived from verified source and all ordered roles,
/// bounds, contracts, calls, ownership transitions and return origins were
/// checked there. This additional boundary refuses an entry assumption and
/// restricts the future representation independently of abstract expansion.
pub fn prepare_closed_resource_plan<'proof>(
    verified: VerifiedResourceExecutionPlan<'proof>,
) -> Result<PreparedClosedResourcePlan<'proof>, ClosedResourcePlanError> {
    use ClosedResourcePlanError as E;
    let plan = verified.plan();
    let frames = plan.frames();
    let entry = frames.get(plan.entry()).ok_or(E::UnsupportedProfile)?;
    if rp::MAX_CAPACITY > CAPACITY_LIMIT
        || frames.is_empty()
        || frames.len() > FUNCTION_LIMIT
        || frames.len() != plan.bounds().len()
        || !entry.params.is_empty()
        || entry.result == rp::ResultMode::Owner
        || entry.return_identity.is_some()
    {
        return Err(E::UnsupportedProfile);
    }
    // Abstract callee preconditions are assumed within their body proof and
    // discharged at actual call sites. A closed process entry has no such
    // caller; this first profile permits no main requires clauses at all.
    if !plan.source().functions[plan.entry()].requires.is_empty() {
        return Err(E::EntryPreconditions);
    }
    let mut schedules = Vec::with_capacity(frames.len());
    let mut primitives = BTreeSet::new();
    for (function, (frame, bounds)) in frames.iter().zip(plan.bounds()).enumerate() {
        if frame.params.len() > PARAM_LIMIT
            || frame.slots.len() > LOCAL_LIMIT
            || frame.blocks.len() > BLOCK_LIMIT
            || frame
                .blocks
                .iter()
                .map(|b| b.instructions.len())
                .sum::<usize>()
                > OP_LIMIT
            || bounds.depth > DEPTH_LIMIT
            || bounds.peak_owners > OWNER_LIMIT
            || bounds.work > WORK_LIMIT
            || !supported_frame(frame)
        {
            return Err(E::FrameLimit { function });
        }
        let order = schedule(frame).ok_or(E::InvalidSchedule { function })?;
        let reachable: BTreeSet<_> = order.iter().copied().collect();
        // Check the supported operation set even in dead blocks. Only
        // schedule-reachable operations may require a runtime primitive.
        for (block, body) in frame.blocks.iter().enumerate() {
            for op in &body.instructions {
                let needs =
                    primitives_for(op).ok_or(E::UnsupportedInstruction { function, block })?;
                if reachable.contains(&block) {
                    primitives.extend(needs.iter().copied());
                }
            }
        }
        schedules.push(order);
    }
    Ok(PreparedClosedResourcePlan {
        verified,
        schedules,
        primitives,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{bind_resource_execution_plan, verify_resource_program};

    const JOURNAL: &str =
        include_str!("../../../tests/spec/resource-record-builder/future-main.rb.txt");
    const EMPTY_MAIN: &str =
        "#[verified] fn main()->u64 effects [Alloc] ensures {result==42} {return 42;}";

    fn lower(source: &str) -> rp::ResourceProgram {
        rp::lower_source(&rable_syntax::parse(source).expect("source parses"))
            .expect("resource source lowers")
    }

    #[test]
    fn journal_preparation_keeps_exact_proof_roles_and_all_storage_needs() {
        let source = lower(JOURNAL);
        let proof = verify_resource_program(&source).unwrap();
        let original = proof.execution_plan().unwrap();
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        assert!(std::ptr::eq(prepared.verified_plan().proof(), &proof));
        assert_eq!(prepared.verified_plan().plan(), original.plan());
        assert_eq!(prepared.capacity_limit(), 64);
        assert_eq!(prepared.owner_limit(), 4);
        use ClosedResourcePrimitive as P;
        assert_eq!(
            prepared.required_primitives(),
            &BTreeSet::from([
                P::NewEmpty,
                P::Capacity,
                P::Grow,
                P::Push,
                P::Len,
                P::Read,
                P::Release
            ])
        );
        let frames = prepared.verified_plan().plan().frames();
        let frame = |name: &str| {
            let index = source
                .functions
                .iter()
                .position(|f| f.name == name)
                .unwrap();
            &frames[index]
        };
        assert_eq!(
            frame("make_empty").return_identity,
            Some(ex::ReturnIdentity::Fresh)
        );
        assert!(
            matches!(frame("identity").params.as_slice(), [ex::Parameter::Take(slot)]
            if frame("identity").return_identity == Some(ex::ReturnIdentity::TransferParam(*slot)))
        );
        assert!(matches!(
            frame("reserve_to").params.as_slice(),
            [ex::Parameter::Mut(_), ex::Parameter::Scalar { .. }]
        ));
        assert!(matches!(
            frame("inspect_len").params.as_slice(),
            [ex::Parameter::Share(_)]
        ));
        for (function, frame) in frames.iter().enumerate() {
            let order = prepared.frame_schedule(function).unwrap();
            assert_eq!(order.first(), Some(&frame.entry));
            for (position, &block) in order.iter().enumerate() {
                for target in successors(&frame.blocks[block].exit).into_iter().flatten() {
                    assert!(order[position + 1..].contains(&target));
                }
            }
        }
        assert!(prepared.frame_schedule(frames.len()).is_none());
    }

    #[test]
    fn no_closed_entry_assumptions_and_no_graph_substitution() {
        // Satisfiable main requires is permitted by the abstract proof but
        // cannot be silently assumed by a process-entry preparation.
        let with_requires = lower(&EMPTY_MAIN.replace("ensures", "requires {true} ensures"));
        let proof = verify_resource_program(&with_requires).unwrap();
        assert_eq!(
            prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap_err(),
            ClosedResourcePlanError::EntryPreconditions
        );
        let plain = lower(EMPTY_MAIN);
        let proof = verify_resource_program(&plain).unwrap();
        let mut changed = plain.clone();
        changed.functions[plain.entry]
            .ensures
            .push(rp::ContractExpr {
                ty: rp::ScalarType::Bool,
                kind: rp::ContractKind::Bool(true),
            });
        let different = ex::lower(&changed).unwrap();
        assert!(bind_resource_execution_plan(&proof, &different).is_err());
        assert!(prepare_closed_resource_plan(proof.execution_plan().unwrap()).is_ok());
        let false_contract = lower(&EMPTY_MAIN.replace("result==42", "result==43"));
        assert!(verify_resource_program(&false_contract).is_err());
    }

    #[test]
    fn dead_storage_ops_remain_in_exact_graph_but_not_scheduled() {
        let mut source = lower(EMPTY_MAIN);
        let main = &mut source.functions[source.entry];
        let local = main.locals.len();
        main.locals.push(rp::ResourceLocal {
            kind: rp::LocalKind::Owner,
            mutable: true,
        });
        let dead = main.blocks.len();
        main.blocks.push(rp::ResourceBlock {
            ops: vec![
                rp::ResourceOp::Empty { owner: local },
                rp::ResourceOp::Drop { owner: local },
            ],
            exit: rp::ResourceExit::ReturnScalar(rp::Operand::U64(42)),
        });
        let proof = verify_resource_program(&source).unwrap();
        let prepared = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
        assert!(
            !prepared
                .frame_schedule(source.entry)
                .unwrap()
                .contains(&dead)
        );
        assert!(prepared.required_primitives().is_empty());
        assert_eq!(prepared.verified_plan().plan().source(), &source);
        // The dead operations are not erased before the structural proof.
        source.functions[source.entry].blocks[dead].ops[0] =
            rp::ResourceOp::Empty { owner: usize::MAX };
        assert!(verify_resource_program(&source).is_err());
    }

    #[test]
    fn unsupported_resource_source_cannot_obtain_prepared_evidence() {
        for source in [
            "#[verified] fn main() effects [Alloc,Io] ensures {true} {return;}",
            "#[verified] fn main() effects [Alloc] ensures {true} {let v:Vec<u16>=vec_empty::<u16>(); vec_drop(v);return;}",
            "#[verified] fn main() effects [Alloc] ensures {true} {let v:Vec<u8>=vec_empty::<u8>(); return;}",
            "#[verified] fn alias(a:&Vec<u8>,b:&mut Vec<u8>) effects [Alloc] ensures {true} {return;} #[verified] fn main() effects [Alloc] ensures {true} {let mut v:Vec<u8>=vec_empty::<u8>(); alias(&v,&mut v); vec_drop(v);return;}",
        ] {
            let syntax = rable_syntax::parse(source).expect("negative syntax parses");
            assert!(rp::lower_source(&syntax).is_err(), "{source}");
        }
    }
}

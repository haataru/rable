//! Bind a structural resource execution plan to the exact compositional
//! proof that permits the abstract operations. This is a checking boundary
//! for consumers of the logical representation, not a backend correctness
//! theorem or admission to any executable/host route.
use crate::VerifiedResourceProgram;
use rable_mir::resource_execution::{self, ExecutionPlan, FramePlan};
use rable_mir::resource_program::{Diagnostic, ResourceBounds, ResourceProgram};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResourceExecutionProofError {
    Structural(Diagnostic),
    EntryMismatch,
    SourceMismatch,
    BoundsMismatch,
    FramesMismatch,
}

/// An immutable canonical structural plan paired with the particular
/// existing proof of its full source graph. The lifetime prevents this
/// handle from outliving that proof; no raw plan is itself a proof token.
#[derive(Debug)]
pub struct VerifiedResourceExecutionPlan<'proof> {
    proof: &'proof VerifiedResourceProgram,
    plan: ExecutionPlan,
}

impl<'proof> VerifiedResourceExecutionPlan<'proof> {
    pub fn proof(&self) -> &'proof VerifiedResourceProgram {
        self.proof
    }

    pub fn plan(&self) -> &ExecutionPlan {
        &self.plan
    }
}

fn check_source(
    proof: &VerifiedResourceProgram,
    source: &ResourceProgram,
    entry: usize,
    bounds: &[ResourceBounds],
) -> Result<(), ResourceExecutionProofError> {
    use ResourceExecutionProofError as E;
    if entry != proof.program().entry {
        return Err(E::EntryMismatch);
    }
    // Includes contracts, source-level identity/provenance, all type roles,
    // instructions and edges, including unused functions and dead blocks.
    if source != proof.program() {
        return Err(E::SourceMismatch);
    }
    if bounds != proof.bounds() {
        return Err(E::BoundsMismatch);
    }
    Ok(())
}

fn canonical(
    proof: &VerifiedResourceProgram,
) -> Result<ExecutionPlan, ResourceExecutionProofError> {
    // Re-run the structural checker and derive every role from the proof's
    // immutable graph, never from unverified artifact hints.
    let plan = resource_execution::lower(proof.program())
        .map_err(ResourceExecutionProofError::Structural)?;
    check_source(proof, plan.source(), plan.entry(), plan.bounds())?;
    Ok(plan)
}

fn check_frames(
    expected: &ExecutionPlan,
    proposed: &[FramePlan],
) -> Result<(), ResourceExecutionProofError> {
    // FramePlan equality is exact and recursive: slot roles and mutability,
    // formal ordering, return identities, instructions, ordered call packet
    // bindings, control edges, return modes and closing loan roles.
    if expected.frames() != proposed {
        return Err(ResourceExecutionProofError::FramesMismatch);
    }
    Ok(())
}

/// Bind an independently supplied structural plan only if it exactly
/// equals the canonical derivation from this proof. Equality of an output,
/// summary, topology or resource bound alone does not grant this handle.
pub fn bind_resource_execution_plan<'proof>(
    proof: &'proof VerifiedResourceProgram,
    proposed: &ExecutionPlan,
) -> Result<VerifiedResourceExecutionPlan<'proof>, ResourceExecutionProofError> {
    check_source(
        proof,
        proposed.source(),
        proposed.entry(),
        proposed.bounds(),
    )?;
    let plan = canonical(proof)?;
    check_frames(&plan, proposed.frames())?;
    // Return the independent canonical derivation, not the proposed object.
    Ok(VerifiedResourceExecutionPlan { proof, plan })
}

impl VerifiedResourceProgram {
    /// Derive the canonical logical execution plan of this exact proof.
    /// No source/native execution capability is conferred by this method.
    pub fn execution_plan(
        &self,
    ) -> Result<VerifiedResourceExecutionPlan<'_>, ResourceExecutionProofError> {
        let plan = canonical(self)?;
        Ok(VerifiedResourceExecutionPlan { proof: self, plan })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify_resource_program;
    use rable_mir::resource_execution as ex;
    use rable_mir::resource_program as rp;

    const JOURNAL: &str =
        include_str!("../../../tests/spec/resource-record-builder/future-main.rb.txt");

    #[test]
    fn exact_journal_plan_is_bound_to_the_actual_proof() {
        let source = rp::lower_source(&rable_syntax::parse(JOURNAL).unwrap()).unwrap();
        let proof = verify_resource_program(&source).unwrap();
        let external = ex::lower(&source).unwrap();
        let bound = bind_resource_execution_plan(&proof, &external).unwrap();
        assert!(std::ptr::eq(bound.proof(), &proof));
        assert_eq!(bound.plan(), &external);
        assert_eq!(bound.plan().source(), proof.program());
        assert_eq!(bound.plan().entry(), proof.program().entry);
        assert_eq!(bound.plan().bounds(), proof.bounds());
        assert_eq!(proof.execution_plan().unwrap().plan(), &external);
    }

    #[test]
    fn altered_graph_and_contracts_cannot_reuse_proof_even_with_equal_roles() {
        let source = rp::lower_source(&rable_syntax::parse(JOURNAL).unwrap()).unwrap();
        let proof = verify_resource_program(&source).unwrap();
        let original = ex::lower(&source).unwrap();
        let mut changed_contract = source.clone();
        changed_contract.functions[source.entry]
            .ensures
            .push(rp::ContractExpr {
                ty: rp::ScalarType::Bool,
                kind: rp::ContractKind::Bool(false),
            });
        let plan = ex::lower(&changed_contract).unwrap();
        assert_eq!(plan.frames(), original.frames());
        assert_eq!(plan.bounds(), original.bounds());
        assert_eq!(
            bind_resource_execution_plan(&proof, &plan).unwrap_err(),
            ResourceExecutionProofError::SourceMismatch
        );
        assert!(verify_resource_program(&changed_contract).is_err());

        let mut changed_body = source.clone();
        let changed = changed_body.functions[source.entry]
            .blocks
            .iter_mut()
            .flat_map(|b| &mut b.ops)
            .find_map(|op| match op {
                rp::ResourceOp::Call { args, .. } => args
                    .iter_mut()
                    .find(|arg| matches!(arg, rp::CallArg::Scalar(rp::Operand::U64(2)))),
                _ => None,
            })
            .unwrap();
        *changed = rp::CallArg::Scalar(rp::Operand::U64(3));
        let plan = ex::lower(&changed_body).unwrap();
        assert_eq!(plan.bounds(), original.bounds());
        assert_ne!(plan.frames(), original.frames());
        assert_eq!(
            bind_resource_execution_plan(&proof, &plan).unwrap_err(),
            ResourceExecutionProofError::SourceMismatch
        );

        let mut dead = source.clone();
        dead.functions[source.entry].blocks.push(rp::ResourceBlock {
            ops: vec![],
            exit: rp::ResourceExit::ReturnScalar(rp::Operand::U8(20)),
        });
        let plan = ex::lower(&dead).unwrap();
        assert_eq!(
            bind_resource_execution_plan(&proof, &plan).unwrap_err(),
            ResourceExecutionProofError::SourceMismatch
        );

        let mut renamed = source.clone();
        renamed.functions[0].name.push_str("_other");
        let plan = ex::lower(&renamed).unwrap();
        assert_eq!(plan.frames(), original.frames());
        assert_eq!(
            bind_resource_execution_plan(&proof, &plan).unwrap_err(),
            ResourceExecutionProofError::SourceMismatch
        );
    }

    #[test]
    fn independent_comparison_rejects_all_nested_plan_metadata_changes() {
        // Public construction cannot inject raw frames or bounds. Exercise
        // the private comparison nevertheless, so the complete check is
        // explicit and remains tested if a future artifact path is added.
        let source = rp::lower_source(&rable_syntax::parse(JOURNAL).unwrap()).unwrap();
        let proof = verify_resource_program(&source).unwrap();
        let plan = ex::lower(&source).unwrap();
        assert_eq!(
            check_source(&proof, &source, source.entry - 1, plan.bounds()),
            Err(ResourceExecutionProofError::EntryMismatch)
        );
        for change in 0..3 {
            let mut bounds = plan.bounds().to_vec();
            match change {
                0 => bounds[source.entry].peak_owners += 1,
                1 => bounds[source.entry].depth += 1,
                _ => bounds[source.entry].work += 1,
            }
            assert_eq!(
                check_source(&proof, &source, source.entry, &bounds),
                Err(ResourceExecutionProofError::BoundsMismatch)
            );
        }
        let mut frames = plan.frames().to_vec();
        frames.pop();
        assert_eq!(
            check_frames(&plan, &frames),
            Err(ResourceExecutionProofError::FramesMismatch)
        );

        for change in 0..7 {
            let mut frames = plan.frames().to_vec();
            match change {
                0 => frames[source.entry].slots.swap(0, 1),
                1 => frames[2].params.swap(0, 1),
                2 => frames[1].return_identity = Some(ex::ReturnIdentity::Fresh),
                3 => frames[source.entry].entry += 1,
                4 => {
                    let block = frames[source.entry]
                        .blocks
                        .iter_mut()
                        .find(|b| matches!(b.exit, ex::Exit::Branch { .. }))
                        .unwrap();
                    let ex::Exit::Branch {
                        then_block,
                        else_block,
                        ..
                    } = &mut block.exit
                    else {
                        unreachable!()
                    };
                    std::mem::swap(then_block, else_block);
                }
                5 => {
                    let call = frames[source.entry]
                        .blocks
                        .iter_mut()
                        .flat_map(|b| &mut b.instructions)
                        .find_map(|op| match op {
                            ex::Instruction::Call(c) if c.bindings.len() > 1 => Some(c),
                            _ => None,
                        })
                        .unwrap();
                    call.bindings.swap(0, 1);
                }
                _ => {
                    let close = frames[2]
                        .blocks
                        .iter_mut()
                        .find_map(|b| match &mut b.exit {
                            ex::Exit::Close(close) => Some(close),
                            _ => None,
                        })
                        .unwrap();
                    assert!(!close.loans.is_empty());
                    close.loans.clear();
                }
            }
            assert_eq!(
                check_frames(&plan, &frames),
                Err(ResourceExecutionProofError::FramesMismatch),
                "change {change}"
            );
        }
    }
}

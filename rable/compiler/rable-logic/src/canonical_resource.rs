//! Exact finite closed-entry composition of resource ownership and ordinary
//! verified scalar calls. Every reachable allocation-response prefix is
//! interpreted; resource contracts are checked on actual reachable calls.
//! This is not a universal proof of resource helpers on arbitrary arguments,
//! an unbounded allocation theorem, or native admission.
mod audit;
use crate::canonical_pure::{CanonicalPureError, VerifiedCanonicalPure};
use rable_mir::canonical_program::CanonicalProgram;
use rable_mir::resource_program::MAX_WORK;
use rable_semantics::resource_reference::{
    CanonicalDetailedReport, Completion, Incomplete, PureCallFailure, Rejected, ReserveResponse,
    run_canonical_detailed,
};

/// Bound the exact response tree, not the number of syntactic reserve sites.
/// No-op reserves do not consume allocator choices.
pub const MAX_CANONICAL_RESERVE_CHOICES: usize = 8;
const MAX_HISTORIES: usize = (1 << (MAX_CANONICAL_RESERVE_CHOICES + 1)) - 1;
const MAX_AGGREGATE_FUEL: u64 = 4_194_304;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalAllocationHistory {
    responses: Vec<ReserveResponse>,
    observation: CanonicalDetailedReport,
}
impl CanonicalAllocationHistory {
    pub fn responses(&self) -> &[ReserveResponse] {
        &self.responses
    }
    pub fn observation(&self) -> &CanonicalDetailedReport {
        &self.observation
    }
}

#[derive(Debug)]
pub enum CanonicalResourceError {
    Reconstruction,
    Pure(CanonicalPureError),
    Structural(Rejected),
    Fault {
        responses: Vec<ReserveResponse>,
        completion: Completion,
    },
    Boundary,
    ResourceLimit,
    NoCompleteOrdinaryCall,
}

/// Sealed token for this exact canonical source and its existing ordinary
/// proof. All complete and incomplete response-prefix observations are
/// retained in deterministic traversal order. The private constructor
/// always uses the typed ordinary interpreter, never an externally
/// supplied callback, forged result, or fabricated resource body.
#[derive(Debug)]
pub struct VerifiedCanonicalResource<'proof, 'graph> {
    pure: &'proof VerifiedCanonicalPure<'graph>,
    histories: Vec<CanonicalAllocationHistory>,
    complete: usize,
    incomplete: usize,
    fuel_used: u64,
}
impl<'proof, 'graph> VerifiedCanonicalResource<'proof, 'graph> {
    pub fn pure(&self) -> &'proof VerifiedCanonicalPure<'graph> {
        self.pure
    }
    pub fn graph(&self) -> &CanonicalProgram {
        self.pure.graph()
    }
    pub fn histories(&self) -> &[CanonicalAllocationHistory] {
        &self.histories
    }
    pub fn complete_histories(&self) -> usize {
        self.complete
    }
    pub fn shorter_histories(&self) -> usize {
        self.incomplete
    }
    pub fn fuel_used(&self) -> u64 {
        self.fuel_used
    }
}

/// Explore the complete binary response tree on the actual closed entry.
/// Every missing positive reserve forces both successors, preserving the
/// exact shorter trace; a complete return closes that subtree. Any other
/// stop, invalid contract/owner/arithmetics, exhausted work or unobserved
/// ordinary boundary refuses the token.
pub fn verify_canonical_resource<'proof, 'graph>(
    pure: &'proof VerifiedCanonicalPure<'graph>,
) -> Result<VerifiedCanonicalResource<'proof, 'graph>, CanonicalResourceError> {
    let graph = pure.graph();
    graph
        .check_reconstruction()
        .map_err(|_| CanonicalResourceError::Reconstruction)?;
    let mut pending = vec![vec![]];
    let mut histories = Vec::new();
    let mut complete = 0usize;
    let mut incomplete = 0usize;
    let mut ordinary_complete = false;
    let mut fuel_used = 0u64;
    while let Some(responses) = pending.pop() {
        if histories.len() >= MAX_HISTORIES || responses.len() > MAX_CANONICAL_RESERVE_CHOICES {
            return Err(CanonicalResourceError::ResourceLimit);
        }
        let fuel = (MAX_AGGREGATE_FUEL - fuel_used).min(MAX_WORK as u64);
        if fuel == 0 {
            return Err(CanonicalResourceError::ResourceLimit);
        }
        let mut pure_error = None;
        let mut actual_calls = Vec::new();
        let observation = run_canonical_detailed(graph, &responses, fuel, |site, args, budget| {
            match pure.evaluate_call(site, args, budget) {
                Ok(actual) => {
                    let result = (actual.result, actual.used_fuel);
                    actual_calls.push(actual);
                    Ok(result)
                }
                Err(error) => {
                    pure_error = Some(error);
                    Err(PureCallFailure::Rejected)
                }
            }
        })
        .map_err(CanonicalResourceError::Structural)?;
        if let Some(error) = pure_error {
            return Err(CanonicalResourceError::Pure(error));
        }
        let report = &observation.resource.report;
        if report.fuel_used == 0 || report.fuel_used > fuel {
            return Err(CanonicalResourceError::Boundary);
        }
        fuel_used += report.fuel_used;
        if matches!(
            report.completion,
            Completion::Incomplete(Incomplete::Fuel | Incomplete::OutsideProfile)
        ) {
            return Err(CanonicalResourceError::ResourceLimit);
        }
        // The resource interpreter's independently observed source operands
        // and scalar destination must agree with the exact ordinary replay.
        // Neither the callback API nor these observations alone are proof.
        if observation.ordinary_calls.len() != actual_calls.len()
            || observation
                .ordinary_calls
                .iter()
                .zip(&actual_calls)
                .any(|(event, actual)| {
                    event.site != actual.site
                        || event.arguments != actual.arguments
                        || event.result != actual.result
                        || event.ordinary_fuel_used != actual.used_fuel
                })
            || report.reserves_consumed != responses.len()
        {
            return Err(CanonicalResourceError::Boundary);
        }
        match report.completion {
            Completion::Returned(_) => {
                audit::check_history(graph, &responses, &observation)?;
                if observation.missing_reserve.is_some() || !report.live.is_empty() {
                    return Err(CanonicalResourceError::Boundary);
                }
                complete += 1;
                ordinary_complete |= !observation.ordinary_calls.is_empty();
            }
            Completion::Incomplete(Incomplete::MissingReserveResponse) => {
                audit::check_history(graph, &responses, &observation)?;
                let boundary = observation
                    .missing_reserve
                    .as_ref()
                    .ok_or(CanonicalResourceError::Boundary)?;
                if boundary.target <= boundary.before.capacity
                    || !report.live.contains(&boundary.before)
                    || responses.len() == MAX_CANONICAL_RESERVE_CHOICES
                {
                    return Err(if responses.len() == MAX_CANONICAL_RESERVE_CHOICES {
                        CanonicalResourceError::ResourceLimit
                    } else {
                        CanonicalResourceError::Boundary
                    });
                }
                incomplete += 1;
                for choice in [ReserveResponse::Denied, ReserveResponse::Available] {
                    let mut child = responses.clone();
                    child.push(choice);
                    pending.push(child);
                }
            }
            Completion::Incomplete(Incomplete::Fuel | Incomplete::OutsideProfile) => {
                return Err(CanonicalResourceError::ResourceLimit);
            }
            completion => {
                return Err(CanonicalResourceError::Fault {
                    responses,
                    completion,
                });
            }
        }
        histories.push(CanonicalAllocationHistory {
            responses,
            observation,
        });
    }
    if complete == 0 || !ordinary_complete || complete != incomplete + 1 {
        return Err(CanonicalResourceError::NoCompleteOrdinaryCall);
    }
    Ok(VerifiedCanonicalResource {
        pure,
        histories,
        complete,
        incomplete,
        fuel_used,
    })
}

//! Backend-neutral classification of the original verified sequence module.
//! Selecting a route alone does not confer code generation or publication authority.
use rable_mir::owned_sequence::Exit;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Route {
    Ordinary,
    Mixed,
    UnsupportedOneKind,
}
pub(crate) fn classify(proof: &rable_logic::VerifiedSequenceModule) -> Result<Route, String> {
    if proof.module().functions.len() < 2 {
        return Err("composed mutation classification requires multiple functions".into());
    }
    let mut pop = false;
    let mut replace = false;
    for block in proof.module().functions.iter().flat_map(|f| &f.blocks) {
        match block.exit {
            Exit::TryPop { .. } => pop = true,
            Exit::TryReplace { .. } => replace = true,
            _ => (),
        }
    }
    Ok(match (pop, replace) {
        (false, false) => Route::Ordinary,
        (true, true) => Route::Mixed,
        _ => Route::UnsupportedOneKind,
    })
}
/// Classify a multi-function typed sequence without preparing a competing
/// profile. True selects the model-only composed mixed mutation gate; false
/// selects the existing nonmutating composed route. Unsupported mutation
/// graphs fail closed, never retry another profile.
pub fn composed_mixed_mutation_profile(
    verified: &rable_logic::VerifiedSequenceModule,
) -> Result<bool, String> {
    match classify(verified)?{
        Route::Ordinary=>Ok(false),
        Route::Mixed=>Ok(true),
        Route::UnsupportedOneKind=>Err("multi-function typed mutation requires both stored operation kinds; one-kind composed mutation is unsupported".into()),
    }
}

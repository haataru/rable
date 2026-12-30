//! Backend-neutral classification of the original one-function typed sequence proof.
//! Classification alone conveys no code generation or publication authority.
use rable_logic::{TypedMutationProfile as Profile, VerifiedSequenceModule};
use rable_mir::owned_sequence::Exit;

type R<T> = Result<T, String>;

/// All stored blocks participate, including dormant sites. Never select by
/// proof result, try one graph after another, or fall back to another profile.
pub fn typed_mutation_profile(verified: &VerifiedSequenceModule) -> R<Option<Profile>> {
    if verified.module().functions.len() != 1 {
        return Err("typed mutation classification requires exactly one stored function".into());
    }
    let mut pop = false;
    let mut replace = false;
    for function in &verified.module().functions {
        for block in &function.blocks {
            match &block.exit {
                Exit::TryPop { .. } => pop = true,
                Exit::TryReplace { .. } => replace = true,
                _ => (),
            }
        }
    }
    match (pop, replace) {
        (true, false) => Ok(Some(Profile::Pop)),
        (false, true) => Ok(Some(Profile::Replace)),
        (true, true) => Ok(Some(Profile::Mixed)),
        (false, false) => Ok(None),
    }
}

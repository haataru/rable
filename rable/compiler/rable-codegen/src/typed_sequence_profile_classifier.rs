//! Backend-neutral classification of the original verified typed sequence.
//! No graph preparation, runtime, native admission or publication.
use crate::{composed_mutation_profile, typed_mutation_profile};
use rable_logic::{TypedMutationProfile, VerifiedSequenceModule};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OwnO0OriginalTypedSequenceRoute {
    SingleOrdinary,
    SinglePop,
    SingleReplace,
    SingleMixed,
    ComposedOrdinary,
    ComposedMixed,
}

type Route = OwnO0OriginalTypedSequenceRoute;

/// Select exactly one original route from the authenticated stored module.
/// Selection alone is not admission; one-kind composed mutation keeps the
/// original rejection before any graph, object or runtime preparation.
pub fn classify_experimental_own_original_typed_sequence(
    proof: &VerifiedSequenceModule,
) -> Result<Route, String> {
    match proof.module().functions.len() {
        1 => Ok(
            match typed_mutation_profile::typed_mutation_profile(proof)? {
                None => Route::SingleOrdinary,
                Some(TypedMutationProfile::Pop) => Route::SinglePop,
                Some(TypedMutationProfile::Replace) => Route::SingleReplace,
                Some(TypedMutationProfile::Mixed) => Route::SingleMixed,
            },
        ),
        2.. => {
            if composed_mutation_profile::composed_mixed_mutation_profile(proof)? {
                Ok(Route::ComposedMixed)
            } else {
                Ok(Route::ComposedOrdinary)
            }
        }
        // The original non-single dispatch falls into ordinary layout
        // preparation; do not claim a composed route or admit a zero frame.
        _ => Err("typed-sequence source requires a stored function".into()),
    }
}

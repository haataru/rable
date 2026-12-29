//! Shared exact typed-mutation observer mappings and fixed runtime object.
//! Neither mapping nor runtime preparation selects a code generator or
//! confers publication, linked-model, or execution authority.
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-typed-mutation-model"
))]
use crate::{buffer_link, native_link::run};
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-typed-mutation-model"
))]
use rable_logic::TypedMutationProfile as Profile;
use rable_logic::{
    TypedMutationCallGuard as Guard, TypedMutationExitKind as Kind,
    TypedMutationExitOperation as Operation, TypedMutationMachineSite as Site,
    TypedMutationMarkerOutcome as Outcome, TypedMutationPrimitive as P,
};
use rable_semantics::{self as model, TypedMutationExitSite};
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-typed-mutation-model"
))]
use std::{collections::BTreeSet, fs, process::Command};

// Private closed ABI only: legacy byte table remains unchanged.
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-typed-mutation-model"
))]
pub(super) const PRIMITIVES: [(P, &str, usize); 9] = [
    (P::New, "rable_buffer_new", 1),
    (P::Cap, "rable_buffer_cap", 1),
    (P::Grow, "rable_buffer_grow", 2),
    (P::Push, "rable_buffer_push", 2),
    (P::Len, "rable_buffer_len", 1),
    (P::Read, "rable_buffer_read", 2),
    (P::Release, "rable_buffer_release", 1),
    (P::Write, "rable_buffer_write", 3),
    (P::TruncateTail, "rable_buffer_truncate_tail", 3),
];

pub(super) fn model_site(site: Site) -> model::TypedMutationSite {
    match site {
        Site::Instruction { block, op } => model::TypedMutationSite::Instruction { block, op },
        Site::Return { block } => model::TypedMutationSite::Return { block },
        Site::Exit { block, kind } => model::TypedMutationSite::Exit {
            block,
            kind: match kind {
                Kind::Pop => model::TypedMutationExitKind::Pop,
                Kind::Replace => model::TypedMutationExitKind::Replace,
            },
        },
    }
}
pub(super) fn model_primitive(p: P) -> model::TypedMutationPrimitive {
    use model::TypedMutationPrimitive as M;
    match p {
        P::New => M::New,
        P::Cap => M::Cap,
        P::Grow => M::Grow,
        P::Push => M::Push,
        P::Len => M::Len,
        P::Read => M::Read,
        P::Release => M::Release,
        P::Write => M::Write,
        P::TruncateTail => M::TruncateTail,
    }
}
pub(super) fn model_guard(g: Guard) -> model::TypedMutationCallGuard {
    use model::TypedMutationCallGuard as M;
    match g {
        Guard::Always => M::Always,
        Guard::GrowNeeded => M::GrowNeeded,
        Guard::PushFits => M::PushFits,
        Guard::Some => M::Some,
    }
}
pub(super) fn model_outcome(o: Outcome) -> model::TypedMutationMarkerOutcome {
    use model::TypedMutationMarkerOutcome as M;
    match o {
        Outcome::Ordinary => M::Ordinary,
        Outcome::Some => M::Some,
        Outcome::None => M::None,
    }
}
pub(super) fn exit_descriptor(e: rable_logic::TypedMutationExitSite) -> TypedMutationExitSite {
    TypedMutationExitSite {
        block: e.block,
        owner: e.owner,
        dest: e.dest,
        shape: e.shape,
        stride: e.stride,
        some_block: e.some_block,
        none_block: e.none_block,
        operation: match e.operation {
            Operation::Pop => model::TypedMutationExitOperation::Pop,
            Operation::Replace { index, range } => {
                model::TypedMutationExitOperation::Replace { index, range }
            }
        },
    }
}

// Only this separate mutation gate may request the exact tail runtime.
// The legacy byte runtime link path and its imports are unchanged.
#[cfg(any(
    test,
    feature = "legacy-cranelift",
    feature = "own-o0-typed-mutation-model"
))]
pub(super) fn compile_mutation_runtime(profile: Profile) -> Result<Vec<u8>, String> {
    if profile == Profile::Replace {
        return buffer_link::compile_buffer_runtime(false, false);
    }
    let directory = tempfile::tempdir().map_err(|e| e.to_string())?;
    fs::write(
        directory.path().join("runtime.rs"),
        include_str!("../../rable-runtime/native/linux-buffer.rs"),
    )
    .map_err(|e| e.to_string())?;
    run(Command::new("rustc").current_dir(directory.path()).args([
        "--edition",
        "2024",
        "--target",
        "x86_64-unknown-linux-gnu",
        "--crate-type",
        "lib",
        "--emit=obj",
        "-C",
        "opt-level=2",
        "-C",
        "panic=abort",
        "-C",
        "relocation-model=static",
        "-D",
        "warnings",
        "--cfg",
        "rable_buffer_typed_tail",
        "runtime.rs",
        "-o",
        "runtime.o",
    ]))?;
    let bytes = fs::read(directory.path().join("runtime.o")).map_err(|e| e.to_string())?;
    buffer_link::validate_object(
        &bytes,
        &BTreeSet::new(),
        &PRIMITIVES.iter().map(|(_, name, _)| *name).collect(),
    )?;
    Ok(bytes)
}

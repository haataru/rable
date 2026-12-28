//! One exact fixed canonical resource-to-ordinary link with both text
//! producers from own O0. The unchanged closed storage runtime and startup
//! are retained through the existing private link pipeline. No process launch.
use super::*;
use crate::o0::{
    mixed_companion_reloc as companion, mixed_own_validate::compare_all_fixed_histories,
    mixed_resource_reloc as caller,
};

#[test]
fn actual_own_o0_resource_and_ordinary_all_three_original_histories_no_launch() {
    let source = rable_mir::canonical_program::lower_source(MIXED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&source).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let role_plan = lower_canonical(&source).unwrap();
    let site = fixed_pure_site(role_plan.frame(role_plan.entry()).unwrap())
        .unwrap()
        .site;
    let companion = companion::Candidate::build(&pure, site).unwrap();
    let caller = caller::Candidate::build(&proof, &companion).unwrap();
    let runtime = buffer_link::compile_buffer_runtime(false, false).unwrap();
    caller.validate_fixed_runtime(&runtime).unwrap();
    let directory = tempfile::tempdir().unwrap();
    let output = directory.path().join("model-only-own-o0-canonical-mixed");
    link_parts_inner(
        caller.object(),
        Some(&runtime),
        None,
        Some(companion.object()),
        &output,
    )
    .unwrap();
    let (original, bytes) = graph::retain_graph_image(directory, &output).unwrap();
    let check = || {
        original.check(&bytes)?;
        caller.bind_linked_image(&proof, &companion, &bytes)?;
        original.check(&bytes)
    };
    check().unwrap();
    let results = compare_all_fixed_histories(&proof, &companion, &bytes, caller.plan()).unwrap();
    check().unwrap();
    let mut exits = BTreeSet::new();
    let mut missing = 0;
    let mut ordinary = 0;
    for result in &results {
        match result {
            CanonicalMixedResourceRun::Complete(actual) => {
                exits.insert(actual.resource.elf.exit_arg);
                assert_eq!(actual.resource.retired, [1]);
                assert_eq!(actual.resource.allocations_consumed, 1);
                if let Some(pure) = &actual.pure {
                    ordinary += 1;
                    assert_eq!(
                        (pure.caller, pure.callee_global, pure.status, pure.result),
                        (1, 2, 0, 73)
                    );
                    assert_eq!(pure.arguments, [1]);
                    assert_eq!(pure.before, pure.after);
                    assert_eq!(pure.owners_before, pure.owners_after);
                    assert_eq!(
                        pure.nested
                            .iter()
                            .map(|n| (n.global, n.mir_index, n.caller_mir, n.result))
                            .collect::<Vec<_>>(),
                        [(0, 0, Some(1), 73), (2, 1, None, 73)]
                    );
                }
            }
            CanonicalMixedResourceRun::MissingResponse(actual) => {
                missing += 1;
                assert!(actual.pure.is_none());
                assert_eq!(actual.allocations_consumed, 0);
                assert_eq!(actual.site, caller.plan().reserves[0]);
            }
        }
    }
    assert_eq!((results.len(), missing, ordinary), (3, 1, 1));
    assert_eq!(exits, [0, 73].into());
    // Tamper memory copies only; never modify the original or run any image.
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes).unwrap();
    let offset = |name: &str| {
        let symbol = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
        let section = file
            .section_by_index(symbol.section_index().unwrap())
            .unwrap();
        let (start, _) = section.file_range().unwrap();
        usize::try_from(start + symbol.address() - section.address()).unwrap()
    };
    for at in [
        offset("rable_main"),
        offset("rable_main") + caller.plan().pure.offset as usize + 1,
        offset("rable_fn_0"),
        offset("rable_entry_scalar"),
    ] {
        let mut bad = bytes.clone();
        bad[at] ^= 1;
        assert!(caller.bind_linked_image(&proof, &companion, &bad).is_err());
    }
    check().unwrap();
    eprintln!(
        "own O0 original resource+ordinary ELF {} bytes: {} exact histories (2 complete, 1 prefix), exits {:?}, one nested score/rate call, same retained original; no Linux launch",
        bytes.len(),
        results.len(),
        exits
    );
}

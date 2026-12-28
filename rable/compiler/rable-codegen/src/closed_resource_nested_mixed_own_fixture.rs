//! Exact fixed nested canonical mixed own O0 link and model acceptance.
//! All three resource frames and both ordinary selected roots use own O0.
//! The existing compiler-owned runtime/start, object link and independent
//! nested observer remain unchanged. No generated process can be launched.
use super::*;
use crate::o0::{nested_companion_union as companion, nested_resource_actual as caller};
use std::os::unix::fs::PermissionsExt;

#[test]
fn actual_own_o0_nested_resource_two_roots_all_seven_original_histories_no_launch() {
    use ReserveResponse::{Available as A, Denied as D};
    let source = rable_mir::canonical_program::lower_source(NESTED_SOURCE).unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&source).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let roles = lower_canonical(proof.graph()).unwrap();
    check_fixed_nested_proof(&proof, &roles).unwrap();
    let companion = companion::Candidate::build(&proof).unwrap();
    let caller = caller::Candidate::build(&proof, &companion).unwrap();
    let runtime = buffer_link::compile_buffer_runtime(false, false).unwrap();
    caller.validate_fixed_runtime(&runtime).unwrap();
    let directory = tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir()
        .unwrap();
    let output = directory.path().join("model-only-own-o0-nested-mixed");
    assert!(!output.exists());
    link_parts_inner(
        caller.object(),
        Some(&runtime),
        None,
        Some(companion.object()),
        &output,
    )
    .unwrap();
    let (original, bytes) = graph::retain_graph_image(directory, &output).unwrap();
    let check = || -> Result<(), String> {
        original.check(&bytes)?;
        caller.bind_linked_image(&proof, &companion, &bytes)?;
        bind_nested_companion(companion.object(), &bytes, caller.plan())?;
        original.check(&bytes)
    };
    check().unwrap();
    let mut exits = BTreeSet::new();
    let (mut complete, mut prefix, mut pure_calls, mut returns) = (0, 0, 0, 0);
    for history in proof.histories() {
        check().unwrap();
        let choices = history
            .responses()
            .iter()
            .map(|r| match r {
                A => ResourceFixtureAllocation::Available,
                D => ResourceFixtureAllocation::Denied,
            })
            .collect::<Vec<_>>();
        let actual = rable_semantics::model_closed_canonical_nested_resource_elf_checked(
            &bytes,
            FUEL,
            caller.plan(),
            &choices,
        )
        .unwrap_or_else(|e| panic!("own nested exact history {:?}: {e}", history.responses()));
        check().unwrap();
        graph::compare_canonical_nested_history(&proof, caller.plan(), history, &actual).unwrap();
        match (history.responses(), actual) {
            ([D] | [A, D], CanonicalNestedResourceRun::Complete(actual)) => {
                complete += 1;
                exits.insert(actual.resource.elf.exit_arg);
                assert_eq!(
                    (actual.resource.elf.exit_arg, actual.resource.elf.exit),
                    (0, 0)
                );
                assert!(actual.pure.is_empty() && actual.returns.is_empty());
            }
            ([A, A, A] | [A, A, D], CanonicalNestedResourceRun::Complete(actual)) => {
                complete += 1;
                exits.insert(actual.resource.elf.exit_arg);
                pure_calls += actual.pure.len();
                returns += actual.returns.len();
                assert_eq!(
                    (actual.resource.elf.exit_arg, actual.resource.elf.exit),
                    (73, 73)
                );
                assert_eq!(actual.returns.len(), 2);
                assert_eq!(
                    actual
                        .pure
                        .iter()
                        .map(|p| (
                            p.call.caller,
                            p.call.callee_global,
                            p.call.arguments.clone(),
                            p.call.result
                        ))
                        .collect::<Vec<_>>(),
                    [
                        (1, 0, vec![1], 73),
                        (
                            1,
                            2,
                            vec![u64::from(history.responses()[2] == A)],
                            u64::from(history.responses()[2] == D)
                        ),
                        (4, 0, vec![1], 73)
                    ]
                );
                assert_eq!(actual.pure[0].roles_before, actual.pure[0].roles_after);
                assert_eq!(actual.pure[0].call.before, actual.pure[0].call.after);
                assert_eq!(actual.pure[0].call.before.len(), 2);
            }
            ([] | [A], CanonicalNestedResourceRun::MissingResponse(actual)) => {
                prefix += 1;
                assert_eq!(actual.target, 1);
                assert!(actual.pure.is_empty() && actual.returns.is_empty());
            }
            ([A, A], CanonicalNestedResourceRun::MissingResponse(actual)) => {
                prefix += 1;
                pure_calls += actual.pure.len();
                assert_eq!((actual.target, actual.function), (2, 1));
                assert_eq!(actual.pure.len(), 1);
                assert!(actual.returns.is_empty());
                assert_eq!(actual.pure[0].call.result, 73);
            }
            other => panic!("unexpected own nested model {other:?}"),
        }
    }
    assert_eq!((complete, prefix, pure_calls, returns), (4, 3, 7, 4));
    assert_eq!(exits, [0, 73].into());
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes).unwrap();
    let offset = |name: &str| {
        let symbol = file.symbols().find(|s| s.name() == Ok(name)).unwrap();
        let section = file
            .section_by_index(symbol.section_index().unwrap())
            .unwrap();
        let (start, _) = section.file_range().unwrap();
        usize::try_from(start + symbol.address() - section.address()).unwrap()
    };
    // In-memory mutations only. Never write or execute altered images.
    let mut offsets = vec![
        offset("rable_main"),
        offset("rable_resource_fn_1"),
        offset("rable_resource_fn_3"),
        offset("rable_fn_0"),
        offset("rable_fn_1"),
        offset("rable_entry_scalar_0"),
        offset("rable_entry_scalar_2"),
    ];
    for site in &caller.plan().pure {
        offsets.push(
            offset(&entry_symbol(4, usize::from(site.caller))) + site.site.offset as usize + 1,
        );
    }
    for site in &caller.plan().returns {
        offsets.push(offset(&entry_symbol(4, usize::from(site.caller))) + site.offset as usize + 1);
    }
    for at in offsets {
        let mut bad = bytes.clone();
        bad[at] ^= 1;
        assert!(caller.bind_linked_image(&proof, &companion, &bad).is_err());
    }
    check().unwrap();
    eprintln!(
        "own O0 original nested resource+two ordinary roots ELF {} bytes: {} exact histories (4 complete,3 prefix), exits {:?}, {} actual pure calls, {} resource returns, same retained original; no Linux launch",
        bytes.len(),
        complete + prefix,
        exits,
        pure_calls,
        returns
    );
}

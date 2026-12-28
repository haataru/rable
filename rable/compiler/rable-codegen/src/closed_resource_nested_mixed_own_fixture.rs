//! Exact fixed nested canonical mixed own O0 link and model acceptance.
//! All three resource frames and both ordinary selected roots use own O0.
//! The existing compiler-owned runtime/start, object link and independent
//! nested observer remain unchanged. Only the separately ignored fixed normal
//! test can launch the retained original, after all seven model histories.
use super::*;
use crate::o0::{
    nested_companion_union as companion, nested_own_validate::audit_nested_companions,
    nested_resource_actual as caller,
};
use std::{
    ffi::OsStr,
    os::unix::fs::{MetadataExt, PermissionsExt},
};

const FIXED_OPT_IN_KEY: &str = "RABLE_OWN_O0_FIXED_NESTED_PHYSICAL";
const FIXED_OPT_IN_VALUE: &str = "normal-73-exact-original-seven-histories-once";
fn explicit_opt_in(value: Option<&OsStr>) -> bool {
    value == Some(OsStr::new(FIXED_OPT_IN_VALUE))
}

// A one-use marker, constructed only after full same-original model and
// independent companion guard audit. The existing bounded child runner
// accepts only the compiler-owned private held descriptor and bytes.
struct FixedReady<'a> {
    original: &'a graph::RetainedGraphImage,
    bytes: &'a [u8],
}
impl FixedReady<'_> {
    fn run(self) -> Result<u8, String> {
        self.original.check(self.bytes)?;
        self.original.change_mode(self.bytes, 0o400, 0o500)?;
        let observed = graph::run_fixed_own_o0_original(self.original, self.bytes);
        let restored = self.original.change_mode(self.bytes, 0o500, 0o400);
        restored?;
        self.original.check(self.bytes)?;
        observed
    }
}

#[test]
fn actual_own_o0_nested_resource_two_roots_all_seven_original_histories_no_launch() {
    fixed_acceptance(false);
}

#[test]
#[ignore = "requires separate explicit approval for one fixed original nested own O0 normal Linux process"]
fn own_o0_fixed_nested_mixed_original_linux_once() {
    assert!(
        explicit_opt_in(std::env::var_os(FIXED_OPT_IN_KEY).as_deref()),
        "fixed nested physical test requires its exact explicit opt-in"
    );
    fixed_acceptance(true);
}

#[test]
fn fixed_nested_physical_opt_in_rejects_missing_or_generic_values_without_launch() {
    for value in [
        None,
        Some(OsStr::new("")),
        Some(OsStr::new("1")),
        Some(OsStr::new("yes")),
        Some(OsStr::new("normal-73")),
    ] {
        assert!(!explicit_opt_in(value));
    }
    assert!(explicit_opt_in(Some(OsStr::new(FIXED_OPT_IN_VALUE))));
}

fn fixed_acceptance(physical: bool) {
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
    let directory_path = fs::canonicalize(directory.path()).unwrap();
    let held_directory = fs::File::open(&directory_path).unwrap();
    let baseline_directory = held_directory.metadata().unwrap();
    let output = directory_path.join("model-only-own-o0-nested-mixed");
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
    let baseline_image = fs::symlink_metadata(&output).unwrap();
    let check = || -> Result<(), String> {
        let io = |e: std::io::Error| e.to_string();
        let same_directory = |m: &fs::Metadata| {
            m.is_dir()
                && m.dev() == baseline_directory.dev()
                && m.ino() == baseline_directory.ino()
                && m.uid() == baseline_directory.uid()
                && m.gid() == baseline_directory.gid()
                && m.nlink() == baseline_directory.nlink()
                && m.mode() & 0o7777 == 0o700
        };
        let inventory = fs::read_dir(&directory_path)
            .map_err(io)?
            .map(|e| e.map(|e| e.file_name()))
            .collect::<Result<Vec<_>, _>>()
            .map_err(io)?;
        let named = fs::symlink_metadata(&output).map_err(io)?;
        if !same_directory(&held_directory.metadata().map_err(io)?)
            || !same_directory(&fs::symlink_metadata(&directory_path).map_err(io)?)
            || fs::canonicalize(&directory_path).map_err(io)? != directory_path
            || inventory.len() != 1
            || inventory[0]
                != output
                    .file_name()
                    .ok_or("own nested fixed original name absent")?
            || named.dev() != baseline_image.dev()
            || named.ino() != baseline_image.ino()
            || named.uid() != baseline_image.uid()
            || named.gid() != baseline_image.gid()
        {
            return Err(
                "own nested fixed original private directory/inode identity differs".into(),
            );
        }
        original.check(&bytes)?;
        caller.bind_linked_image(&proof, &companion, &bytes)?;
        bind_nested_companion(companion.object(), &bytes, caller.plan())?;
        audit_nested_companions(&proof, &companion, &bytes)?;
        original.check(&bytes)
    };
    check().unwrap();
    let mut exits = BTreeSet::new();
    let mut normal_available = 0;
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
                if history.responses() == [A, A, A] {
                    normal_available += 1;
                }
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
    assert_eq!(normal_available, 1);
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
    for name in [
        "rable_entry_scalar_0",
        "rable_entry_scalar_2",
        "rable_fn_0",
        "rable_fn_1",
    ] {
        let mut bad = bytes.clone();
        bad[offset(name)] ^= 1;
        assert!(audit_nested_companions(&proof, &companion, &bad).is_err());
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
    if physical {
        // No physical denial sweep, retries or alternate source/path. The
        // only physical expectation is the fixed normal all-available exit.
        check().unwrap();
        let ready = FixedReady {
            original: &original,
            bytes: &bytes,
        };
        let status = ready.run();
        check().unwrap();
        assert_eq!(status.unwrap(), 73);
        eprintln!(
            "own O0 fixed nested mixed original Linux normal exit 73; empty stdout/stderr, same inode and bytes restored to 0400"
        );
    }
}

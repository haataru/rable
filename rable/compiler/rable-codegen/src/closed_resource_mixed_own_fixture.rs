//! One exact fixed canonical resource-to-ordinary link with both text
//! producers from own O0. The unchanged closed storage runtime and startup
//! are retained through the existing private link pipeline. Default tests never
//! launch a generated image; the sole physical test is explicitly ignored.
use super::*;
use crate::o0::{
    mixed_companion_reloc as companion, mixed_own_validate::compare_all_fixed_histories,
    mixed_resource_reloc as caller,
};

use std::os::unix::fs::{MetadataExt, PermissionsExt};

// A one-use marker constructed only after the fixed source, every original
// allocation history, exact linked bytes, and independent guard audit pass.
struct FixedReady<'a> {
    original: &'a graph::RetainedGraphImage,
    bytes: &'a [u8],
}
impl FixedReady<'_> {
    fn run(self) -> Result<u8, String> {
        self.original.check(self.bytes)?;
        self.original.change_mode(self.bytes, 0o400, 0o500)?;
        let observed = graph::run_fixed_own_o0_original(self.original, self.bytes);
        let restore = self.original.change_mode(self.bytes, 0o500, 0o400);
        restore?;
        self.original.check(self.bytes)?;
        observed
    }
}

#[test]
fn actual_own_o0_resource_and_ordinary_all_three_original_histories_no_launch() {
    fixed_acceptance(false);
}

#[test]
#[ignore = "requires separate explicit approval for one fixed original own O0 mixed normal Linux process"]
fn own_o0_fixed_mixed_original_linux_once() {
    fixed_acceptance(true);
}

fn fixed_acceptance(physical: bool) {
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
    let directory = tempfile::Builder::new()
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir()
        .unwrap();
    let directory_path = fs::canonicalize(directory.path()).unwrap();
    let held_directory = fs::File::open(&directory_path).unwrap();
    let baseline_directory = held_directory.metadata().unwrap();
    let output = directory_path.join("model-only-own-o0-canonical-mixed");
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
    // The held directory and named original are kept through preflight and
    // (if separately approved) the one physical observation. The unchanged
    // graph runner also checks this directory and the retained descriptor.
    let check = || -> Result<(), String> {
        let io = |error: std::io::Error| error.to_string();
        let same_directory = |meta: &fs::Metadata| {
            meta.is_dir()
                && meta.dev() == baseline_directory.dev()
                && meta.ino() == baseline_directory.ino()
                && meta.uid() == baseline_directory.uid()
                && meta.gid() == baseline_directory.gid()
                && meta.nlink() == baseline_directory.nlink()
                && meta.permissions().mode() & 0o7777 == 0o700
        };
        let inventory = fs::read_dir(&directory_path)
            .map_err(io)?
            .map(|entry| entry.map(|e| e.file_name()))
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
                    .ok_or("fixed mixed original name absent")?
            || named.dev() != baseline_image.dev()
            || named.ino() != baseline_image.ino()
            || named.uid() != baseline_image.uid()
            || named.gid() != baseline_image.gid()
        {
            return Err("fixed own O0 mixed directory or original inode identity differs".into());
        }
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
    for (history, result) in proof.histories().iter().zip(&results) {
        match (history.responses(), result) {
            (
                [ReserveResponse::Available] | [ReserveResponse::Denied],
                CanonicalMixedResourceRun::Complete(actual),
            ) => {
                exits.insert(actual.resource.elf.exit_arg);
                assert_eq!(actual.resource.retired, [1]);
                assert_eq!(actual.resource.allocations_consumed, 1);
                assert_eq!(actual.resource.unused_allocations, 0);
                if let Some(pure) = &actual.pure {
                    assert_eq!(history.responses(), [ReserveResponse::Available]);
                    assert_eq!(
                        (actual.resource.elf.exit_arg, actual.resource.elf.exit),
                        (73, 73)
                    );
                    ordinary += 1;
                    assert_eq!(
                        (pure.caller, pure.callee_global, pure.status, pure.result),
                        (1, 2, 0, 73)
                    );
                    assert_eq!(pure.arguments, [1]);
                    assert_eq!(
                        pure.before,
                        [rable_semantics::ResourceFixtureSnapshot {
                            id: 1,
                            capacity: 1,
                            bytes: vec![42]
                        }]
                    );
                    assert_eq!(pure.before, pure.after);
                    assert_eq!(pure.owners_before, [(caller.plan().reserves[0].owner, 1)]);
                    assert_eq!(pure.owners_before, pure.owners_after);
                    assert_eq!(
                        pure.nested
                            .iter()
                            .map(|n| (n.global, n.mir_index, n.caller_mir, n.result))
                            .collect::<Vec<_>>(),
                        [(0, 0, Some(1), 73), (2, 1, None, 73)]
                    );
                } else {
                    assert_eq!(history.responses(), [ReserveResponse::Denied]);
                    assert_eq!(
                        (actual.resource.elf.exit_arg, actual.resource.elf.exit),
                        (0, 0)
                    );
                }
            }
            ([], CanonicalMixedResourceRun::MissingResponse(actual)) => {
                missing += 1;
                assert!(actual.pure.is_none());
                assert_eq!(actual.allocations_consumed, 0);
                assert_eq!(actual.site, caller.plan().reserves[0]);
                assert_eq!((actual.owner, actual.target), (1, 1));
                assert!(actual.retired.is_empty());
                assert_eq!(
                    actual.state,
                    [rable_semantics::ResourceFixtureSnapshot {
                        id: 1,
                        capacity: 0,
                        bytes: vec![]
                    }]
                );
                assert_eq!(actual.owners, [(actual.site.owner, 1)]);
            }
            unexpected => panic!("unexpected exact mixed history {unexpected:?}"),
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
    if physical {
        // Never inject allocator failures into Linux. The full model remains
        // the authority for denial and prefix behavior, not this normal run.
        check().unwrap();
        let ready = FixedReady {
            original: &original,
            bytes: &bytes,
        };
        let status = ready.run();
        check().unwrap();
        assert_eq!(status.unwrap(), 73);
        eprintln!(
            "own O0 fixed mixed original Linux normal exit 73; empty stdout/stderr, same inode and bytes restored to 0400"
        );
    }
}

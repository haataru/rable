use std::process::{Command, Output};

fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn build_help_describes_the_output_without_opening_any_input() {
    let dir = tempfile::tempdir().unwrap();
    // A real file with this name makes the test sensitive to accidentally
    // dispatching the compiler rather than returning help.
    std::fs::write(dir.path().join("--help"), "@").unwrap();
    let expected = "Usage: rable build FILE.rb [--profile resource|typed-sequence|text|file-prefix|file-fold|file-report|scoped-loan|heap-map|heap-set] [-o OUTPUT]\n\nWrite a verified Linux x86-64 ELF (default: FILE without .rb). Explicit profiles require -o OUTPUT: resource admits bounded standalone byte-owner graphs with exact finite model validation, without executing the generated ELF during compilation; typed-sequence admits bounded standalone Vector Copy-element graphs, including one-frame Pop or Replace, one-frame or composed mixed Pop/Replace (model-only publication), and closed fresh-owner and Take/return helpers; text admits bounded closed String/Vec<u8>/Vec<u16> graphs with bool/u8/u16/u64 Copy roles and checked distinct-owner String append, validated by complete finite decoded histories without executing the artifact during compilation; file-prefix admits a fixed input.txt read-only composition (0..16 bytes); file-fold admits verified pure init/step/finish over fixed input.txt (up to 4096 bytes); file-report adds a proved pure final formatter and up to 16 stdout bytes. Both use proof and sampled model only, no generated process or runtime input access during compilation. scoped-loan admits bounded direct shared/exclusive Vec loans to Unit helpers (uniform arity one or two, distinct lenders) with exact finite model validation, without executing the generated ELF during build. heap-map admits bounded one-frame legacy u64/u64 Copy maps with capacities 0/2/4/8/16/32/64/128/256/512/1024/2048/4096 (minimum tier selected from literal reserve sites); through 256 slots up to 64 operations and three positive reserve sites, above 256 slots a sparse profile up to 16 operations and two positive reserve sites. The distinct typed bool/u8/i16/u64 Copy maps admit capacities 0/2/4/8, up to 64 operations and three positive reserve sites, and byte-domain u64 status/u8 payload or literal return. Both dialects have up to two live owners, explicit move/drop and exact finite modeled allocation histories, without executing the generated ELF during compilation. heap-set admits bounded standalone HashSet of exact bool/u8/i16/u64 keys, capacities 0/2/4/8, at most 64 operations, two live owners and three positive reserve sites, distinct read-only duplicate insertion and Bool or byte-domain u64 return, exact finite model validation without executing the generated ELF during compilation. All require proof and profile-specific validation. Never overwrites an existing output.\n";
    #[cfg(all(
        feature = "own-o0-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nExperimental ordinary build: rable build FILE.rb --backend own-o0 --o0-route ROUTE [-o OUTPUT]\nRoutes: closed-scalar, closed-width, closed-scalar-direct, wide-direct, ranked-scalar-loop, fixed-copy, dynamic-copy, nominal-sum-copy, fixed-shared-array. Explicit selection only; no profiles, retry, fallback, run or validate.\n"
    );
    #[cfg(all(
        feature = "own-o0-typed-mutation-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nWith own-o0-typed-mutation-experimental: typed-mutation (bounded composed mixed typed Vec Pop/Replace, model-only, no execution or fallback).\n"
    );
    #[cfg(all(
        feature = "own-o0-typed-sequence-profile-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nOriginal typed-sequence profile: rable build FILE.rb --backend own-o0 --profile typed-sequence -o OUTPUT (only original one-frame mixed Pop/Replace, model-only mode 0500 in an existing owned private 0700 directory; no --o0-route, generated process, native readiness or fallback).\n"
    );
    #[cfg(all(
        feature = "own-o0-resource-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nWith own-o0-resource-experimental: byte-resource (bounded closed Vec<u8> resource graph, finite model-only publication; own output mode 0755 subject to umask, not legacy mode parity; no native readiness, execution or fallback).\nOriginal resource profile: rable build FILE.rb --backend own-o0 --profile resource -o OUTPUT (same bounded resource proof and model-only report, exact mode 0500; no --o0-route, no fallback).\n"
    );
    #[cfg(all(
        feature = "own-o0-typed-map-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nWith own-o0-typed-map-experimental: typed-map8 (source-classified typed bool/u8/i16/u64 Copy keys/values, capacities 0/2/4/8 and bounded status/byte return; finite model-only publication, own output mode 0755 subject to umask, not legacy mode parity; no native readiness, execution or fallback).\n"
    );
    #[cfg(all(
        feature = "own-o0-heap-map-profile-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nOriginal heap-map profile: rable build FILE.rb --backend own-o0 --profile heap-map -o OUTPUT (same classified typed Map8 or bounded legacy 8/16/64/256/sparse4096, exact model-only report and mode 0500; no --o0-route, no fallback).\n"
    );
    #[cfg(all(
        feature = "own-o0-typed-text-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nWith own-o0-typed-text-experimental: typed-text (bounded String conversion/move/UTF8, not Append or full legacy text parity; finite model-only publication, own output mode 0755 subject to umask; no native readiness, execution or fallback).\n"
    );
    #[cfg(all(
        feature = "own-o0-text-profile-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nOriginal text profile: rable build FILE.rb --backend own-o0 --profile text -o OUTPUT (bounded conversion or Append, exact model-only report and mode 0500; no --o0-route, no fallback).\n"
    );
    #[cfg(all(
        feature = "own-o0-scoped-profile-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nOriginal scoped-loan profile: rable build FILE.rb --backend own-o0 --profile scoped-loan -o OUTPUT (same homogeneous direct one/two-loan Unit-helper proof, exact model-only report and mode 0500; no --o0-route, no generated execution or fallback).\n"
    );
    #[cfg(all(
        feature = "own-o0-typed-set-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nWith own-o0-typed-set-experimental: typed-set8 (original distinct Set proof, bool/u8/i16/u64 Copy keys, capacities 0/2/4/8 and bounded status/byte return; duplicate insertion is read-only; finite model-only publication, own output mode 0755 subject to umask, not legacy mode parity; no native readiness, execution or fallback).\nOriginal heap-set profile: rable build FILE.rb --backend own-o0 --profile heap-set -o OUTPUT (same distinct Set proof and model-only report, exact mode 0500; no --o0-route, no fallback).\n"
    );
    #[cfg(all(
        feature = "own-o0-original-byte-build-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nWith own-o0-original-byte-build-experimental: original-byte-buffer (original closed allocation/stdio proof; finite model-only Build, allocation extent 64 bytes, up to 4 allocation choices, 256 source steps and 1024 histories; -o OUTPUT or default leaf in an existing canonical caller-owned private 0700 directory, exact mode 0500; no full legacy parity, native readiness, generated execution or fallback).\n"
    );
    #[cfg(all(
        feature = "own-o0-nominal-build-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nRestricted nominal Build: rable build FILE.rb --backend own-o0 --o0-route nominal-build -o OUTPUT\nSingle source and output leaves in one existing canonical private 0700 directory; six verified nominal pure/Copy-local register/stack routes, integer/Bool entry only, mode 0500. Build only; no generated process, fallback, run or validate.\n"
    );
    #[cfg(all(
        feature = "own-o0-nominal-mixed-build-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nRestricted mixed nominal Build: rable build FILE.rb --backend own-o0 --o0-route nominal-mixed-build -o OUTPUT\nSingle source and output leaves in one existing canonical private 0700 directory; admitted mixed nominal/Copy register/stack routes, integer/Bool entry only, mode 0500. Build only; no generated process, fallback, run or validate.\n"
    );
    #[cfg(all(
        feature = "own-o0-original-file-build-experimental",
        target_os = "linux",
        target_arch = "x86_64"
    ))]
    let expected = format!(
        "{expected}\nWith own-o0-original-file-build-experimental: original-file-buffer (original closed single-read File proof; raw/path-valid/standalone UTF-8 only; finite model-only Build, linked allocation extent at most 64 bytes, up to 4 allocation choices, 256 source steps and 1024 histories, one abstract basename; 1 MiB is an abstract threshold allowance only, not a larger linked extent; -o OUTPUT or default leaf in an existing canonical caller-owned private 0700 directory, exact mode 0500; no full legacy parity, native readiness, generated execution or fallback).\n"
    );
    // A native-disabled CLI advertises that boundary explicitly. Keep the
    // exact help bytes in both feature configurations, rather than dropping
    // the notice or allowing arbitrary extra text.
    #[cfg(not(feature = "legacy-cranelift"))]
    let expected = format!(
        "{expected}\nThis CLI was built without legacy-cranelift. Legacy native build/run/validate,\nobject and native proof-artifact publication routes are disabled; verification\nand interpretation remain available. No automatic backend replacement.\n"
    );
    for args in [["build", "--help"], ["build", "-h"], ["help", "build"]] {
        let out = Command::new(env!("CARGO_BIN_EXE_rable"))
            .current_dir(dir.path())
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(0));
        assert_eq!(out.stdout, expected.as_bytes());
        assert!(out.stderr.is_empty());
    }
    assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
}

#[test]
fn all_commands_in_the_overview_offer_focused_help() {
    let all = cli(&["--help"]);
    assert_eq!(all.status.code(), Some(0));
    let overview = String::from_utf8(all.stdout).unwrap();
    let mut topics = Vec::new();
    for line in overview.lines().filter_map(|s| s.strip_prefix("  rable ")) {
        let (command, _) = line.split_once(' ').unwrap();
        let topic = cli(&["help", command]);
        assert_eq!(topic.status.code(), Some(0), "{command}");
        assert!(topic.stderr.is_empty());
        let body = String::from_utf8(topic.stdout).unwrap();
        assert!(body.starts_with(&format!("Usage: rable {line}\n\n")));
        topics.push(command);
    }
    for required in ["verify", "build", "run", "validate", "verify-sequence"] {
        assert!(topics.contains(&required));
    }
}

#[test]
fn unknown_topic_is_a_usage_error_and_trailing_tokens_are_not_ignored() {
    for args in [["help", "buidl"], ["buidl", "--help"]] {
        let out = cli(&args);
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
        assert_eq!(
            out.stderr,
            b"Unknown command 'buidl'. Use 'rable --help' to list commands.\n"
        );
    }
    for args in [["build", "--help", "input.rb"], ["help", "build", "extra"]] {
        let out = cli(&args);
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
}

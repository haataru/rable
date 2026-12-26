use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn example(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name)
}
fn errors(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}
#[test]
fn help_and_malformed_invocations() {
    assert!(rable().arg("--help").output().unwrap().status.success());
    assert_eq!(
        rable()
            .args(["verify", "f.rb", "unexpected"])
            .output()
            .unwrap()
            .status
            .code(),
        Some(2)
    );
    assert_eq!(rable().arg("run").output().unwrap().status.code(), Some(2));
}
#[test]
fn source_error_reports_file_and_position() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bad.rb");
    fs::write(&path, "// explanatory line\n@").unwrap();
    let o = rable().arg("verify").arg(path).output().unwrap();
    assert!(!o.status.success());
    assert!(errors(&o).contains("bad.rb:2:1: syntax"), "{}", errors(&o));
}
#[test]
fn accepts_positive_contract_and_rejects_counterexample() {
    let good = rable()
        .arg("verify")
        .arg(example("answer.rb"))
        .output()
        .unwrap();
    assert!(good.status.success(), "{}", errors(&good));
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("forbidden");
    let bad = rable()
        .arg("build")
        .arg(example("negative/off_by_one.rb"))
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(!bad.status.success());
    assert!(!exe.exists());
    assert!(errors(&bad).contains("refuted"), "{}", errors(&bad));
    assert!(errors(&bad).contains("x=1"), "{}", errors(&bad));
}
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn produces_real_elf_and_compares_native_result() {
    let dir = tempfile::tempdir().unwrap();
    let exe = dir.path().join("answer");
    let build = || {
        rable()
            .arg("build")
            .arg(example("answer.rb"))
            .arg("-o")
            .arg(&exe)
            .output()
            .unwrap()
    };
    let o = build();
    assert!(o.status.success(), "{}", errors(&o));
    assert_eq!(&fs::read(&exe).unwrap()[..4], b"\x7fELF");
    assert_eq!(Command::new(&exe).status().unwrap().code(), Some(42));
    // Building never clobbers a previous file at the requested destination.
    fs::write(&exe, b"keep me").unwrap();
    assert!(!build().status.success());
    assert_eq!(fs::read(&exe).unwrap(), b"keep me");
    let run = rable()
        .arg("run")
        .arg(example("answer.rb"))
        .output()
        .unwrap();
    assert_eq!(run.status.code(), Some(42), "{}", errors(&run));
    assert!(errors(&run).contains("MIR and native exit agree: 42"));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn positive_examples_match_both_models_and_real_linux() {
    for (name, expected) in [
        ("answer.rb", 42),
        ("local_loan.rb", 7),
        ("bounded_at.rb", 7),
        ("binary_search.rb", 3),
        ("countdown.rb", 0),
        ("read_packet.rb", 12),
        ("array_calls.rb", 11),
    ] {
        let o = rable().arg("validate").arg(example(name)).output().unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains("decoded ELF model"));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn unknown_obligation_and_false_entry_precondition_are_not_executable() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("not-generated");
    let o = rable()
        .arg("build")
        .arg(example("negative/nondecreasing.rb"))
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(!o.status.success());
    assert!(!out.exists());
    assert!(
        errors(&o).contains("unknown") || errors(&o).contains("refuted"),
        "{}",
        errors(&o)
    );
    let src = dir.path().join("false.rb");
    fs::write(
        &src,
        "fn main() -> i64 requires { false } ensures { true } { return 0; }",
    )
    .unwrap();
    let o = rable()
        .arg("build")
        .arg(src)
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(!o.status.success());
    assert!(!out.exists());
}

#[test]
fn lower_bound_contract_requires_sorted_input() {
    let src = fs::read_to_string(example("binary_search.rb")).unwrap();
    let without_sort = src
        .lines()
        .filter(|l| !l.trim_start().starts_with("requires { table[0]"))
        .collect::<Vec<_>>()
        .join("\n");
    assert_ne!(src.trim_end(), without_sort);
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("unsorted.rb");
    fs::write(&path, without_sort).unwrap();
    let o = rable().arg("verify").arg(path).output().unwrap();
    assert!(!o.status.success(), "unsorted lower_bound was admitted");
}

#[test]
fn rejects_aliasing_and_invalid_index() {
    for (name, reason) in [
        ("overlapping_loans.rb", "loan"),
        ("out_of_bounds.rb", "refuted"),
    ] {
        let o = rable()
            .arg("verify")
            .arg(example(&format!("negative/{name}")))
            .output()
            .unwrap();
        assert!(!o.status.success());
        assert!(errors(&o).contains(reason), "{name}: {}", errors(&o));
    }
}

#[test]
fn json_reports_machine_readable_proof_status_and_counterexample() {
    fn verify(name: &str) -> Output {
        rable()
            .arg("verify")
            .arg(example(name))
            .arg("--json")
            .output()
            .unwrap()
    }
    let good = verify("answer.rb");
    assert!(good.status.success());
    assert!(good.stderr.is_empty());
    let json = String::from_utf8(good.stdout).unwrap();
    assert!(json.contains("\"schema_version\":1"));
    assert!(json.contains("\"status\":\"verified\",\"admitted\":true"));
    assert!(json.contains("\"function\":\"main\""));
    let bad = verify("negative/off_by_one.rb");
    assert_eq!(bad.status.code(), Some(1));
    assert!(bad.stderr.is_empty());
    let repeated = verify("negative/off_by_one.rb");
    assert_eq!(bad.stdout, repeated.stdout);
    let json = String::from_utf8(bad.stdout).unwrap();
    assert!(json.contains("\"status\":\"refuted\",\"admitted\":false"));
    assert!(json.contains("\"counterexample\":[{\"name\":\"x\",\"value\":\"1\"}]"));
    let unknown = verify("negative/nondecreasing.rb");
    assert_eq!(unknown.status.code(), Some(1));
    let json = String::from_utf8(unknown.stdout).unwrap();
    assert!(json.contains("\"status\":\"unknown\",\"admitted\":false"));
}

#[test]
fn json_reports_syntax_error_location() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("bad.rb");
    fs::write(&path, "// explanatory line\n@").unwrap();
    let o = rable()
        .arg("verify")
        .arg(path)
        .arg("--json")
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(1));
    assert!(o.stderr.is_empty());
    let json = String::from_utf8(o.stdout).unwrap();
    assert!(json.contains("\"status\":\"error\",\"admitted\":false"));
    assert!(json.contains("\"stage\":\"syntax\""));
    assert!(json.contains("\"line\":2,\"column\":1"));
    assert!(json.contains("\"findings\":[]"));
}

#[test]
fn emits_actual_solver_queries_for_non_admitted_program_and_never_clobbers() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("vcs.json");
    let export = || {
        rable()
            .arg("verify")
            .arg("--json")
            .arg("--emit-vcs")
            .arg(&path)
            .arg(example("negative/off_by_one.rb"))
            .output()
            .unwrap()
    };
    let result = export();
    assert_eq!(result.status.code(), Some(1));
    assert!(result.stderr.is_empty(), "{}", errors(&result));
    let artifact = fs::read_to_string(&path).unwrap();
    assert!(artifact.contains("\"trace_complete\":true"));
    assert!(artifact.contains("\"solver_outcome\":\"sat\""));
    assert!(artifact.contains("(check-sat)"));
    assert!(artifact.contains("(get-value"));
    assert!(artifact.contains("prove:"));
    fs::write(&path, "keep existing output").unwrap();
    let second = export();
    assert_eq!(second.status.code(), Some(1));
    assert!(
        errors(&second).contains("cannot publish"),
        "{}",
        errors(&second)
    );
    assert_eq!(fs::read_to_string(path).unwrap(), "keep existing output");
}

#[test]
fn export_good_queries_is_reproducible_in_same_configuration() {
    let dir = tempfile::tempdir().unwrap();
    let export = |name: &str| {
        let path = dir.path().join(name);
        let result = rable()
            .arg("verify")
            .arg(example("answer.rb"))
            .arg("--emit-vcs")
            .arg(&path)
            .output()
            .unwrap();
        assert!(result.status.success(), "{}", errors(&result));
        fs::read_to_string(path).unwrap()
    };
    let first = export("first.json");
    let second = export("second.json");
    assert_eq!(first, second);
    assert!(first.contains("\"admitted\":true"));
    assert!(first.contains("\"solver_outcome\":\"unsat\""));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn verified_scalar_calls_match_models_and_linux() {
    for (name, expected) in [
        ("verified_calls.rb", 42),
        ("boolean_calls.rb", 0),
        ("loop_calls.rb", 10),
    ] {
        let o = rable().arg("validate").arg(example(name)).output().unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains("decoded ELF model"));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn cannot_build_bad_calls_or_unverified_callees() {
    for name in [
        "call_precondition.rb",
        "recursive_call.rb",
        "false_callee_contract.rb",
    ] {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("denied");
        let o = rable()
            .arg("build")
            .arg(example(&format!("negative/{name}")))
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(!o.status.success(), "{name}: invalid program compiled");
        assert!(!out.exists());
    }
}

#[test]
fn verification_must_prove_call_site_preconditions() {
    // The main fixture would pass, but there are legal pipeline inputs for
    // which increment's own requires is false once its caller is weakened.
    let src = fs::read_to_string(example("verified_calls.rb")).unwrap();
    let weakened = src.replace(
        "fn pipeline(x: i64) -> i64\n    requires { 0 <= x && x < 100 }",
        "fn pipeline(x: i64) -> i64\n    requires { 0 <= x && x <= 100 }",
    );
    assert_ne!(src, weakened);
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("weakened.rb");
    fs::write(&path, weakened).unwrap();
    let o = rable().arg("verify").arg(path).output().unwrap();
    assert!(!o.status.success(), "invalid scalar call was admitted");
}

#[test]
fn rejects_bad_array_calls_without_native_output() {
    for name in [
        "unsorted_call.rb",
        "array_arg_mismatch.rb",
        "immutable_array_param.rb",
    ] {
        let dir = tempfile::tempdir().unwrap();
        let out = dir.path().join("denied");
        let o = rable()
            .arg("build")
            .arg(example(&format!("negative/{name}")))
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(!o.status.success(), "{name}: invalid array call compiled");
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn empty_fixed_argument_consumes_no_abi_word() {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("empty.rb");
    fs::write(
        &src,
        r#"
#[total]
fn empty(a: [bool; 0], n: i64) -> i64 ensures { result == n } { return n; }
fn main() -> i64 ensures { result == 5 } {
    let a: [bool; 0] = [];
    return empty(a, 5);
}
"#,
    )
    .unwrap();
    let o = rable().arg("validate").arg(src).output().unwrap();
    assert!(o.status.success(), "{}", errors(&o));
    assert!(errors(&o).contains("MIR and native exit agree: 5"));
}

#[test]
fn explicit_dependent_proof_examples_are_checked() {
    for name in [
        "dependent_identity",
        "dependent_composition",
        "indexed_reflexivity",
        "nat_add_zero",
        "nat_zero_add",
        "dependent_transport",
        "sigma_second",
        "sigma_beta",
        "beta_conversion",
    ] {
        let o = rable()
            .arg("prove")
            .arg(example(&format!("proofs/{name}.rproof")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        let out = String::from_utf8(o.stdout).unwrap();
        assert!(out.starts_with("proved "));
        assert!(out.ends_with(&format!(": {name}\n")));
    }
}

#[test]
fn explicit_proof_errors_never_report_success() {
    for name in [
        "wrong_refl",
        "type_in_type",
        "free_variable",
        "wrong_pair",
        "hole",
    ] {
        let o = rable()
            .arg("prove")
            .arg(example(&format!("proofs/negative/{name}.rproof")))
            .output()
            .unwrap();
        assert_eq!(o.status.code(), Some(1), "{name}: {}", errors(&o));
        assert!(o.stdout.is_empty());
        assert!(
            errors(&o).contains("invalid proof term"),
            "{name}: {}",
            errors(&o)
        );
    }
}

#[test]
fn exhausted_proof_resource_limit_is_inconclusive() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("deep.rproof");
    let term = format!("{}zero{}", "(succ ".repeat(200), ")".repeat(200));
    fs::write(&path, format!("(theorem too_deep nat {term})")).unwrap();
    let o = rable().arg("prove").arg(path).output().unwrap();
    assert_eq!(o.status.code(), Some(1));
    assert!(o.stdout.is_empty());
    assert!(errors(&o).contains("inconclusive"), "{}", errors(&o));
}

#[test]
fn named_proof_modules_check_every_declaration() {
    for (name, module, count) in [
        ("functions", "functions", 10),
        ("naturals", "naturals", 4),
        ("dependent_pairs", "dependentPairs", 4),
    ] {
        let o = rable()
            .arg("prove-module")
            .arg(example(&format!("proof-modules/{name}.rmodule")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        let out = String::from_utf8(o.stdout).unwrap();
        assert!(out.starts_with("proved module "));
        assert!(out.ends_with(&format!(": {module} ({count} declarations)\n")));
    }
}

#[test]
fn invalid_named_modules_never_report_partial_success() {
    for name in [
        "duplicate",
        "forward_reference",
        "wrong_contract",
        "shadowed_function",
        "recursive",
    ] {
        let o = rable()
            .arg("prove-module")
            .arg(example(&format!("proof-modules/negative/{name}.rmodule")))
            .output()
            .unwrap();
        assert_eq!(o.status.code(), Some(1), "{name}: {}", errors(&o));
        assert!(o.stdout.is_empty(), "{name}: partial success printed");
        assert!(
            errors(&o).contains("invalid proof term"),
            "{name}: {}",
            errors(&o)
        );
    }
}

#[test]
fn exhausted_module_resource_limit_is_inconclusive() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("deep.rmodule");
    let term = format!("{}zero{}", "(succ ".repeat(200), ")".repeat(200));
    fs::write(&path, format!("(module too_deep (def a nat {term}))")).unwrap();
    let o = rable().arg("prove-module").arg(path).output().unwrap();
    assert_eq!(o.status.code(), Some(1));
    assert!(o.stdout.is_empty());
    assert!(errors(&o).contains("inconclusive"), "{}", errors(&o));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn narrow_integer_examples_match_full_model_and_real_process() {
    for (name, expected) in [
        ("signed8", 128),
        ("signed16", 86),
        ("signed32", 255),
        ("unsigned8", 255),
        ("unsigned16", 255),
        ("unsigned32", 255),
        ("signed_array", 251),
        ("remainder", 254),
        ("multiply", 252),
        ("radix_literals", 175),
    ] {
        let o = rable()
            .arg("validate")
            .arg(example(&format!("numeric/{name}.rb")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains("decoded ELF model"));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
        let bits = match name {
            "signed8" => Some("0xffffffffffffff80"),
            "signed16" => Some("0xffffffffffffd556"),
            "unsigned32" => Some("0x00000000ffffffff"),
            "radix_literals" => Some("0xf00000000003e8af"),
            _ => None,
        };
        if let Some(bits) = bits {
            assert!(errors(&o).contains(bits), "{name}: {}", errors(&o));
        }
    }
}

#[test]
fn narrow_invalid_arithmetic_and_types_block_emission() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("denied");
    let base = example("numeric/negative");
    for entry in fs::read_dir(base).unwrap() {
        let path = entry.unwrap().path();
        assert!(path.extension().is_some_and(|ext| ext == "rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{}", path.display());
        let json = String::from_utf8(verify.stdout).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let wanted = if matches!(
            name.as_ref(),
            "literal_out_of_range" | "radix_out_of_range" | "mixed_types" | "narrow_index"
        ) {
            "error"
        } else {
            "refuted"
        };
        assert!(
            json.contains(&format!("\"status\":\"{wanted}\",\"admitted\":false")),
            "{}: {json}",
            path.display()
        );
        if let Some(value) = match name.as_ref() {
            "overflow_i8" => Some("127"),
            "overflow_i16" => Some("32767"),
            "overflow_i32" => Some("2147483647"),
            "overflow_u8" => Some("255"),
            "overflow_u16" => Some("65535"),
            "overflow_u32" => Some("4294967295"),
            _ => None,
        } {
            assert!(
                json.contains(&format!(
                    "\"counterexample\":[{{\"name\":\"x\",\"value\":\"{value}\"}}]"
                )),
                "{name}: {json}"
            );
        }
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(
            !build.status.success(),
            "{} invalid program compiled",
            path.display()
        );
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn explicit_integer_casts_match_full_native_model() {
    for (name, expected, bits) in [
        ("signed_widen", 128, "0xffffffffffffff80"),
        ("unsigned_widen", 255, "0x00000000000000ff"),
        ("sign_change", 255, "0x7fffffffffffffff"),
        ("length", 4, "0x0000000000000004"),
        ("guarded_narrow", 255, "0x00000000000000ff"),
        ("mixed_width", 255, "0x000000000000ffff"),
        ("signed_narrow", 249, "0xfffffffffffffff9"),
        ("unsigned_narrow", 255, "0x00000000000000ff"),
    ] {
        let o = rable()
            .arg("validate")
            .arg(example(&format!("casts/{name}.rb")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(bits), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn invalid_casts_and_undefined_contracts_block_emission() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("denied");
    let base = example("casts/negative");
    for entry in fs::read_dir(base).unwrap() {
        let path = entry.unwrap().path();
        assert!(path.extension().is_some_and(|ext| ext == "rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{}", path.display());
        let json = String::from_utf8(verify.stdout).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let wanted = if name.starts_with("invalid_")
            || matches!(
                name.as_ref(),
                "implicit_conversion" | "literal_not_target_typed"
            ) {
            "error"
        } else {
            "refuted"
        };
        assert!(
            json.contains(&format!("\"status\":\"{wanted}\",\"admitted\":false")),
            "{name}: {json}"
        );
        if let Some(value) = match name.as_ref() {
            "negative_to_unsigned" => Some("-1"),
            "narrow_above_range" => Some("256"),
            "narrow_below_range" => Some("-129"),
            "source_overflow" => Some("255"),
            "u64_max_to_signed" => Some("18446744073709551615"),
            _ => None,
        } {
            assert!(
                json.contains(&format!(
                    "\"counterexample\":[{{\"name\":\"x\",\"value\":\"{value}\"}}]"
                )),
                "{name}: {json}"
            );
        }
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(!build.status.success(), "{name}: invalid program compiled");
        assert!(!out.exists());
    }
}

#[test]
fn raw_linear_certificate_roundtrip_and_tamper_rejection() {
    let dir = tempfile::tempdir().unwrap();
    let proof = dir.path().join("proof.rlinear");
    let query = example("linear/queries/contradiction.smt2");
    let generate = || rable().arg("certify-query").arg(&query).output().unwrap();
    let o = generate();
    assert!(o.status.success(), "{}", errors(&o));
    assert_eq!(o.stdout, generate().stdout);
    assert!(o.stdout.starts_with(b"rable-linear-v1\nbranches 1\n"));
    fs::write(&proof, &o.stdout).unwrap();
    let check = || {
        rable()
            .arg("check-linear-query")
            .arg(&query)
            .arg(&proof)
            .output()
            .unwrap()
    };
    assert!(check().status.success());
    // Change the query while retaining the original certificate.
    let other = rable()
        .arg("check-linear-query")
        .arg(example("linear/queries/satisfiable.smt2"))
        .arg(&proof)
        .output()
        .unwrap();
    assert!(!other.status.success());
    // Syntactically valid text, but an invalid linear combination.
    fs::write(&proof, "rable-linear-v1\nbranches 1\nbranch 2\n0 2\n1 1\n").unwrap();
    let bad = check();
    assert_eq!(bad.status.code(), Some(1));
    assert!(
        errors(&bad).contains("invalid linear certificate"),
        "{}",
        errors(&bad)
    );
}

#[test]
fn raw_linear_certificate_covers_every_disjunct_and_rejects_noncertifiable_inputs() {
    let dir = tempfile::tempdir().unwrap();
    let proof = dir.path().join("proof");
    let query = example("linear/queries/disjunction.smt2");
    let good = rable().arg("certify-query").arg(&query).output().unwrap();
    assert!(good.status.success(), "{}", errors(&good));
    assert!(good.stdout.starts_with(b"rable-linear-v1\nbranches 2\n"));
    fs::write(&proof, &good.stdout).unwrap();
    assert!(
        rable()
            .arg("check-linear-query")
            .arg(&query)
            .arg(&proof)
            .output()
            .unwrap()
            .status
            .success()
    );
    fs::write(&proof, "rable-linear-v1 branches 0").unwrap();
    assert!(
        !rable()
            .arg("check-linear-query")
            .arg(&query)
            .arg(&proof)
            .output()
            .unwrap()
            .status
            .success()
    );
    for name in ["satisfiable", "nonlinear"] {
        let o = rable()
            .arg("certify-query")
            .arg(example(&format!("linear/queries/{name}.smt2")))
            .output()
            .unwrap();
        assert_eq!(o.status.code(), Some(1));
        assert!(o.stdout.is_empty(), "partial certificate emitted");
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn certify_and_build_linear_programs() {
    let dir = tempfile::tempdir().unwrap();
    for (name, expected) in [("affine", 41), ("guarded", 6)] {
        let input = example(&format!("linear/{name}.rb"));
        let report = dir.path().join(format!("{name}.json"));
        let output = dir.path().join(name);
        let o = rable()
            .arg("certify-linear")
            .arg(&input)
            .arg("--emit-certificates")
            .arg(&report)
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        let json = fs::read_to_string(&report).unwrap();
        assert!(json.contains("\"certified_unsat_queries\":"));
        assert!(json.contains("\"query_id\":"));
        assert!(json.contains("rable-linear-v1"));
        assert!(json.contains("(check-sat)"));
        let build = rable()
            .arg("build-linear")
            .arg(input)
            .arg("-o")
            .arg(&output)
            .output()
            .unwrap();
        assert!(build.status.success(), "{name}: {}", errors(&build));
        assert_eq!(
            Command::new(output).status().unwrap().code(),
            Some(expected)
        );
    }
}

#[test]
fn build_linear_never_falls_back_to_ordinary_verification() {
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("denied");
    let nonlinear = example("linear/negative/nonlinear.rb");
    let ordinary = rable().arg("verify").arg(&nonlinear).output().unwrap();
    assert!(ordinary.status.success(), "{}", errors(&ordinary));
    for name in ["nonlinear", "false_contract"] {
        let input = example(&format!("linear/negative/{name}.rb"));
        let verify = rable().arg("certify-linear").arg(&input).output().unwrap();
        assert_eq!(verify.status.code(), Some(1), "{name}: {}", errors(&verify));
        assert!(verify.stdout.is_empty());
        let build = rable()
            .arg("build-linear")
            .arg(&input)
            .arg("-o")
            .arg(&output)
            .output()
            .unwrap();
        assert!(!build.status.success());
        assert!(!output.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn nominal_record_examples_cross_native_abi_and_match_model() {
    for (name, expected, bits) in [
        ("point", 12, "0x000000000000000c"),
        ("heterogeneous", 239, "0xffffffffffffffef"),
        ("linear_record", 42, "0x000000000000002a"),
    ] {
        let o = rable()
            .arg("validate")
            .arg(example(&format!("records/{name}.rb")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(bits), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn bad_record_contract_and_invalid_shapes_are_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("denied");
    for entry in fs::read_dir(example("records/negative")).unwrap() {
        let path = entry.unwrap().path();
        assert!(path.extension().is_some_and(|ext| ext == "rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{}", path.display());
        let json = String::from_utf8(verify.stdout).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let wanted = match name.as_ref() {
            "bad_field_contract" | "false_method_contract" | "method_precondition" => "refuted",
            _ => "error",
        };
        assert!(
            json.contains(&format!("\"status\":\"{wanted}\",\"admitted\":false")),
            "{name}: {json}"
        );
        if name == "bad_field_contract" {
            for (field, val) in [("p.x", "2"), ("p.y", "3"), ("p.active", "true")] {
                assert!(
                    json.contains(&format!("{{\"name\":\"{field}\",\"value\":\"{val}\"}}")),
                    "{json}"
                );
            }
        }
        let method_finding = match name.as_ref() {
            "false_method_contract" => {
                Some(("__rable_value_method_5_Point_5_get_x", "ensures[1] at bb0"))
            }
            "method_precondition" => Some((
                "main",
                "bb0:3 call __rable_value_method_5_Point_5_get_x requires[1]",
            )),
            _ => None,
        };
        if let Some((function, obligation)) = method_finding {
            assert!(
                json.contains(&format!(
                    "\"function\":\"{function}\",\"obligation\":\"{obligation}\",\"status\":\"refuted\""
                )),
                "{name}: {json}"
            );
        }
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(
            !build.status.success(),
            "{name}: invalid record program compiled"
        );
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn linear_certificate_build_supports_compatible_record_fields() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("record");
    let o = rable()
        .arg("build-linear")
        .arg(example("records/linear_record.rb"))
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", errors(&o));
    assert!(String::from_utf8_lossy(&o.stdout).contains("certified linear"));
    assert_eq!(Command::new(out).status().unwrap().code(), Some(42));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn aggregate_returns_use_independent_values_and_match_machine() {
    for (name, expected, bits) in [
        ("returned_records", 19, "0x0000000000000013"),
        ("returned_arrays", 17, "0x0000000000000011"),
        ("wide_record", 239, "0xffffffffffffffef"),
        ("empty_array", 0, "0x0000000000000000"),
        ("large_array", 255, "0x000000000000ffff"),
        ("full_abi", 42, "0x000000000000002a"),
    ] {
        let o = rable()
            .arg("validate")
            .arg(example(&format!("aggregate-results/{name}.rb")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(bits), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn wrong_aggregate_results_and_contracts_block_emission() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("denied");
    for entry in fs::read_dir(example("aggregate-results/negative")).unwrap() {
        let path = entry.unwrap().path();
        assert!(path.extension().is_some_and(|ext| ext == "rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{}", path.display());
        let json = String::from_utf8(verify.stdout).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let wanted = if name.starts_with("false_") {
            "refuted"
        } else {
            "error"
        };
        assert!(
            json.contains(&format!("\"status\":\"{wanted}\",\"admitted\":false")),
            "{name}: {json}"
        );
        let witness = match name.as_ref() {
            "false_field_contract" => Some([("p.x", "2"), ("p.y", "3")]),
            "false_index_contract" => Some([("a[0]", "2"), ("a[1]", "3")]),
            _ => None,
        };
        if let Some(witness) = witness {
            for (field, val) in witness {
                assert!(
                    json.contains(&format!("{{\"name\":\"{field}\",\"value\":\"{val}\"}}")),
                    "{json}"
                );
            }
        }
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(
            !build.status.success(),
            "{name}: invalid aggregate-result program compiled"
        );
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn linear_certificate_build_supports_aggregate_returns() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("record");
    let o = rable()
        .arg("build-linear")
        .arg(example("aggregate-results/returned_records.rb"))
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", errors(&o));
    assert!(String::from_utf8_lossy(&o.stdout).contains("certified linear"));
    assert_eq!(Command::new(out).status().unwrap().code(), Some(19));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn enum_helpers_and_exhaustive_matches_cross_native_abi() {
    for (name, expected, bits) in [
        ("transition", 42, "0x000000000000002a"),
        ("copied_state", 7, "0x0000000000000007"),
        ("one_variant", 9, "0x0000000000000009"),
        ("max_variants", 15, "0x000000000000000f"),
    ] {
        let o = rable()
            .arg("validate")
            .arg(example(&format!("enums/{name}.rb")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(bits), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn invalid_enums_and_false_contracts_block_native_output() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("denied");
    for entry in fs::read_dir(example("enums/negative")).unwrap() {
        let path = entry.unwrap().path();
        assert!(path.extension().is_some_and(|ext| ext == "rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{}", path.display());
        let json = String::from_utf8(verify.stdout).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let wanted = if name == "false_enum_contract" {
            "refuted"
        } else {
            "error"
        };
        assert!(
            json.contains(&format!("\"status\":\"{wanted}\",\"admitted\":false")),
            "{name}: {json}"
        );
        if name == "false_enum_contract" {
            assert!(
                json.contains("{\"name\":\"state\",\"value\":\"Ready\"}"),
                "{json}"
            );
        }
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(
            !build.status.success(),
            "{name}: invalid enum program compiled"
        );
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn enum_transitions_build_with_independent_linear_certificates() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("transition");
    let o = rable()
        .arg("build-linear")
        .arg(example("enums/transition.rb"))
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", errors(&o));
    assert!(String::from_utf8_lossy(&o.stdout).contains("certified linear"));
    assert_eq!(Command::new(out).status().unwrap().code(), Some(42));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn payload_sums_match_returns_and_abi_cross_native_model() {
    for (name, expected, bits) in [
        ("maybe", 12, "0x000000000000000c"),
        ("reply", 242, "0xfffffffffffffff2"),
        ("guarded_projection", 248, "0xfffffffffffffff8"),
        ("full_abi", 42, "0x000000000000002a"),
        ("nested_payload", 42, "0x000000000000002a"),
        ("nested_limits", 42, "0x000000000000002a"),
        ("linear_sum", 12, "0x000000000000000c"),
    ] {
        let o = rable()
            .arg("validate")
            .arg(example(&format!("sums/{name}.rb")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(bits), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn invalid_sum_shapes_and_wrong_variant_access_are_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("denied");
    for entry in fs::read_dir(example("sums/negative")).unwrap() {
        let path = entry.unwrap().path();
        assert!(path.extension().is_some_and(|ext| ext == "rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{}", path.display());
        let json = String::from_utf8(verify.stdout).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let wanted = if matches!(
            name.as_ref(),
            "false_payload_contract"
                | "wrong_runtime_variant"
                | "wrong_spec_variant"
                | "nested_wrong_outer_tag"
                | "nested_wrong_inner_tag"
                | "nested_wrong_spec_inner_tag"
        ) {
            "refuted"
        } else {
            "error"
        };
        assert!(
            json.contains(&format!("\"status\":\"{wanted}\",\"admitted\":false")),
            "{name}: {json}"
        );
        if name == "false_payload_contract" {
            assert!(
                json.contains("{\"name\":\"m\",\"value\":\"Some\"}"),
                "{json}"
            );
            assert!(
                json.contains("{\"name\":\"m.Some.0\",\"value\":\"7\"}"),
                "{json}"
            );
        }
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(
            !build.status.success(),
            "{name}: invalid sum program compiled"
        );
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn linear_certification_supports_simple_payload_sums() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("maybe");
    let o = rable()
        .arg("build-linear")
        .arg(example("sums/linear_sum.rb"))
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", errors(&o));
    assert!(String::from_utf8_lossy(&o.stdout).contains("certified linear"));
    assert_eq!(Command::new(out).status().unwrap().code(), Some(12));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn explicit_generic_record_instances_match_native_model() {
    for (name, expected, bits) in [
        ("owned_nested_values", 42, "0x000000000000002a"),
        ("boxes", 127, "0x000000000000007f"),
        ("pair_copy", 19, "0x0000000000000013"),
        ("mixed_instances", 249, "0xfffffffffffffff9"),
        ("linear_generic", 42, "0x000000000000002a"),
    ] {
        let o = rable()
            .arg("validate")
            .arg(example(&format!("generics/{name}.rb")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(bits), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn invalid_generic_templates_instances_and_contracts_block_emission() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("denied");
    for entry in fs::read_dir(example("generics/negative")).unwrap() {
        let path = entry.unwrap().path();
        assert!(path.extension().is_some_and(|ext| ext == "rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{}", path.display());
        let json = String::from_utf8(verify.stdout).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let wanted = if name == "false_generic_contract" {
            "refuted"
        } else {
            "error"
        };
        assert!(
            json.contains(&format!("\"status\":\"{wanted}\",\"admitted\":false")),
            "{name}: {json}"
        );
        if name == "false_generic_contract" {
            assert!(
                json.contains("{\"name\":\"b.value\",\"value\":\"7\"}"),
                "{json}"
            );
        }
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(
            !build.status.success(),
            "{name}: invalid generic record program compiled"
        );
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn monomorphized_generic_records_can_build_linear() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("generic");
    let o = rable()
        .arg("build-linear")
        .arg(example("generics/linear_generic.rb"))
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", errors(&o));
    assert!(String::from_utf8_lossy(&o.stdout).contains("certified linear"));
    assert_eq!(Command::new(out).status().unwrap().code(), Some(42));
}

#[test]
fn object_build_requires_explicit_entry_and_output() {
    for command in ["build-object", "build-linear-object"] {
        for args in [
            vec!["input.rb"],
            vec!["input.rb", "-o", "out.o"],
            vec!["input.rb", "--entry", "boot"],
            vec!["input.rb", "--entry", "boot", "-o"],
            vec!["input.rb", "--entry", "--entry", "-o", "out.o"],
            vec!["input.rb", "--entry", "a::b", "-o", "out.o"],
            vec!["input.rb", "--entry", "boot", "-o", "out.elf"],
            vec!["input.rb", "--entry", "boot", "-o", "--entry"],
            vec![
                "input.rb", "--entry", "boot", "-o", "out.o", "--entry", "boot",
            ],
            vec![
                "input.rb", "--entry", "boot", "-o", "out.o", "-o", "other.o",
            ],
        ] {
            let o = rable().arg(command).args(&args).output().unwrap();
            assert_eq!(
                o.status.code(),
                Some(2),
                "{command} {args:?}: {}",
                errors(&o)
            );
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn object_build_emits_relocatable_artifact_without_main_and_never_clobbers() {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("entry.rb");
    fs::write(
        &src,
        r#"
#[verified]
#[total]
fn selected() -> i64 ensures { result == 42 } { return 42; }
"#,
    )
    .unwrap();
    for command in ["build-object", "build-linear-object"] {
        let out = dir.path().join(format!("{command}.o"));
        // Accept either ordering of the two required options.
        let build = || {
            rable()
                .arg(command)
                .arg(&src)
                .arg("-o")
                .arg(&out)
                .args(["--entry", "selected"])
                .output()
                .unwrap()
        };
        let o = build();
        assert!(o.status.success(), "{command}: {}", errors(&o));
        let bytes = fs::read(&out).unwrap();
        assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
        assert_eq!(
            u16::from_le_bytes([bytes[16], bytes[17]]),
            1,
            "must be ET_REL, not ET_EXEC"
        );
        assert_eq!(
            u16::from_le_bytes([bytes[18], bytes[19]]),
            62,
            "must be x86-64"
        );
        // Publication of an object is distinct from running or linking it.
        assert!(String::from_utf8_lossy(&o.stdout).contains("freestanding object"));
        fs::write(&out, b"keep me").unwrap();
        assert!(!build().status.success());
        assert_eq!(fs::read(out).unwrap(), b"keep me");
    }
}

#[test]
fn object_build_never_skips_verification_or_linear_certification() {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("entry.rb");
    let out = dir.path().join("denied.o");
    // A false contract in an unselected function still denies the module.
    fs::write(
        &src,
        r#"
#[verified] #[total] fn selected() -> i64 { return 1; }
fn invalid() -> i64 ensures { result == 1 } { return 0; }
"#,
    )
    .unwrap();
    let build = |cmd: &str| {
        rable()
            .arg(cmd)
            .arg(&src)
            .args(["--entry", "selected", "-o"])
            .arg(&out)
            .output()
            .unwrap()
    };
    let o = build("build-object");
    assert_eq!(o.status.code(), Some(1));
    assert!(errors(&o).contains("refuted"), "{}", errors(&o));
    assert!(!out.exists());
    fs::write(
        &src,
        r#"
#[verified] #[total] fn selected() -> i64 { return 1; }
fn square(x:i64)->i64 requires { -10 <= x && x <= 10 } ensures { result >= 0 } { return x * x; }
"#,
    )
    .unwrap();
    // Ordinary proof admission succeeds, but nonlinear UNSAT queries are not
    // independently certified and must not reach the object backend.
    let verified = rable().arg("verify").arg(&src).output().unwrap();
    assert!(verified.status.success(), "{}", errors(&verified));
    let o = build("build-linear-object");
    assert_eq!(o.status.code(), Some(1));
    assert!(errors(&o).contains("unsupported linear"), "{}", errors(&o));
    assert!(!out.exists());
}

#[test]
fn object_build_rejects_nonclosed_or_unmarked_entry() {
    let dir = tempfile::tempdir().unwrap();
    let src = dir.path().join("entry.rb");
    let out = dir.path().join("denied.o");
    for (source, entry) in [
        (
            "#[verified] #[total] fn selected() -> i64 { return 1; }",
            "missing",
        ),
        ("#[verified] fn selected() -> i64 { return 1; }", "selected"),
        ("#[total] fn selected() -> i64 { return 1; }", "selected"),
        (
            "#[verified] #[total] fn selected(x:i64) -> i64 { return x; }",
            "selected",
        ),
        (
            "#[verified] #[total] fn selected() -> i64 requires { 1 == 1 } { return 1; }",
            "selected",
        ),
        (
            "#[verified] #[total] fn selected() -> [i64;1] { return [1]; }",
            "selected",
        ),
    ] {
        fs::write(&src, source).unwrap();
        let o = rable()
            .arg("build-object")
            .arg(&src)
            .args(["--entry", entry, "-o"])
            .arg(&out)
            .output()
            .unwrap();
        assert_eq!(o.status.code(), Some(1), "{source}: {}", errors(&o));
        assert!(o.stdout.is_empty(), "partial success printed");
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn explicit_generic_function_instances_match_native_model() {
    for (name, expected, bits) in [
        ("owned_values", 32, "0x0000000000000020"),
        ("identity", 249, "0xfffffffffffffff9"),
        ("generic_records", 42, "0x000000000000002a"),
        ("nested_calls", 255, "0x000000000000ffff"),
        ("linear_generic", 42, "0x000000000000002a"),
    ] {
        let o = rable()
            .arg("validate")
            .arg(example(&format!("generic-functions/{name}.rb")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(bits), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn invalid_generic_function_instances_block_emission() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("denied");
    for entry in fs::read_dir(example("generic-functions/negative")).unwrap() {
        let path = entry.unwrap().path();
        assert!(path.extension().is_some_and(|ext| ext == "rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{}", path.display());
        let json = String::from_utf8(verify.stdout).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let wanted = if matches!(
            name.as_ref(),
            "false_instance"
                | "inferred_wrong_contract"
                | "inferred_copy_wrong_contract"
                | "inferred_structural_wrong_contract"
                | "inferred_method_wrong_contract"
                | "inferred_nested_wrong_contract"
                | "inferred_const_wrong_contract"
                | "inferred_initializer_wrong_contract"
                | "inferred_call_result_precondition"
                | "inferred_nominal_const_precondition"
                | "inferred_field_precondition"
                | "inferred_array_bounds"
        ) {
            "refuted"
        } else {
            "error"
        };
        assert!(
            json.contains(&format!("\"status\":\"{wanted}\",\"admitted\":false")),
            "{name}: {json}"
        );
        if name == "false_instance" {
            assert!(
                json.contains("{\"name\":\"x\",\"value\":\"127\"}"),
                "{json}"
            );
            assert!(json.contains("__rable_mono_fn_4_bump_i8"), "{json}");
        }
        if name == "inferred_wrong_contract" {
            assert!(
                json.contains("\"function\":\"main\",\"obligation\":\"ensures[1] at bb0\",\"status\":\"refuted\""),
                "{json}"
            );
        }
        if name == "inferred_copy_wrong_contract" {
            assert!(
                json.contains("\"function\":\"__rable_mono_fn_agg_5_wrong_1_4_r1_A\",\"obligation\":\"ensures[1] at bb0\",\"status\":\"refuted\""),
                "{json}"
            );
            assert!(json.contains("{\"name\":\"x.x\",\"value\":"), "{json}");
        }
        if name == "inferred_structural_wrong_contract" {
            assert!(
                json.contains("\"function\":\"__rable_mono_fn_5_wrong_u16\",\"obligation\":\"ensures[1] at bb0\",\"status\":\"refuted\""),
                "{json}"
            );
            assert!(json.contains("{\"name\":\"x.value\",\"value\":"), "{json}");
        }
        if name == "inferred_method_wrong_contract" {
            assert!(
                json.contains("\"function\":\"__rable_mono_fn_34___rable_value_method_3_Tag_5_wrong_u16\",\"obligation\":\"ensures[1] at bb0\",\"status\":\"refuted\""),
                "{json}"
            );
            assert!(json.contains("{\"name\":\"x\",\"value\":"), "{json}");
        }
        if name == "inferred_nested_wrong_contract" {
            assert!(
                json.contains("\"function\":\"__rable_mono_fn_5_wrong_u16\",\"obligation\":\"ensures[1] at bb0\",\"status\":\"refuted\""),
                "{json}"
            );
            assert!(
                json.contains("{\"name\":\"x.value.value\",\"value\":"),
                "{json}"
            );
        }
        if name == "inferred_const_wrong_contract" {
            assert!(
                json.contains("\"function\":\"__rable_mono_fn_const_5_wrong_0_1_c2\",\"obligation\":\"ensures[1] at bb0\",\"status\":\"refuted\""),
                "{json}"
            );
            assert!(json.contains("{\"name\":\"x[0]\",\"value\":"), "{json}");
        }
        if name == "inferred_nominal_const_precondition" {
            assert!(
                json.contains("\"function\":\"main\",\"obligation\":\"bb0:3 call __rable_mono_fn_const_4_free_0_1_c2 requires[1]\",\"status\":\"refuted\""),
                "{json}"
            );
        }
        if name == "inferred_field_precondition" {
            assert!(
                json.contains("\"function\":\"main\",\"obligation\":\"bb0:7 call __rable_mono_fn_const_3_get_1_1_t2_u8_c2 requires[1]\",\"status\":\"refuted\""),
                "{json}"
            );
        }
        if name == "inferred_array_bounds" {
            assert!(json.contains("Bounds check"), "{json}");
        }
        if name == "inferred_initializer_wrong_contract" {
            assert!(
                json.contains("\"function\":\"__rable_mono_fn_5_wrong_u16\",\"obligation\":\"ensures[1] at bb0\",\"status\":\"refuted\""),
                "{json}"
            );
            assert!(json.contains("{\"name\":\"v.value\",\"value\":"), "{json}");
        }
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(
            !build.status.success(),
            "{name}: invalid specialization compiled"
        );
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn generic_functions_build_linear_and_freestanding_via_concrete_wrapper() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("generic");
    let o = rable()
        .arg("build-linear")
        .arg(example("generic-functions/linear_generic.rb"))
        .arg("-o")
        .arg(&out)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", errors(&o));
    assert!(String::from_utf8_lossy(&o.stdout).contains("certified linear"));
    assert_eq!(Command::new(out).status().unwrap().code(), Some(42));
    let out = dir.path().join("generic.o");
    let o = rable()
        .arg("build-object")
        .arg(example("generic-functions/freestanding/entry.rb"))
        .args(["--entry", "boot_value", "-o"])
        .arg(&out)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", errors(&o));
    let bytes = fs::read(out).unwrap();
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
    assert_eq!(u16::from_le_bytes([bytes[16], bytes[17]]), 1);
    assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), 62);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn lexical_slice_examples_match_native_model_without_copying() {
    for (name, expected, bits) in [
        ("shared_views", 60, "0x000000000000003c"),
        ("exclusive_write", 36, "0x0000000000000024"),
        ("snapshot_endpoints", 20, "0x0000000000000014"),
        ("empty_endpoint", 0, "0x0000000000000000"),
        ("slice_loop", 2, "0x0000000000000002"),
    ] {
        let o = rable()
            .arg("validate")
            .arg(example(&format!("slices/{name}.rb")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(bits), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn invalid_slice_bounds_and_lexical_escapes_block_emission() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("denied");
    for entry in fs::read_dir(example("slices/negative")).unwrap() {
        let path = entry.unwrap().path();
        assert!(path.extension().is_some_and(|ext| ext == "rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{}", path.display());
        let json = String::from_utf8(verify.stdout).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let wanted = if matches!(
            name.as_ref(),
            "invalid_interval" | "outside_owner" | "out_of_slice"
        ) {
            "refuted"
        } else {
            "error"
        };
        assert!(
            json.contains(&format!("\"status\":\"{wanted}\",\"admitted\":false")),
            "{name}: {json}"
        );
        if name == "shadowed_loan" {
            assert!(json.contains("has a live exclusive loan"), "{json}");
        }
        let witness: &[(&str, &str)] = match name.as_ref() {
            "invalid_interval" => &[("start", "3"), ("end", "2")],
            "outside_owner" => &[("end", "5")],
            "reborrow_parameter" => &[("r.len", "0")],
            "out_of_slice" => &[("i", "2")],
            _ => &[],
        };
        for (binding, value) in witness {
            assert!(
                json.contains(&format!("{{\"name\":\"{binding}\",\"value\":\"{value}\"}}")),
                "{name}: {json}"
            );
        }
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(
            !build.status.success(),
            "{name}: invalid slice program compiled"
        );
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn lexical_slice_freestanding_entry_emits_relocatable_object() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("slice.o");
    let o = rable()
        .arg("build-object")
        .arg(example("slices/freestanding/entry.rb"))
        .args(["--entry", "boot_value", "-o"])
        .arg(&out)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", errors(&o));
    let bytes = fs::read(out).unwrap();
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
    assert_eq!(u16::from_le_bytes([bytes[16], bytes[17]]), 1);
    assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), 62);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn shared_reference_helpers_match_native_model() {
    for (name, expected, bits) in [
        ("read", 50, "0x0000000000000032"),
        ("forward_alias", 42, "0x000000000000002a"),
        ("large_array", 255, "0x000000000000ffff"),
        ("copy_result", 42, "0x000000000000002a"),
        ("empty_ref", 0, "0x0000000000000000"),
    ] {
        let o = rable()
            .arg("validate")
            .arg(example(&format!("shared-refs/{name}.rb")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(bits), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn shared_reference_writes_escapes_and_invalid_bounds_block_emission() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("denied");
    for entry in fs::read_dir(example("shared-refs/negative")).unwrap() {
        let path = entry.unwrap().path();
        assert!(path.extension().is_some_and(|ext| ext == "rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{}", path.display());
        let json = String::from_utf8(verify.stdout).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let wanted = if matches!(
            name.as_ref(),
            "out_of_bounds" | "false_reference_contract" | "empty_mutable_slice_read"
        ) {
            "refuted"
        } else {
            "error"
        };
        assert!(
            json.contains(&format!("\"status\":\"{wanted}\",\"admitted\":false")),
            "{name}: {json}"
        );
        let witness: &[(&str, &str)] = match name.as_ref() {
            "out_of_bounds" => &[("i", "4"), ("r[0]", "7")],
            "false_reference_contract" => &[("r[0]", "2"), ("r[1]", "3")],
            "empty_mutable_slice_read" => &[("r.len", "0")],
            _ => &[],
        };
        for (binding, value) in witness {
            assert!(
                json.contains(&format!("{{\"name\":\"{binding}\",\"value\":\"{value}\"}}")),
                "{name}: {json}"
            );
        }
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(
            !build.status.success(),
            "{name}: invalid shared-reference program compiled"
        );
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn shared_reference_freestanding_entry_emits_relocatable_object() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("reference.o");
    let o = rable()
        .arg("build-object")
        .arg(example("shared-refs/freestanding/entry.rb"))
        .args(["--entry", "boot_value", "-o"])
        .arg(&out)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", errors(&o));
    let bytes = fs::read(out).unwrap();
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
    assert_eq!(u16::from_le_bytes([bytes[16], bytes[17]]), 1);
    assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), 62);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn exclusive_references_apply_verified_effects_to_native_callers() {
    for (name, expected, bits) in [
        ("set_value", 42, "0x000000000000002a"),
        ("forward_distinct", 42, "0x000000000000002a"),
        ("value_snapshot", 49, "0x0000000000000031"),
        ("shared_and_exclusive", 42, "0x000000000000002a"),
        ("loop_effect", 5, "0x0000000000000005"),
        ("nested_distinct_effects", 42, "0x000000000000002a"),
        ("unit_procedure", 42, "0x000000000000002a"),
    ] {
        let o = rable()
            .arg("validate")
            .arg(example(&format!("exclusive-refs/{name}.rb")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(bits), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn exclusive_reference_aliases_escapes_and_invalid_effects_block_emission() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("denied");
    for entry in fs::read_dir(example("exclusive-refs/negative")).unwrap() {
        let path = entry.unwrap().path();
        assert!(path.extension().is_some_and(|ext| ext == "rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{}", path.display());
        let json = String::from_utf8(verify.stdout).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let wanted = if matches!(
            name.as_ref(),
            "false_contract" | "out_of_bounds_write" | "stale_postcondition"
        ) {
            "refuted"
        } else if matches!(
            name.as_ref(),
            "unproved_caller_assumption" | "weak_loop_effect"
        ) {
            "unknown"
        } else {
            "error"
        };
        assert!(
            json.contains(&format!("\"status\":\"{wanted}\",\"admitted\":false")),
            "{name}: {json}"
        );
        let witness: &[(&str, &str)] = match name.as_ref() {
            "false_contract" => &[("r[0]", "7")],
            "out_of_bounds_write" => &[("r[0]", "7"), ("i", "2")],
            _ => &[],
        };
        for (binding, value) in witness {
            assert!(
                json.contains(&format!("{{\"name\":\"{binding}\",\"value\":\"{value}\"}}")),
                "{name}: {json}"
            );
        }
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(
            !build.status.success(),
            "{name}: invalid exclusive-reference program compiled"
        );
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn exclusive_reference_freestanding_entry_emits_relocatable_object() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("exclusive.o");
    let o = rable()
        .arg("build-object")
        .arg(example("exclusive-refs/freestanding/entry.rb"))
        .args(["--entry", "boot_value", "-o"])
        .arg(&out)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", errors(&o));
    let bytes = fs::read(out).unwrap();
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
    assert_eq!(u16::from_le_bytes([bytes[16], bytes[17]]), 1);
    assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), 62);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn shared_slice_parameters_match_native_pointer_length_model() {
    for (name, expected, bits) in [
        ("read", 60, "0x000000000000003c"),
        ("forward_alias", 42, "0x000000000000002a"),
        ("empty_extent", 0, "0x0000000000000000"),
        ("copy_pair", 42, "0x000000000000002a"),
        ("dynamic_loop", 3, "0x0000000000000003"),
        ("large_backing", 255, "0x000000000000ffff"),
        ("exact_cap", 42, "0x000000000000002a"),
    ] {
        let o = rable()
            .arg("validate")
            .arg(example(&format!("shared-slices/{name}.rb")))
            .output()
            .unwrap();
        assert!(o.status.success(), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(bits), "{name}: {}", errors(&o));
        assert!(errors(&o).contains(&format!("MIR and native exit agree: {expected}")));
    }
}

#[test]
fn invalid_slice_parameters_extents_and_aliases_block_emission() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("denied");
    for entry in fs::read_dir(example("shared-slices/negative")).unwrap() {
        let path = entry.unwrap().path();
        assert!(path.extension().is_some_and(|ext| ext == "rb"));
        let verify = rable()
            .arg("verify")
            .arg(&path)
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(verify.status.code(), Some(1), "{}", path.display());
        let json = String::from_utf8(verify.stdout).unwrap();
        let name = path.file_stem().unwrap().to_string_lossy();
        let wanted = if matches!(
            name.as_ref(),
            "false_contract"
                | "bad_interval"
                | "outside_owner"
                | "relative_bounds"
                | "length_cap"
                | "reborrow_parameter"
        ) {
            "refuted"
        } else {
            "error"
        };
        assert!(
            json.contains(&format!("\"status\":\"{wanted}\",\"admitted\":false")),
            "{name}: {json}"
        );
        let witness: &[(&str, &str)] = match name.as_ref() {
            "false_contract" => &[("r.len", "2"), ("r[0]", "7"), ("r[1]", "8")],
            "relative_bounds" => &[("r.len", "2"), ("r[0]", "7"), ("i", "2")],
            "bad_interval" => &[("start", "3"), ("end", "2")],
            "outside_owner" => &[("end", "5")],
            "reborrow_parameter" => &[("r.len", "0")],
            _ => &[],
        };
        for (binding, value) in witness {
            assert!(
                json.contains(&format!("{{\"name\":\"{binding}\",\"value\":\"{value}\"}}")),
                "{name}: {json}"
            );
        }
        let build = rable()
            .arg("build")
            .arg(&path)
            .arg("-o")
            .arg(&out)
            .output()
            .unwrap();
        assert!(
            !build.status.success(),
            "{name}: invalid shared-slice program compiled"
        );
        assert!(!out.exists());
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn shared_slice_freestanding_entry_emits_relocatable_object() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("shared-slice.o");
    let o = rable()
        .arg("build-object")
        .arg(example("shared-slices/freestanding/entry.rb"))
        .args(["--entry", "boot_value", "-o"])
        .arg(&out)
        .output()
        .unwrap();
    assert!(o.status.success(), "{}", errors(&o));
    let bytes = fs::read(out).unwrap();
    assert_eq!(&bytes[..6], b"\x7fELF\x02\x01");
    assert_eq!(u16::from_le_bytes([bytes[16], bytes[17]]), 1);
    assert_eq!(u16::from_le_bytes([bytes[18], bytes[19]]), 62);
}

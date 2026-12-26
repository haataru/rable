use std::path::Path;
use std::process::Command;

fn run(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .args(args)
        .current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .output()
        .unwrap()
}

#[test]
fn inferred_calls_preserve_proof_admission() {
    for source in [
        "examples/generic-functions/inferred_scalars.rb",
        "examples/generic-functions/inferred_copy_values.rb",
        "examples/generic-functions/inferred_structures.rb",
        "examples/generic-functions/inferred_method_args.rb",
        "examples/generic-functions/inferred_nested_patterns.rb",
        "examples/generic-functions/inferred_const_capacity.rb",
        "examples/generic-functions/inferred_nominal_const_capacity.rb",
        "examples/generic-functions/inferred_local_initializers.rb",
        "examples/generic-functions/inferred_call_result.rb",
        "examples/generic-functions/inferred_record_fields.rb",
        "examples/generic-functions/inferred_array_elements.rb",
    ] {
        let ok = run(&["verify", source, "--json"]);
        assert!(
            ok.status.success(),
            "{}",
            String::from_utf8_lossy(&ok.stdout)
        );
        // The inferred program takes the same native path as explicit calls.
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let native = run(&["validate", source]);
            assert!(
                native.status.success(),
                "{}",
                String::from_utf8_lossy(&native.stderr)
            );
            let report = format!(
                "{}{}",
                String::from_utf8_lossy(&native.stdout),
                String::from_utf8_lossy(&native.stderr)
            );
            assert!(report.contains("0x000000000000002a"), "{report}");
            assert!(report.contains("MIR and native exit agree: 42"), "{report}");
        }
    }
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("not-admitted");
    for (name, status, detail) in [
        (
            "ambiguous_scalar_call.rb",
            "error",
            "cannot infer type parameter",
        ),
        ("inferred_wrong_contract.rb", "refuted", "ensures[1]"),
        (
            "ambiguous_copy_call.rb",
            "error",
            "conflicting type evidence",
        ),
        ("inferred_copy_wrong_contract.rb", "refuted", "ensures[1]"),
        (
            "structural_conflict.rb",
            "error",
            "conflicting type evidence",
        ),
        (
            "inferred_structural_wrong_contract.rb",
            "refuted",
            "ensures[1]",
        ),
        (
            "ambiguous_method_type.rb",
            "error",
            "conflicting scalar type evidence",
        ),
        ("inferred_method_wrong_contract.rb", "refuted", "ensures[1]"),
        (
            "nested_witness_conflict.rb",
            "error",
            "conflicting type evidence",
        ),
        ("inferred_nested_wrong_contract.rb", "refuted", "ensures[1]"),
        (
            "const_dimension_conflict.rb",
            "error",
            "conflicting capacity evidence",
        ),
        ("inferred_const_wrong_contract.rb", "refuted", "ensures[1]"),
        (
            "field_capacity_conflict.rb",
            "error",
            "conflicting capacity evidence",
        ),
        ("inferred_field_precondition.rb", "refuted", "requires"),
        ("inferred_array_bounds.rb", "refuted", "Bounds check"),
        (
            "nominal_const_capacity_conflict.rb",
            "error",
            "conflicting capacity evidence",
        ),
        (
            "inferred_nominal_const_precondition.rb",
            "refuted",
            "requires",
        ),
        (
            "ambiguous_local_initializer.rb",
            "error",
            "cannot infer type parameter",
        ),
        (
            "inferred_call_result_precondition.rb",
            "refuted",
            "requires",
        ),
        (
            "inferred_initializer_wrong_contract.rb",
            "refuted",
            "ensures[1]",
        ),
    ] {
        let source = format!("examples/generic-functions/negative/{name}");
        let denied = run(&["verify", &source, "--json"]);
        let report = String::from_utf8_lossy(&denied.stdout);
        assert!(!denied.status.success(), "{name}");
        assert!(
            report.contains(&format!("\"status\":\"{status}\"")),
            "{report}"
        );
        assert!(report.contains(detail), "{report}");
        let built = run(&["build", &source, "-o", output.to_str().unwrap()]);
        assert!(!built.status.success() && !output.exists(), "{name}");
    }
}

#[test]
fn actual_temperature_parser_records_supply_generic_field_evidence() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = tempfile::tempdir().unwrap();
    for module in ["outcome.rb", "temperature_token.rb", "temperature_line.rb"] {
        std::fs::copy(root.join("library").join(module), dir.path().join(module)).unwrap();
    }
    let source = dir.path().join("entry.rb");
    std::fs::write(
        &source,
        r#"
        mod outcome;
        mod temperature_token;
        mod temperature_line;
        use crate::outcome::Result;
        use crate::temperature_line::Batch;
        use crate::temperature_line::next_token;
        use crate::temperature_line::parse_line;
        #[verified] #[total]
        fn capacity<T,const N:u64>(x:[T;N])->u64 ensures{result==N}{return N;}
        #[verified] #[total]
        fn batch_capacity(x:Batch)->u64 ensures{result==4}{return capacity(x.readings);}
        #[verified] #[total]
        fn main()->u64 ensures{result==42}{
            let src:[u8;16]=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0];
            let span=next_token(src,0,0);
            let n=capacity(span.bytes);
            let parsed=parse_line(src,0);
            match parsed {
                Result::<Batch,u8>::Ok(batch)=>{return 32+n+batch_capacity(batch);},
                Result::<Batch,u8>::Err(error)=>{return 0;},
            }
        }
        "#,
    )
    .unwrap();
    let o = run(&["verify", source.to_str().unwrap(), "--json"]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stdout));
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let o = run(&["validate", source.to_str().unwrap()]);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        );
        assert!(o.status.success(), "{report}");
        assert!(report.contains("0x000000000000002a"), "{report}");
        assert!(report.contains("MIR and native exit agree: 42"), "{report}");
    }
}

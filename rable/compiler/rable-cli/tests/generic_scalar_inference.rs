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
fn scalar_inference_preserves_proof_admission() {
    let source = "examples/generic-functions/inferred_scalars.rb";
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
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("not-admitted");
    for (name, status, detail) in [
        (
            "ambiguous_scalar_call.rb",
            "error",
            "cannot infer scalar type parameter",
        ),
        ("inferred_wrong_contract.rb", "refuted", "ensures[1]"),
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

use rable_cli::portable_file;
use rable_logic::portable::{PortableProof, QueryEvidence};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn rable() -> Command {
    Command::new(env!("CARGO_BIN_EXE_rable"))
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(name)
}
fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}
fn generate(source: &Path, proof: &Path) -> Output {
    rable()
        .arg("generate-portable")
        .arg(source)
        .arg("-o")
        .arg(proof)
        .output()
        .unwrap()
}
fn check(source: &Path, proof: &Path) -> Output {
    rable()
        .arg("check-portable")
        .arg(source)
        .arg(proof)
        .arg("--json")
        .output()
        .unwrap()
}
fn build(source: &Path, proof: &Path, output: &Path) -> Output {
    rable()
        .arg("build-portable")
        .arg(source)
        .arg(proof)
        .arg("-o")
        .arg(output)
        .output()
        .unwrap()
}
fn expect_status(o: &Output, admitted: bool) -> String {
    let report = text(o);
    assert_eq!(
        o.status.code(),
        Some(if admitted { 0 } else { 1 }),
        "{report}"
    );
    assert!(o.stderr.is_empty(), "{report}");
    assert!(report.contains("\"solver_used\":false"), "{report}");
    assert!(
        report.contains(&format!(
            "\"status\":\"{}\",\"admitted\":{admitted}",
            if admitted { "verified" } else { "error" }
        )),
        "{report}"
    );
    report
}

#[test]
fn generation_and_independent_replay_bind_exact_fresh_module_mir() {
    let dir = tempfile::tempdir().unwrap();
    let source = dir.path().join("main.rb");
    let child = dir.path().join("helper.rb");
    fs::write(
        &source,
        "mod helper; use crate::helper::affine; #[verified] fn main()->i64 ensures{result==41}{return affine(20);}",
    )
    .unwrap();
    let original = "#[verified] #[total] pub fn affine(x:i64)->i64 requires{0<=x && x<100} ensures{result==2*x+1}{return x*2+1;}";
    fs::write(&child, original).unwrap();
    let artifact = dir.path().join("proof.rprf");
    let o = generate(&source, &artifact);
    assert!(o.status.success(), "{}", text(&o));
    let proof = portable_file::read_file(&artifact).unwrap();
    assert!(
        proof
            .queries
            .iter()
            .any(|q| matches!(q.evidence, QueryEvidence::Sat(_)))
    );
    assert!(
        proof
            .queries
            .iter()
            .any(|q| matches!(q.evidence, QueryEvidence::Unsat(_)))
    );
    let bytes = fs::read(&artifact).unwrap();
    assert_eq!(&bytes[..8], b"RABLEPRF");
    assert_eq!(portable_file::encode(&proof).unwrap(), bytes);

    let mir = dir.path().join("source.rmir");
    let emitted = rable()
        .arg("emit-mir")
        .arg(&source)
        .arg("-o")
        .arg(&mir)
        .output()
        .unwrap();
    assert!(emitted.status.success(), "{}", text(&emitted));
    assert_eq!(proof.program, fs::read(&mir).unwrap());
    let report = expect_status(&check(&source, &artifact), true);
    assert!(report.contains(&format!("\"queries\":{}", proof.queries.len())));

    let repeated = generate(&source, &artifact);
    assert_eq!(repeated.status.code(), Some(1), "{}", text(&repeated));
    assert_eq!(fs::read(&artifact).unwrap(), bytes);

    // Change the actual child contract without changing source paths.
    fs::write(&child, original.replace("2*x+1", "2*x+2")).unwrap();
    let stale = expect_status(&check(&source, &artifact), false);
    assert!(stale.contains("canonical MIR identity mismatch"), "{stale}");
    let forbidden = dir.path().join("stale-native");
    let denied = build(&source, &artifact, &forbidden);
    assert_eq!(denied.status.code(), Some(1), "{}", text(&denied));
    assert!(!forbidden.exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn independently_replayed_admission_builds_actual_native_and_preserves_output() {
    let dir = tempfile::tempdir().unwrap();
    let source = fixture("linear/guarded.rb");
    let artifact = dir.path().join("proof.rprf");
    let generated = generate(&source, &artifact);
    assert!(generated.status.success(), "{}", text(&generated));
    expect_status(&check(&source, &artifact), true);

    let output = dir.path().join("native");
    let built = build(&source, &artifact, &output);
    assert!(built.status.success(), "{}", text(&built));
    assert!(text(&built).contains("no solver"), "{}", text(&built));
    assert_eq!(&fs::read(&output).unwrap()[..4], b"\x7fELF");
    assert_eq!(Command::new(&output).status().unwrap().code(), Some(6));
    fs::write(&output, b"preserve").unwrap();
    let repeated = build(&source, &artifact, &output);
    assert_eq!(repeated.status.code(), Some(1), "{}", text(&repeated));
    assert_eq!(fs::read(&output).unwrap(), b"preserve");
}

fn reject_tamper(dir: &Path, name: &str, source: &Path, proof: &PortableProof) {
    let artifact = dir.join(format!("{name}.rprf"));
    portable_file::write_file(&artifact, proof).unwrap();
    let report = expect_status(&check(source, &artifact), false);
    assert!(report.contains("\"stage\":\"replay\""), "{name}: {report}");
    let forbidden = dir.join(format!("{name}-native"));
    let denied = build(source, &artifact, &forbidden);
    assert_eq!(denied.status.code(), Some(1), "{name}: {}", text(&denied));
    assert!(!forbidden.exists(), "{name}");
}

#[test]
fn canonical_tampering_missing_model_extra_and_stale_query_evidence_fail_closed() {
    let dir = tempfile::tempdir().unwrap();
    let source = fixture("linear/guarded.rb");
    let original = dir.path().join("original.rprf");
    let generated = generate(&source, &original);
    assert!(generated.status.success(), "{}", text(&generated));
    let proof = portable_file::read_file(&original).unwrap();
    assert!(proof.queries.len() > 2);

    let mut bad = proof.clone();
    bad.program[0] ^= 1;
    reject_tamper(dir.path(), "wrong-program", &source, &bad);

    let mut bad = proof.clone();
    bad.queries[0].query.push('\n');
    reject_tamper(dir.path(), "wrong-query", &source, &bad);

    let mut bad = proof.clone();
    bad.queries[0].obligation.push_str(" edited");
    reject_tamper(dir.path(), "wrong-obligation", &source, &bad);

    let mut bad = proof.clone();
    bad.queries.pop().unwrap();
    reject_tamper(dir.path(), "missing-query", &source, &bad);

    let mut bad = proof.clone();
    let mut extra = bad.queries.last().unwrap().clone();
    extra.id = bad.queries.len();
    bad.queries.push(extra);
    reject_tamper(dir.path(), "extra-query", &source, &bad);

    let mut bad = proof.clone();
    bad.queries.swap(0, 1);
    for (i, q) in bad.queries.iter_mut().enumerate() {
        q.id = i;
    }
    reject_tamper(dir.path(), "reordered-queries", &source, &bad);

    let mut bad = proof.clone();
    let model = bad
        .queries
        .iter_mut()
        .find_map(|q| match &mut q.evidence {
            QueryEvidence::Sat(model) if !model.is_empty() => Some(model),
            _ => None,
        })
        .expect("fixture has a nonempty SAT assignment");
    model.pop().unwrap();
    reject_tamper(dir.path(), "missing-sat-binding", &source, &bad);

    let mut bad = proof.clone();
    let certificate = bad
        .queries
        .iter_mut()
        .find_map(|q| match &mut q.evidence {
            QueryEvidence::Unsat(cert) if !cert.branches.is_empty() => Some(cert),
            _ => None,
        })
        .expect("fixture has nonempty UNSAT branches");
    certificate.branches.clear();
    reject_tamper(dir.path(), "missing-unsat-branches", &source, &bad);

    // The original unaltered evidence remains usable.
    expect_status(&check(&source, &original), true);
}

#[test]
fn unsupported_or_refuted_source_and_malformed_envelopes_never_publish() {
    let dir = tempfile::tempdir().unwrap();
    let denied = dir.path().join("denied.rprf");
    let nonlinear = fixture("linear/negative/nonlinear.rb");
    let ordinary = rable().arg("verify").arg(&nonlinear).output().unwrap();
    assert!(ordinary.status.success(), "{}", text(&ordinary));
    for name in [
        "linear/negative/nonlinear.rb",
        "negative/off_by_one.rb",
        "bitwise/linear_unsupported.rb",
    ] {
        let o = generate(&fixture(name), &denied);
        assert_eq!(o.status.code(), Some(1), "{name}: {}", text(&o));
        assert!(!denied.exists());
    }
    let source = fixture("linear/affine.rb");
    let malformed = dir.path().join("malformed.rprf");
    fs::write(&malformed, b"RABLEPRF\x01").unwrap();
    let report = expect_status(&check(&source, &malformed), false);
    assert!(report.contains("\"stage\":\"artifact\""), "{report}");
    let forbidden = dir.path().join("denied-native");
    assert_eq!(
        build(&source, &malformed, &forbidden).status.code(),
        Some(1)
    );
    assert!(!forbidden.exists());
}

#[test]
fn portable_commands_require_explicit_paths_and_exact_invocations() {
    let source = fixture("linear/affine.rb");
    let dir = tempfile::tempdir().unwrap();
    let artifact = dir.path().join("never.rprf");
    let output = dir.path().join("never-native");
    for args in [
        vec!["generate-portable", source.to_str().unwrap()],
        vec![
            "generate-portable",
            source.to_str().unwrap(),
            "-o",
            "wrong.rmir",
        ],
        vec![
            "generate-portable",
            source.to_str().unwrap(),
            "-o",
            artifact.to_str().unwrap(),
            "extra",
        ],
        vec!["check-portable", source.to_str().unwrap()],
        vec![
            "check-portable",
            source.to_str().unwrap(),
            artifact.to_str().unwrap(),
            "--json",
            "--json",
        ],
        vec![
            "build-portable",
            source.to_str().unwrap(),
            artifact.to_str().unwrap(),
        ],
        vec![
            "build-portable",
            source.to_str().unwrap(),
            artifact.to_str().unwrap(),
            "-o",
            output.to_str().unwrap(),
            "extra",
        ],
    ] {
        let o = rable().args(args).output().unwrap();
        assert_eq!(o.status.code(), Some(2), "{}", text(&o));
        assert!(!artifact.exists());
        assert!(!output.exists());
    }
}

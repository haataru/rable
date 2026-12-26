use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const SOURCE: &str = r#"
struct Packet {lo:u64, hi:u64, used:u64, status:u8}
#[verified] fn main()->Packet effects [Io] ensures { result.used == 1 } {
    let mut lo:u64=0;
    let mut hi:u64=0;
    let mut used:u64=0;
    let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);
    lo=10;
    hi=0;
    used=1;
    return new Packet {lo,hi,used,status:kind};
}
"#;

fn run(action: &str, source: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg(action)
        .arg(source)
        .args(args)
        .output()
        .unwrap()
}

fn success(out: Output) -> String {
    assert!(out.status.success(), "{:?}: {:?}", out.stdout, out.stderr);
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn reject(out: Output) {
    assert!(!out.status.success(), "{:?}", out.stdout);
    assert!(out.stdout.is_empty(), "{:?}", out.stdout);
}

#[test]
fn exact_record_is_interpreted_and_keeps_original_mutable_local_bindings() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("main.rb");
    fs::write(&source, SOURCE).unwrap();
    assert!(
        success(run("verify-line-output", &source, &[]))
            .contains("No actual stdout or executable admission")
    );
    let text = success(run(
        "interpret-line-output",
        &source,
        &["41:eof", "0a:none", ":error"],
    ));
    assert!(text.contains("\"execution_supported\":false"));
    assert!(text.contains(
        "\"output_lo\":10,\"output_hi\":0,\"output_used\":1,\"status\":1,\"output_hex\":\"0a\""
    ));
    assert!(text.contains("\"output_used\":1,\"status\":0,\"output_hex\":\"0a\""));
    assert!(text.contains("\"output_used\":1,\"status\":4,\"output_hex\":\"0a\""));
    // No success stream leaks for a batch with a later incomplete schedule.
    reject(run(
        "interpret-line-output",
        &source,
        &["0a:none", "41:none"],
    ));
    for cmd in [
        "verify",
        "verify-line-stdio",
        "verify-line-abi",
        "run",
        "validate",
    ] {
        reject(run(cmd, &source, &[]));
    }
    let output = d.path().join("program");
    for cmd in ["build", "build-byte-stdio", "build-line-stdio"] {
        reject(run(cmd, &source, &["-o", output.to_str().unwrap()]));
        assert!(!output.exists());
    }
}

#[test]
fn malformed_output_shape_domain_or_false_extent_fails_closed() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("main.rb");
    for program in [
        SOURCE.replace("result.used == 1", "result.used == 2"),
        SOURCE
            .replace("result.used == 1", "true")
            .replace("used=1;", "used=17;"),
        SOURCE
            .replace("status:u8", "status:u64")
            .replace("status:kind", "status:cast::<u64>(kind)"),
        SOURCE.replace(
            "struct Packet {lo:u64, hi:u64",
            "struct Packet {hi:u64, lo:u64",
        ),
        SOURCE.replace("result.used == 1", "used == 1"),
        SOURCE.replace("#[verified]", "#[verified] #[total]"),
        SOURCE.replace("&mut lo,&mut hi", "&mut hi,&mut lo"),
        SOURCE.replace(
            "lo=10;",
            "let again:u8=io_read_line16(&mut lo,&mut hi,&mut used); lo=10;",
        ),
        SOURCE.replace("lo=10;", "let written:bool=io_write_byte(kind); lo=10;"),
        SOURCE.replace("effects [Io]", "effects [Io, Alloc]"),
        format!("{SOURCE}\n#[verified] #[total] fn bad()->u64 ensures{{result==1}}{{return 0;}}"),
    ] {
        fs::write(&source, program).unwrap();
        reject(run("verify-line-output", &source, &[]));
        reject(run("interpret-line-output", &source, &["0a:none"]));
        reject(run("interpret-line-output-fields", &source, &["0a:none"]));
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let output = d.path().join("denied");
            reject(run(
                "build-line-report",
                &source,
                &["-o", output.to_str().unwrap()],
            ));
            assert!(!output.exists());
        }
    }
}

#[test]
fn projected_private_entry_is_not_callable_from_user_source_or_alias() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("main.rb");
    let child = d.path().join("child.rb");
    fs::write(
        &source,
        format!(
            "{SOURCE}\n#[verified] #[total] fn bad()->u64{{let p=main(0,0,0,0);return p.used;}}"
        ),
    )
    .unwrap();
    reject(run("verify-line-output", &source, &[]));
    fs::write(
        &source,
        format!("mod child;\n{}", SOURCE.replace("fn main", "pub fn main")),
    )
    .unwrap();
    fs::write(&child,"use crate::main as entry; #[verified] #[total] fn bad()->u64{let p=entry(0,0,0,0);return p.used;}").unwrap();
    reject(run("verify-line-output", &source, &[]));
    fs::write(
        &source,
        SOURCE.replace("lo=10;", "lo=__rable_module_line_output_lo;"),
    )
    .unwrap();
    reject(run("verify-line-output", &source, &[]));
}

#[test]
fn real_imported_classification_and_presentation_produce_exact_text_values() {
    let source = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../library/temperature_line_output_example.rb");
    let text = success(run(
        "interpret-line-output",
        &source,
        &[
            "3931203932:eof",
            "39312039320a7461696c:none",
            ":eof",
            "3931203932:error",
            "3132333435363738414243444546474858:none",
        ],
    ));
    for expected in [
        "\"output_used\":8,\"status\":2,\"output_hex\":\"61626f766520300a\"",
        "\"output_used\":10,\"status\":80,\"output_hex\":\"656d70747920656f660a\"",
        "\"output_used\":11,\"status\":81,\"output_hex\":\"72656164206572726f720a\"",
        "\"output_used\":14,\"status\":67,\"output_hex\":\"6c696e6520746f6f206c6f6e670a\"",
    ] {
        assert!(text.contains(expected), "{expected}: {text}");
    }
}

#[test]
fn scalar_fields_compare_exactly_and_incomplete_batches_fail_closed() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("main.rb");
    fs::write(&source, SOURCE).unwrap();
    let answers = ["41:eof", "0a:none", ":error"];
    let aggregate = success(run("interpret-line-output", &source, &answers));
    let fields = success(run("interpret-line-output-fields", &source, &answers));
    assert_eq!(
        aggregate,
        fields.replace(
            "bounded-line-output-fields-reference-only",
            "bounded-line-output-reference-only"
        )
    );
    reject(run(
        "interpret-line-output-fields",
        &source,
        &["0a:none", "41:none"],
    ));
    fs::write(
        &source,
        SOURCE.replace("lo=10;", "lo=__rable_module_line_output_field(0,0,0,0,0);"),
    )
    .unwrap();
    reject(run("interpret-line-output-fields", &source, &["0a:none"]));
}

#[test]
fn report_command_requires_an_explicit_destination_and_has_scoped_help() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("main.rb");
    fs::write(&source, SOURCE).unwrap();
    let output = d.path().join("unexpected");
    for args in [
        vec![],
        vec!["-o"],
        vec!["-o", ""],
        vec!["-o", "--help"],
        vec!["-o", output.to_str().unwrap(), "extra"],
    ] {
        reject(run("build-line-report", &source, &args));
        assert!(!output.exists());
    }
    let help = success(
        Command::new(env!("CARGO_BIN_EXE_rable"))
            .args(["build-line-report", "--help"])
            .output()
            .unwrap(),
    );
    assert!(help.contains("build-line-report FILE.rb -o OUTPUT"));
    assert!(help.contains("at most 16 stdout bytes"));
    assert!(help.contains("write failure returns 255"));
    assert!(help.contains("Linux x86-64 only"));
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn reserved_status_is_denied_only_for_native_reports_and_never_emits_an_elf() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("main.rb");
    let output = d.path().join("denied");
    fs::write(&source, SOURCE.replace("status:kind", "status:255")).unwrap();
    success(run("verify-line-output", &source, &[]));
    let observed = success(run("interpret-line-output", &source, &[":eof"]));
    assert!(observed.contains("\"status\":255"), "{observed}");
    let denied = run(
        "build-line-report",
        &source,
        &["-o", output.to_str().unwrap()],
    );
    assert!(
        String::from_utf8_lossy(&denied.stderr)
            .contains("reserved write-failure status 255 not proved"),
        "{:?}",
        denied.stderr
    );
    reject(denied);
    assert!(!output.exists());
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn report_output_preflight_never_replaces_files_or_broken_symlinks() {
    let d = tempfile::tempdir().unwrap();
    let source = d.path().join("main.rb");
    fs::write(&source, SOURCE).unwrap();
    let output = d.path().join("existing");
    fs::write(&output, b"preserve this file").unwrap();
    reject(run(
        "build-line-report",
        &source,
        &["-o", output.to_str().unwrap()],
    ));
    assert_eq!(fs::read(&output).unwrap(), b"preserve this file");
    let absent = d.path().join("absent");
    let link = d.path().join("broken-link");
    std::os::unix::fs::symlink(&absent, &link).unwrap();
    reject(run(
        "build-line-report",
        &source,
        &["-o", link.to_str().unwrap()],
    ));
    assert_eq!(fs::read_link(&link).unwrap(), absent);
    assert!(!absent.exists());
}

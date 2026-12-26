use rable_logic::{prove_line_report_status, verify_pure_line_output};
use rable_mir::{RawModuleUnit, pure_line_output::lower_project};
use std::{fs, path::Path};

fn unit(path: Vec<String>, source: &str, offset: &mut usize) -> RawModuleUnit {
    let origin = *offset;
    *offset += source.len() + 1;
    RawModuleUnit {
        path,
        offset: origin,
        file: rable_syntax::parse_project_module(source).unwrap(),
    }
}

#[test]
fn actual_imported_analyzer_proves_distinct_future_report_failure_status() {
    // No interpreter samples or host effects establish this proof. The
    // complete ordinary mathematical domain of the actual imported source
    // and both compiler-owned scalar projections must be checked.
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library");
    let text = fs::read_to_string(library.join("temperature_line_output_example.rb")).unwrap();
    let mut offset = 0;
    let mut units = vec![unit(vec![], &text, &mut offset)];
    for name in [
        "outcome",
        "temperature_token",
        "temperature_line",
        "temperature_line_transport",
        "temperature_excursions",
        "temperature_line_compact",
        "temperature_line_classification",
        "temperature_report",
        "temperature_line_report",
        "temperature_line_presentation",
    ] {
        let text = fs::read_to_string(library.join(format!("{name}.rb"))).unwrap();
        units.push(unit(vec![name.into()], &text, &mut offset));
    }
    let source = lower_project(units).unwrap();
    let source = verify_pure_line_output(&source).unwrap();
    let proof = prove_line_report_status(source).unwrap();
    assert!(proof.checked_ordinary().is_ok());
}

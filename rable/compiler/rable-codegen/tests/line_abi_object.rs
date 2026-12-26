#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_logic::{LineAbiObservation, prepare_line_abi, verify_pure_line_io};
use rable_mir::{RawModuleUnit, pure_line_io::lower_project};
use rable_semantics::execute_scalar_entry;
use std::{fs, path::Path, process::Command};

fn run(cmd: &mut Command) {
    let output = cmd.output().unwrap();
    assert!(
        output.status.success(),
        "{cmd:?}: {:?}: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
}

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
fn actual_imported_parser_uses_checked_pure_scalar_object_without_io() {
    // All files are the real declared local library modules; the test does
    // not reproduce the parser or select an external symbol.
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library");
    let source = fs::read_to_string(library.join("temperature_line_stdio_example.rb")).unwrap();
    let mut offset = 0;
    let mut units = vec![unit(vec![], &source, &mut offset)];
    for name in [
        "outcome",
        "temperature_token",
        "temperature_line",
        "temperature_line_transport",
        "temperature_excursions",
    ] {
        let source = fs::read_to_string(library.join(format!("{name}.rb"))).unwrap();
        units.push(unit(vec![name.into()], &source, &mut offset));
    }
    let source = lower_project(units).unwrap();
    let original = verify_pure_line_io(&source).unwrap();
    let abi = prepare_line_abi(&original).unwrap();
    let ordinary = abi.checked_ordinary().unwrap();
    let graph = ordinary.program();

    let data = u64::from_le_bytes(*b"91 92\0\0\0");
    let cases = [
        ([data, 0, 5, 0], LineAbiObservation::Value(2)),
        ([data, 0, 5, 1], LineAbiObservation::Value(2)),
        ([0, 0, 0, 2], LineAbiObservation::Value(50001)),
        ([data, 0, 16, 3], LineAbiObservation::Value(40004)),
        ([data, 0, 5, 4], LineAbiObservation::Value(50002)),
        ([0, 0, 0, 0], LineAbiObservation::Value(0)),
        ([data, 0, 17, 0], LineAbiObservation::InvalidDomain),
        ([data, 0, 0, 1], LineAbiObservation::InvalidDomain),
        ([data, 0, 5, 2], LineAbiObservation::InvalidDomain),
        ([data, 0, 15, 3], LineAbiObservation::InvalidDomain),
        ([data, 0, 5, 5], LineAbiObservation::InvalidDomain),
        ([data, 0, 5, 256], LineAbiObservation::InvalidCanonical),
    ];
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    // Existing ordinary external scalar ABI: no I/O linker/runtime or
    // new native admission. This emits only the fixed compiler entry.
    rable_codegen::build_scalar_object(ordinary, "main", &dir.join("entry.o")).unwrap();
    let exports = Command::new("nm")
        .current_dir(dir)
        .args(["-g", "--defined-only", "entry.o"])
        .output()
        .unwrap();
    assert!(exports.status.success());
    assert_eq!(String::from_utf8_lossy(&exports.stdout).lines().count(), 1);
    assert!(String::from_utf8_lossy(&exports.stdout).ends_with(" T rable_entry_scalar\n"));
    let imports = Command::new("nm")
        .current_dir(dir)
        .args(["-u", "entry.o"])
        .output()
        .unwrap();
    assert!(imports.status.success() && imports.stdout.is_empty());

    let mut fixture = String::from(
        "#include <stdint.h>\ntypedef struct { uint64_t status, value; } Result;\n        _Static_assert(sizeof(Result)==16, \"ABI\");\n        extern Result rable_entry_scalar(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);\n        int main(void) {\n",
    );
    let mut index = 0;
    for (words, expected) in cases {
        assert_eq!(abi.evaluate_words(words).unwrap(), expected);
        for mode in [0, 1, 2] {
            index += 1;
            let [lo, hi, used, kind] = words;
            let transport =
                execute_scalar_entry(graph, "main", &[lo, hi, used, kind, mode], 100_000).unwrap();
            let (status, value) = if mode == 2 || expected == LineAbiObservation::InvalidCanonical {
                (1, 0)
            } else if let LineAbiObservation::Value(v) = expected {
                (0, if mode == 1 { 1 } else { v })
            } else {
                (0, 0)
            };
            assert_eq!((transport.status, transport.value), (status, value));
            fixture.push_str(&format!(
                "{{Result r=rable_entry_scalar(UINT64_C({lo}),UINT64_C({hi}),UINT64_C({used}),UINT64_C({kind}),UINT64_C({mode}));if(r.status!=UINT64_C({status})||r.value!=UINT64_C({value}))return {index};}}\n"
            ));
        }
    }
    fixture.push_str("return 0;}\n");
    fs::write(dir.join("host.c"), fixture).unwrap();
    run(Command::new("cc").current_dir(dir).args([
        "-std=c11",
        "-O2",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-Wl,-z,noexecstack",
        "host.c",
        "entry.o",
        "-o",
        "host",
    ]));
    run(&mut Command::new(dir.join("host")));
}

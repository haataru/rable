#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use rable_logic::{
    LineAbiObservation, prepare_line_output_abi, prove_line_output_fields, verify_pure_line_output,
};
use rable_mir::{RawModuleUnit, pure_line_output::lower_project};
use std::{collections::BTreeSet, fmt::Write, fs, path::Path, process::Command};

fn run(cmd: &mut Command) -> String {
    let output = cmd.output().unwrap();
    assert!(
        output.status.success(),
        "{cmd:?}: {:?}: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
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

/// The independent existing Python oracle, not the compiler or the source
/// formatter, supplies numeric fixture data. No executable or object path
/// enters this process; only the declared test modules and constants.
fn oracle_rows(directory: &Path) -> Vec<[u64; 8]> {
    let rows = run(Command::new("python3").current_dir(directory).args(["-B", "-c", r#"
from temperature_line_presentation_cases import corpus, oracle, self_test, MAPPING, KINDS
cases = corpus()
self_test(cases)
for case in cases:
    event = oracle(case)
    code = event.status
    if code is None:
        code = 50001 if event.kind == "empty_eof" else 50002
    status, text = MAPPING[code]
    padded = text.ljust(16, b"\0")
    print(event.lo, event.hi, event.used, KINDS[event.kind],
          int.from_bytes(padded[:8], "little"), int.from_bytes(padded[8:], "little"), len(text), status)
"#]));
    let rows: Vec<[u64; 8]> = rows
        .lines()
        .map(|line| {
            line.split_whitespace()
                .map(|x| x.parse().unwrap())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap()
        })
        .collect();
    assert_eq!(rows.len(), 1863);
    rows
}

#[test]
fn actual_imported_line_output_fields_use_existing_scalar_object_only() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let library = root.join("library");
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
    let aggregate = verify_pure_line_output(&source).unwrap();
    let fields = prove_line_output_fields(&aggregate).unwrap();
    let abi = prepare_line_output_abi(&fields).unwrap();
    let ordinary = abi.checked_ordinary().unwrap();

    let rows = oracle_rows(&root.join("tests/integration"));
    let mut seen = BTreeSet::new();
    for row in &rows {
        // All 13 independent output classes are additionally compared
        // through pure ABI interpretation and the exact private field
        // selector. All 1863 complete native tuples below are checked for
        // every field directly against the independent oracle.
        if seen.insert(row[7]) {
            for i in 0..4 {
                assert_eq!(
                    abi.evaluate_words([row[0], row[1], row[2], row[3], i as u64])
                        .unwrap(),
                    LineAbiObservation::Value(row[4 + i])
                );
            }
        }
    }
    assert_eq!(
        seen,
        BTreeSet::from([0, 1, 2, 3, 4, 5, 6, 64, 65, 66, 67, 80, 81])
    );
    for words in [
        [0, 0, 17, 0, 0],
        [0, 0, 0, 1, 0],
        [0, 0, 16, 3, 4],
        [0, 0, 0, 5, 0],
    ] {
        assert_eq!(
            abi.evaluate_words(words).unwrap(),
            LineAbiObservation::InvalidDomain
        );
    }
    for words in [[0, 0, 0, 2, 256], [0, 0, 0, 256, 1]] {
        assert_eq!(
            abi.evaluate_words(words).unwrap(),
            LineAbiObservation::InvalidCanonical
        );
    }

    // Only the existing ordinary scalar object is emitted for this fixed
    // test; no public command, I/O runtime or Rable effectful executable.
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    rable_codegen::build_scalar_object(ordinary, "main", &dir.join("entry.o")).unwrap();
    let exports =
        run(Command::new("nm")
            .current_dir(dir)
            .args(["-g", "--defined-only", "entry.o"]));
    assert_eq!(exports.lines().count(), 1);
    assert!(exports.ends_with(" T rable_entry_scalar\n"));
    assert!(run(Command::new("nm").current_dir(dir).args(["-u", "entry.o"])).is_empty());

    let mut fixture = String::from(
        r#"
#include <stdint.h>
#include <stddef.h>
typedef struct { uint64_t status, value; } Result;
_Static_assert(sizeof(Result)==16, "ABI");
extern Result rable_entry_scalar(uint64_t,uint64_t,uint64_t,uint64_t,uint64_t,uint64_t);
static const uint64_t cases[][8] = {
"#,
    );
    for row in &rows {
        fixture.push('{');
        for word in row {
            write!(fixture, "UINT64_C({word}),").unwrap();
        }
        fixture.push_str("},\n");
    }
    fixture.push_str(
        r#"
};
int main(void) {
    for (size_t i=0; i<sizeof(cases)/sizeof(cases[0]); ++i) {
        const uint64_t *r=cases[i];
        for (uint64_t s=0; s<4; ++s) {
            Result q=rable_entry_scalar(r[0],r[1],r[2],r[3],s,1);
            Result v=rable_entry_scalar(r[0],r[1],r[2],r[3],s,0);
            if(q.status!=0 || q.value!=1 || v.status!=0 || v.value!=r[4+s]) return 1;
        }
    }
    // Query domain partition without calling the field on invalid tuples.
    // Includes noncanonical raw transport values, all narrow invalid
    // selectors, kind/length partition and out-of-range mode.
    for (uint64_t k=0; k<=256; ++k) {
        for (uint64_t n=0; n<=17; ++n) {
            int valid = (k==0 || k==4) ? n<=16 :
                        (k==1 ? n>=1 && n<=16 : (k==2 ? n==0 : k==3 && n==16));
            for (uint64_t s=0; s<=4; ++s) {
                Result q=rable_entry_scalar(UINT64_MAX,0,n,k,s,1);
                int allowed=valid && s<4;
                if(q.status!=(uint64_t)(k==256) || q.value!=(uint64_t)allowed) return 2;
                if(!allowed) {
                    Result v=rable_entry_scalar(UINT64_MAX,0,n,k,s,0);
                    if(v.status!=(uint64_t)(k==256) || v.value!=0) return 3;
                }
            }
        }
    }
    for(uint64_t s=4; s<=256; ++s) {
        Result q=rable_entry_scalar(0,0,0,2,s,1);
        Result v=rable_entry_scalar(0,0,0,2,s,0);
        if(q.status!=(uint64_t)(s==256) || v.status!=q.status || q.value!=0 || v.value!=0) return 4;
    }
    Result m=rable_entry_scalar(0,0,0,2,0,2);
    if(m.status!=1 || m.value!=0) return 5;
    return 0;
}
"#,
    );
    // C is exclusively a constant-data test fixture; the native analyzer
    // object contains the actual pure Rable parser and output computation.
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

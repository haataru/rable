use std::{fs, process::Command};

#[test]
fn nested_exclusive_window_preserves_original_parent_and_peer_cells() {
    let tmp = tempfile::tempdir().unwrap();
    let source = tmp.path().join("window.rb");
    fs::write(&source, r#"
#[total]
fn set(r: &mut [i64], v: i64) -> i64
requires { (*r).len() == 1 }
ensures { (*r)[0] == v && result == old(*r)[0] }
{ let old_value: i64 = (*r)[0]; (*r)[0] = v; return old_value; }
#[total]
fn window(r: &mut [i64], v: i64) -> i64
requires { (*r).len() == 3 }
ensures { (*r).len() == old(*r).len() && (*r)[0] == old(*r)[0] && (*r)[1] == v && (*r)[2] == old(*r)[2] && result == old(*r)[1] }
{ return set(&mut (*r)[1..2], v); }
#[total]
fn outer(r: &mut [i64]) -> i64
requires { (*r).len() == 5 }
ensures { (*r).len() == 5 && (*r)[0] == old(*r)[0] && (*r)[1] == old(*r)[1] && (*r)[2] == 77 && (*r)[3] == old(*r)[3] && (*r)[4] == old(*r)[4] && result == old(*r)[2] }
{ return window(&mut (*r)[1..4], 77); }
fn main() -> i64 ensures { result == 42 } {
    let mut a: [i64;7] = [0,1,2,42,4,5,6];
    let x: i64 = outer(&mut a[1..6]);
    assert(a[0]==0 && a[1]==1 && a[2]==2 && a[3]==77 && a[4]==4 && a[5]==5 && a[6]==6);
    return x;
}
"#).unwrap();
    let result = Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg("validate")
        .arg(&source)
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&result.stdout),
        String::from_utf8_lossy(&result.stderr)
    );
    let output = String::from_utf8_lossy(&result.stderr);
    assert!(output.contains("MIR and native exit agree: 42"), "{output}");
}

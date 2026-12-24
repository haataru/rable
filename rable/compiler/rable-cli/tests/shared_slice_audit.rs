#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::fs;
use std::process::Command;

fn validate(source: &str, expected: u64) {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("audit.rb");
    fs::write(&file, source).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_rable"))
        .arg("validate")
        .arg(file)
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{report}");
    assert!(
        report.contains(&format!("MIR and native exit agree: {}", expected & 255)),
        "{report}"
    );
    assert!(
        report.contains("MIR and decoded ELF model agree on full return")
            && report.contains(&format!("0x{expected:016x}")),
        "{report}"
    );
}

#[test]
fn shared_slice_endpoints_complete_in_order_before_reserving_view() {
    validate(
        r#"
#[total] fn start(data:&mut [i64;3])->u64
    ensures {result==1}
    ensures {(*data)[1]==8}
{
    (*data)[1]=8;
    return 1;
}
#[total] fn end(data:&mut [i64;3])->u64
    requires {(*data)[1]==8}
    ensures {result==2}
    ensures {(*data)[1]==19}
{
    (*data)[1]=19;
    return 2;
}
#[total] fn first(data:&[i64])->i64
    requires {(*data).len()==1}
    ensures {result==old(*data)[0]}
{
    return (*data)[0];
}
fn main()->i64 ensures {result==19} {
    let mut data:[i64;3]=[0,2,0];
    return first(&data[start(&mut data)..end(&mut data)]);
}
"#,
        19,
    );
}

#[test]
fn shared_slice_mixed_abi_and_disjoint_later_mutation_preserve_exact_words() {
    validate(
        r#"
#[total] fn mutate(data:&mut [u64;1])->u64
    ensures {(*data)[0]==18446744073709551615}
    ensures {result==(*data)[0]}
{
    (*data)[0]=18446744073709551615;
    return (*data)[0];
}
#[total] fn combine(a:&[bool],b:&[i8],c:&[u64],d:u64)->[u64;2]
    requires {(*a).len()==1 && (*b).len()==1 && (*c).len()==1}
    requires {(*a)[0] && (*b)[0]==-128}
    ensures {result[0]==old(*c)[0]}
    ensures {result[1]==d}
{
    if (*a)[0] && (*b)[0]==-128 {
        return [(*c)[0],d];
    } else {
        return [0,0];
    }
}
fn main()->u64 ensures {result==9223372036854775808} {
    let flags:[bool;2]=[false,true];
    let signed:[i8;2]=[127,-128];
    let unsigned:[u64;2]=[0,9223372036854775808];
    let mut target:[u64;1]=[0];
    let x=combine(&flags[1..2],&signed[1..2],&unsigned[1..2],mutate(&mut target));
    assert(x[1]==target[0]);
    return x[0];
}
"#,
        9223372036854775808,
    );
}

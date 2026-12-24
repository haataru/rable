use rable_logic::{Verdict, certify_linear, verify};
use rable_mir::lower;
fn mir(src: &str) -> rable_mir::Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
#[test]
fn actual_page_status_contracts_and_composition_are_proved() {
    let codec = include_str!("../../../examples/bitwise/page_flags/codec.rb");
    let status = include_str!("../../../examples/bitwise/page_flags/status.rb");
    let main = include_str!("../../../examples/bitwise/page_flags/main.rb")
        .lines()
        .filter(|line| !line.starts_with("mod ") && !line.starts_with("use "))
        .collect::<Vec<_>>()
        .join("\n");
    let p = mir(&format!("{codec}\n{status}\n{main}"));
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    assert_eq!(
        rable_semantics::execute(&p, "main", &[], 100_000),
        rable_semantics::Outcome::Returned(rable_semantics::Value::U8(202))
    );
}
#[test]
fn actual_nibble_rotation_is_involution_but_not_linear_certifiable() {
    let p = mir(include_str!(
        "../../../examples/bitwise/linear_unsupported.rb"
    ));
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    assert!(certify_linear(&p).is_err());
}
#[test]
fn finite_result_equality_with_out_of_range_math_is_false_not_modular() {
    for source in [
        "fn f(x:u8)->u8 requires{x==0} ensures{result!=(x+255+2)}{return x|1;}",
        "fn f(x:u8)->u8 requires{x==255} ensures{result!=x+1}{return x&1;}",
        "fn f(x:i8)->i8 requires{x==127} ensures{result!=x+127}{return x<<1;}",
    ] {
        let p = mir(source);
        let r = verify(&p);
        assert!(r.verified.is_some(), "{source} {:?}", r.findings);
    }
    let p = mir("fn f(x:u8)->u8 requires{x==255} ensures{result==x+2}{return x&1;}");
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(|f| f.verdict == Verdict::Refuted),
        "{:?}",
        r.findings
    );
}
#[test]
fn inaccurate_bit_frame_contract_refuted_not_proved() {
    let p = mir("fn f(x:u8)->u8 requires{x==0} ensures{(result&32)==0}{return x|32;}");
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(|f| f.verdict == Verdict::Refuted),
        "{:?}",
        r.findings
    );
    let p = mir("fn f(x:u8)->bool requires{x==255} ensures{((x+1)&1)==0}{return true;}");
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(
        r.findings
            .iter()
            .any(|f| f.verdict == Verdict::Refuted && f.obligation.contains("definedness")),
        "{:?}",
        r.findings
    );
}

#[test]
fn dynamic_store_does_not_reuse_stale_word_metadata() {
    let p = mir(
        "fn f(i:u64)->u8 requires{i<2} ensures{i!=0 || result==0} ensures{i!=1 || result==32}{let mut a:[u8;2]=[0,0];let word:u8=1|32;a[i]=word;return a[1]&32;}",
    );
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    for (i, expected) in [(0, 0), (1, 32)] {
        assert_eq!(
            rable_semantics::execute(&p, "f", &[rable_semantics::Value::U64(i)], 100_000),
            rable_semantics::Outcome::Returned(rable_semantics::Value::U8(expected))
        );
    }
}

#[test]
fn conditional_record_array_word_equality_keeps_exact_integer_interpretation() {
    let source = r#"
        struct Buffer { data: [u16; 4] }
        #[total] fn update(s: Buffer, i: u64, count: u64, mask: u16) -> Buffer
            requires { i == 1 && count == 3 }
            ensures { result.data[i] == (old(s).data[i] ^ (mask << count)) }
            ensures { result.data[0] == old(s).data[0] }
        {
            let mut next: Buffer = s;
            next.data[i] = next.data[i] ^ (mask << count);
            return next;
        }
    "#;
    let report = verify(&mir(source));
    assert!(report.verified.is_some(), "{:?}", report.findings);
    // Exact equality must not degrade to a modular comparator or assume
    // the selected old value survived a dynamic store.
    let wrong = source.replace("(old(s).data[i] ^ (mask << count))", "old(s).data[i]");
    let report = verify(&mir(&wrong));
    assert!(report.verified.is_none());
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.verdict == Verdict::Refuted),
        "{:?}",
        report.findings
    );
}

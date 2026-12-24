use rable_logic::{Verdict, verify};
use rable_mir::{ExprKind, Program, Terminator, Ty, decode_program, encode_program, lower};
use rable_semantics::{Outcome, Value, execute};

const CELL: &str = "struct Cell{v:u8,flag:bool}";
const NESTED: &str =
    "struct Cell{v:u8,flag:bool} struct Nested{item:Cell,bytes:[u8;2],empty:[Cell;0]}";

fn mir(source: &str) -> Program {
    lower(&rable_syntax::parse(source).expect("parse fixture")).expect("lower fixture")
}
fn good(source: &str) -> Program {
    let program = mir(source);
    let p = decode_program(&encode_program(&program).unwrap()).unwrap();
    assert_eq!(p, program);
    let report = verify(&p);
    assert!(report.verified.is_some(), "{source}\n{:?}", report.findings);
    p
}
fn cell(v: u8, flag: bool) -> Value {
    Value::Record {
        name: "Cell".into(),
        fields: vec![Value::U8(v), Value::Bool(flag)],
    }
}

#[test]
fn same_nominal_record_equality_in_contracts_matches_reference_values() {
    let p = good(&format!(
        "{CELL} #[total] fn eq_spec(a:Cell,b:Cell,expected:bool)->bool requires{{(a==b)==expected}} ensures{{result==(a==b)}} ensures{{(!result)==(a!=b)}}{{return expected;}}"
    ));
    for a in [0, 1, 255] {
        for b in [0, 1, 255] {
            for x in [false, true] {
                for y in [false, true] {
                    let expected = a == b && x == y;
                    assert_eq!(
                        execute(
                            &p,
                            "eq_spec",
                            &[cell(a, x), cell(b, y), Value::Bool(expected)],
                            5000
                        ),
                        Outcome::Returned(Value::Bool(expected))
                    );
                }
            }
        }
    }
}

#[test]
fn recursive_product_and_array_frames_are_precise() {
    good(&format!(
        "{NESTED} #[total] fn identity(value:Nested)->Nested ensures{{result==old(value)}}{{return value;}} #[total] fn replace(a:Nested,x:Cell)->Nested ensures{{result.item==x && result.empty==old(a).empty && result.bytes[0]==old(a).bytes[0] && result.bytes[1]==old(a).bytes[1]}}{{let mut b:Nested=a;b.item=x;return b;}}"
    ));
    let p = good(&format!(
        "{CELL} #[total] fn set(a:[Cell;3],i:u64,x:Cell)->[Cell;3] requires{{i<3}} ensures{{result[i]==x}} ensures{{forall k:u64 in 0..3{{k==i || result[k]==old(a)[k]}}}}{{let mut b:[Cell;3]=a;b[i]=x;return b;}} #[total] fn unchanged(a:[Cell;3])->[Cell;3] ensures{{result==old(a)}}{{return a;}}"
    ));
    for i in 0..3 {
        let before = vec![cell(1, false), cell(2, true), cell(255, true)];
        let item = cell(42, false);
        let mut after = before.clone();
        after[i] = item.clone();
        assert_eq!(
            execute(
                &p,
                "set",
                &[Value::Array(before), Value::U64(i as u64), item],
                5000
            ),
            Outcome::Returned(Value::Array(after))
        );
    }
}

#[test]
fn zero_width_same_type_and_aggregate_payload_guard() {
    let p = good(&format!(
        "{CELL} #[total] fn empty(a:[Cell;0],b:[Cell;0])->bool ensures{{a==b && result}}{{return true;}} enum Maybe{{None,Some(Cell)}} #[total] fn wrap(a:Cell,b:bool)->Maybe ensures{{is_variant(result,Maybe::Some)==b}} ensures{{!b || payload(result,Maybe::Some,0)==a}}{{if b{{return Maybe::Some(a);}}return Maybe::None;}}"
    ));
    assert_eq!(
        execute(
            &p,
            "empty",
            &[Value::Array(vec![]), Value::Array(vec![])],
            5000
        ),
        Outcome::Returned(Value::Bool(true))
    );
    assert_eq!(
        execute(&p, "wrap", &[cell(7, true), Value::Bool(false)], 5000),
        Outcome::Returned(Value::Sum {
            name: "Maybe".into(),
            variant: "None".into(),
            fields: vec![]
        })
    );
    assert_eq!(
        execute(&p, "wrap", &[cell(7, true), Value::Bool(true)], 5000),
        Outcome::Returned(Value::Sum {
            name: "Maybe".into(),
            variant: "Some".into(),
            fields: vec![cell(7, true)]
        })
    );
}

#[test]
fn false_contracts_require_concrete_reference_replay() {
    for source in [
        format!(
            "{CELL} #[total] fn f(a:Cell)->Cell requires{{a.v==1 && a.flag}} ensures{{result==old(a)}}{{return new Cell{{v:1,flag:false}};}}"
        ),
        format!(
            "{CELL} #[total] fn f(a:[Cell;1],i:u64)->bool requires{{i==1}} ensures{{a[0]==a[i]}}{{return true;}}"
        ),
        format!(
            "{CELL} enum Maybe{{None,Some(Cell)}} #[total] fn f(a:Cell)->Maybe ensures{{payload(result,Maybe::Some,0)==a}}{{return Maybe::None;}}"
        ),
        format!(
            "{CELL} #[total] fn f(a:Cell,b:Cell)->bool requires{{a.v==2 && b.v==2 && a.flag && b.flag}} ensures{{a!=b}}{{return true;}}"
        ),
    ] {
        let r = verify(&mir(&source));
        assert!(r.verified.is_none());
        assert!(
            r.findings.iter().any(|f| f.verdict == Verdict::Refuted),
            "{source}\n{:?}",
            r.findings
        );
    }
}

#[test]
fn source_runtime_and_other_nominal_shapes_stay_unsupported() {
    for source in [
        format!("{CELL} fn f(a:Cell,b:Cell)->bool{{return a==b;}}"),
        format!(
            "{CELL} struct Other{{v:u8,flag:bool}} fn f(a:Cell,b:Other)->bool ensures{{a==b}}{{return true;}}"
        ),
        format!(
            "{CELL} struct Other{{v:u8,flag:bool}} fn f(a:[Cell;0],b:[Other;0])->bool ensures{{a==b}}{{return true;}}"
        ),
        format!(
            "{CELL} enum Maybe{{None,Some(Cell)}} fn f(a:Maybe,b:Maybe)->bool ensures{{a==b}}{{return true;}}"
        ),
    ] {
        let ast = rable_syntax::parse(&source).expect("parse negative");
        assert!(lower(&ast).is_err(), "{source}");
    }
}

#[test]
fn raw_ghost_does_not_escape_specification_and_checks_exact_nominal_shape() {
    let p = good(&format!(
        "{CELL} struct Other{{v:u8,flag:bool}} #[total] fn f(a:Cell,b:Cell,c:Other)->bool requires{{a==b}} ensures{{result}}{{return true;}}"
    ));
    assert!(matches!(
        p.functions[0].requires[0].kind,
        ExprKind::ValueEq(..)
    ));
    for change in 0..4 {
        let mut bad = p.clone();
        let f = &mut bad.functions[0];
        let ghost = f.requires[0].clone();
        match change {
            0 => {
                let mut dead = f.blocks[0].clone();
                dead.terminator = Terminator::Return(ghost);
                f.blocks.push(dead);
            }
            1 => {
                let other = f.params[2];
                let ExprKind::ValueEq(_, right) = &mut f.requires[0].kind else {
                    unreachable!()
                };
                right.ty = f.locals[other].ty.clone();
                right.kind = ExprKind::Local(other);
            }
            2 => {
                let ExprKind::ValueEq(_, right) = &mut f.requires[0].kind else {
                    unreachable!()
                };
                // Forged record constructor without fields; structural
                // artifact decoding does not grant validity.
                right.kind = ExprKind::Record(vec![]);
            }
            _ => f.requires[0].ty = Ty::U8,
        }
        let decoded = decode_program(&encode_program(&bad).unwrap()).unwrap();
        assert!(verify(&decoded).verified.is_none(), "change {change}");
        let other = Value::Record {
            name: "Other".into(),
            fields: vec![Value::U8(7), Value::Bool(true)],
        };
        assert!(
            matches!(
                execute(&decoded, "f", &[cell(7, true), cell(7, true), other], 5000),
                Outcome::Trapped(_)
            ),
            "change {change}"
        );
    }
}

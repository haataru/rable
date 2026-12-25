use rable_logic::{Verdict, verify};
use rable_mir::lower;

const SOURCE: &str = r#"
const ZERO:u64=0;
const TWO:u64=2;
const ALIAS:u64=TWO;
struct Cell<T,const N:u64>{values:[T;N],live:bool}
struct Packet<T,const N:u64>{cell:Cell<T,const N>, fixed:Cell<T,const 1>,tag:u8}

#[total] fn echo<T,const N:u64>(packet:Packet<T,const N>)->Packet<T,const N>
ensures{result==old(packet)}
{return packet;}

#[total] fn zero()->Packet<i16,const ZERO>
ensures{result.cell.values.len()==0 && result.cell.live &&
        result.fixed.values[0]==-1 && !result.fixed.live && result.tag==0}
{
 let p:Packet<i16,const 0> = new Packet<i16,const ZERO>{
   cell:new Cell<i16,const ZERO>{values:[],live:true},
   fixed:new Cell<i16,const 1>{values:[-1],live:false},tag:0};
 return echo::<i16,const ZERO>(p);
}

#[total] fn two()->Packet<i16,const ALIAS>
ensures{result.cell.values[0]==-32768 && result.cell.values[1]==32767 &&
        result.cell.live && result.fixed.values[0]==-12 &&
        result.fixed.live && result.tag==2}
{
 let p:Packet<i16,const TWO> = new Packet<i16,const ALIAS>{
   cell:new Cell<i16,const 2>{values:[-32768,32767],live:true},
   fixed:new Cell<i16,const 1>{values:[-12],live:true},tag:2};
 return echo::<i16,const ALIAS>(p);
}

#[total] fn main()->bool ensures{result}
{
 let a:Packet<i16,const 0> = zero();
 let b:Packet<i16,const TWO> = two();
 return a.cell.values.len()==0 && a.cell.live && a.fixed.values[0]==-1 &&
        b.cell.values[0]==-32768 && b.cell.values[1]==32767 &&
        b.fixed.values[0]==-12 && b.tag==2;
}
"#;

#[test]
fn nested_const_record_return_contracts_compose_through_closed_helpers() {
    let program = lower(&rable_syntax::parse(SOURCE).unwrap()).expect("source");
    let report = verify(&program);
    assert!(report.verified.is_some(), "{:?}", report.findings);
    let params = program
        .functions
        .iter()
        .filter(|f| !f.params.is_empty())
        .map(|f| &f.locals[f.params[0]].ty)
        .collect::<Vec<_>>();
    assert_eq!(params.len(), 2);
    assert_ne!(params[0], params[1]);

    for (function, before, after) in [
        (
            "two",
            "result.cell.values[1]==32767",
            "result.cell.values[1]==32766",
        ),
        (
            "zero",
            "result.cell.values.len()==0",
            "result.cell.values.len()==1",
        ),
    ] {
        let wrong = SOURCE.replace(before, after);
        let program = lower(&rable_syntax::parse(&wrong).unwrap()).expect("false contract source");
        let report = verify(&program);
        assert!(report.verified.is_none());
        assert!(
            report
                .findings
                .iter()
                .any(|finding| finding.function == function && finding.verdict == Verdict::Refuted),
            "{:?}",
            report.findings
        );
    }
    let wrong = SOURCE.replace(
        "return echo::<i16,const ALIAS>(p);",
        "return echo::<i16,const ZERO>(p);",
    );
    assert!(
        lower(&rable_syntax::parse(&wrong).unwrap()).is_err(),
        "distinct const specialization accepted"
    );
}

use rable_mir::Ty;
use rable_mir::owned_sequence::*;

fn lower(text: &str) -> Result<SequenceModule, Vec<rable_syntax::Diagnostic>> {
    lower_module(&rable_syntax::parse(text)?)
}
fn rejects(text: &str, needle: &str) {
    let diagnostics = lower(text).unwrap_err();
    assert!(
        diagnostics.iter().any(|d| d.message.contains(needle)),
        "expected {needle:?}, got {diagnostics:?}"
    );
}

const RECORD: &str = r#"
struct Sample<T,const N:u64>{tick:u64,reading:T,tags:[u8;N]}
#[verified] fn save(value:Sample<i16,const 2>)->Sample<i16,const 2> effects [Alloc]
ensures{result==value || result==new Sample<i16,const 2>{tick:0,reading:0,tags:[0,0]}}
{
 let mut v:Vec<Sample<i16,const 2>>=vec_empty::<Sample<i16,const 2>>();
 let ready:bool=vec_try_reserve(&mut v,1);
 if ready {
  let added:bool=vec_try_push(&mut v,value);
  match vec_try_pop(&mut v) {
   Option::<Sample<i16,const 2>>::Some(previous)=>{vec_drop(v);return previous;},
   Option::<Sample<i16,const 2>>::None=>{vec_drop(v);return value;},
  }
 } else {vec_drop(v);return new Sample<i16,const 2>{tick:0,reading:0,tags:[0,0]};}
}
#[verified] fn twice(value:Sample<i16,const 2>)->Sample<i16,const 2> effects [Alloc]
ensures{result==value || result==new Sample<i16,const 2>{tick:0,reading:0,tags:[0,0]}}
{
 let mut next:Sample<i16,const 2>=save(value);
 next=save(next);
 return next;
}
#[verified] fn main()->Sample<i16,const 2> effects [Alloc]
ensures{result==new Sample<i16,const 2>{tick:7,reading:-32768,tags:[1,255]} ||
        result==new Sample<i16,const 2>{tick:0,reading:0,tags:[0,0]}}
{
 let mut anchor:Vec<u8>=vec_empty::<u8>();
 let input:Sample<i16,const 2>=new Sample<i16,const 2>{reading:-32768,tick:7,tags:[1,255]};
 let answer:Sample<i16,const 2>=twice(input);
 vec_drop(anchor);
 return answer;
}
"#;

#[test]
fn shared_nominal_catalog_and_parameter_results_and_repeated_call() {
    let p = lower(RECORD).unwrap();
    let main = &p.functions[p.entry];
    let save = &p.functions[0];
    let twice = &p.functions[1];
    let shape = main.result.copy_result().flatten().unwrap();
    let Ty::Record { fields, .. } = &p.shapes[shape] else {
        panic!()
    };
    assert_eq!(
        fields,
        &[
            ("tick".into(), Ty::U64),
            ("reading".into(), Ty::I16),
            ("tags".into(), Ty::Array(Box::new(Ty::U8), 2)),
        ]
    );
    assert_eq!(save.result, FunctionResult::Copy(shape));
    assert_eq!(twice.result, FunctionResult::Copy(shape));
    assert_eq!(
        save.locals[save.params[0]],
        LocalDecl {
            kind: LocalKind::Value(shape),
            mutable: false
        }
    );
    assert_eq!(
        save.returns.copy_alternatives().unwrap()[0],
        ReturnAlternative::Param(save.params[0])
    );
    assert_eq!(
        twice.returns.copy_alternatives().unwrap()[0],
        ReturnAlternative::Param(twice.params[0])
    );
    assert!(matches!(twice.blocks[0].ops.as_slice(), [
        Op::Call { callee: 0, dest: CallDest::Copy(first), .. },
        Op::Call { callee: 0, args, dest: CallDest::Copy(second) }
    ] if first == second && *args == [CallArg::Copy(Operand::Local(*first))]));
    assert!(
        save.blocks
            .iter()
            .any(|b| matches!(b.exit, Exit::TryPop { .. }))
    );
    let checked = check_module(&p).unwrap();
    assert_eq!((checked.peak_owners, checked.call_depth), (2, 3));
    assert!(lower_source(&rable_syntax::parse(RECORD).unwrap()).is_err());
}

const UNIT: &str = r#"
#[verified] fn echo(v:[u8;0])->[u8;0] effects [] ensures{result==v}
{ return v; }
#[verified] fn inspect(v:[u8;0]) effects [Alloc] ensures{true}
{
 let copy:[u8;0]=echo(v);
 let mut q:Vec<[u8;0]>=vec_empty::<[u8;0]>();
 let ready:bool=vec_try_reserve(&mut q,1);
 if ready {let ok:bool=vec_try_push(&mut q,copy);} else {}
 vec_drop(q);
 return;
}
#[verified] fn main()->u64 effects [Alloc] ensures{result==3}
{
 let v:[u8;0]=[];
 inspect(v);
 return 3;
}
"#;

#[test]
fn unit_and_zero_width_copy_helper() {
    let p = lower(UNIT).unwrap();
    let main = &p.functions[p.entry];
    assert!(matches!(
        main.blocks[0].ops.last(),
        Some(Op::Call {
            callee: 1,
            dest: CallDest::Unit,
            ..
        })
    ));
    let inspect = &p.functions[1];
    assert_eq!(inspect.returns, ReturnRelation::Unit);
    assert!(matches!(
        inspect.blocks[0].ops.first(),
        Some(Op::Call {
            callee: 0,
            dest: CallDest::Copy(_),
            ..
        })
    ));
    assert_eq!(p.functions[0].effects, []);
    assert_eq!(check_module(&p).unwrap().call_depth, 3);
}

#[test]
fn exact_signatures_effects_and_contracts() {
    rejects(
        &UNIT.replace("fn echo(v:", "fn echo(mut v:"),
        "distinct immutable copy, owner or scoped loan bindings",
    );
    rejects(
        &UNIT.replace("fn echo(v:[u8;0])", "fn echo(v:Vec<u8>)"),
        "expected complete owned sequence literal",
    );
    rejects(
        &UNIT
            .replace("-> [u8;0]", "-> Vec<u8>")
            .replace("->[u8;0]", "->Vec<u8>"),
        "exactly two ensures",
    );
    rejects(
        &UNIT.replace("ensures{result==v}", "requires{false} ensures{result==v}"),
        "no precondition",
    );
    rejects(
        &UNIT.replace(
            "effects [] ensures{result==v}",
            "effects [Alloc] ensures{result==v}",
        ),
        "InvalidEffect",
    );
    rejects(
        &UNIT.replace("inspect(v);", "let x:u64=inspect(v);"),
        "exact copy destination",
    );
    rejects(
        &UNIT.replace("inspect(v);", "echo(v);"),
        "exact copy destination",
    );
    rejects(
        &UNIT.replace("inspect(v);", "inspect(echo(v));"),
        "expected complete",
    );
    rejects(&UNIT.replace("inspect(v);", "inspect();"), "argument count");
    rejects(&UNIT.replace("inspect(v);", "main();"), "entry function");
    rejects(
        &UNIT.replace("inspect(v);", "unknown(v);"),
        "unknown or unsupported",
    );
    rejects(
        &UNIT.replace("inspect(v);", "inspect(3);"),
        "integer literal outside exact",
    );
}

#[test]
fn relation_is_retained_not_assumed_and_cleanup_is_checked() {
    // False helper postconditions are proof obligations, not lowering
    // failures or implicitly assumed facts.
    let p = lower(&RECORD.replace(
        "result==value ||",
        "result==new Sample<i16,const 2>{tick:88,reading:1,tags:[1,1]} ||",
    ))
    .unwrap();
    assert!(matches!(
        p.functions[0].returns.copy_alternatives().unwrap()[0],
        ReturnAlternative::Literal(_)
    ));
    rejects(
        &RECORD.replace("vec_drop(v);return previous;", "return previous;"),
        "OutstandingOwner",
    );
    rejects(
        &RECORD.replace("next=save(next);", "next=twice(next);"),
        "CallCycle",
    );
}

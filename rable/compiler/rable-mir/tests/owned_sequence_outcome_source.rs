use rable_mir::Ty;
use rable_mir::owned_sequence::*;

fn lower(s: &str) -> Result<(SequenceProgram, Vec<Option<Value>>), Vec<rable_syntax::Diagnostic>> {
    lower_source(&rable_syntax::parse(s)?)
}
fn rejects(s: &str, needle: &str) {
    let d = lower(s).unwrap_err();
    assert!(
        d.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {d:?} for {s}"
    );
}
const RECORD: &str = r#"
struct Sample<T>{tick:u64,reading:T}
#[verified] fn main()->Sample<u16> effects [Alloc]
ensures{result==new Sample<u16>{tick:9,reading:7}||result==new Sample<u16>{tick:0,reading:0}}
{
 let mut v:Vec<Sample<u16>>=vec_empty::<Sample<u16>>();
 let ok:bool=vec_try_reserve(&mut v,1);
 if ok {} else {vec_drop(v);return new Sample<u16>{tick:0,reading:0};}
 let pushed:bool=vec_try_push(&mut v,new Sample<u16>{tick:9,reading:7});
 match vec_try_replace(&mut v,0,new Sample<u16>{reading:8,tick:10}) {
   Option::<Sample<u16>>::None=>{vec_drop(v);return new Sample<u16>{tick:0,reading:0};},
   Option::<Sample<u16>>::Some(previous)=>{vec_drop(v);return previous;},
 }
}
"#;
#[test]
fn actual_generic_replace_exit_and_some_only_result_slot() {
    let (p, a) = lower(RECORD).unwrap();
    let result = p.result.unwrap();
    let Ty::Record { name, fields } = &p.shapes[result] else {
        panic!()
    };
    assert_eq!(
        fields,
        &[("tick".into(), Ty::U64), ("reading".into(), Ty::U16)]
    );
    assert_eq!(
        a,
        [
            Some(Value::Record {
                name: name.clone(),
                fields: vec![Value::U64(9), Value::U16(7)]
            }),
            Some(Value::Record {
                name: name.clone(),
                fields: vec![Value::U64(0), Value::U16(0)]
            })
        ]
    );
    let (owner, index, value, dest, some_block, none_block) = p
        .blocks
        .iter()
        .find_map(|b| match &b.exit {
            Exit::TryReplace {
                owner,
                index,
                value,
                dest,
                some_block,
                none_block,
            } => Some((*owner, index, value, *dest, *some_block, *none_block)),
            _ => None,
        })
        .unwrap();
    assert!(matches!(
        index,
        Operand::Literal {
            value: Value::U64(0),
            ..
        }
    ));
    assert_eq!(
        *value,
        Operand::Literal {
            shape: result,
            value: Value::Record {
                name: name.clone(),
                fields: vec![Value::U64(10), Value::U16(8)]
            }
        }
    );
    assert_eq!(
        p.locals[dest],
        LocalDecl {
            kind: LocalKind::Value(result),
            mutable: false
        }
    );
    assert_eq!(p.blocks[some_block].ops, [Op::Drop { owner }]);
    assert_eq!(
        p.blocks[some_block].exit,
        Exit::Return(Some(Operand::Local(dest)))
    );
    assert_eq!(p.blocks[none_block].ops, [Op::Drop { owner }]);
    assert_eq!(
        p.blocks[none_block].exit,
        Exit::Return(Some(Operand::Literal {
            shape: result,
            value: a[1].clone().unwrap()
        }))
    );
    assert_eq!(check(&p).unwrap().peak_owners, 1);
}
const NESTED: &str = r#"
#[verified] fn main()->i16 effects [Alloc] ensures{result==-7||result==0}
{
 let mut v:Vec<i16>=vec_empty::<i16>();
 let ready:bool=vec_try_reserve(&mut v,1);
 if ready {} else {vec_drop(v);return 0;}
 let pushed:bool=vec_try_push(&mut v,-7);
 let mut result_value:i16=0;
 match vec_try_pop(&mut v) {
    Option::<i16>::Some(previous)=>{
       result_value=previous;
       match vec_try_replace(&mut v,0,9) {
         Option::<i16>::Some(other)=>{result_value=other;},
         Option::<i16>::None=>{}
       }
    },
    Option::<i16>::None=>{result_value=0;}
 }
 let count:u64=vec_len(&v);
 vec_drop(v);
 return result_value;
}
"#;
#[test]
fn nested_matches_join_outer_copy_without_releasing_owner() {
    let (p, _) = lower(NESTED).unwrap();
    let dests = p
        .blocks
        .iter()
        .filter_map(|b| match b.exit {
            Exit::TryPop { dest, .. } | Exit::TryReplace { dest, .. } => Some(dest),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(dests.len(), 2);
    assert_ne!(dests[0], dests[1]);
    assert!(dests.iter().all(|id| !p.locals[*id].mutable));
    assert_eq!(
        p.blocks
            .iter()
            .flat_map(|b| &b.ops)
            .filter(|op| matches!(op, Op::Drop { .. }))
            .count(),
        2
    );
    assert!(check(&p).is_ok());
}
#[test]
fn exact_pattern_modes_arity_and_scope_reject() {
    rejects(
        &RECORD.replace("Option::<Sample<u16>>::None", "Option::<Sample<i16>>::None"),
        "exact owner element type",
    );
    rejects(
        &RECORD.replace(
            "Option::<Sample<u16>>::Some(previous)",
            "Option::<Sample<u16>>::Some",
        ),
        "Some(value) or None",
    );
    rejects(
        &RECORD.replace(
            "Option::<Sample<u16>>::None",
            "Option::<Sample<u16>>::Some(x)",
        ),
        "duplicate Some",
    );
    rejects(
        &RECORD.replace(
            "Option::<Sample<u16>>::None=>{vec_drop(v);return new Sample<u16>{tick:0,reading:0};},",
            "",
        ),
        "exactly Some and None",
    );
    rejects(
        &RECORD.replace("vec_try_replace(&mut v,0,", "vec_try_replace(&v,0,"),
        "wrong borrow mode",
    );
    rejects(
        &RECORD.replace("vec_try_replace(&mut v,0,", "vec_try_replace(&mut v,true,"),
        "complete owned sequence literal",
    );
    rejects(
        &RECORD.replace(
            "new Sample<u16>{reading:8,tick:10})",
            "new Sample<i16>{reading:8,tick:10})",
        ),
        "wrong exact concrete nominal type",
    );
    rejects(
        &RECORD.replace(
            "return new Sample<u16>{tick:0,reading:0};},",
            "return previous;},",
        ),
        "unknown owned sequence local",
    );
    rejects(
        &RECORD.replace(
            "vec_drop(v);return previous;",
            "previous=new Sample<u16>{tick:0,reading:0};vec_drop(v);return previous;",
        ),
        "immutable local assignment",
    );
    rejects(&RECORD.replace("vec_drop(v);return previous;","let previous:Sample<u16>=new Sample<u16>{tick:0,reading:0};vec_drop(v);return previous;"),"duplicate local declaration");
    rejects(
        &NESTED.replace("return result_value;", "return previous;"),
        "unknown owned sequence local",
    );
    rejects(
        &NESTED.replace(
            "Option::<i16>::None=>{result_value=0;}",
            "Option::<i16>::None=>{vec_drop(v);result_value=0;}",
        ),
        "incoming branches",
    );
}
#[test]
fn typed_option_marker_is_only_immediate_outcome_match() {
    let wrap = |body: &str| {
        format!(
            "#[verified] fn main() effects [Alloc] ensures{{true}}{{let mut v:Vec<u8>=vec_empty::<u8>();{body}vec_drop(v);return;}}"
        )
    };
    for bad in [
        "let r:Option<u8>=vec_try_pop(&mut v);",
        "let b:bool=vec_try_pop(&mut v);",
        "vec_try_pop(&mut v);",
        "match vec_len(&v){Option::<u8>::Some(x)=>{},Option::<u8>::None=>{}}",
        "match vec_try_replace(&mut v,true,1){Option::<u8>::Some(x)=>{},Option::<u8>::None=>{}}",
    ] {
        assert!(lower(&wrap(bad)).is_err(), "{bad}");
    }
    assert!(lower(&wrap("match vec_try_pop(&mut v){Option::<u8>::None=>{},Option::<u8>::Some(x)=>{let copied:u8=x;}}")).is_ok());
    let p = rable_syntax::parse(RECORD).unwrap();
    assert!(rable_mir::lower(&p).is_err());
    assert!(rable_mir::resource_program::lower_source(&p).is_err());
    assert!(rable_mir::byte_buffer::lower_source_multi(&p).is_err());
}

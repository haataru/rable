use rable_mir::Ty;
use rable_mir::owned_sequence::*;
const SAMPLE: &str = include_str!("fixtures/owned_sequence_sample.rb");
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
#[test]
fn concrete_generic_record_source_maps_exact_actual_graph() {
    let (p, allowed) = lower(SAMPLE).unwrap();
    let result = p.result.unwrap();
    let Ty::Record { name, fields } = &p.shapes[result] else {
        panic!()
    };
    assert!(
        name.starts_with("__rable_mono_record_") || name.starts_with("__rable_mono_"),
        "{name}"
    );
    assert_eq!(
        fields,
        &[("tick".into(), Ty::U64), ("reading".into(), Ty::U16)]
    );
    assert_eq!(
        allowed,
        vec![
            Some(Value::Record {
                name: name.clone(),
                fields: vec![Value::U64(9), Value::U16(7)]
            }),
            Some(Value::Record {
                name: name.clone(),
                fields: vec![Value::U64(0), Value::U16(0)]
            }),
        ]
    );
    let ops = p.blocks.iter().flat_map(|b| &b.ops).collect::<Vec<_>>();
    assert_eq!(
        ops.iter().filter(|o| matches!(o, Op::Empty { .. })).count(),
        1
    );
    assert_eq!(
        ops.iter()
            .filter(|o| matches!(o, Op::ReserveTo { .. }))
            .count(),
        1
    );
    assert_eq!(
        ops.iter().filter(|o| matches!(o, Op::Push { .. })).count(),
        1
    );
    assert_eq!(ops.iter().filter(|o| matches!(o, Op::At { .. })).count(), 1);
    assert_eq!(
        ops.iter().filter(|o| matches!(o, Op::Move { .. })).count(),
        1
    );
    assert_eq!(
        ops.iter().filter(|o| matches!(o, Op::Drop { .. })).count(),
        3
    );
    assert!(ops.iter().any(|o|matches!(o,Op::Copy{value:Operand::Literal{shape,value:Value::Record{fields,..}},..} if *shape==result&&fields==&vec![Value::U64(9),Value::U16(7)])));
    assert_eq!(check(&p).unwrap().shapes[result].cap, 32);
    assert_eq!((p, allowed), lower(SAMPLE).unwrap());
}
#[test]
fn signed_scalar_and_zero_array_with_exact_literal_type() {
    let (p,a)=lower("#[verified] fn main()->i8 effects [Alloc] ensures{result==-128||result==0}{let mut v:Vec<i8>=vec_empty::<i8>();let ok:bool=vec_try_reserve(&mut v,1);if ok{let good:bool=vec_try_push(&mut v,-128);let x:i8=vec_at(&v,0);vec_drop(v);return x;}else{vec_drop(v);return 0;}}").unwrap();
    assert_eq!(p.shapes[p.result.unwrap()], Ty::I8);
    assert_eq!(a, [Some(Value::I8(i8::MIN)), Some(Value::I8(0))]);
    let (p,a)=lower("#[verified] fn main()->[u8;0] effects [Alloc] ensures{result==[]}{let mut v:Vec<[u8;0]>=vec_empty::<[u8;0]>();let ok:bool=vec_try_reserve(&mut v,1);if ok{let good:bool=vec_try_push(&mut v,[]);let x:[u8;0]=vec_at(&v,0);vec_drop(v);return x;}else{vec_drop(v);return [];}}").unwrap();
    assert_eq!(check(&p).unwrap().shapes[p.result.unwrap()].cap, 64);
    assert_eq!(a, [Some(Value::Array(vec![]))]);
}
#[test]
fn concrete_const_record_specialization_and_module_constants() {
    let source = r#"
const CAP:u64=2;
const X:i16=-12;
struct Packet<T,const N:u64>{reading:T,flags:[u8;N]}
#[verified] fn main()->Packet<i16,const CAP> effects [Alloc]
ensures {result==new Packet<i16,const CAP>{reading:-12,flags:[1,2]}}
{
 let item:Packet<i16,const CAP>=new Packet<i16,const CAP>{flags:[1,2],reading:X};
 let mut v:Vec<Packet<i16,const CAP>>=vec_empty::<Packet<i16,const CAP>>();
 let ok:bool=vec_try_reserve(&mut v,1);
 if ok {let done:bool=vec_try_push(&mut v,item);let mut observed:Packet<i16,const CAP>=vec_at(&v,0);observed=item;vec_drop(v);return observed;}
 else {vec_drop(v);return item;}
}
"#;
    let (p, a) = lower(source).unwrap();
    let ty = &p.shapes[p.result.unwrap()];
    let Ty::Record { fields, .. } = ty else {
        panic!()
    };
    assert_eq!(
        fields,
        &[
            ("reading".into(), Ty::I16),
            ("flags".into(), Ty::Array(Box::new(Ty::U8), 2))
        ]
    );
    assert_eq!(check(&p).unwrap().shapes[p.result.unwrap()].cap, 21);
    validate_value(ty, a[0].as_ref().unwrap()).unwrap();
    rejects(
        &source.replace("const X:i16=-12", "const X:i32=-12"),
        "constant has different exact type",
    );
}
#[test]
fn exact_record_constructor_and_generic_owner_mismatches_reject() {
    rejects(
        &SAMPLE.replace(
            "new Sample<u16>{reading:7,tick:9}",
            "new Sample<u16>{reading:7}",
        ),
        "missing initializer",
    );
    rejects(
        &SAMPLE.replace(
            "new Sample<u16>{reading:7,tick:9}",
            "new Sample<u16>{reading:7,tick:9,tick:10}",
        ),
        "duplicate initializer",
    );
    rejects(
        &SAMPLE.replace(
            "new Sample<u16>{reading:7,tick:9}",
            "new Sample<u16>{reading:7,other:9}",
        ),
        "unknown field",
    );
    rejects(
        &SAMPLE.replace(
            "new Sample<u16>{reading:7,tick:9}",
            "new Sample<u16>{reading:65536,tick:9}",
        ),
        "literal outside",
    );
    rejects(
        &SAMPLE.replace("vec_empty::<Sample<u16>>()", "vec_empty::<Sample<i16>>()"),
        "type argument differs",
    );
    rejects(
        &SAMPLE.replace("let w:Vec<Sample<u16>> = v;", "let w:Vec<Sample<i16>> = v;"),
        "move must preserve exact",
    );
    rejects(
        &SAMPLE.replace(
            "let observed:Sample<u16> = vec_at",
            "let observed:Sample<i16> = vec_at",
        ),
        "result must match exact",
    );
    rejects(
        &format!("struct Vec{{x:u8}} {SAMPLE}"),
        "reserved owned sequence nominal",
    );
}
#[test]
fn owner_cleanup_and_source_scope_fail_closed() {
    rejects(
        &SAMPLE.replace("vec_at(&w,0)", "vec_at(&v,0)"),
        "use after move",
    );
    rejects(
        &SAMPLE.replace("vec_drop(w);", "vec_drop(w); vec_drop(w);"),
        "use after move",
    );
    rejects(&SAMPLE.replace("vec_drop(w);", ""), "OutstandingOwner");
    rejects(
        &SAMPLE.replace("let mut v:Vec", "let v:Vec"),
        "immutable owner",
    );
    rejects(
        &SAMPLE.replace("vec_try_push(&mut v,item)", "vec_try_push(&v,item)"),
        "wrong borrow mode",
    );
    rejects(
        &SAMPLE.replace(
            "if ready {}",
            "if ready {let leaked:Vec<u8>=vec_empty::<u8>();}",
        ),
        "live branch-local owner",
    );
    rejects(
        &SAMPLE.replace("if ready {}", "if ready {vec_drop(v);}"),
        "use after move",
    );
    rejects(
        &SAMPLE.replace("vec_at(&w,0)", "vec_at(&w,0).tick"),
        "complete owned sequence literal",
    );
}
#[test]
fn result_relation_is_declared_and_unsupported_source_not_erased() {
    rejects(
        &SAMPLE.replace("result == new Sample<u16>{tick:0,reading:0}", "true"),
        "requires result ==",
    );
    rejects(
        &SAMPLE.replace("effects [Alloc]", "effects [Alloc,Io]"),
        "exactly effects",
    );
    rejects(
        &SAMPLE.replace(
            "let ready:bool = vec_try_reserve(&mut v,1);",
            "{let ready:bool = vec_try_reserve(&mut v,1);}",
        ),
        "unsupported statement",
    );
    rejects(
        &SAMPLE.replace("if ready {}", "if ready == true {}"),
        "complete owned sequence literal",
    );
    rejects(
        &SAMPLE.replace("vec_try_push(&mut v,item)", "other(&mut v,item)"),
        "unsupported owned sequence primitive",
    );
    let ast = rable_syntax::parse(SAMPLE).unwrap();
    assert!(rable_mir::lower(&ast).is_err());
    assert!(rable_mir::resource_program::lower_source(&ast).is_err());
    assert!(rable_mir::byte_buffer::lower_source_multi(&ast).is_err());
    let byte = rable_syntax::parse(include_str!("fixtures/byte-buffer/closed-main.rb")).unwrap();
    assert!(rable_mir::byte_buffer::lower_source_multi(&byte).is_ok());
    assert!(rable_mir::resource_program::lower_source(&byte).is_ok());
}

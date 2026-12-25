//! Cross-profile source-level observations of ordinary initialized values.
//! This compares the two existing logical evaluators, not native execution
//! or their proof admission. Expected data is written independently.
use rable_mir::owned_sequence as seq;
use rable_mir::{Program, Ty};
use rable_semantics::owned_sequence_reference::{Completion, Event, run};
use rable_semantics::resource_reference::ReserveResponse as R;
use rable_semantics::{Outcome, Value as PureValue, execute};

const FUEL: u64 = 65_536;

fn pure(source: &str) -> Program {
    let ast = rable_syntax::parse(source).expect("pure fixture syntax");
    rable_mir::lower(&ast).unwrap_or_else(|d| panic!("pure lowering: {d:?}"))
}
fn sequence(source: &str) -> (seq::SequenceProgram, Vec<Option<seq::Value>>) {
    let ast = rable_syntax::parse(source).expect("sequence fixture syntax");
    seq::lower_source(&ast).unwrap_or_else(|d| panic!("sequence lowering: {d:?}"))
}

fn convert(value: &seq::Value) -> PureValue {
    use seq::Value as S;
    match value {
        S::I8(v) => PureValue::I8(*v),
        S::I16(v) => PureValue::I16(*v),
        S::I32(v) => PureValue::I32(*v),
        S::I64(v) => PureValue::I64(*v),
        S::U8(v) => PureValue::U8(*v),
        S::U16(v) => PureValue::U16(*v),
        S::U32(v) => PureValue::U32(*v),
        S::U64(v) => PureValue::U64(*v),
        S::Bool(v) => PureValue::Bool(*v),
        S::Record { name, fields } => PureValue::Record {
            name: name.clone(),
            fields: fields.iter().map(convert).collect(),
        },
        S::Array(items) => PureValue::Array(items.iter().map(convert).collect()),
    }
}

/// Expected field order and scalar payloads are explicit in each case.
/// Resolve only the nominal identity from the independently lowered type.
fn record(ty: &Ty, fields: Vec<PureValue>) -> PureValue {
    let Ty::Record {
        name,
        fields: declared,
    } = ty
    else {
        panic!("record expected: {ty:?}")
    };
    assert_eq!(declared.len(), fields.len());
    PureValue::Record {
        name: name.clone(),
        fields,
    }
}
fn array(items: Vec<PureValue>) -> PureValue {
    PureValue::Array(items)
}

fn common_value(
    declarations: &str,
    name: &str,
    literal: &str,
    other: &str,
    expected: impl FnOnce(&Ty) -> PureValue,
) -> Ty {
    let pure_source = format!(
        r#"
{declarations}
#[total] fn observe()->{name} {{
    let mut item:{name}={literal};
    let saved:{name}=item;
    item={other};
    return saved;
}}"#
    );
    let seq_source = format!(
        r#"
{declarations}
#[verified] fn main()->{name} effects [Alloc] ensures {{result=={literal}}}
{{
    let mut item:{name}={literal};
    let saved:{name}=item;
    let mut v:Vec<{name}>=vec_empty::<{name}>();
    let ready:bool=vec_try_reserve(&mut v,1);
    if ready {{
        let pushed:bool=vec_try_push(&mut v,item);
        item={other};
        let observed:{name}=vec_at(&v,0);
        vec_drop(v);
        return observed;
    }} else {{
        item={other};
        vec_drop(v);
        return saved;
    }}
}}"#
    );
    let p = pure(&pure_source);
    let f = p.functions.iter().find(|f| f.name == "observe").unwrap();
    let (s, allowed) = sequence(&seq_source);
    let exact = &s.shapes[s.result.unwrap()];
    assert_eq!(&f.ret, exact, "exact shape and nominal agreement: {name}");
    let expected = expected(exact);
    assert_eq!(
        execute(&p, "observe", &[], FUEL),
        Outcome::Returned(expected.clone())
    );
    assert_eq!(allowed.len(), 1);
    let typed = allowed[0].as_ref().unwrap();
    assert_eq!(convert(typed), expected);
    for response in [R::Available, R::Denied] {
        let r = run(&s, &[response], FUEL).unwrap();
        let Completion::Returned(Some(actual)) = &r.completion else {
            panic!("unexpected {r:?}")
        };
        assert_eq!(actual, typed);
        assert_eq!(convert(actual), expected);
        assert_eq!(r.reserves_consumed, 1);
        assert!(r.live.is_empty());
        let retired = r
            .steps
            .iter()
            .find_map(|step| match &step.event {
                Event::Drop { retired } => Some(retired),
                _ => None,
            })
            .unwrap();
        if response == R::Available {
            assert_eq!(retired.capacity, 1);
            assert_eq!(retired.initialized.as_slice(), std::slice::from_ref(typed));
            let read = r
                .steps
                .iter()
                .find_map(|step| match &step.event {
                    Event::At { value, .. } => Some(value),
                    _ => None,
                })
                .unwrap();
            assert_eq!(read.shape, s.result.unwrap());
            assert_eq!(&read.value, typed);
        } else {
            assert_eq!(retired.capacity, 0);
            assert!(retired.initialized.is_empty());
            assert!(
                !r.steps
                    .iter()
                    .any(|step| matches!(step.event, Event::At { .. }))
            );
        }
    }
    exact.clone()
}

#[test]
fn shared_scalar_widths_and_constant_literals() {
    let cases = [
        ("i8", "-128", "127", Ty::I8, PureValue::I8(i8::MIN)),
        ("i16", "-32768", "32767", Ty::I16, PureValue::I16(i16::MIN)),
        (
            "i32",
            "-2147483648",
            "2147483647",
            Ty::I32,
            PureValue::I32(i32::MIN),
        ),
        (
            "i64",
            "-9223372036854775808",
            "9223372036854775807",
            Ty::I64,
            PureValue::I64(i64::MIN),
        ),
        ("u8", "255", "0", Ty::U8, PureValue::U8(u8::MAX)),
        ("u16", "65535", "0", Ty::U16, PureValue::U16(u16::MAX)),
        ("u32", "4294967295", "0", Ty::U32, PureValue::U32(u32::MAX)),
        (
            "u64",
            "18446744073709551615",
            "0",
            Ty::U64,
            PureValue::U64(u64::MAX),
        ),
        ("bool", "true", "false", Ty::Bool, PureValue::Bool(true)),
    ];
    for (name, first, other, ty, value) in cases {
        assert_eq!(
            common_value("", name, first, other, |t| {
                assert_eq!(t, &ty);
                value
            }),
            ty
        );
    }
    common_value(
        "const NEG:i16=-17;const ALIAS:i16=NEG;",
        "i16",
        "ALIAS",
        "0",
        |_| PureValue::I16(-17),
    );
}

#[test]
fn shared_arrays_record_order_and_recursive_literal_values() {
    for (name, first, other, expected) in [
        (
            "[u8;3]",
            "[255,0,42]",
            "[0,0,0]",
            array(vec![
                PureValue::U8(255),
                PureValue::U8(0),
                PureValue::U8(42),
            ]),
        ),
        (
            "[i16;2]",
            "[-32768,32767]",
            "[0,0]",
            array(vec![PureValue::I16(i16::MIN), PureValue::I16(i16::MAX)]),
        ),
        (
            "[bool;2]",
            "[false,true]",
            "[true,false]",
            array(vec![PureValue::Bool(false), PureValue::Bool(true)]),
        ),
        ("[u8;0]", "[]", "[]", array(vec![])),
        ("[i64;0]", "[]", "[]", array(vec![])),
    ] {
        common_value("", name, first, other, |_| expected);
    }
    common_value(
        "struct Header{ready:bool,reading:i16} struct Packet{seq:u64,header:Header,tags:[u8;2]}",
        "Packet",
        "new Packet{tags:[255,0],header:new Header{reading:-7,ready:true},seq:18446744073709551615}",
        "new Packet{seq:0,header:new Header{ready:false,reading:0},tags:[0,0]}",
        |ty| {
            let Ty::Record { fields, .. } = ty else {
                panic!()
            };
            assert_eq!(
                fields
                    .iter()
                    .map(|(name, _)| name.as_str())
                    .collect::<Vec<_>>(),
                ["seq", "header", "tags"]
            );
            record(
                ty,
                vec![
                    PureValue::U64(u64::MAX),
                    record(
                        &fields[1].1,
                        vec![PureValue::Bool(true), PureValue::I16(-7)],
                    ),
                    array(vec![PureValue::U8(255), PureValue::U8(0)]),
                ],
            )
        },
    );
}

#[test]
fn generic_nominals_const_aliases_and_zero_width_are_exact() {
    common_value(
        "const N:u64=2; const M:u64=N;const C:i16=-12; struct Sample<T,const N:u64>{flag:bool,data:[T;N]}",
        "Sample<i16,const N>",
        "new Sample<i16,const M>{data:[C,32767],flag:true}",
        "new Sample<i16,const 2>{flag:false,data:[0,0]}",
        |ty| {
            let Ty::Record { fields, .. } = ty else {
                panic!()
            };
            assert_eq!(
                fields,
                &[
                    ("flag".into(), Ty::Bool),
                    ("data".into(), Ty::Array(Box::new(Ty::I16), 2))
                ]
            );
            record(
                ty,
                vec![
                    PureValue::Bool(true),
                    array(vec![PureValue::I16(-12), PureValue::I16(i16::MAX)]),
                ],
            )
        },
    );
    let declarations = "struct Slot<T>{value:T,ready:bool} struct Batch<T,const N:u64>{cells:[Slot<T>;N],marker:u8}";
    common_value(
        declarations,
        "Batch<i16,const 2>",
        "new Batch<i16,const 2>{marker:255,cells:[new Slot<i16>{ready:true,value:-7},new Slot<i16>{value:42,ready:false}]}",
        "new Batch<i16,const 2>{cells:[new Slot<i16>{value:0,ready:false},new Slot<i16>{value:0,ready:false}],marker:0}",
        |ty| {
            let Ty::Record { fields, .. } = ty else {
                panic!()
            };
            let Ty::Array(slot, 2) = &fields[0].1 else {
                panic!()
            };
            record(
                ty,
                vec![
                    array(vec![
                        record(slot, vec![PureValue::I16(-7), PureValue::Bool(true)]),
                        record(slot, vec![PureValue::I16(42), PureValue::Bool(false)]),
                    ]),
                    PureValue::U8(255),
                ],
            )
        },
    );
    common_value(
        declarations,
        "[Slot<i16>;2]",
        "[new Slot<i16>{value:-1,ready:true},new Slot<i16>{ready:false,value:2}]",
        "[new Slot<i16>{value:0,ready:false},new Slot<i16>{value:0,ready:false}]",
        |ty| {
            let Ty::Array(slot, 2) = ty else { panic!() };
            array(vec![
                record(slot, vec![PureValue::I16(-1), PureValue::Bool(true)]),
                record(slot, vec![PureValue::I16(2), PureValue::Bool(false)]),
            ])
        },
    );
    let zero_i = common_value(declarations, "[Slot<i16>;0]", "[]", "[]", |_| array(vec![]));
    let zero_u = common_value(declarations, "[Slot<u16>;0]", "[]", "[]", |_| array(vec![]));
    assert_ne!(
        zero_i, zero_u,
        "empty representation does not erase nominal element type"
    );
    let phantom = "struct Phantom<const N:u64>{flag:bool}";
    let a = common_value(
        phantom,
        "Phantom<const 0>",
        "new Phantom<const 0>{flag:true}",
        "new Phantom<const 0>{flag:false}",
        |ty| record(ty, vec![PureValue::Bool(true)]),
    );
    let b = common_value(
        phantom,
        "Phantom<const 1>",
        "new Phantom<const 1>{flag:true}",
        "new Phantom<const 1>{flag:false}",
        |ty| record(ty, vec![PureValue::Bool(true)]),
    );
    assert_ne!(
        a, b,
        "equal record layout does not erase const specialization"
    );
}

fn rejects(pure_source: &str, sequence_source: &str) {
    let a = rable_syntax::parse(pure_source).unwrap();
    let b = rable_syntax::parse(sequence_source).unwrap();
    assert!(
        rable_mir::lower(&a).is_err(),
        "unexpected pure admission: {pure_source}"
    );
    assert!(
        seq::lower_source(&b).is_err(),
        "unexpected sequence admission: {sequence_source}"
    );
}
#[test]
fn common_values_do_not_implicitly_coerce_exact_shapes() {
    for (declarations, ty, literal) in [
        ("", "u8", "256"),
        ("const N:u16=7;", "u8", "N"),
        ("struct A{x:u8} struct B{x:u8}", "A", "new B{x:1}"),
        ("struct A{x:u8,y:bool}", "A", "new A{x:1}"),
        ("struct A{x:u8}", "A", "new A{x:1,x:2}"),
        ("", "[u8;2]", "[0]"),
        (
            "struct P<const N:u64>{flag:bool}",
            "P<const 0>",
            "new P<const 1>{flag:true}",
        ),
    ] {
        let pure_source = format!(
            "{declarations} #[total] fn observe()->{ty} {{let x:{ty}={literal};return x;}}"
        );
        let sequence_source = format!(
            "{declarations} #[verified] fn main()->u8 effects [Alloc] ensures {{result==0}} {{let x:{ty}={literal};let v:Vec<u8>=vec_empty::<u8>();vec_drop(v);return 0;}}"
        );
        rejects(&pure_source, &sequence_source);
    }
    rejects(
        "#[total] fn observe()->[u8;0] {let x:[u16;0]=[];return x;}",
        "#[verified] fn main()->[u8;0] effects [Alloc] ensures {result==[]} {let x:[u16;0]=[];let v:Vec<u8>=vec_empty::<u8>();vec_drop(v);return x;}",
    );
}

#[test]
fn ordinary_pure_expression_surface_is_wider_than_closed_sequence_literals() {
    // These are normal pure expressions, not malformed shared values.
    // The narrower sequence route currently rejects each as unsupported.
    let examples = [
        ("", "let n:u8=1+2;", "n", PureValue::U8(3)),
        (
            "struct U{x:u8}",
            "let item:U=new U{x:7};let n:u8=item.x;",
            "n",
            PureValue::U8(7),
        ),
        (
            "",
            "let x:u8=9;let data:[u8;2]=[x,2];let n:u8=data[0];",
            "n",
            PureValue::U8(9),
        ),
        (
            "struct U{x:u8}",
            "let mut item:U=new U{x:7};item.x=42;let n:u8=item.x;",
            "n",
            PureValue::U8(42),
        ),
    ];
    for (declarations, body, result, expected) in examples {
        let source = format!("{declarations} #[verified] fn main()->u8 {{{body}return {result};}}");
        assert_eq!(
            execute(&pure(&source), "main", &[], FUEL),
            Outcome::Returned(expected)
        );
        let narrower = format!(
            "{declarations} #[verified] fn main()->u8 effects [Alloc] ensures {{result==0}} {{{body}let v:Vec<u8>=vec_empty::<u8>();vec_drop(v);return {result};}}"
        );
        let ast = rable_syntax::parse(&narrower).unwrap();
        assert!(
            seq::lower_source(&ast).is_err(),
            "unexpected sequence expression: {narrower}"
        );
    }
}

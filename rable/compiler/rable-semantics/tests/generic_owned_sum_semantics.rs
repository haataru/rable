use rable_mir::{ModuleUnit, Program, Ty, resolve_modules};
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::{parse, parse_module};

fn source(source: &str) -> Program {
    let ast = parse(source).unwrap_or_else(|e| panic!("fixture syntax: {e:?}"));
    rable_mir::lower(&ast).unwrap_or_else(|e| panic!("fixture MIR: {e:?}"))
}
fn ret<'a>(p: &'a Program, f: &str) -> &'a Ty {
    &p.functions.iter().find(|x| x.name == f).unwrap().ret
}
fn param<'a>(p: &'a Program, f: &str, index: usize) -> &'a Ty {
    let f = p.functions.iter().find(|x| x.name == f).unwrap();
    &f.locals[f.params[index]].ty
}
fn sum_name(ty: &Ty) -> &str {
    let Ty::Sum { name, .. } = ty else {
        panic!("not a sum {ty:?}")
    };
    name
}
fn record_name(ty: &Ty) -> &str {
    let Ty::Record { name, .. } = ty else {
        panic!("not record {ty:?}")
    };
    name
}
fn variant_ty<'a>(ty: &'a Ty, variant: &str, index: usize) -> &'a Ty {
    let Ty::Sum { variants, .. } = ty else {
        panic!("not a sum {ty:?}")
    };
    &variants.iter().find(|(n, _)| n == variant).unwrap().1[index]
}
fn tagged(ty: &Ty, variant: &str, fields: Vec<Value>) -> Value {
    Value::Sum {
        name: sum_name(ty).into(),
        variant: variant.into(),
        fields,
    }
}
fn slot(ty: &Ty, generation: u8, used: bool) -> Value {
    Value::Record {
        name: record_name(ty).into(),
        fields: vec![Value::U8(generation), Value::Bool(used)],
    }
}
fn check(p: &Program, f: &str, args: &[Value], expected: Value) {
    assert_eq!(execute(p, f, args, 20_000), Outcome::Returned(expected));
}
fn trap(p: &Program, f: &str, args: &[Value], expected: &str) {
    match execute(p, f, args, 20_000) {
        Outcome::Trapped(s) => assert!(s.contains(expected), "{s:?}, wanted {expected:?}"),
        actual => panic!("{actual:?}, wanted {expected:?}"),
    }
}
fn canonical(p: &Program) -> Program {
    let bytes = rable_mir::encode_program(p).unwrap();
    let decoded = rable_mir::decode_program(&bytes).unwrap();
    assert_eq!(&decoded, p);
    assert_eq!(rable_mir::encode_program(&decoded).unwrap(), bytes);
    decoded
}
const GENERIC: &str = r#"
const CAP:u64=2;
struct Slot{generation:u8,used:bool}
struct Twin{generation:u8,used:bool}
enum Option<T>{None,Some(T)}
enum Result<T,E>{Ok(T),Err(E)}

#[total] fn option(g:u8,used:bool,present:bool)->Option<Slot>
    ensures{!present || (is_variant(result,Option::<Slot>::Some) &&
       payload(result,Option::<Slot>::Some,0).generation==g &&
       payload(result,Option::<Slot>::Some,0).used==used)}
    ensures{present || is_variant(result,Option::<Slot>::None)}
{if present{return Option::<Slot>::Some(new Slot{generation:g,used:used});}
 else{return Option::<Slot>::None;}}

#[total] fn read_option(input:Option<Slot>)->u8
    ensures{!is_variant(input,Option::<Slot>::Some) ||
        result==payload(old(input),Option::<Slot>::Some,0).generation}
    ensures{!is_variant(input,Option::<Slot>::None) || result==0}
{match input {Option::<Slot>::Some(s)=>{return s.generation;},Option::<Slot>::None=>{return 0;},}}

#[total] fn option_twin(g:u8)->Option<Twin>
{return Option::<Twin>::Some(new Twin{generation:g,used:false});}

#[total] fn bytes(a:u8,b:u8,flag:bool,success:bool)->Result<[u8;CAP],bool>
    ensures{!success || (is_variant(result,Result::<[u8;CAP],bool>::Ok) &&
       payload(result,Result::<[u8;CAP],bool>::Ok,0)[0]==a &&
       payload(result,Result::<[u8;CAP],bool>::Ok,0)[1]==b)}
    ensures{success || (is_variant(result,Result::<[u8;CAP],bool>::Err) &&
       payload(result,Result::<[u8;CAP],bool>::Err,0)==flag)}
{ if success {return Result::<[u8;CAP],bool>::Ok([a,b]);}
  else {return Result::<[u8;CAP],bool>::Err(flag);} }

#[total] fn inspect(input:Result<[u8;CAP],bool>)->u16
    ensures{!is_variant(input,Result::<[u8;CAP],bool>::Ok) ||
       result==cast::<u16>(payload(old(input),Result::<[u8;CAP],bool>::Ok,0)[0]) * 256 +
       cast::<u16>(payload(old(input),Result::<[u8;CAP],bool>::Ok,0)[1])}
{match input {
  Result::<[u8;CAP],bool>::Ok(bytes)=>{
    return cast::<u16>(bytes[0])*256+cast::<u16>(bytes[1]);},
  Result::<[u8;CAP],bool>::Err(flag)=>{if flag{return 1;}else{return 0;}},
}}

#[total] fn slots(a:u8,b:u8)->Result<[Slot;CAP],bool>
{return Result::<[Slot;CAP],bool>::Ok([
    new Slot{generation:a,used:true},new Slot{generation:b,used:false}]);}
#[total] fn copy_slot(input:Result<[Slot;CAP],bool>,index:u64,replacement:u8)->Result<[Slot;CAP],bool>
    requires{index<CAP && is_variant(input,Result::<[Slot;CAP],bool>::Ok)}
    ensures{is_variant(result,Result::<[Slot;CAP],bool>::Ok)}
    ensures{payload(result,Result::<[Slot;CAP],bool>::Ok,0)[index].generation==replacement}
    ensures{forall k:u64 in 0..CAP {
       k==index || payload(result,Result::<[Slot;CAP],bool>::Ok,0)[k].generation==
       payload(old(input),Result::<[Slot;CAP],bool>::Ok,0)[k].generation}}
{
    let mut list:[Slot;CAP]=payload(input,Result::<[Slot;CAP],bool>::Ok,0);
    list[index]=new Slot{generation:replacement,used:true};
    return Result::<[Slot;CAP],bool>::Ok(list);
}
#[total] fn zero_slots(present:bool)->Option<[Slot;0]>
{if present{return Option::<[Slot;0]>::Some([]);}else{return Option::<[Slot;0]>::None;}}
#[total] fn zero_twins()->Option<[Twin;0]>
{return Option::<[Twin;0]>::Some([]);}
#[total] fn zero_byte()->Option<[u8;0]>
{return Option::<[u8;0]>::Some([]);}
"#;
const FLAT: &str = r#"
struct Slot{generation:u8,used:bool}
enum SlotOption{None,Some(Slot)}
enum ByteResult{Ok([u8;2]),Err(bool)}
enum TableResult{Ok([Slot;2]),Err(bool)}
#[total] fn option(g:u8,used:bool,present:bool)->SlotOption
{if present{return SlotOption::Some(new Slot{generation:g,used:used});}
 else{return SlotOption::None;}}
#[total] fn read_option(input:SlotOption)->u8
{match input {SlotOption::Some(s)=>{return s.generation;},SlotOption::None=>{return 0;},}}
#[total] fn bytes(a:u8,b:u8,flag:bool,success:bool)->ByteResult
{if success{return ByteResult::Ok([a,b]);}else{return ByteResult::Err(flag);}}
#[total] fn inspect(input:ByteResult)->u16
{match input {
  ByteResult::Ok(bytes)=>{return cast::<u16>(bytes[0])*256+cast::<u16>(bytes[1]);},
  ByteResult::Err(flag)=>{if flag{return 1;}else{return 0;}},
}}
#[total] fn slots(a:u8,b:u8)->TableResult
{return TableResult::Ok([new Slot{generation:a,used:true},new Slot{generation:b,used:false}]);}
#[total] fn copy_slot(input:TableResult,index:u64,replacement:u8)->TableResult
    requires{index<2 && is_variant(input,TableResult::Ok)}
{
    let mut list:[Slot;2]=payload(input,TableResult::Ok,0);
    list[index]=new Slot{generation:replacement,used:true};
    return TableResult::Ok(list);
}
"#;

#[test]
fn option_record_and_result_array_match_manually_specialized_programs() {
    let generic = source(GENERIC);
    let decoded = canonical(&generic);
    let flat = source(FLAT);
    for p in [&generic, &decoded, &flat] {
        let o = ret(p, "option");
        let s = variant_ty(o, "Some", 0);
        let b = ret(p, "bytes");
        assert_eq!(o, param(p, "read_option", 0));
        assert_eq!(b, param(p, "inspect", 0));
        assert_eq!(o.sum_layout().unwrap().words, 3);
        assert_eq!(b.sum_layout().unwrap().words, 4);
        for g in [0, 1, 42, 255] {
            for used in [false, true] {
                for present in [false, true] {
                    let v = if present {
                        tagged(o, "Some", vec![slot(s, g, used)])
                    } else {
                        tagged(o, "None", vec![])
                    };
                    check(
                        p,
                        "option",
                        &[Value::U8(g), Value::Bool(used), Value::Bool(present)],
                        v.clone(),
                    );
                    check(
                        p,
                        "read_option",
                        &[v],
                        Value::U8(if present { g } else { 0 }),
                    );
                }
            }
        }
        for a in [0, 1, 127, 255] {
            for bval in [0, 1, 127, 255] {
                for flag in [false, true] {
                    for success in [false, true] {
                        let v = if success {
                            tagged(
                                b,
                                "Ok",
                                vec![Value::Array(vec![Value::U8(a), Value::U8(bval)])],
                            )
                        } else {
                            tagged(b, "Err", vec![Value::Bool(flag)])
                        };
                        check(
                            p,
                            "bytes",
                            &[
                                Value::U8(a),
                                Value::U8(bval),
                                Value::Bool(flag),
                                Value::Bool(success),
                            ],
                            v.clone(),
                        );
                        check(
                            p,
                            "inspect",
                            &[v],
                            Value::U16(if success {
                                u16::from(a) * 256 + u16::from(bval)
                            } else {
                                u16::from(flag)
                            }),
                        );
                    }
                }
            }
        }
    }
}
#[test]
fn generic_record_array_payloads_are_exact_deep_owned_copies() {
    let generic = source(GENERIC);
    let decoded = canonical(&generic);
    let flat = source(FLAT);
    for p in [&generic, &decoded, &flat] {
        let ty = ret(p, "slots");
        assert_eq!(ty, ret(p, "copy_slot"));
        assert_eq!(ty, param(p, "copy_slot", 0));
        let Ty::Array(elem, n) = variant_ty(ty, "Ok", 0) else {
            panic!("not array payload")
        };
        assert_eq!(*n, 2);
        for a in [0, 17, 255] {
            for b in [0, 99, 255] {
                for i in 0..2 {
                    for next in [0, 42, 255] {
                        let slots = vec![slot(elem, a, true), slot(elem, b, false)];
                        let input = tagged(ty, "Ok", vec![Value::Array(slots.clone())]);
                        check(p, "slots", &[Value::U8(a), Value::U8(b)], input.clone());
                        let mut out = slots;
                        out[i] = slot(elem, next, true);
                        check(
                            p,
                            "copy_slot",
                            &[input, Value::U64(i as u64), Value::U8(next)],
                            tagged(ty, "Ok", vec![Value::Array(out)]),
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn same_layout_different_nominal_and_zero_element_specializations_remain_distinct() {
    let p = source(GENERIC);
    let some = ret(&p, "option");
    let twin = ret(&p, "option_twin");
    assert_eq!(some.sum_layout(), twin.sum_layout());
    assert_ne!(some, twin);
    let twin_value = tagged(
        twin,
        "Some",
        vec![slot(variant_ty(twin, "Some", 0), 42, false)],
    );
    trap(
        &p,
        "read_option",
        &[twin_value],
        "sum argument type mismatch",
    );
    let wrong_payload = tagged(
        some,
        "Some",
        vec![slot(variant_ty(twin, "Some", 0), 42, false)],
    );
    trap(
        &p,
        "read_option",
        &[wrong_payload],
        "record argument type mismatch",
    );
    let zero_s = ret(&p, "zero_slots");
    let zero_t = ret(&p, "zero_twins");
    let zero_b = ret(&p, "zero_byte");
    assert_eq!(zero_s.sum_layout(), zero_t.sum_layout());
    assert_eq!(zero_t.sum_layout(), zero_b.sum_layout());
    assert_ne!(zero_s, zero_t);
    assert_ne!(zero_s, zero_b);
    assert_ne!(zero_t, zero_b);
    check(
        &p,
        "zero_slots",
        &[Value::Bool(true)],
        tagged(zero_s, "Some", vec![Value::Array(vec![])]),
    );
    check(
        &p,
        "zero_slots",
        &[Value::Bool(false)],
        tagged(zero_s, "None", vec![]),
    );
    check(
        &p,
        "zero_twins",
        &[],
        tagged(zero_t, "Some", vec![Value::Array(vec![])]),
    );
    check(
        &p,
        "zero_byte",
        &[],
        tagged(zero_b, "Some", vec![Value::Array(vec![])]),
    );
    canonical(&p);
}

fn unit(path: &[&str], text: &str, offset: usize) -> ModuleUnit {
    ModuleUnit {
        path: path.iter().map(|n| (*n).into()).collect(),
        file: parse_module(text).unwrap(),
        offset,
    }
}
#[test]
fn module_aliases_share_exact_type_instance_and_codec_identity() {
    let mut units = vec![
        unit(
            &[],
            r#"
mod types;
use crate::types::Option as Maybe;
use crate::types::Option as MaybeAlias;
use crate::types::Slot as Entry;
use crate::types::Slot as EntryAlias;
#[total] fn produce(v:u8)->Maybe<Entry>
    ensures{is_variant(result,Maybe::<Entry>::Some) &&
        payload(result,Maybe::<Entry>::Some,0).generation==v}
{return Maybe::<Entry>::Some(new Entry{generation:v,used:true});}
#[total] fn inspect(input:MaybeAlias<EntryAlias>)->u8
    ensures{!is_variant(input,Maybe::<Entry>::Some)||result==payload(old(input),Maybe::<Entry>::Some,0).generation}
{
    match input{Maybe::<Entry>::Some(s)=>{return s.generation;},Maybe::<Entry>::None=>{return 0;},}
}
"#,
            0,
        ),
        unit(
            &["types"],
            "pub struct Slot{generation:u8,used:bool} pub enum Option<T>{None,Some(T)}",
            4096,
        ),
    ];
    let p = rable_mir::lower(&resolve_modules(&units).unwrap()).unwrap();
    let t = ret(&p, "produce");
    assert_eq!(t, param(&p, "inspect", 0));
    for v in [0, 42, 255] {
        let expected = tagged(t, "Some", vec![slot(variant_ty(t, "Some", 0), v, true)]);
        check(&p, "produce", &[Value::U8(v)], expected.clone());
        check(&p, "inspect", &[expected], Value::U8(v));
    }
    let bytes = rable_mir::encode_program(&p).unwrap();
    canonical(&p);
    units.reverse();
    let reversed = rable_mir::lower(&resolve_modules(&units).unwrap()).unwrap();
    assert_eq!(rable_mir::encode_program(&reversed).unwrap(), bytes);
}

#[test]
fn direct_nested_specializations_execute_active_values_without_layout_coercion() {
    // The old layout rejection of Option<Option<u8>> is obsolete. Keep its
    // exact source as an admitted program and exercise all nested tag states.
    let old = source("enum Option<T>{None,Some(T)} fn f(x:Option<Option<u8>>)->i64{return 0;}");
    let t = param(&old, "f", 0);
    check(&old, "f", &[tagged(t, "None", vec![])], Value::I64(0));
    let p = source(
        r#"
        enum Option<T>{None,Some(T)}
        #[total] fn wrap(v:u8)->Option<Option<u8>> {
            return Option::<Option<u8>>::Some(Option::<u8>::Some(v));
        }
        #[total] fn inspect(x:Option<Option<u8>>)->u16 {
            match x {
                Option::<Option<u8>>::None=>{return 0;},
                Option::<Option<u8>>::Some(inner)=>{
                    match inner {
                        Option::<u8>::None=>{return 1;},
                        Option::<u8>::Some(v)=>{return 256+cast::<u16>(v);},
                    }
                },
            }
        }
    "#,
    );
    let p = canonical(&p);
    let outer = param(&p, "inspect", 0);
    assert_eq!(outer, ret(&p, "wrap"));
    let inner = variant_ty(outer, "Some", 0);
    assert_ne!(outer, inner);
    assert_eq!(outer.sum_layout().unwrap().words, 3);
    check(
        &p,
        "inspect",
        &[tagged(outer, "None", vec![])],
        Value::U16(0),
    );
    check(
        &p,
        "inspect",
        &[tagged(outer, "Some", vec![tagged(inner, "None", vec![])])],
        Value::U16(1),
    );
    for value in 0..=u8::MAX {
        let expected = tagged(
            outer,
            "Some",
            vec![tagged(inner, "Some", vec![Value::U8(value)])],
        );
        check(&p, "wrap", &[Value::U8(value)], expected.clone());
        check(
            &p,
            "inspect",
            &[expected],
            Value::U16(256 + u16::from(value)),
        );
    }
}

#[test]
fn explicit_specialization_no_aggregate_equality_or_layout_coercion() {
    for s in [
        "struct S{x:i64} struct T{x:i64} enum Option<U>{None,Some(U)} fn f(x:Option<S>)->Option<T>{return x;}",
        "struct S{x:i64} enum Option<U>{None,Some(U)} fn f(x:Option<S>)->bool{return x==x;}",
        "struct S{x:i64} enum Option<U>{None,Some(U)} fn f(x:Option<[S;0]>)->bool{return x!=x;}",
        "struct S{x:i64} enum Option<U>{None,Some(U)} fn f(x:S)->Option<S>{return Option::Some(x);}",
        "struct S{x:i64} enum Option<U>{None,Some(U)} fn f(x:Option<&S>)->i64{return 0;}",
        "enum Option<T>{None,Some(T)} fn f(x:Option<[[u8;2];2]>)->i64{return 0;}",
        "enum Option<T>{None,Some(T)} fn f(x:Option<[Option<u8>;0]>)->i64{return 0;}",
        "enum Option<T>{None,Some(T)} #[total] fn f(x:Option<Option<u8>>)->Option<Option<i8>>{return x;}",
        "enum Option<T>{None,Some(T)} fn f(x:Option<Option<u8>>)->bool{return x==x;}",
    ] {
        let ast = parse(s).unwrap_or_else(|e| panic!("negative fixture syntax: {e:?}"));
        assert!(
            rable_mir::lower(&ast).is_err(),
            "unexpected admitted source {s}"
        );
    }
}

#[test]
fn direct_empty_active_payload_projection_traps_on_relative_bound_not_physical_tag() {
    // Independent stage32 semantic audit: a zero-width payload is still
    // a logical field, but never an addressable cell. Inactive projection
    // must fail on tag *before* attempting array bounds. An adjacent
    // scalar variant's ABI word must never serve as an empty-array element.
    use rable_mir::{BasicBlock, BinOp, Expr, ExprKind, Function, Local, Terminator};
    let slot = Ty::Record {
        name: "AuditSlot".into(),
        fields: vec![("field".into(), Ty::U8)],
    };
    let arr = Ty::Array(Box::new(slot.clone()), 0);
    let sum = Ty::Sum {
        name: "AuditSum".into(),
        variants: vec![
            ("Scalar".into(), vec![Ty::U8]),
            ("EmptyPayload".into(), vec![arr.clone()]),
        ],
    };
    let e = |ty, kind| Expr { ty, kind };
    let projection = e(
        arr,
        ExprKind::SumField {
            base: Box::new(e(sum.clone(), ExprKind::Local(0))),
            variant: 1,
            field: 0,
        },
    );
    let index = e(
        slot,
        ExprKind::Index(Box::new(projection), Box::new(e(Ty::U64, ExprKind::Int(0)))),
    );
    let read = e(Ty::U8, ExprKind::Field(Box::new(index), 0));
    let mut f = Function {
        name: "read".into(),
        locals: vec![Local {
            name: "v".into(),
            ty: sum.clone(),
            mutable: false,
        }],
        params: vec![0],
        ret: Ty::U8,
        entry: 0,
        blocks: vec![BasicBlock {
            statements: vec![],
            invariants: vec![],
            decreases: None,
            terminator: Terminator::Return(read.clone()),
        }],
        requires: vec![],
        ensures: vec![],
        total: true,
        verified: false,
    };
    let active = tagged(&sum, "EmptyPayload", vec![Value::Array(vec![])]);
    let inactive = tagged(&sum, "Scalar", vec![Value::U8(42)]);
    let p = Program {
        functions: vec![f.clone()],
    };
    trap(
        &p,
        "read",
        std::slice::from_ref(&active),
        "index out of bounds",
    );
    trap(
        &p,
        "read",
        std::slice::from_ref(&inactive),
        "sum payload variant mismatch",
    );
    f.blocks[0].terminator = Terminator::Return(e(Ty::U8, ExprKind::Int(1)));
    let condition = e(
        Ty::Bool,
        ExprKind::Binary(
            BinOp::Eq,
            Box::new(read),
            Box::new(e(Ty::U8, ExprKind::Int(42))),
        ),
    );
    f.ensures.push(e(
        Ty::Bool,
        ExprKind::Binary(
            BinOp::Or,
            Box::new(e(Ty::Bool, ExprKind::Bool(true))),
            Box::new(condition),
        ),
    ));
    let guarded = canonical(&Program { functions: vec![f] });
    check(&guarded, "read", &[active], Value::U8(1));
    check(&guarded, "read", &[inactive], Value::U8(1));
}

#[test]
fn false_owned_generic_postcondition_replays_actual_active_field() {
    let p = source(
        r#"
struct Slot{generation:u8,used:bool}
enum Option<T>{None,Some(T)}
#[total] fn wrong(x:Option<Slot>)->Option<Slot>
    requires{is_variant(x,Option::<Slot>::Some)}
    ensures{is_variant(result,Option::<Slot>::Some) &&
        payload(result,Option::<Slot>::Some,0).generation==payload(old(x),Option::<Slot>::Some,0).generation}
{return Option::<Slot>::Some(new Slot{generation:42,used:true});}
"#,
    );
    let t = ret(&p, "wrong");
    let elem = variant_ty(t, "Some", 0);
    trap(
        &p,
        "wrong",
        &[tagged(t, "Some", vec![slot(elem, 7, false)])],
        "postcondition false",
    );
    let good = tagged(t, "Some", vec![slot(elem, 42, false)]);
    check(
        &p,
        "wrong",
        &[good],
        tagged(t, "Some", vec![slot(elem, 42, true)]),
    );
}

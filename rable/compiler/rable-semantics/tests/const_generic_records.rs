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
fn name(ty: &Ty) -> &str {
    let Ty::Record { name, .. } = ty else {
        panic!("not a record: {ty:?}")
    };
    name
}
fn record(ty: &Ty, fields: Vec<Value>) -> Value {
    Value::Record {
        name: name(ty).into(),
        fields,
    }
}
fn buffer(ty: &Ty, data: Vec<Value>, live: bool) -> Value {
    record(ty, vec![Value::Array(data), Value::Bool(live)])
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
const CAP:u64=4;
const ALIAS:u64=CAP;
struct Buffer<T,const N:u64>{data:[T;N],live:bool}
struct Phantom<const N:u64>{flag:bool}
#[total] fn pack(x:[u16;CAP],live:bool)->Buffer<u16,const 4>
    ensures{result.live==live}
    ensures{forall k:u64 in 0..CAP {result.data[k]==old(x)[k]}}
{return new Buffer<u16,const ALIAS>{data:x,live:live};}
#[total] fn update(input:Buffer<u16,const CAP>,i:u64,v:u16)->Buffer<u16,const ALIAS>
    requires{i<CAP}
    ensures{result.live==old(input).live && result.data[i]==v}
    ensures{forall k:u64 in 0..CAP {k==i || result.data[k]==old(input).data[k]}}
{
    let mut copy:Buffer<u16,const 4> = input;
    copy.data[i]=v;
    return copy;
}
#[total] fn zero(live:bool)->Buffer<u16,const 0>
{return new Buffer<u16,const 0>{data:[],live:live};}
#[total] fn zero_i(live:bool)->Buffer<i16,const 0>
{return new Buffer<i16,const 0>{data:[],live:live};}
#[total] fn zero_read(x:Buffer<u16,const 0>)->bool{return x.live;}
#[total] fn phantom_zero()->Phantom<const 0>{return new Phantom<const 0>{flag:true};}
#[total] fn phantom_one()->Phantom<const 1>{return new Phantom<const 1>{flag:true};}
#[total] fn phantom_read(x:Phantom<const 0>)->bool{return x.flag;}
"#;
const FLAT: &str = r#"
struct FlatBuffer{data:[u16;4],live:bool}
#[total] fn pack(x:[u16;4],live:bool)->FlatBuffer
{return new FlatBuffer{data:x,live:live};}
#[total] fn update(input:FlatBuffer,i:u64,v:u16)->FlatBuffer
    requires{i<4}
{
    let mut copy:FlatBuffer=input;
    copy.data[i]=v;return copy;
}
"#;

#[test]
fn const_capacity_aliases_and_literal_have_one_concrete_type_and_exact_frame() {
    let p = source(GENERIC);
    let q = canonical(&p);
    let f = source(FLAT);
    for p in [&p, &q, &f] {
        let t = ret(p, "pack");
        assert_eq!(t, ret(p, "update"));
        assert_eq!(t, param(p, "update", 0));
        assert_eq!(t.record_layout().unwrap().words, 5);
        let before = [0, 17, 255, u16::MAX];
        for i in 0..4 {
            for new in [0, 42, u16::MAX] {
                for live in [false, true] {
                    let before_value = before.into_iter().map(Value::U16).collect::<Vec<_>>();
                    let expected = buffer(t, before_value.clone(), live);
                    check(
                        p,
                        "pack",
                        &[Value::Array(before_value), Value::Bool(live)],
                        expected.clone(),
                    );
                    let mut after = before;
                    after[i] = new;
                    check(
                        p,
                        "update",
                        &[expected, Value::U64(i as u64), Value::U16(new)],
                        buffer(t, after.into_iter().map(Value::U16).collect(), live),
                    );
                }
            }
        }
        trap(
            p,
            "update",
            &[
                buffer(t, before.into_iter().map(Value::U16).collect(), false),
                Value::U64(4),
                Value::U16(42),
            ],
            "precondition false",
        );
    }
}
#[test]
fn zero_and_phantom_const_specializations_preserve_nominal_identity() {
    let p = source(GENERIC);
    let z = ret(&p, "zero");
    let zi = ret(&p, "zero_i");
    assert_eq!(z.record_layout(), zi.record_layout());
    assert_ne!(z, zi);
    assert_ne!(z, ret(&p, "pack"));
    assert_eq!(z, param(&p, "zero_read", 0));
    check(&p, "zero", &[Value::Bool(true)], buffer(z, vec![], true));
    check(
        &p,
        "zero_read",
        &[buffer(z, vec![], true)],
        Value::Bool(true),
    );
    trap(
        &p,
        "zero_read",
        &[buffer(zi, vec![], true)],
        "record argument type mismatch",
    );
    let a = ret(&p, "phantom_zero");
    let b = ret(&p, "phantom_one");
    assert_eq!(a.record_layout(), b.record_layout());
    assert_ne!(a, b);
    let av = record(a, vec![Value::Bool(true)]);
    let bv = record(b, vec![Value::Bool(true)]);
    check(&p, "phantom_zero", &[], av.clone());
    check(&p, "phantom_one", &[], bv.clone());
    check(&p, "phantom_read", &[av], Value::Bool(true));
    trap(&p, "phantom_read", &[bv], "record argument type mismatch");
    canonical(&p);
}

#[test]
fn const_generic_nested_record_array_preserves_complete_cells_and_exact_stride() {
    let p = source(
        r#"
const CAP:u64=3;
struct Slot<T>{generation:T,used:bool}
struct Table<T,const N:u64>{slots:[Slot<T>;N],marker:u8}
#[total] fn make(a:u16,b:u16,c:u16)->Table<u16,const CAP>
{return new Table<u16,const 3>{
    slots:[new Slot<u16>{generation:a,used:true},new Slot<u16>{generation:b,used:false},
           new Slot<u16>{generation:c,used:true}],marker:7};}
#[total] fn update(input:Table<u16,const 3>,i:u64,v:u16)->Table<u16,const CAP>
    requires{i<CAP}
    ensures{result.slots[i].generation==v && result.slots[i].used && result.marker==old(input).marker}
    ensures{forall k:u64 in 0..CAP {k==i ||
        (result.slots[k].generation==old(input).slots[k].generation &&
         result.slots[k].used==old(input).slots[k].used)}}
{
   let mut copy:Table<u16,const CAP> = input;
   copy.slots[i]=new Slot<u16>{generation:v,used:true};
   return copy;
}
"#,
    );
    let decoded = canonical(&p);
    for prog in [&p, &decoded] {
        let t = ret(prog, "make");
        assert_eq!(t, ret(prog, "update"));
        assert_eq!(t, param(prog, "update", 0));
        let Ty::Record { fields, .. } = t else {
            unreachable!()
        };
        let arr = &fields[0].1;
        let Ty::Array(slot, n) = arr else {
            panic!("not record array field")
        };
        assert_eq!(*n, 3);
        let layout = arr.owned_record_array_layout().unwrap();
        assert_eq!(
            (layout.length, layout.element_words, layout.words),
            (3, 2, 6)
        );
        let cells = vec![
            record(slot, vec![Value::U16(0), Value::Bool(true)]),
            record(slot, vec![Value::U16(17), Value::Bool(false)]),
            record(slot, vec![Value::U16(u16::MAX), Value::Bool(true)]),
        ];
        let tv = record(t, vec![Value::Array(cells.clone()), Value::U8(7)]);
        check(
            prog,
            "make",
            &[Value::U16(0), Value::U16(17), Value::U16(u16::MAX)],
            tv.clone(),
        );
        for i in 0..3 {
            for v in [0, 42, u16::MAX] {
                let mut out = cells.clone();
                out[i] = record(slot, vec![Value::U16(v), Value::Bool(true)]);
                check(
                    prog,
                    "update",
                    &[tv.clone(), Value::U64(i as u64), Value::U16(v)],
                    record(t, vec![Value::Array(out), Value::U8(7)]),
                );
            }
        }
    }
}

fn unit(path: &[&str], text: &str, offset: usize) -> ModuleUnit {
    ModuleUnit {
        path: path.iter().map(|n| (*n).into()).collect(),
        file: parse_module(text).unwrap(),
        offset,
    }
}
#[test]
fn module_const_import_aliases_and_equal_literal_values_deduplicate_types() {
    let mut units = vec![
        unit(
            &[],
            r#"
mod types;
mod caps;
use crate::types::Buffer as B;
use crate::types::Buffer as Alias;
use crate::caps::CAP as SIZE;
use crate::caps::OTHER as SAME;
#[total] fn pack(x:[u8;SIZE])->B<u8,const SIZE>
    ensures{result.data[1]==old(x)[1] && result.live}
{return new Alias<u8,const SAME>{data:x,live:true};}
#[total] fn inspect(x:Alias<u8,const 2>)->u8
    ensures{result==old(x).data[1]}
{return x.data[1];}
"#,
            0,
        ),
        unit(
            &["types"],
            "pub struct Buffer<T,const N:u64>{data:[T;N],live:bool}",
            4096,
        ),
        unit(
            &["caps"],
            "pub const CAP:u64=2; pub const OTHER:u64=CAP;",
            8192,
        ),
    ];
    let p = rable_mir::lower(&resolve_modules(&units).unwrap()).unwrap();
    let t = ret(&p, "pack");
    assert_eq!(t, param(&p, "inspect", 0));
    for v in [0, 42, 255] {
        let xs = vec![Value::U8(17), Value::U8(v)];
        let b = buffer(t, xs.clone(), true);
        check(&p, "pack", &[Value::Array(xs)], b.clone());
        check(&p, "inspect", &[b], Value::U8(v));
    }
    let bytes = rable_mir::encode_program(&p).unwrap();
    canonical(&p);
    units.reverse();
    let rev = rable_mir::lower(&resolve_modules(&units).unwrap()).unwrap();
    assert_eq!(rable_mir::encode_program(&rev).unwrap(), bytes);
}

#[test]
fn exact_capacity_word_cap_and_malformed_const_arguments_are_rejected() {
    let src = "struct Buffer<const N:u64>{data:[u8;N],live:bool} fn read(x:Buffer<const 31>)->bool{return x.live;}";
    let p = source(src);
    let ty = param(&p, "read", 0);
    assert_eq!(ty.record_layout().unwrap().words, 32);
    check(
        &p,
        "read",
        &[buffer(ty, vec![Value::U8(0); 31], true)],
        Value::Bool(true),
    );
    for bad in [
        "struct B<const N:u64>{data:[u8;N],live:bool} fn f(a:B<const 32>){}",
        "struct B<const N:u64>{data:[u8;N]} fn f(a:B<const 0>){}",
        "struct B<const N:u64>{data:[u8;N]} fn f(a:B<const 33>){}",
        "struct B<const N:u64>{flag:bool} fn f(a:B<const 33>){}",
        "struct B<const N:u64>{data:[u8;N],flag:bool} const CAP:i64=2; fn f(a:B<const CAP>){}",
        "struct B<const N:u64>{data:[u8;N],flag:bool} fn f(a:B<CAP>){}",
        "struct B<const N:u64>{data:[u8;N],flag:bool} fn f(a:B<const UNKNOWN>){}",
        "struct B<const N:u64>{flag:bool} fn f(x:B<const 1>)->B<const 2>{return x;}",
        "struct B<T,const N:u64>{data:[T;N],flag:bool} fn f(x:B<u8,const 0>)->B<i8,const 0>{return x;}",
        "struct B<T,const N:u64>{data:[T;N],flag:bool} fn f(x:B<const 2,u8>){}",
        "struct B<const N:u64,const N:u64>{flag:bool} fn f(x:B<const 1,const 1>){}",
    ] {
        if let Ok(ast) = parse(bad) {
            assert!(rable_mir::lower(&ast).is_err(), "unexpected admitted {bad}");
        }
    }
}

#[test]
fn const_specialization_composes_with_generic_owned_sum_and_active_payload_contracts() {
    let p = source(
        r#"
const CAP:u64=2;
struct Buffer<T,const N:u64>{data:[T;N],live:bool}
enum Option<T>{None,Some(T)}
#[total] fn pack(x:[u8;CAP],present:bool)->Option<Buffer<u8,const CAP>>
    ensures{!present || (is_variant(result,Option::<Buffer<u8,const 2>>::Some) &&
         payload(result,Option::<Buffer<u8,const CAP>>::Some,0).data[1]==old(x)[1])}
    ensures{present || is_variant(result,Option::<Buffer<u8,const 2>>::None)}
{
    if present {
        return Option::<Buffer<u8,const 2>>::Some(new Buffer<u8,const CAP>{data:x,live:true});
    } else {return Option::<Buffer<u8,const CAP>>::None;}
}
#[total] fn read(x:Option<Buffer<u8,const 2>>)->u8
    ensures{!is_variant(x,Option::<Buffer<u8,const CAP>>::Some) ||
        result==payload(old(x),Option::<Buffer<u8,const 2>>::Some,0).data[1]}
{
    match x {
       Option::<Buffer<u8,const CAP>>::Some(buf)=>{return buf.data[1];},
       Option::<Buffer<u8,const 2>>::None=>{return 0;},
    }
}
#[total] fn wrong(buf:Buffer<u8,const CAP>)->Buffer<u8,const 2>
    ensures{result.data[1]==old(buf).data[1]}
{
   let mut copy:Buffer<u8,const 2> = buf;
   copy.data[1]=42;
   return copy;
}
"#,
    );
    let decoded = canonical(&p);
    for p in [&p, &decoded] {
        let t = ret(p, "pack");
        assert_eq!(t, param(p, "read", 0));
        let Ty::Sum { name, variants } = t else {
            panic!("not sum")
        };
        let child = &variants.iter().find(|(n, _)| n == "Some").unwrap().1[0];
        assert_eq!(child, param(p, "wrong", 0));
        assert_eq!(child, ret(p, "wrong"));
        assert_eq!(t.sum_layout().unwrap().words, 4);
        for b in [0, 42, 255] {
            let xs = vec![Value::U8(7), Value::U8(b)];
            let payload = buffer(child, xs.clone(), true);
            for present in [false, true] {
                let expected = Value::Sum {
                    name: name.clone(),
                    variant: if present { "Some" } else { "None" }.into(),
                    fields: if present {
                        vec![payload.clone()]
                    } else {
                        vec![]
                    },
                };
                check(
                    p,
                    "pack",
                    &[Value::Array(xs.clone()), Value::Bool(present)],
                    expected.clone(),
                );
                check(
                    p,
                    "read",
                    &[expected],
                    Value::U8(if present { b } else { 0 }),
                );
            }
            if b == 42 {
                check(p, "wrong", std::slice::from_ref(&payload), payload.clone());
            } else {
                trap(p, "wrong", &[payload], "postcondition false");
            }
        }
    }
}

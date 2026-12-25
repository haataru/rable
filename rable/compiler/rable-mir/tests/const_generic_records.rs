use rable_mir::*;
use std::collections::BTreeSet;

fn low(s: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(s).expect("fixture parses"))
}
fn fail(s: &str, needle: &str) {
    let d = low(s).unwrap_err();
    assert!(
        d.iter().any(|e| e.message.contains(needle)),
        "{s}: expected {needle:?}, got {d:?}"
    );
}
fn record(t: &Ty) -> (&str, &[(String, Ty)]) {
    match t {
        Ty::Record { name, fields } => (name, fields),
        _ => panic!("expected record"),
    }
}
const DEFS: &str =
    "const CAP:u64=4; const SAME:u64=2+2; struct Buffer<T,const N:u64>{data:[T;N],count:u64}";

#[test]
fn capacities_aliases_and_literal_have_exact_nominal_shape() {
    let p=low(&format!("{DEFS} fn f(a:Buffer<u16,const 2>,b:Buffer<u16,const 4>,c:Buffer<u16,const CAP>,d:Buffer<u16,const SAME>,e:Buffer<u16,const 8>,z:Buffer<u16,const 0>,u:Buffer<i16,const 4>){{}}")).unwrap();
    let f = &p.functions[0];
    let types = f
        .params
        .iter()
        .map(|id| &f.locals[*id].ty)
        .collect::<Vec<_>>();
    assert_eq!(types[1], types[2]);
    assert_eq!(types[1], types[3]);
    assert_eq!(
        types
            .iter()
            .map(|t| record(t).0)
            .collect::<BTreeSet<_>>()
            .len(),
        5
    );
    assert_eq!(
        record(types[1]).0,
        "__rable_mono_record_const_6_Buffer_2_tu16_c4"
    );
    assert_eq!(record(types[1]).1[0].1, Ty::Array(Box::new(Ty::U16), 4));
    assert_eq!(types[4].record_layout().unwrap().words, 9);
    assert_eq!(types[5].record_layout().unwrap().words, 1);
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
}
#[test]
fn real_owned_queue_mutation_contracts_and_local_value_shadow_are_exact() {
    let s = format!(
        r#"
       {DEFS}
       #[total] fn fill(b:Buffer<u16,const CAP>,v:u16)->Buffer<u16,const SAME>
         ensures {{result.data[1]==v && result.count==old(b).count}}
       {{
          let mut out=b;
          out.data[1]=v;
          return out;
       }}
       fn main()->u16 {{
          let CAP:u64=0;
          let b:Buffer<u16,const CAP> =new Buffer<u16,const 4>{{data:[1,2,3,4],count:0}};
          let out=fill(b,42);
          return out.data[1];
       }}
    "#
    );
    let p = low(&s).unwrap();
    let helper = &p.functions[0];
    assert_eq!(helper.ret, helper.locals[0].ty);
    let st = helper
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .collect::<Vec<_>>();
    assert!(
        st.iter().any(
            |s| matches!(s,Statement::Assign{place:Place::FieldIndex{path,..},..} if path==&[0])
        )
    );
    assert!(st.iter().any(|s| matches!(
        s,
        Statement::Check {
            kind: CheckKind::Bounds,
            ..
        }
    )));
}
#[test]
fn owned_record_children_and_aggregate_sum_specialization() {
    let p=low(r#"
      struct Block<T>{v:T}
      struct Slot{generation:u8,value:u16}
      struct Table<T,const N:u64>{head:Block<T>,slots:[Slot;N],aux:[Block<T>;N]}
      enum Option<T>{None,Some(T)}
      #[total] fn pack(x:Table<u16,const 2>)->Option<Table<u16,const 2>>
         ensures {is_variant(result,Option::<Table<u16,const 2>>::Some)&&payload(result,Option::<Table<u16,const 2>>::Some,0).head.v==old(x).head.v}
      {return Option::<Table<u16,const 2>>::Some(x);}
      fn main()->u16{
          let mut t=new Table<u16,const 2>{head:new Block<u16>{v:42},slots:[new Slot{generation:0,value:1},new Slot{generation:0,value:2}],aux:[new Block<u16>{v:3},new Block<u16>{v:4}]};
          let r=pack(t);
          t.head.v=0;
          return payload(r,Option::<Table<u16,const 2>>::Some,0).head.v;
      }
    "#).unwrap();
    assert_eq!(
        p.functions[0].locals[0].ty.record_layout().unwrap().words,
        7
    );
    assert_eq!(p.functions[0].ret.sum_layout().unwrap().words, 8);
}
#[test]
fn const_binder_shadows_global_only_in_template_capacity_namespace() {
    let p=low("const N:u64=7; const G:u64=3; struct B<const N:u64>{x:[u8;N],y:[u8;G],live:bool} fn f(a:B<const 2>,b:B<const N>){}").unwrap();
    let f = &p.functions[0];
    assert_eq!(
        record(&f.locals[0].ty).1[0].1,
        Ty::Array(Box::new(Ty::U8), 2)
    );
    assert_eq!(
        record(&f.locals[0].ty).1[1].1,
        Ty::Array(Box::new(Ty::U8), 3)
    );
    assert_eq!(
        record(&f.locals[1].ty).1[0].1,
        Ty::Array(Box::new(Ty::U8), 7)
    );
    let p=low("struct B<T,const X:u64,const Y:u64>{x:[T;X],y:[T;Y],live:bool} fn f(a:B<u8,const 1,const 2>,b:B<u8,const 2,const 1>){}").unwrap();
    assert_ne!(p.functions[0].locals[0].ty, p.functions[0].locals[1].ty);
}
#[test]
fn exact_args_shapes_caps_and_unused_template_rejection() {
    for (s, n) in [
        (
            "struct B<T,const N:u64>{data:[T;N]} fn f(a:B<u8,const 33>){}",
            "capacity exceeds 32",
        ),
        (
            "struct B<const N:u64>{data:[u8;N]} fn f(a:B<const 18446744073709551615>){}",
            "capacity exceeds 32",
        ),
        (
            "struct B<const N:u64>{data:[u8;N]} fn f(a:B<const 0>){}",
            "layout",
        ),
        (
            "struct B<const N:u64>{data:[u8;N],live:bool} fn f(a:B<const 32>){}",
            "32",
        ),
        (
            "struct B<const N:u64>{data:[u8;N],live:bool} fn f(a:B<const 33>){}",
            "capacity exceeds 32",
        ),
        (
            "struct B<const N:u64>{data:[u8;N],live:bool} fn f(a:B<N>){}",
            "explicit 'const'",
        ),
        (
            "struct B<T,const N:u64>{x:[T;N]} fn f(a:B<const 4,u8>){}",
            "scalar integer or bool",
        ),
        (
            "struct B<T,const N:u64>{x:[T;N]} fn f(a:B<u8>){}",
            "const arguments",
        ),
        (
            "struct B<const N:u64>{x:[u8;N]} fn f(a:B<const Unknown>){}",
            "unknown array capacity",
        ),
        (
            "const C:i64=4; struct B<const N:u64>{x:[u8;N]} fn f(a:B<const C>){}",
            "exact u64",
        ),
        (
            "const C:u64=cast::<u64>(-1); struct B<const N:u64>{x:[u8;N]} fn f(a:B<const C>){}",
            "cast",
        ),
        (
            "const A:u64=B; const B:u64=A; struct C<const N:u64>{x:[u8;N]} fn f(a:C<const A>){}",
            "cycle",
        ),
        (
            "struct B<T,const T:u64>{x:[T;T]}",
            "duplicate generic parameter",
        ),
        (
            "struct B<const N:u64,const N:u64>{x:[u8;N]}",
            "duplicate generic parameter",
        ),
        ("struct B<A,B,C,D,const N:u64>{x:[A;N]}", "1..=4"),
        (
            "struct B<T,const N:u64>{x:[T;Unknown]}",
            "unknown array capacity",
        ),
        (
            "const CAP:i64=1; struct B<const N:u64>{x:[u8;CAP]}",
            "exact u64",
        ),
        ("struct B<T,const N:u64>{x:[[T;2];N]}", "owned record leaf"),
        (
            "enum E{A} struct B<const N:u64>{x:[E;N]}",
            "owned record leaf",
        ),
        ("struct B<const N:u64>{x:[&u8;N]}", "owned record leaf"),
        (
            "struct B<const N:u64>{x:[B<const N>;N]}",
            "nested const-generic",
        ),
        (
            "struct B<const N:u64>{x:[C;N]} struct C{b:B<const 1>} fn f(a:B<const 1>){}",
            "recursive record layout",
        ),
        (
            "struct R{data:[u8;16],live:bool} struct B<const N:u64>{x:[R;N]} fn f(a:B<const 2>){}",
            "32",
        ),
        (
            "struct B<T,const N:u64>{x:[T;N]} #[total] fn f(a:B<u8,const 2>)->B<u8,const 3>{return a;}",
            "expected Record",
        ),
        ("enum O<T>{A} fn f(a:O<const 4>){}", "generic sum arguments"),
        (
            "struct S<T>{x:T} fn f(x:S<const 2>){}",
            "scalar integer or bool",
        ),
    ] {
        fail(s, n);
    }
    low("struct B<const N:u64>{data:[u8;N],live:bool} fn f(a:B<const 0>){}").unwrap();
    low("struct B<const N:u64>{data:[u8;N]} fn f(a:B<const 32>){}").unwrap();
}
#[test]
fn actual_specialization_in_scalar_generic_function_uses_declaration_bindings() {
    let p = low(r#"
        const CAP:u64=2;
        struct Leaf<T>{v:T}
        struct Buffer<T,const N:u64>{a:[T;N],leaf:Leaf<T>}
        #[total] fn make<Leaf>(x:Leaf)->Buffer<Leaf,const CAP>{
          return new Buffer<Leaf,const 2>{a:[x,x],leaf:new Leaf<u8>{v:3}};
        }
        fn main()->u8{return make::<u8>(42).a[1];}
    "#);
    // Source generic binder 'Leaf' must not be used as a constructor in
    // function body. Declaration's own child remains independent.
    assert!(
        p.unwrap_err()
            .iter()
            .any(|e| e.message.contains("bound scalar type parameter"))
    );
    let p = low(r#"
        const CAP:u64=2;
        struct Child<T>{v:T}
        struct Buffer<T,const N:u64>{a:[T;N],leaf:Child<T>}
        #[total] fn keep<Child>(x:Buffer<Child,const CAP>)->Buffer<Child,const CAP>{return x;}
        fn main()->u8{
          let b=new Buffer<u8,const 2>{a:[1,42],leaf:new Child<u8>{v:0}};
          return keep::<u8>(b).a[1];
        }
    "#)
    .unwrap();
    let helper = p
        .functions
        .iter()
        .find(|f| f.name.starts_with("__rable_mono_fn_"))
        .unwrap();
    assert_eq!(helper.ret, helper.locals[0].ty);
    assert_eq!(helper.ret.record_layout().unwrap().words, 3);
}

#[test]
fn module_const_aliases_and_type_binders_remain_hygienic() {
    let root = ModuleUnit {
        path: vec![],
        offset: 0,
        file: rable_syntax::parse_module(
            r#"
      mod types;
      use crate::types::Buffer as B;
      use crate::types::Buffer as Alias;
      use crate::types::CAP as N;
      fn main()->u16 {
          let mut x:B<u16,const N> = new Alias<u16,const 2>{data:[1,42],tag:0};
          let N:u64=0;
          let y:Alias<u16,const N> = x;
          x.data[1]=0;
          return y.data[1];
      }
    "#,
        )
        .unwrap(),
    };
    let child=ModuleUnit{path:vec!["types".into()],offset:1000,file:rable_syntax::parse_module("pub const CAP:u64=2; const N:u64=7; pub struct Buffer<T,const N:u64>{data:[T;N],tag:u8}").unwrap()};
    let mut units = vec![root, child];
    let flat = resolve_modules(&units).unwrap();
    assert_eq!(
        flat.structs[0].const_generics,
        ["__rable_module_const_binder_0_N"]
    );
    assert!(
        matches!(&flat.structs[0].fields[0].ty,rable_syntax::Type::ArrayConst(_,n) if n==&flat.structs[0].const_generics[0])
    );
    let p = lower(&flat).unwrap();
    let f = &p.functions[0];
    let record_names = f
        .locals
        .iter()
        .filter_map(|l| match &l.ty {
            Ty::Record { name, .. } => Some(name),
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    assert_eq!(record_names.len(), 1);
    units.reverse();
    assert_eq!(p, lower(&resolve_modules(&units).unwrap()).unwrap());
}

#[test]
fn nested_child_instances_recheck_shared_budget() {
    let mut source = String::from("struct B<T,const N:u64>{a:[T;N],live:bool}");
    let mut i = 0;
    'outer: for ty in ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "bool"] {
        for n in 0..31 {
            if i == 255 {
                break 'outer;
            }
            source.push_str(&format!("fn f{i}(x:B<{ty},const {n}>){{}}"));
            i += 1;
        }
    }
    source.push_str("fn reuse(x:B<i8,const 0>){}");
    low(&source).unwrap();
    source.push_str("struct Child<T>{v:T} struct Parent<const N:u64>{x:[Child<u8>;N],tag:u8} fn too_many(x:Parent<const 1>){}");
    fail(&source, "monomorphization limit 256");
}

#[test]
fn nested_const_children_and_arrays_keep_exact_nominal_shape() {
    let source = r#"
        const CAP:u64=2;
        struct SortedValues<T,const N:u64>{data:[T;N],count:u64}
        struct Insertion<T,const N:u64>{state:SortedValues<T,const N>, inserted:bool}
        struct Pair<T,const N:u64>{states:[Insertion<T,const N>;2], tag:u8}
        #[total] fn inspect(x:Insertion<i16,const CAP>)->i16
        ensures{result==old(x).state.data[1]}
        {return x.state.data[1];}
        fn main()->i16 {
            let item=new Insertion<i16,const 2>{
                state:new SortedValues<i16,const CAP>{data:[-3,42],count:2},
                inserted:true
            };
            let pair=new Pair<i16,const CAP>{states:[item,item],tag:0};
            return inspect(pair.states[0]);
        }
    "#;
    let p = low(source).unwrap();
    let t = &p.functions[0].locals[0].ty;
    let (_, fields) = record(t);
    assert_eq!(record(&fields[0].1).1[0].1, Ty::Array(Box::new(Ty::I16), 2));
    assert_eq!(t.record_layout().unwrap().words, 4);
    let p = low(r#"
        const CAP:u64=2;
        struct Child<T,const N:u64>{data:[T;N],ready:bool}
        struct Outer<T,const N:u64>{child:Child<T,const N>,tag:u8}
        fn same(a:Outer<u8,const CAP>,b:Outer<u8,const 2>,c:Outer<u8,const 1>,z:Outer<u8,const 0>){}
    "#)
    .unwrap();
    let f = &p.functions[0];
    assert_eq!(f.locals[0].ty, f.locals[1].ty);
    assert_ne!(f.locals[0].ty, f.locals[2].ty);
    assert_eq!(
        record(&record(&f.locals[3].ty).1[0].1).1[0].1,
        Ty::Array(Box::new(Ty::U8), 0)
    );
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
}

#[test]
fn nested_const_declaration_names_are_not_captured_by_callers() {
    let p = low(r#"
        const N:u64=3;
        const FIXED:u64=2;
        struct Child<T,const N:u64>{data:[T;N],ready:bool}
        struct Outer<T,const M:u64>{global:Child<T,const N>,forwarded:Child<T,const M>,fixed:Child<T,const FIXED>}
        #[total] fn keep<T,const N:u64>(x:Outer<T,const N>)->Outer<T,const N>{return x;}
        fn main()->u16 {
            let result_value=keep::<u16,const 1>(new Outer<u16,const 1>{
                global:new Child<u16,const 3>{data:[1,2,3],ready:true},
                forwarded:new Child<u16,const 1>{data:[42],ready:true},
                fixed:new Child<u16,const 2>{data:[4,5],ready:true}
            });
            return result_value.forwarded.data[0];
        }
    "#).unwrap();
    let helper = p
        .functions
        .iter()
        .find(|f| f.name.starts_with("__rable_mono_fn_"))
        .unwrap();
    let (_, fields) = record(&helper.ret);
    for ((_, ty), n) in fields.iter().zip([3, 1, 2]) {
        assert_eq!(record(ty).1[0].1, Ty::Array(Box::new(Ty::U16), n));
    }
    let p = low(r#"
        const N:u64=3;
        struct Child<const N:u64>{data:[u8;N],ready:bool}
        struct Outer<const N:u64>{child:Child<const N>,tag:u8}
        fn f(a:Outer<const 1>,b:Outer<const N>){}
    "#)
    .unwrap();
    let f = &p.functions[0];
    for (local, n) in f.locals.iter().zip([1, 3]) {
        assert_eq!(
            record(&record(&local.ty).1[0].1).1[0].1,
            Ty::Array(Box::new(Ty::U8), n)
        );
    }
}

#[test]
fn nested_const_template_invalid_arguments_and_cycles_are_rejected_even_unused() {
    for (source, needle) in [
        (
            "struct Inner<const N:u64>{x:[u8;N],ready:bool} struct Outer<const N:u64>{child:Inner<N>}",
            "explicit 'const'",
        ),
        (
            "struct Inner<const N:u64>{x:[u8;N],ready:bool} struct Outer<const N:u64>{child:Inner<const Missing>}",
            "unknown array capacity",
        ),
        (
            "const BAD:i64=1; struct Inner<const N:u64>{x:[u8;N],ready:bool} struct Outer<const N:u64>{child:Inner<const BAD>}",
            "exact u64",
        ),
        (
            "struct Inner<const N:u64>{x:[u8;N],ready:bool} struct Outer<const N:u64>{child:Inner<const 33>}",
            "capacity exceeds 32",
        ),
        (
            "struct Inner<T,const N:u64>{x:[T;N],ready:bool} struct Outer<T,const N:u64>{child:Inner<const N,T>}",
            "scalar type arguments",
        ),
        (
            "struct Inner<const N:u64>{x:[u8;N],ready:bool} struct Outer<const N:u64>{child:Inner}",
            "argument count",
        ),
        (
            "struct Inner<const N:u64>{x:[u8;N],ready:bool} struct Outer<T>{child:Inner<const 1>}",
            "generic record field",
        ),
        (
            "struct A<const N:u64>{child:B<const N>} struct B<const N:u64>{child:A<const N>}",
            "recursive nested const-generic",
        ),
        (
            "struct A<const N:u64>{children:[A<const 0>;0],ready:bool}",
            "recursive nested const-generic",
        ),
        (
            "struct A<const N:u64>{child:A<const 1>} fn f(a:A<const 2>){}",
            "recursive nested const-generic",
        ),
        (
            "struct Inner<const N:u64>{x:[u8;N],ready:bool} struct Outer<const N:u64>{child:[Inner<const 4>;N],tag:u8} fn f(a:Outer<const 8>){}",
            "32",
        ),
    ] {
        fail(source, needle);
    }
}

#[test]
fn nested_const_module_aliases_forward_exact_binders() {
    let root = ModuleUnit {
        path: vec![],
        offset: 0,
        file: rable_syntax::parse_module(
            r#"
          mod types;
          use crate::types::Outer as Alias;
          use crate::types::Inner;
          use crate::types::CAP;
          fn main()->u16 {
            let value:Alias<u16,const CAP> = new Alias<u16,const 2>{
               child:new Inner<u16,const 2>{data:[1,42],live:true},tag:0
            };
            return value.child.data[1];
          }
        "#,
        )
        .unwrap(),
    };
    let child = ModuleUnit {
        path: vec!["types".into()],
        offset: 1000,
        file: rable_syntax::parse_module(
            r#"
          pub const CAP:u64=2;
          pub struct Inner<T,const M:u64>{data:[T;M],live:bool}
          pub struct Outer<T,const N:u64>{child:Inner<T,const N>,tag:u8}
        "#,
        )
        .unwrap(),
    };
    let units = vec![root, child];
    let p = lower(&resolve_modules(&units).unwrap()).unwrap();
    assert_eq!(p.functions[0].ret, Ty::U16);
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
}

#[test]
fn same_specialization_in_closed_sequence_source() {
    use rable_mir::owned_sequence as seq;
    let source = r#"
        struct SortedValues<T,const N:u64>{data:[T;N],count:u64}
        struct Insertion<T,const N:u64>{state:SortedValues<T,const N>,inserted:bool}
        #[verified] fn main()->u64 effects [Alloc] ensures{result==2||result==0}
        {
          let mut v:Vec<Insertion<u16,const 2>>=vec_empty::<Insertion<u16,const 2>>();
          let ready:bool=vec_try_reserve(&mut v,1);
          if ready {
            let added:bool=vec_try_push(&mut v,new Insertion<u16,const 2>{
                state:new SortedValues<u16,const 2>{data:[1,42],count:2},inserted:true
            });
            match vec_try_pop(&mut v){
              Option::<Insertion<u16,const 2>>::Some(previous)=>{
                let state:SortedValues<u16,const 2>=previous.state;
                vec_drop(v);
                return state.count;
              },
              Option::<Insertion<u16,const 2>>::None=>{vec_drop(v);return 0;},
            }
          } else {vec_drop(v);return 0;}
        }
    "#;
    let (p, allowed) = seq::lower_source(&rable_syntax::parse(source).unwrap()).unwrap();
    assert_eq!(
        allowed,
        [Some(seq::Value::U64(2)), Some(seq::Value::U64(0))]
    );
    assert_eq!(
        p.blocks
            .iter()
            .flat_map(|b| &b.ops)
            .filter(|op| matches!(op, seq::Op::Project { .. }))
            .count(),
        2
    );
    assert_eq!(seq::check(&p).unwrap().peak_owners, 1);
}

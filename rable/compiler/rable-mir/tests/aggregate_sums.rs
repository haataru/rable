use rable_mir::*;

fn rec(name: &str, fields: Vec<(&str, Ty)>) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: fields.into_iter().map(|(n, t)| (n.into(), t)).collect(),
    }
}
fn array(t: Ty, n: usize) -> Ty {
    Ty::Array(Box::new(t), n)
}
fn sum(name: &str, variants: Vec<(&str, Vec<Ty>)>) -> Ty {
    Ty::Sum {
        name: name.into(),
        variants: variants.into_iter().map(|(n, t)| (n.into(), t)).collect(),
    }
}
fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn fail(src: &str, needle: &str) {
    let errors = lower_src(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "{src}: expected {needle:?}, got {errors:?}"
    );
}

#[test]
fn shared_layout_exact_word_offsets_inactive_zero_and_scalar_only() {
    let child = rec("Slot", vec![("v", Ty::I64), ("live", Ty::Bool)]);
    let t = sum(
        "Result",
        vec![
            ("Empty", vec![]),
            ("Ready", vec![child.clone(), array(Ty::U64, 0), Ty::U8]),
            ("Batch", vec![array(child, 3), array(Ty::Bool, 4)]),
        ],
    );
    let layout = t.sum_layout().unwrap();
    assert_eq!(layout.words, 14);
    assert!(!layout.scalar_only);
    assert_eq!(
        layout.variants,
        vec![
            SumVariantLayout { fields: vec![] },
            SumVariantLayout {
                fields: vec![
                    SumFieldLayout {
                        offset: 1,
                        words: 2
                    },
                    SumFieldLayout {
                        offset: 3,
                        words: 0
                    },
                    SumFieldLayout {
                        offset: 3,
                        words: 1
                    },
                ]
            },
            SumVariantLayout {
                fields: vec![
                    SumFieldLayout {
                        offset: 4,
                        words: 6
                    },
                    SumFieldLayout {
                        offset: 10,
                        words: 4
                    },
                ]
            },
        ]
    );
    let old = sum("Old", vec![("E", vec![]), ("V", vec![Ty::U8; 15])])
        .sum_layout()
        .unwrap();
    assert_eq!(old.words, 16);
    assert!(old.scalar_only);
    let z = sum("Zero", vec![("V", vec![array(Ty::U8, 0)])])
        .sum_layout()
        .unwrap();
    assert_eq!(z.words, 1);
    assert!(!z.scalar_only);
}

#[test]
fn malformed_layouts_reject_even_zero_extent_and_same_nominal_conflicts() {
    let t = rec("R", vec![("value", Ty::I64)]);
    let conflict = rec("R", vec![("value", Ty::U64)]);
    let bad = vec![
        sum(
            "X",
            vec![("V", vec![t.clone()]), ("W", vec![array(conflict, 0)])],
        ),
        sum("R", vec![("V", vec![t.clone()])]),
        sum("X", vec![("V", vec![array(Ty::U64, 32)])]),
        sum("X", vec![("V", vec![array(t.clone(), 32)])]),
        sum("X", vec![("V", vec![Ty::U8; 16])]),
        sum("X", vec![("V", vec![array(Ty::U8, 0); 16])]),
        sum("X", vec![("V", vec![])]),
        sum("X", vec![]),
        sum("X", vec![("V", vec![Ty::I64]), ("V", vec![])]),
        sum("X", vec![("V", vec![Ty::Unit])]),
        sum("X", vec![("V", vec![array(array(Ty::U8, 0), 0)])]),
        sum(
            "X",
            vec![(
                "V",
                vec![array(sum("Inner", vec![("V", vec![Ty::I64])]), 0)],
            )],
        ),
        sum("X", vec![("V", vec![array(rec("R", vec![]), 0)])]),
    ];
    for ty in bad {
        assert!(ty.sum_layout().is_none(), "{ty:?}");
    }
    let valid = sum("X", vec![("V", vec![array(Ty::U64, 31)])]);
    assert_eq!(valid.sum_layout().unwrap().words, 32);
}

const DEFS: &str = "const CAP:u64=2; struct Slot{generation:u8,value:i64} struct Batch{slots:[Slot;CAP],count:u64} enum Response{Empty,Value(Batch),Pair([Slot;CAP]),EmptyArray([u64;0])}";

#[test]
fn contracts_match_payloads_snapshots_and_codec_are_exact() {
    let src = format!(
        r#"
        {DEFS}
        #[total] fn pack(x:Batch)->Response
          ensures {{is_variant(result,Response::Value)&&payload(result,Response::Value,0).slots[1].value==old(x).slots[1].value}}
        {{return Response::Value(x);}}
        #[total] fn read(r:Response)->i64
          requires {{is_variant(r,Response::Pair)}}
          ensures {{result==payload(old(r),Response::Pair,0)[0].value}}
        {{return payload(r,Response::Pair,0)[0].value;}}
        fn main()->i64 {{
          let mut batch=new Batch{{slots:[new Slot{{generation:1,value:20}},new Slot{{generation:2,value:42}}],count:2}};
          let r=pack(batch);
          batch.slots[1]=new Slot{{generation:3,value:0}};
          match r {{
            Response::Empty=>{{return 0;}},
            Response::Value(copy)=>{{return copy.slots[1].value;}},
            Response::Pair(slots)=>{{return slots[0].value;}},
            Response::EmptyArray(xs)=>{{return cast::<i64>(len(xs));}},
          }}
        }}
    "#
    );
    let p = lower_src(&src).unwrap();
    let sum_type = &p.functions[0].ret;
    assert_eq!(sum_type.sum_layout().unwrap().words, 10);
    assert!(
        matches!(&sum_type, Ty::Sum{variants,..} if matches!(&variants[1].1[0],Ty::Record{..}))
    );
    let main = p.functions.last().unwrap();
    assert!(main.blocks.iter().flat_map(|b| &b.statements).any(|s| matches!(s,
        Statement::Assign{place:Place::Local(id),value:Expr{ty:Ty::Record{..},kind:ExprKind::SumField{variant:1,field:0,..}}} if !main.locals[*id].mutable)));
    assert!(main.blocks.iter().flat_map(|b| &b.statements).any(|s| matches!(s,
        Statement::Assign{value:Expr{ty:Ty::Array(elem,2),kind:ExprKind::SumField{variant:2,field:0,..}},..} if matches!(elem.as_ref(),Ty::Record{..}))));
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
}

#[test]
fn aggregate_constructor_snapshots_earlier_array_before_nested_mutation() {
    let p = lower_src(
        r#"
        enum Response { Empty, Value([i64;1],i64) }
        #[total] fn change(r:&mut[i64;1])->i64 { (*r)[0]=9; return 0; }
        fn main()->i64 {
            let mut a=[42];
            let out=Response::Value(a, change(&mut a));
            return payload(out,Response::Value,0)[0];
        }
    "#,
    )
    .unwrap();
    let f = &p.functions[1];
    let bb = &f.blocks[0];
    let call = bb
        .statements
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="change"))
        .unwrap();
    let fields = bb
        .statements
        .iter()
        .find_map(|s| match s {
            Statement::Assign {
                value:
                    Expr {
                        kind: ExprKind::SumVariant { variant: 1, fields },
                        ..
                    },
                ..
            } => Some(fields),
            _ => None,
        })
        .unwrap();
    let ExprKind::Local(snapshot) = fields[0].kind else {
        panic!()
    };
    assert!(bb.statements[..call].iter().any(|s| matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{ty:Ty::Array(_,1),kind:ExprKind::Local(_),..}} if *id==snapshot)));
}

#[test]
fn exact_abi_limits_and_restrictions_remain() {
    lower_src("enum R{V([u8;31])} #[total] fn read(a:R)->u64{return payload(a,R::V,0).len();}")
        .unwrap();
    lower_src("enum R{V([u8;30])} #[total] fn pass(a:R)->R{return a;}").unwrap();
    fail(
        "enum R{V([u8;31])} #[total] fn pass(a:R)->R{return a;}",
        "exceeds 32 flattened ABI words",
    );
    fail("enum R{V([u8;32])}", "exceeds 32 flattened words");
    fail("enum R{V([u8;31]),W(i64)}", "exceeds 32 flattened words");
    fail(
        "struct T{v:i64} enum R{V([T;0]),W([T;0])} fn f(a:R,b:R)->bool{return a==b;}",
        "cannot compare",
    );
    fail(
        "struct T{v:i64} struct U{v:i64} enum R{V(T)} fn f(x:U){let r=R::V(x);}",
        "expected Record",
    );
    fail(
        "enum R{V([u8;2])} fn f(r:R){match r{R::V(a)=>{a[0]=1;}}}",
        "immutable",
    );
    fail("enum R{V([u8;2])} fn f(r:R){let p=&r;}", "enum references");
    lower_src("enum S{V(i64)} enum R{V(S)}").unwrap();
    fail(
        "enum S{V(i64)} enum R{V([S;0])}",
        "requires scalar integer or bool",
    );
    fail("enum R{V([R;0])}", "requires scalar integer or bool");
    fail("enum R{V(&[i64;2])}", "requires scalar integer or bool");
    fail("enum R{V(())}", "requires scalar integer or bool");
    fail("enum R<T>{V([T;2])}", "generic enum payload");
}

#[test]
fn module_payload_alias_and_concrete_generic_record() {
    let root=ModuleUnit{path:vec![],offset:0,file:rable_syntax::parse_module("mod types; use crate::types::Response as R; use crate::types::Handle as H; fn main()->u8{let r=R::Ready(new H<u8>{value:42});return payload(r,R::Ready,0).value;}").unwrap()};
    let child = ModuleUnit {
        path: vec!["types".into()],
        offset: 300,
        file: rable_syntax::parse_module(
            "pub struct Handle<T>{value:T} pub enum Response{Full,Ready(Handle<u8>)}",
        )
        .unwrap(),
    };
    let p = lower(&resolve_modules(&[root, child]).unwrap()).unwrap();
    assert!(p.functions[0].locals.iter().any(|l| {
        l.ty.sum_layout()
            .is_some_and(|x| x.words == 2 && !x.scalar_only)
    }));
}

use rable_mir::*;
fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn fail(src: &str, needle: &str) {
    let errors = lower_src(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {errors:?}"
    );
}

#[test]
fn returned_array_is_initialized_typed_destination_and_directly_indexed() {
    let p=lower_src("fn main()->bool{return 42==make()[0];} #[total] fn make()->[u8;2] ensures {result[0]==42}{return [42,7];}").unwrap();
    let f = &p.functions[0];
    let st = &f.blocks[0].statements;
    let (pos, dest) = st
        .iter()
        .enumerate()
        .find_map(|(i, s)| {
            if let Statement::Call { function, dest, .. } = s {
                assert_eq!(function, "make");
                Some((i, *dest))
            } else {
                None
            }
        })
        .unwrap();
    assert_eq!(f.locals[dest].ty, Ty::Array(Box::new(Ty::U8), 2));
    assert!(matches!(
        st[pos + 1],
        Statement::Check {
            kind: CheckKind::Bounds,
            ..
        }
    ));
    assert!(
        matches!(&st[pos+2],Statement::Assign{value:Expr{ty:Ty::U8,kind:ExprKind::Index(base,..)},..} if base.kind==ExprKind::Local(dest))
    );
    let h = &p.functions[1];
    let ExprKind::Binary(BinOp::Eq, left, _) = &h.ensures[0].kind else {
        panic!()
    };
    let ExprKind::Index(base, ..) = &left.kind else {
        panic!()
    };
    assert_eq!(base.kind, ExprKind::Result);
    assert_eq!(base.ty, h.ret);
}
#[test]
fn record_result_nominal_layout_and_field_projection_contract() {
    let p=lower_src("struct P{x:i8,ok:bool} fn main()->bool{return -1==h(new P{x:-1,ok:true}).x;} #[total] fn h(p:P)->P ensures {result.x==old(p).x}{return p;}").unwrap();
    let f = &p.functions[0];
    let (pos, id) = f.blocks[0]
        .statements
        .iter()
        .enumerate()
        .find_map(|(i, s)| {
            if let Statement::Call { dest, .. } = s {
                Some((i, *dest))
            } else {
                None
            }
        })
        .unwrap();
    assert_eq!(f.locals[id].ty, p.functions[1].ret);
    assert!(
        matches!(&f.blocks[0].statements[pos+1],Statement::Assign{value:Expr{kind:ExprKind::Field(base,0),ty:Ty::I8},..} if base.kind==ExprKind::Local(id))
    );
    let ExprKind::Binary(BinOp::Eq, left, right) = &p.functions[1].ensures[0].kind else {
        panic!()
    };
    let ExprKind::Field(base, 0) = &left.kind else {
        panic!()
    };
    assert_eq!(base.kind, ExprKind::Result);
    let ExprKind::Field(base, 0) = &right.kind else {
        panic!()
    };
    assert_eq!(base.kind, ExprKind::Old(0));
}
#[test]
fn returned_values_have_independent_copy_slots_and_onward_calls() {
    let p=lower_src("fn main()->i64{let mut a=mk(1);let copy=a;a=mk(2);return take(copy)+take(a);} #[total] fn mk(x:i64)->[i64;2] ensures {result[0]==x}{return [x,0];} #[total] fn take(v:[i64;2])->i64{return v[0];}").unwrap();
    let f = &p.functions[0];
    let st = &f.blocks[0].statements;
    let results = st
        .iter()
        .filter_map(|s| {
            if let Statement::Call { function, dest, .. } = s
                && function == "mk"
            {
                Some(*dest)
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(results.len(), 2);
    assert_ne!(results[0], results[1]);
    let a = f.locals.iter().position(|l| l.name == "a").unwrap();
    let copy = f.locals.iter().position(|l| l.name == "copy").unwrap();
    assert!(st.iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Local(source),..}} if *id==copy&&*source==a)));
    assert_eq!(st.iter().filter(|s|matches!(s,Statement::Call{function,args,..} if function=="take"&& args[0].ty==Ty::Array(Box::new(Ty::I64),2))).count(),2);
    lower_src("struct P{x:i64} #[total] fn mk()->P{return new P{x:5};} #[total] fn h(p:P)->P{return p;} fn main()->i64{return h(mk()).x;}").unwrap();
}
#[test]
fn empty_and_sixteen_element_returns_accepted_and_abi_hidden_word_counted() {
    lower_src("fn main()->u64{return empty().len();} #[total] fn empty()->[bool;0] ensures {result.len()==0}{return [];}").unwrap();
    lower_src(
        "#[total] fn f(x:[u8;16])->[u8;16]{return x;} fn main(x:[u8;16])->u8{return f(x)[0];}",
    )
    .unwrap();
    // Exactly 32 words: hidden out pointer + 16+15 input scalars.
    lower_src("#[total] fn f(x:[u8;16],y:[u8;15])->[u8;0]{return [];}").unwrap();
    fail(
        "#[total] fn f(x:[u8;16],y:[u8;16])->[u8;0]{return [];}",
        "exceeds 32 flattened ABI words",
    );
    fail("#[total] fn f()->[i64;17]{return [];}", "length <= 16");
}
#[test]
fn unsupported_aggregate_results_and_signature_constraints_reject() {
    fail(
        "#[total] fn main()->[i64;0]{return [];}",
        "entrypoint cannot return an aggregate",
    );
    fail("fn f()->[i64;1]{return [1];}", "explicitly #[total]");
    fail(
        "#[total] fn f()->[[i64;1];1]{return [[1]];}",
        "aggregate result must",
    );
    fail(
        "struct P{x:i8} #[total] fn f()->[[P;1];1]{return [[new P{x:0}]];}",
        "arrays of records",
    );
    fail("#[total] fn f()->&i64{return 0;}", "references");
    fail(
        "#[total] fn f(mut x:i64)->[i64;1]{return [x];}",
        "must be immutable",
    );
    fail(
        "#[total] fn f(x:[[i64;1];1])->[i64;1]{return [x[0][0]];}",
        "callee parameter",
    );
    fail("#[total] fn f(x:i64)->[i64;1]{return f(x);}", "recursive");
    fail(
        "fn main()->i64{return f()[0];} #[total] fn f()->[i64;1]{if true{return [1];}}",
        "reachable fallthrough",
    );
}
#[test]
fn result_and_initializer_types_must_match_exactly() {
    fail("#[total] fn f()->[i64;2]{return [1];}", "does not match");
    fail(
        "#[total] fn f(x:[u8;2])->[i8;2]{return x;}",
        "expected Array(I8, 2)",
    );
    fail(
        "struct A{x:i8} struct B{x:i8} #[total] fn f()->A{return new B{x:0};}",
        "expected Record",
    );
    fail(
        "struct A{x:i8,y:u8} #[total] fn f()->A{return new A{x:0};}",
        "missing initializer",
    );
    fail(
        "#[total] fn f()->[i64;1] ensures {result[0]} {return [1];}",
        "expected Bool",
    );
    fail("#[total] fn f()->[i64;1]{return [true];}", "expected I64");
}

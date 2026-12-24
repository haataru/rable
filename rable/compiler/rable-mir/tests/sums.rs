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
fn constructors_have_nominal_layout_and_ordered_active_payload() {
    let p=lower_src("enum R{None,Fail(u8),Ok(i64,bool)} #[total] fn x()->i64{return 42;} #[total] fn b()->bool{return true;} fn main()->bool{let r=R::Ok(x(),b());let n=R::None;return r!=n;}").unwrap();
    let f = &p.functions[2];
    let st = &f.blocks[0].statements;
    let calls = st
        .iter()
        .filter_map(|s| {
            if let Statement::Call { function, dest, .. } = s {
                Some((function.as_str(), *dest))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(calls.iter().map(|x| x.0).collect::<Vec<_>>(), ["x", "b"]);
    let sum = Ty::Sum {
        name: "R".into(),
        variants: vec![
            ("None".into(), vec![]),
            ("Fail".into(), vec![Ty::U8]),
            ("Ok".into(), vec![Ty::I64, Ty::Bool]),
        ],
    };
    let values = st
        .iter()
        .filter_map(|s| {
            if let Statement::Assign {
                value:
                    Expr {
                        ty,
                        kind: ExprKind::SumVariant { variant, fields },
                    },
                ..
            } = s
            {
                assert_eq!(ty, &sum);
                Some((*variant, fields))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(values.len(), 2);
    assert_eq!(values[0].0, 2);
    assert_eq!(values[1].0, 0);
    assert!(values[1].1.is_empty());
    assert_eq!(
        values[0].1.iter().map(|e| e.ty.clone()).collect::<Vec<_>>(),
        [Ty::I64, Ty::Bool]
    );
    for (field, call) in values[0].1.iter().zip(calls) {
        let ExprKind::Local(tmp) = field.kind else {
            panic!()
        };
        assert!(st.iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Local(source),..}} if *id==tmp&&*source==call.1)));
    }
}
#[test]
fn match_branches_on_tag_then_binds_immutable_payloads() {
    let p=lower_src("enum R{Empty,Value(u8,bool)} #[total] fn source()->R{return R::Value(7,true);} fn main()->u8{match source(){R::Value(n,ok)=>{if ok{return n;}else{return 0;}},R::Empty=>{return 1;}}}").unwrap();
    let f = &p.functions[1];
    let bb = &f.blocks[0];
    assert_eq!(
        bb.statements
            .iter()
            .filter(|s| matches!(s,Statement::Call{function,..} if function=="source"))
            .count(),
        1
    );
    let Terminator::Branch {
        condition,
        then_block,
        else_block,
    } = &bb.terminator
    else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Eq, left, right) = &condition.kind else {
        panic!()
    };
    assert_eq!(left.ty, Ty::U64);
    assert!(matches!(left.kind, ExprKind::SumTag(_)));
    assert_eq!(right.kind, ExprKind::Int(1));
    let st = &f.blocks[*then_block].statements;
    assert_eq!(st.len(), 2);
    for (index, (s, t)) in st.iter().zip([Ty::U8, Ty::Bool]).enumerate() {
        let Statement::Assign {
            place: Place::Local(id),
            value:
                Expr {
                    ty,
                    kind:
                        ExprKind::SumField {
                            base,
                            variant,
                            field,
                        },
                },
        } = s
        else {
            panic!()
        };
        assert_eq!((*variant, *field), (1, index));
        assert_eq!(*ty, t);
        assert_eq!(f.locals[*id].ty, t);
        assert!(!f.locals[*id].mutable);
        assert!(matches!(base.kind, ExprKind::Local(_)));
    }
    let Terminator::Branch { else_block, .. } = &f.blocks[*else_block].terminator else {
        panic!()
    };
    assert_eq!(f.blocks[*else_block].terminator, Terminator::Unreachable);
    assert!(
        !f.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(s, Statement::Check { .. }))
    );
}
#[test]
fn explicit_tag_tests_and_payload_guards_remain_typed_partial_expressions() {
    let p=lower_src("enum R{Empty,Value(u8)} #[total] fn f(x:u8)->R ensures {is_variant(result,R::Value)&&payload(result,R::Value,0)==old(x)} {return R::Value(x);} fn main()->bool{return 42==payload(f(42),R::Value,0);}").unwrap();
    let ExprKind::Binary(BinOp::And, left, right) = &p.functions[0].ensures[0].kind else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Eq, tag, constant) = &left.kind else {
        panic!()
    };
    let ExprKind::SumTag(base) = &tag.kind else {
        panic!()
    };
    assert_eq!(base.kind, ExprKind::Result);
    assert_eq!(constant.kind, ExprKind::Int(1));
    let ExprKind::Binary(BinOp::Eq, value, old) = &right.kind else {
        panic!()
    };
    let ExprKind::SumField {
        base,
        variant,
        field,
    } = &value.kind
    else {
        panic!()
    };
    assert_eq!((*variant, *field), (1, 0));
    assert_eq!(base.kind, ExprKind::Result);
    assert_eq!(value.ty, Ty::U8);
    assert_eq!(old.kind, ExprKind::Old(0));
    let main = &p.functions[1];
    assert!(main.blocks[0].statements.iter().any(|s| matches!(
        s,
        Statement::Assign {
            value: Expr {
                ty: Ty::U8,
                kind: ExprKind::SumField { .. }
            },
            ..
        }
    )));
    assert!(
        main.blocks[0]
            .statements
            .iter()
            .all(|s| !matches!(s, Statement::Check { .. }))
    );
    // A wrong-tag access is partial at runtime and in specs. Lowering must
    // retain it rather than reducing the value to arbitrary/default data.
    lower_src("enum R{Empty,Value(u8)} fn main()->u8{return payload(R::Empty,R::Value,0);}")
        .unwrap();
    let unit = lower_src("enum S{A,B} fn f(s:S)->bool{return is_variant(s,S::B);}").unwrap();
    let Terminator::Return(expr) = &unit.functions[0].blocks[0].terminator else {
        panic!()
    };
    assert!(
        matches!(&expr.kind,ExprKind::Binary(BinOp::Eq,_,right) if right.kind==ExprKind::EnumVariant(1))
    );
}
#[test]
fn aggregate_result_abi_and_exact_nominal_shape() {
    lower_src("enum R{Empty,V(i64)} #[total] fn make(x:i64)->R{return R::V(x);} #[total] fn pass(a:R)->R{return a;} fn main()->i64{let mut x=pass(make(1));let y=x;x=make(2);return payload(y,R::V,0);}").unwrap();
    let fields = (0..15).map(|_| "u8").collect::<Vec<_>>().join(",");
    let sum = format!("enum R{{Empty,V({fields})}}");
    lower_src(&format!(
        "{sum} #[total] fn f(a:R,x:[i64;15])->R{{return a;}}"
    ))
    .unwrap();
    fail(
        &format!("{sum} #[total] fn f(a:R,x:[i64;16])->R{{return a;}}"),
        "exceeds 32 flattened ABI words",
    );
    fail(
        &format!("enum R{{V({fields}),W(bool)}}"),
        "15 total payload slots",
    );
    fail(
        "enum R{V(i64)} #[total] fn main()->R{return R::V(0);}",
        "entrypoint cannot return an aggregate",
    );
    fail(
        "enum R{V(i64)} fn f()->R{return R::V(0);}",
        "explicitly #[total]",
    );
    fail(
        "enum R{V(i64)} #[total] fn f(mut x:R)->R{return x;}",
        "must be immutable",
    );
    fail(
        "enum A{V(i64)} enum B{V(i64)} #[total] fn f()->A{return B::V(0);}",
        "expected Sum",
    );
    fail(
        "enum A{V(i64)} enum B{V(i64)} fn f(a:A,b:B)->bool{return a==b;}",
        "expected Sum",
    );
}
#[test]
fn malformed_constructors_bindings_and_accessors_reject() {
    fail(
        "enum R{Empty,V(i64)} fn f(){let x=R::V;}",
        "requires 1 payload fields",
    );
    fail("enum R{V(i64)} fn f(){let x=R::V(true);}", "expected I64");
    fail(
        "enum R{V(i64)} fn f(){let x=R::V(1,2);}",
        "requires 1 payload fields",
    );
    fail(
        "enum R{Empty,V(i64)} fn f(){let x=R::Empty(1);}",
        "unit variant",
    );
    fail(
        "enum R{V(i64)} fn f(r:R){match r{R::V=>{}}}",
        "payload bindings",
    );
    fail(
        "enum R{V(i64,bool)} fn f(r:R){match r{R::V(x,x)=>{}}}",
        "duplicate match binding",
    );
    fail(
        "enum R{V(i64)} fn f(r:R){match r{R::V(x)=>{x=2;}}}",
        "immutable",
    );
    fail(
        "enum R{V(i64)} fn f(r:R){match r{R::V(x)=>{let x=2;}}}",
        "duplicate local",
    );
    fail(
        "enum R{V(i64)} fn f(r:R)->i64{match r{R::V(x)=>{}}return x;}",
        "unknown local",
    );
    fail(
        "enum R{V(i64)} fn f(r:R)->i64{return payload(r,R::V,1);}",
        "out of range",
    );
    fail(
        "enum R{A} fn f(r:R)->i64{return payload(r,R::A,0);}",
        "out of range",
    );
    fail(
        "enum R{V(i64)} enum S{V(i64)} fn f(r:R)->i64{return payload(r,S::V,0);}",
        "expected enum 'R'",
    );
    fail(
        "enum R{V(i64)} fn f(r:R)->bool{return is_variant(r,R::Other);}",
        "unknown variant",
    );
}
#[test]
fn sums_cannot_nest_or_be_used_as_integers() {
    fail("enum R{V(R)}", "requires scalar integer or bool");
    fail("enum R{V([[u8;2];2])}", "requires scalar integer or bool");
    fail("enum R{V(&i64)}", "requires scalar integer or bool");
    fail("enum R{V(i64)} struct T{r:R}", "record fields");
    fail("enum R{V(i64)} fn f(r:[R;1]){}", "arrays of enums");
    fail("enum R{V(i64)} fn f(){let a=[R::V(0)];}", "arrays of enums");
    fail("enum R{V(i64)} fn f(r:R){let loan=&r;}", "enum references");
    fail(
        "enum R{V(i64)} fn f(r:R)->i64{return cast::<i64>(r);}",
        "cast operand",
    );
    fail(
        "enum R{V(i64)} fn f(r:R)->bool{return r<R::V(0);}",
        "cannot compare",
    );
    fail(
        "enum R{V(i64)} fn f(r:R)->bool{return r==0;}",
        "cannot be represented as Sum",
    );
}

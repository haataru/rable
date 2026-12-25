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
fn initializer_evaluation_order_then_declaration_layout() {
    let p=lower_src("struct Point {x:i8,y:u16} #[total] fn x_fn()->i8{return 7;} #[total] fn y_fn()->u16{return 9;} fn main()->i8{let p:Point=new Point {y:y_fn(),x:x_fn()};return p.x;}").unwrap();
    let f = &p.functions[2];
    let stmts = &f.blocks[0].statements;
    let calls = stmts
        .iter()
        .filter_map(|s| {
            if let Statement::Call { function, dest, .. } = s {
                Some((function.as_str(), *dest))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(
        calls.iter().map(|(n, _)| *n).collect::<Vec<_>>(),
        ["y_fn", "x_fn"]
    );
    let (point, fields) = stmts
        .iter()
        .find_map(|s| {
            if let Statement::Assign {
                place: Place::Local(id),
                value:
                    Expr {
                        kind: ExprKind::Record(values),
                        ..
                    },
            } = s
            {
                Some((*id, values))
            } else {
                None
            }
        })
        .unwrap();
    assert_eq!(
        f.locals[point].ty,
        Ty::Record {
            name: "Point".into(),
            fields: vec![("x".into(), Ty::I8), ("y".into(), Ty::U16)]
        }
    );
    assert_eq!(
        fields.iter().map(|v| v.ty.clone()).collect::<Vec<_>>(),
        [Ty::I8, Ty::U16]
    );
    for (field, call) in fields.iter().zip(calls.iter().rev()) {
        let ExprKind::Local(tmp) = field.kind else {
            panic!()
        };
        assert!(stmts.iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Local(source),..}} if *id==tmp && *source==call.1)));
    }
    assert!(stmts.iter().any(|s|matches!(s,Statement::Assign{value:Expr{ty:Ty::I8,kind:ExprKind::Field(base,0)},..} if base.kind==ExprKind::Local(point))));
}

#[test]
fn mutable_whole_value_assignment_and_copy() {
    let p=lower_src("struct Item {ready:bool,count:u8} fn main()->u8{let mut a=new Item {ready:true,count:4};let b=a;a=new Item {count:9,ready:false};return b.count;}").unwrap();
    let f = &p.functions[0];
    let a = f.locals.iter().position(|l| l.name == "a").unwrap();
    let b = f.locals.iter().position(|l| l.name == "b").unwrap();
    assert_ne!(a, b);
    let st = &f.blocks[0].statements;
    assert_eq!(st.iter().filter(|s|matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Record(..),..}} if *id==a)).count(),2);
    assert!(st.iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Local(source),..}} if *id==b && *source==a)));
    assert!(st.iter().any(|s|matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Field(base,1),..},..} if base.kind==ExprKind::Local(b))));
}

#[test]
fn nominal_values_and_field_type_checks() {
    fail(
        "struct A{x:i8} struct B{x:i8} fn f(){let x:A=new B{x:0};}",
        "expected Record",
    );
    fail(
        "struct A{x:i8} struct B{x:i8} fn f(a:A,b:B){let mut v=a;v=b;}",
        "expected Record",
    );
    fail(
        "struct A{x:i8} struct B{x:i8} #[total] fn h(a:A)->i8{return a.x;} fn f(b:B)->i8{return h(b);}",
        "expected Record",
    );
    fail(
        "struct A{x:u8} fn f()->u8{let a=new A{x:256};return a.x;}",
        "cannot be represented as U8",
    );
    fail("struct A{x:i8} fn f(a:A)->i16{return a.x;}", "expected I16");
    fail(
        "struct A{x:i8} fn f(a:A)->bool{return a==a;}",
        "cannot compare",
    );
    lower_src("struct A{x:i8} fn f(a:A)->bool{return -1<=a.x;}").unwrap();
    lower_src("struct A{size:u8} fn f()->u8{return (new A {size:7}).size;}").unwrap();
}
#[test]
fn invalid_declarations_and_initializers_fail_closed() {
    fail("struct A{x:i8} struct A{y:u8}", "conflicting record name");
    fail("struct A{x:i8} fn A(){}", "conflicting record name");
    fail("struct A{x:i8,x:u8}", "duplicate record field");
    fail("struct A{}", "1..=16 fields");
    fail("struct A<T>{x:[i8;2]}", "generic record field");
    fail("struct A{x:&i8}", "record fields");
    fail("struct A{x:A}", "recursive record layout");
    fail("struct A{x:[[i8;1];1]}", "record fields");
    fail("struct A{x:()}", "record fields");
    fail(
        "struct A{x:i8,y:u8} fn f(){let a=new A{x:0};}",
        "missing initializer",
    );
    fail(
        "struct A{x:i8} fn f(){let a=new A{x:0,x:1};}",
        "duplicate initializer",
    );
    fail("struct A{x:i8} fn f(){let a=new A{y:0};}", "unknown field");
    fail("fn f(){let a=new Unknown{x:0};}", "unknown record");
    fail("fn f(x:Unknown){}", "unknown nominal type");
    fail("struct A{x:i8} fn f(a:A)->i8{return a.z;}", "unknown field");
    fail("fn f(x:i8)->i8{return x.z;}", "field projection");
}
#[test]
fn unsupported_record_abi_and_mutation_paths_rejected() {
    fail(
        "struct A{x:i8} #[total] fn main()->A{return new A{x:0};}",
        "entrypoint cannot return an aggregate",
    );
    fail(
        "struct A{x:i8} fn f(mut a:A){}",
        "record parameters must be immutable",
    );
    fail("struct A{x:i8} fn f(a:[[A;1];1]){}", "arrays of records");
    fail(
        "struct A{x:i8} fn f(){let a=[[new A{x:0}]];}",
        "arrays of records",
    );
    fail(
        "struct A{x:i8} fn f(){let a=new A{x:0};a.x=1;}",
        "immutable binding",
    );
    fail(
        "struct A{x:i8} fn f(){let mut a=new A{x:0};let r=&mut a;}",
        "record references",
    );
    fail("struct A{x:i8} fn f(a:&A){}", "#[total]");
}
#[test]
fn helper_flattened_word_bound_and_contract_old_field() {
    let fields = (0..16)
        .map(|i| format!("x{i}:u8"))
        .collect::<Vec<_>>()
        .join(",");
    let record = format!("struct A {{{fields}}}");
    let over = format!(
        "{record} #[total] fn h(a:A,b:A,x:u8)->u8{{return a.x0;}} fn f(a:A,b:A)->u8{{return h(a,b,0);}}"
    );
    fail(&over, "exceeds 32 flattened ABI words");
    let good = format!(
        "{record} #[total] fn h(a:A,b:A)->u8 requires {{a.x0==b.x0}} ensures {{result==old(a).x0}} {{return a.x0;}} fn f(a:A,b:A)->u8{{return h(a,b);}}"
    );
    let p = lower_src(&good).unwrap();
    let ExprKind::Binary(BinOp::Eq, _, rhs) = &p.functions[0].ensures[0].kind else {
        panic!()
    };
    let ExprKind::Field(base, 0) = &rhs.kind else {
        panic!()
    };
    assert_eq!(base.kind, ExprKind::Old(0));
    assert_eq!(rhs.ty, Ty::U8);
    assert!(p.functions[1].blocks[0].statements.iter().any(|s|matches!(s,Statement::Call{args,..} if args.iter().all(|v|matches!(v.ty,Ty::Record{..})&&matches!(v.kind,ExprKind::Local(_))))));
    fail(
        &format!("struct Big {{{fields},extra:u8}}"),
        "1..=16 fields",
    );
}

#[test]
fn record_field_shorthand_lowers_like_explicit_initializers() {
    let source =
        "struct Pair<T>{a:T,b:T} fn f(a:u8,b:u8)->u8{let p=new Pair<u8>{b,a,};return p.a;}";
    let explicit = source.replace("{b,a,}", "{b:b,a:a,}");
    assert_eq!(lower_src(source).unwrap(), lower_src(&explicit).unwrap());

    fail(
        "struct A{x:i8} fn f(){let a=new A{x};}",
        "unknown local 'x'",
    );
    fail(
        "struct A{x:i8} fn f(x:bool){let a=new A{x};}",
        "expected I8",
    );
    fail(
        "struct A{x:i8} fn f(x:i8){let a=new A{x:0,x};}",
        "duplicate initializer",
    );
}

use rable_mir::*;

fn rec(name: &str, fields: Vec<(&str, Ty)>) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: fields.into_iter().map(|(n, t)| (n.into(), t)).collect(),
    }
}
fn arr(elem: Ty, n: usize) -> Ty {
    Ty::Array(Box::new(elem), n)
}
fn lower_src(s: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(s).expect("fixture parses"))
}
fn fail(s: &str, n: &str) {
    let d = lower_src(s).unwrap_err();
    assert!(
        d.iter().any(|d| d.message.contains(n)),
        "expected {n:?}, got {d:?} in {s}"
    );
}
const DEFS: &str = "const CAP:u64=3; struct Slot{used:bool,generation:u8,value:u16} struct Table{slots:[Slot;CAP],count:u64}";
const SLOT: &str = "new Slot{used:false,generation:0,value:0}";
const TABLE: &str = "new Table{slots:[new Slot{used:false,generation:0,value:0},new Slot{used:false,generation:0,value:0},new Slot{used:false,generation:0,value:0}],count:0}";

#[test]
fn shared_array_layout_product_depth_zero_and_nominal_exactness() {
    let slot = rec(
        "Slot",
        vec![
            ("used", Ty::Bool),
            ("generation", Ty::U8),
            ("value", Ty::U16),
        ],
    );
    let a = arr(slot.clone(), 3);
    assert_eq!(
        a.owned_record_array_layout(),
        Some(RecordArrayLayout {
            length: 3,
            element_words: 3,
            words: 9,
            depth: 1
        })
    );
    let z = arr(slot.clone(), 0);
    assert_eq!(
        z.owned_record_array_layout(),
        Some(RecordArrayLayout {
            length: 0,
            element_words: 3,
            words: 0,
            depth: 1
        })
    );
    let table = rec(
        "Table",
        vec![
            ("active", Ty::Bool),
            ("slots", a.clone()),
            ("empty", z.clone()),
            ("count", Ty::U64),
        ],
    );
    let layout = table.record_layout().unwrap();
    assert_eq!((layout.words, layout.depth), (11, 2));
    assert_eq!(
        layout.fields[1],
        RecordFieldLayout {
            offset: 1,
            words: 9
        }
    );
    assert_eq!(
        layout.fields[2],
        RecordFieldLayout {
            offset: 10,
            words: 0
        }
    );
    assert_eq!(table.record_field_path(&[1]), Some((1, &a)));
    assert_eq!(table.record_field_path(&[2]), Some((10, &z)));
    assert!(table.record_field_path(&[1, 0]).is_none());
    let nested = arr(table, 2);
    assert_eq!(nested.owned_record_array_layout().unwrap().words, 22);
    assert_eq!(nested.owned_record_array_layout().unwrap().depth, 2);
    assert!(arr(slot.clone(), 11).owned_record_array_layout().is_none());
    assert!(arr(slot.clone(), 33).owned_record_array_layout().is_none());
    assert!(arr(arr(slot, 1), 1).owned_record_array_layout().is_none());
    assert!(arr(Ty::I64, 1).owned_record_array_layout().is_none());
}
#[test]
fn direct_layout_checks_zero_element_tree_cycles_mismatches_and_depth() {
    let a = rec("A", vec![("x", Ty::I8)]);
    let other = rec("A", vec![("x", Ty::U8)]);
    for t in [
        arr(rec("Zero", vec![("x", arr(Ty::U8, 0))]), 0),
        arr(
            rec(
                "Recursive",
                vec![
                    ("x", Ty::Bool),
                    ("nested", arr(rec("Recursive", vec![("x", Ty::Bool)]), 0)),
                ],
            ),
            0,
        ),
        arr(
            rec(
                "Bad",
                vec![(
                    "x",
                    Ty::Ref {
                        mutable: true,
                        inner: Box::new(Ty::I8),
                    },
                )],
            ),
            0,
        ),
        arr(
            rec(
                "Outer",
                vec![("x", arr(a, 0)), ("y", arr(other, 0)), ("z", Ty::Bool)],
            ),
            0,
        ),
    ] {
        assert!(t.owned_record_array_layout().is_none(), "{t:?}");
    }
    let mut t = rec("Leaf", vec![("v", Ty::I8)]);
    for n in 1..MAX_RECORD_DEPTH {
        t = rec(
            &format!("Nest{n}"),
            vec![("children", arr(t, 0)), ("v", Ty::Bool)],
        );
    }
    assert_eq!(
        arr(t.clone(), 0).owned_record_array_layout().unwrap().depth,
        MAX_RECORD_DEPTH
    );
    assert!(
        rec("TooDeep", vec![("child", arr(t, 0)), ("v", Ty::Bool)])
            .record_layout()
            .is_none()
    );
}
#[test]
fn typed_table_update_and_exact_owned_snapshot_projection() {
    let src = format!(
        "{DEFS} #[total] fn store(input:Table,i:u64,v:u16)->Table requires{{i<input.slots.len()}} ensures{{result.slots[i].value==v&&result.slots[i].generation==old(input).slots[i].generation}}{{let mut t=input;let prior=t.slots[i];t.slots[i]=new Slot{{used:true,generation:prior.generation,value:v}};t.count=t.count+1;return t;}} fn main()->u16{{let t={TABLE};return store(t,1,42).slots[1].value;}}"
    );
    let p = lower_src(&src).unwrap();
    let f = &p.functions[0];
    let st = &f.blocks[0].statements;
    assert_eq!(f.ret.record_layout().unwrap().words, 10);
    let at = st
        .iter()
        .position(|s| {
            matches!(
                s,
                Statement::Assign {
                    place: Place::FieldIndex { .. },
                    ..
                }
            )
        })
        .unwrap();
    let Statement::Assign {
        place: Place::FieldIndex { local, path, index },
        value,
    } = &st[at]
    else {
        panic!()
    };
    assert_eq!(path, &[0]);
    let (offset, array) = f.locals[*local].ty.record_field_path(path).unwrap();
    assert_eq!(offset, 0);
    assert_eq!(array.owned_record_array_layout().unwrap().element_words, 3);
    let ExprKind::Local(temp) = value.kind else {
        panic!()
    };
    assert!(!f.locals[temp].mutable);
    assert!(st[..at].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value,..} if *id==temp&&matches!(value.ty,Ty::Record{..}))));
    let Statement::Check {
        kind: CheckKind::Bounds,
        predicate,
        ..
    } = &st[at - 1]
    else {
        panic!()
    };
    assert!(
        matches!(&predicate.kind,ExprKind::Binary(BinOp::And,_,r) if matches!(&r.kind,ExprKind::Binary(BinOp::Lt,idx,limit) if idx.as_ref()==index&&limit.kind==ExprKind::Int(3)))
    );
    let ExprKind::Binary(BinOp::And, _, right) = &f.ensures[0].kind else {
        panic!()
    };
    assert!(
        matches!(&right.kind,ExprKind::Binary(BinOp::Eq,_,old) if matches!(&old.kind,ExprKind::Field(elem,1) if matches!(&elem.kind,ExprKind::Index(base,_) if matches!(&base.kind,ExprKind::Field(owner,0) if owner.kind==ExprKind::Old(0)))))
    );
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
}
#[test]
fn direct_record_array_value_copy_and_element_rhs_before_effectful_index() {
    let src = format!(
        "{DEFS} #[total] fn index(a:&mut [u64;1])->u64{{let n=(*a)[0];(*a)[0]=9;return n;}} fn main()->u16{{let mut slots:[Slot;2]=[{SLOT},{SLOT}];let copy=slots;let mut key:[u64;1]=[1];slots[index(&mut key)]=slots[0];return copy[0].value;}}"
    );
    let p = lower_src(&src).unwrap();
    let f = &p.functions[1];
    let st = &f.blocks[0].statements;
    let call = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="index"))
        .unwrap();
    let write=st.iter().position(|s|matches!(s,Statement::Assign{place:Place::Index{..},value} if matches!(value.ty,Ty::Record{..}))).unwrap();
    let Statement::Assign {
        value: Expr {
            kind: ExprKind::Local(tmp),
            ..
        },
        ..
    } = &st[write]
    else {
        panic!()
    };
    let selected = st[..call]
        .iter()
        .find_map(|s| match s {
            Statement::Assign {
                place: Place::Local(id),
                value:
                    Expr {
                        kind: ExprKind::Local(source),
                        ..
                    },
            } if id == tmp => Some(*source),
            _ => None,
        })
        .unwrap();
    assert!(st[..call].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Index(..),ty:Ty::Record{..}}} if *id==selected)));
    assert!(call < write);
    assert!(
        matches!(&st[write-1],Statement::Check{kind:CheckKind::Bounds,predicate:Expr{kind:ExprKind::Binary(BinOp::And,_,r),..},..} if matches!(&r.kind,ExprKind::Binary(BinOp::Lt,_,limit) if limit.kind==ExprKind::Int(2)))
    );
}
#[test]
fn private_abi_uses_exact_flattened_record_array_words_and_hidden_result() {
    let p=lower_src("struct S{x:i64,y:bool} #[total] fn read(a:[S;16])->i64{return a[0].x;} fn f(a:[S;16])->i64{return read(a);}").unwrap();
    assert_eq!(
        p.functions[0].locals[0]
            .ty
            .owned_record_array_layout()
            .unwrap()
            .words,
        32
    );
    fail(
        "struct S{x:i64,y:bool} #[total] fn read(a:[S;16],k:u8)->i64{return a[0].x;} fn f(a:[S;16])->i64{return read(a,0);}",
        "exceeds 32 flattened ABI words",
    );
    fail(
        "struct S{x:i64,y:bool} #[total] fn copy(a:[S;16])->[S;16]{return a;}",
        "exceeds 32 flattened ABI words",
    );
    fail("struct S{x:i64,y:bool} fn f(a:[S;17]){}", "32-word layout");
    lower_src("struct S{x:u8} #[total] fn read(a:[S;32])->u8{return a[31].x;} fn f(a:[S;32])->u8{return read(a);}").unwrap();
    fail(
        "#[total] fn read(a:[u8;17])->u8{return a[0];} fn f(a:[u8;17])->u8{return read(a);}",
        "callee parameter",
    );
    lower_src("struct S{x:u8} #[total] fn empty()->[S;0]{return [];} fn main()->u64{return empty().len();}").unwrap();
    lower_src("struct Box<T>{value:T} #[total] fn read(a:[Box<u8>;2])->u8{return a[0].value;} fn f()->u8{return read([new Box<u8>{value:7},new Box<u8>{value:8}]);}").unwrap();
}
#[test]
fn invalid_declaration_dag_zero_length_cycle_and_metadata_limits_fail_closed() {
    for (s, n) in [
        ("struct A{x:u8,children:[A;0]}", "recursive record layout"),
        (
            "struct A{x:u8,b:[B;0]} struct B{x:u8,a:[A;0]}",
            "recursive record layout",
        ),
        (
            "struct Z{a:[u8;0]} struct A{x:u8,z:[Z;0]}",
            "at least one stored scalar word",
        ),
        ("struct A{x:u8,b:[Missing;0]}", "unknown nominal type"),
        (
            "struct S{x:u64,y:u64} struct A{slots:[S;17]}",
            "exceeds 32 flattened scalar words",
        ),
        (
            "struct S{x:u8} struct A{slots:[[S;1];1]}",
            "flat scalar array element type",
        ),
        (
            "enum E{A(i64)} struct A{slots:[E;1]}",
            "flat scalar array element type",
        ),
        (
            "struct S{x:u8} fn f(a:[[S;1];1]){}",
            "nested arrays of records",
        ),
        (
            "struct S{x:u8} fn f(){let a=[[new S{x:0}]];}",
            "nested arrays of records",
        ),
    ] {
        fail(s, n);
    }
    let mut source = "struct R0{value:u8}".to_owned();
    for level in 1..5 {
        let fields = (0..15)
            .map(|i| format!("f{i}:[R{};0]", level - 1))
            .collect::<Vec<_>>()
            .join(",");
        source += &format!("struct R{level}{{value:u8,{fields}}}");
    }
    fail(&source, "structural type nodes");
}
#[test]
fn wrong_nominal_shape_and_dynamic_partial_mutation_or_loan_rejected() {
    let prefix = "struct X{x:i64} struct Y{x:i64} struct Table{slots:[X;1]}";
    for (body, n) in [
        (
            "let mut a:[X;1]=[new X{x:0}];a[0]=new Y{x:0};",
            "expected Record",
        ),
        (
            "let a:[X;1]=[new X{x:0}];a[0]=new X{x:1};",
            "immutable binding",
        ),
        (
            "let mut a:[X;1]=[new X{x:0}];a[0].x=7;",
            "direct owned local path",
        ),
        (
            "let mut t=new Table{slots:[new X{x:0}]};t.slots[0].x=7;",
            "direct owned local path",
        ),
        (
            "let mut a:[X;1]=[new X{x:0}];let r=&a;a[0]=new X{x:7};",
            "live shared loan",
        ),
        (
            "let mut a:[X;1]=[new X{x:0}];let r=&mut a;",
            "record references",
        ),
        (
            "let mut a:[X;1]=[new X{x:0}];let r=&a[0..1];",
            "scalar array",
        ),
        ("let a:[X;1]=[new Y{x:0}];", "expected Record"),
    ] {
        fail(&format!("{prefix} fn f(){{{body}}}"), n);
    }
    fail(
        &format!("{prefix} #[total] fn f(r:&mut [X;1])->i64{{return (*r)[0].x;}}"),
        "exclusive owned procedure",
    );
    fail(
        &format!("{prefix} fn f(mut a:[X;1]){{}}"),
        "record parameters must be immutable",
    );
    fail(
        &format!("{prefix} fn f(a:[X;1],b:[X;1])->bool{{return a==b;}}"),
        "cannot compare",
    );
    let p = lower_src(&format!(
        "{prefix} fn f()->u64{{let mut a:[X;0]=[];a[0]=new X{{x:9}};return a.len();}}"
    ))
    .unwrap();
    assert!(p.functions[0].blocks[0].statements.iter().any(|s|matches!(s,Statement::Check{kind:CheckKind::Bounds,predicate:Expr{kind:ExprKind::Binary(BinOp::And,_,r),..},..} if matches!(&r.kind,ExprKind::Binary(BinOp::Lt,_,limit) if limit.kind==ExprKind::Int(0)))));
}

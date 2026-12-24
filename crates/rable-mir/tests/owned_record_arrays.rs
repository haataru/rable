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
    let errors = lower_src(s).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(n)),
        "expected {n:?}, got {errors:?} in {s}"
    );
}
const DEFS: &str =
    "struct Buffer{data:[u16;8],head:u64,count:u64} struct Queue{active:bool,inner:Buffer}";
const INIT: &str = "new Queue{active:true,inner:new Buffer{data:[0,0,0,0,0,0,0,0],head:0,count:0}}";

#[test]
fn layout_counts_scalar_array_cells_and_zero_width_offsets() {
    let empty = arr(Ty::Bool, 0);
    let data = arr(Ty::U16, 8);
    let inner = rec(
        "Buffer",
        vec![
            ("empty", empty.clone()),
            ("data", data.clone()),
            ("head", Ty::U64),
            ("end", empty.clone()),
        ],
    );
    let root = rec(
        "Queue",
        vec![
            ("active", Ty::Bool),
            ("inner", inner.clone()),
            ("trailing", empty.clone()),
        ],
    );
    let layout = root.record_layout().unwrap();
    assert_eq!((layout.words, layout.depth), (10, 2));
    assert_eq!(
        layout.fields,
        vec![
            RecordFieldLayout {
                offset: 0,
                words: 1
            },
            RecordFieldLayout {
                offset: 1,
                words: 9
            },
            RecordFieldLayout {
                offset: 10,
                words: 0
            }
        ]
    );
    assert_eq!(root.record_field_path(&[1, 0]), Some((1, &empty)));
    assert_eq!(root.record_field_path(&[1, 1]), Some((1, &data)));
    assert_eq!(root.record_field_path(&[1, 2]), Some((9, &Ty::U64)));
    assert_eq!(root.record_field_path(&[1, 3]), Some((10, &empty)));
    assert_eq!(root.record_field_path(&[2]), Some((10, &empty)));
    assert!(root.record_field_path(&[1, 1, 0]).is_none());
    let full = rec(
        "Full",
        vec![
            ("data", arr(Ty::U8, MAX_RECORD_ARRAY_ELEMENTS)),
            ("empty", empty),
        ],
    );
    assert_eq!(full.record_layout().unwrap().words, MAX_RECORD_WORDS);
}
#[test]
fn malformed_layouts_and_large_zero_field_trees() {
    for t in [
        rec("Zero", vec![("x", arr(Ty::U8, 0))]),
        rec("Over", vec![("x", arr(Ty::U8, 33))]),
        rec("Over", vec![("x", arr(Ty::U8, 32)), ("y", Ty::Bool)]),
        rec("Nested", vec![("x", arr(arr(Ty::U8, 1), 1))]),
        rec("EmptyBad", vec![("x", Ty::U8), ("y", arr(Ty::Unit, 0))]),
        rec(
            "RefBad",
            vec![(
                "x",
                arr(
                    Ty::Ref {
                        mutable: false,
                        inner: Box::new(Ty::U8),
                    },
                    1,
                ),
            )],
        ),
        rec(
            "RecordArray",
            vec![("x", arr(arr(rec("Leaf", vec![("x", Ty::U8)]), 1), 1))],
        ),
        rec(
            "BadChild",
            vec![
                ("x", Ty::U8),
                ("y", rec("Zero", vec![("v", arr(Ty::U8, 0))])),
            ],
        ),
        rec(
            "Mismatch",
            vec![
                ("a", rec("Inner", vec![("x", arr(Ty::U8, 1))])),
                ("b", rec("Inner", vec![("x", arr(Ty::U8, 2))])),
            ],
        ),
    ] {
        assert!(t.record_layout().is_none(), "{t:?}");
    }
    // An admitted thin record chain with many zero arrays can contain more
    // type nodes than the old scalar-word-only bound. Layout remains finite
    // and must not reject a valid zero-width field pattern.
    let mut child = rec("Leaf", vec![("value", Ty::U8)]);
    for level in 0..5 {
        let mut fields = (0..15)
            .map(|i| (format!("empty{i}"), arr(Ty::U8, 0)))
            .collect::<Vec<_>>();
        fields.push(("child".into(), child));
        child = Ty::Record {
            name: format!("Chain{level}"),
            fields,
        };
    }
    let many = Ty::Record {
        name: "Many".into(),
        fields: (0..16).map(|i| (format!("f{i}"), child.clone())).collect(),
    };
    let root = rec("Root", vec![("a", many.clone()), ("b", many)]);
    let layout = root.record_layout().unwrap();
    assert_eq!((layout.words, layout.depth), (32, 8));
}
#[test]
fn nested_index_store_has_exact_path_rhs_snapshot_and_relative_bound() {
    let src = format!(
        "{DEFS} #[total] fn update(input:Queue,i:u64,v:u16)->Queue requires{{i<input.inner.data.len()}} ensures{{result.inner.data[i]==v&&result.inner.head==old(input).inner.head}}{{let mut q=input;q.inner.data[i]=v;return q;}} fn main()->u16{{let q={INIT};return update(q,3,42).inner.data[3];}}"
    );
    let p = lower_src(&src).unwrap();
    let f = &p.functions[0];
    let q = f.locals.iter().position(|l| l.name == "q").unwrap();
    let st = &f.blocks[0].statements;
    let pos = st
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
    } = &st[pos]
    else {
        panic!()
    };
    assert_eq!(*local, q);
    assert_eq!(path, &[1, 0]);
    assert_eq!(
        f.locals[q].ty.record_field_path(path),
        Some((1, &arr(Ty::U16, 8)))
    );
    let ExprKind::Local(tmp) = value.kind else {
        panic!()
    };
    assert!(!f.locals[tmp].mutable);
    assert_eq!(index.ty, Ty::U64);
    let Statement::Check {
        kind: CheckKind::Bounds,
        predicate,
        ..
    } = &st[pos - 1]
    else {
        panic!()
    };
    let ExprKind::Binary(BinOp::And, _, right) = &predicate.kind else {
        panic!()
    };
    assert!(
        matches!(&right.kind,ExprKind::Binary(BinOp::Lt,idx,limit) if idx.as_ref()==index&&limit.kind==ExprKind::Int(8))
    );
    assert!(st[..pos-1].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Local(2),..}} if *id==tmp)));
    let ExprKind::Binary(BinOp::And, first, second) = &f.ensures[0].kind else {
        panic!()
    };
    assert!(
        matches!(&first.kind,ExprKind::Binary(BinOp::Eq,a,_) if matches!(&a.kind,ExprKind::Index(base,_) if matches!(&base.kind,ExprKind::Field(..))))
    );
    assert!(
        matches!(&second.kind,ExprKind::Binary(BinOp::Eq,_,b) if matches!(&b.kind,ExprKind::Field(inner,1) if matches!(&inner.kind,ExprKind::Field(owner,1) if owner.kind==ExprKind::Old(0))))
    );
    assert!(f.ret.record_layout().is_some());
}
#[test]
fn direct_field_array_index_and_len_do_not_copy_aggregate_place() {
    let src = format!(
        "{DEFS} #[total] fn idx(a:&mut [u64;1])->u64{{(*a)[0]=9;return 3;}} fn main()->u64{{let q={INIT};let mut a:[u64;1]=[0];let cell=q.inner.data[idx(&mut a)];return cast::<u64>(cell)+q.inner.data.len();}}"
    );
    let p = lower_src(&src).unwrap();
    let f = &p.functions[1];
    let q = f.locals.iter().position(|l| l.name == "q").unwrap();
    let st = &f.blocks[0].statements;
    let call = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="idx"))
        .unwrap();
    let read=st.iter().position(|s| matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Index(base,_),..},..} if matches!(&base.kind,ExprKind::Field(inner,0) if matches!(&inner.kind,ExprKind::Field(owner,1) if owner.kind==ExprKind::Local(q))))).unwrap();
    assert!(call < read);
    assert!(!st.iter().any(|s| matches!(
        s,
        Statement::Assign {
            value: Expr {
                kind: ExprKind::Field(..),
                ty: Ty::Array(..) | Ty::Record { .. }
            },
            ..
        }
    )));
    let found_len=st.iter().any(|s|matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Len(base),..},..} if matches!(&base.kind,ExprKind::Field(inner,0) if matches!(&inner.kind,ExprKind::Field(owner,1) if owner.kind==ExprKind::Local(q)))));
    // The binary RHS can carry Len directly, so search that expression too.
    let returned_len=st.iter().any(|s|matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Binary(BinOp::Add,_,r),..},..} if matches!(&r.kind,ExprKind::Len(base) if matches!(&base.kind,ExprKind::Field(inner,0) if matches!(&inner.kind,ExprKind::Field(owner,1) if owner.kind==ExprKind::Local(q))))));
    assert!(found_len || returned_len);
}
#[test]
fn whole_array_copy_and_rhs_snapshot_before_effectful_index() {
    let src = format!(
        "{DEFS} #[total] fn idx(a:&mut [u64;1])->u64{{let prior=(*a)[0];(*a)[0]=9;return prior;}} fn main()->u16{{let mut q={INIT};let mut a:[u64;1]=[3];let copy=q.inner.data;q.inner.data=[1,2,3,4,5,6,7,8];q.inner.data[idx(&mut a)]=q.inner.data[0];return copy[0];}}"
    );
    let p = lower_src(&src).unwrap();
    let f = &p.functions[1];
    let st = &f.blocks[0].statements;
    let whole=st.iter().position(|s|matches!(s,Statement::Assign{place:Place::Field{path,..},value} if path==&[1,0]&&matches!(value.ty,Ty::Array(..)))).unwrap();
    let call = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="idx"))
        .unwrap();
    let write = st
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
    assert!(whole < call && call < write);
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
    let snapshot = st[..call]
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
    assert!(st[..call].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Index(..),..}} if *id==snapshot)));
}
#[test]
fn queue_shape_error_paths_and_relative_zero_guard() {
    for (s, n) in [
        ("struct A{x:[u8;0]}", "at least one stored scalar word"),
        ("struct A{x:[u8;33]}", "length exceeds 32"),
        (
            "struct A{x:[u8;32],y:bool}",
            "exceeds 32 flattened scalar words",
        ),
        ("struct A{x:[[u8;1];1]}", "flat scalar array element"),
        ("struct A{x:[();0],y:u8}", "flat scalar array element"),
        ("struct A{x:[&i64;1]}", "flat scalar array element"),
        (
            "struct L{x:u8} struct A{x:[[L;1];1]}",
            "flat scalar array element",
        ),
        (
            "enum E{A(i64)} struct A{x:[E;1]}",
            "flat scalar array element",
        ),
        ("struct A<T>{x:[T;2]}", "generic record field"),
    ] {
        fail(s, n);
    }
    let src = "struct S{data:[u8;0],flag:bool} fn f()->bool{let mut s=new S{flag:true,data:[]};s.data[0]=1;return s.flag;}";
    let p = lower_src(src).unwrap();
    let st = &p.functions[0].blocks[0].statements;
    assert!(st.iter().any(|s|matches!(s,Statement::Check{kind:CheckKind::Bounds,predicate:Expr{kind:ExprKind::Binary(BinOp::And,_,right),..},..} if matches!(&right.kind,ExprKind::Binary(BinOp::Lt,_,limit) if limit.kind==ExprKind::Int(0)))));
    let p = lower_src(
        "struct S{a:[u8;2],b:u64} fn f()->u64{let mut s=new S{a:[1,2],b:42};s.a[2]=0;return s.b;}",
    )
    .unwrap();
    // MIR emits a relative failure obligation even if physical parent has
    // space for that offset; the verifier must reject the false check.
    assert!(p.functions[0].blocks[0].statements.iter().any(|s|matches!(s,Statement::Check{kind:CheckKind::Bounds,predicate:Expr{kind:ExprKind::Binary(BinOp::And,_,right),..},..} if matches!(&right.kind,ExprKind::Binary(BinOp::Lt,idx,limit) if idx.kind==ExprKind::Int(2)&&limit.kind==ExprKind::Int(2)))));
    for (body, n) in [
        ("q.inner.data[0]=true;", "expected U16"),
        (
            "q.inner.data[0]=(new Buffer{data:[0,0,0,0,0,0,0,0],head:0,count:0});",
            "expected U16",
        ),
        ("q.inner.data[false]=1;", "array index must be i64 or u64"),
        (
            "let i:u8=0;q.inner.data[i]=1;",
            "array index must be i64 or u64",
        ),
        ("q.inner.head[0]=1;", "requires a scalar array field"),
        ("q.inner.data[0].x=1;", "direct owned local path"),
        ("q.inner.data=[0,0];", "array literal of length"),
        ("let loan=&q;q.inner.data[0]=1;", "record references"),
    ] {
        fail(&format!("{DEFS} fn f(){{let mut q={INIT};{body}}}"), n);
    }
    fail(
        &format!("{DEFS} fn f(){{let q={INIT};q.inner.data[0]=1;}}"),
        "immutable binding",
    );
}

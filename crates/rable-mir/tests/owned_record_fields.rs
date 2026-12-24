use rable_mir::*;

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
fn rec(name: &str, fields: Vec<(&str, Ty)>) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: fields.into_iter().map(|(n, t)| (n.into(), t)).collect(),
    }
}
const DEFS: &str = "struct Cell{x:i64,y:u8} struct Pair{head:bool,left:Cell,right:Cell}";

#[test]
fn shared_path_offsets_and_exact_terminal_types_are_checked() {
    let cell = rec("Cell", vec![("x", Ty::I64), ("y", Ty::U8)]);
    let root = rec(
        "Pair",
        vec![
            ("head", Ty::Bool),
            ("left", cell.clone()),
            ("right", cell.clone()),
        ],
    );
    assert_eq!(root.record_field_path(&[0]), Some((0, &Ty::Bool)));
    assert_eq!(root.record_field_path(&[1]), Some((1, &cell)));
    assert_eq!(root.record_field_path(&[1, 0]), Some((1, &Ty::I64)));
    assert_eq!(root.record_field_path(&[1, 1]), Some((2, &Ty::U8)));
    assert_eq!(root.record_field_path(&[2]), Some((3, &cell)));
    assert_eq!(root.record_field_path(&[2, 1]), Some((4, &Ty::U8)));
    for path in [&[][..], &[3], &[1, 2], &[0, 0], &[1, 0, 0], &[usize::MAX]] {
        assert!(root.record_field_path(path).is_none());
    }
    assert!(Ty::I64.record_field_path(&[0]).is_none());
    let bad_root = rec(
        "Bad",
        vec![
            ("valid", Ty::I64),
            ("duplicate", cell),
            ("duplicate", Ty::Bool),
        ],
    );
    assert!(bad_root.record_field_path(&[0]).is_none()); // whole root validated
    let mut deep = rec("Leaf", vec![("x", Ty::I8)]);
    for i in 1..MAX_RECORD_DEPTH {
        deep = rec(&format!("D{i}"), vec![("child", deep)]);
    }
    assert_eq!(
        deep.record_field_path(&[0; MAX_RECORD_DEPTH]),
        Some((0, &Ty::I8))
    );
    assert!(deep.record_field_path(&[0; MAX_RECORD_DEPTH + 1]).is_none());
}
#[test]
fn scalar_and_subrecord_assignment_have_precise_static_paths_and_immutable_rhs() {
    let src = format!(
        "{DEFS} fn main()->i64{{let mut p=new Pair{{head:true,left:new Cell{{x:1,y:2}},right:new Cell{{x:3,y:4}}}};let old_copy=p;p.left.x=9;p.right=p.left;p.left.y=8;return old_copy.left.x+p.right.x;}}"
    );
    let p = lower_src(&src).unwrap();
    let f = &p.functions[0];
    let id = f.locals.iter().position(|l| l.name == "p").unwrap();
    let saved = f.locals.iter().position(|l| l.name == "old_copy").unwrap();
    let st = &f.blocks[0].statements;
    let writes = st
        .iter()
        .enumerate()
        .filter_map(|(i, s)| match s {
            Statement::Assign {
                place: Place::Field { local, path },
                value,
            } => Some((i, local, path, value)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(writes.len(), 3);
    assert_eq!(
        writes
            .iter()
            .map(|(_, _, p, _)| p.as_slice())
            .collect::<Vec<_>>(),
        [&[1, 0][..], &[2][..], &[1, 1][..]]
    );
    assert!(writes.iter().all(|(_, local, _, _)| **local == id));
    for (at, _, path, rhs) in writes {
        let ExprKind::Local(tmp) = rhs.kind else {
            panic!()
        };
        assert!(!f.locals[tmp].mutable);
        let (_, expected) = f.locals[id].ty.record_field_path(path).unwrap();
        assert_eq!(&rhs.ty, expected);
        assert!(
            matches!(&st[at-1],Statement::Assign{place:Place::Local(local),value} if *local==tmp && &value.ty==expected)
        );
    }
    let copy_at=st.iter().position(|s|matches!(s,Statement::Assign{place:Place::Local(local),value:Expr{kind:ExprKind::Local(source),..}} if *local==saved&&*source==id)).unwrap();
    let first = st
        .iter()
        .position(|s| {
            matches!(
                s,
                Statement::Assign {
                    place: Place::Field { .. },
                    ..
                }
            )
        })
        .unwrap();
    assert!(copy_at < first);
    assert_eq!(f.locals[id].ty, f.locals[saved].ty);
}
#[test]
fn exact_subrecord_rhs_snapshots_and_old_postconditions() {
    let src = format!(
        "{DEFS} #[total] fn update(input:Pair)->Pair ensures{{result.left.x==old(input).right.x&&result.right.y==old(input).right.y}}{{let mut p=input;p.left=p.right;p.left.y=0;return p;}} fn main()->i64{{let x=new Pair{{head:false,left:new Cell{{x:1,y:2}},right:new Cell{{x:3,y:4}}}};return update(x).left.x;}}"
    );
    let p = lower_src(&src).unwrap();
    let update = &p.functions[0];
    assert!(!update.locals[update.params[0]].mutable);
    let st = &update.blocks[0].statements;
    let at = st
        .iter()
        .position(|s| matches!(s,Statement::Assign{place:Place::Field{path,..},..} if path==&[1]))
        .unwrap();
    let Statement::Assign { value: rhs, .. } = &st[at] else {
        panic!()
    };
    let ExprKind::Local(temp) = rhs.kind else {
        panic!()
    };
    let Statement::Assign {
        place: Place::Local(snapshot),
        value: Expr {
            kind: ExprKind::Local(source),
            ..
        },
    } = &st[at - 1]
    else {
        panic!()
    };
    assert_eq!(*snapshot, temp);
    assert!(st[..at].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(local),value:Expr{kind:ExprKind::Field(_,2),..}} if local==source)));
    let ExprKind::Binary(BinOp::And, left, _) = &update.ensures[0].kind else {
        panic!()
    };
    let ExprKind::Binary(BinOp::Eq, _, old) = &left.kind else {
        panic!()
    };
    let ExprKind::Field(base, 0) = &old.kind else {
        panic!()
    };
    assert!(matches!(&base.kind,ExprKind::Field(owner,2) if owner.kind==ExprKind::Old(0)));
}
#[test]
fn effectful_rhs_completed_before_static_store() {
    let src = "struct S{x:i64,y:i64} #[total] fn read(a:&[i64;2])->S{return new S{x:(*a)[0],y:(*a)[1]};} #[total] fn mutate(a:&mut [i64;2])->i64{(*a)[0]=9;return 7;} fn main()->i64{let mut a:[i64;2]=[1,2];let mut r=new S{x:0,y:0};r.x=read(&a).x+mutate(&mut a);return r.x;}";
    let p = lower_src(src).unwrap();
    let st = &p.functions[2].blocks[0].statements;
    let read = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="read"))
        .unwrap();
    let mutate = st
        .iter()
        .position(|s| matches!(s,Statement::Call{function,..} if function=="mutate"))
        .unwrap();
    let write = st
        .iter()
        .position(|s| {
            matches!(
                s,
                Statement::Assign {
                    place: Place::Field { .. },
                    ..
                }
            )
        })
        .unwrap();
    assert!(read < mutate && mutate < write);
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
    assert!(matches!(&st[write-1],Statement::Assign{place:Place::Local(id),..} if id==tmp));
}
#[test]
fn wrong_type_path_and_ownership_fail_closed() {
    let init = "new Pair{head:false,left:new Cell{x:1,y:2},right:new Cell{x:3,y:4}}";
    for (body, n) in [
        (format!("let p={init};p.left.x=7;"), "immutable binding"),
        (format!("let mut p={init};p.left.x=true;"), "expected I64"),
        (
            format!("let mut p={init};p.left.x.y=1;"),
            "non-record value",
        ),
        (format!("let mut p={init};p.left.z=1;"), "unknown field"),
        (
            format!("let mut p={init};p.left=0;"),
            "cannot be represented as Record",
        ),
        (
            format!("let mut p={init};p.left=new Other{{x:0,y:0}};"),
            "expected Record",
        ),
        (
            format!("let mut p={init};let r=&p;p.left.x=7;"),
            "record references",
        ),
        (
            format!("let mut p={init};let r=&mut p;p.left.x=7;"),
            "record references",
        ),
        (
            "let mut a:[i64;1]=[0];a[0].x=1;".to_owned(),
            "direct owned local path",
        ),
        (
            "let mut a:i64=0;let r=&mut a;(*r).x=1;".to_owned(),
            "direct owned local path",
        ),
        ("let mut a:i64=0;a.x=1;".to_owned(), "owned record local"),
        (
            "(new Cell{x:0,y:0}).x=1;".to_owned(),
            "direct owned local path",
        ),
    ] {
        fail(
            &format!("{DEFS} struct Other{{x:i64,y:u8}} fn f(){{{body}}}"),
            n,
        );
    }
    fail(
        &format!("{DEFS} fn f(p:Pair){{p.left.x=0;}}"),
        "immutable binding",
    );
    fail(
        &format!("{DEFS} fn f(mut p:Pair){{p.left.x=0;}}"),
        "record parameters must be immutable",
    );
}
#[test]
fn nested_path_limit_exact_and_loop_store_is_explicit() {
    let mut defs = "struct A0{x:i8}".to_owned();
    for i in 1..MAX_RECORD_DEPTH {
        defs += &format!("struct A{i}{{child:A{}}}", i - 1);
    }
    let mut value = "new A0{x:0}".to_owned();
    for i in 1..MAX_RECORD_DEPTH {
        value = format!("new A{i}{{child:{value}}}");
    }
    let path = format!("{}x", "child.".repeat(MAX_RECORD_DEPTH - 1));
    let p = lower_src(&format!(
        "{defs} fn main()->i8{{let mut a={value};a.{path}=7;return a.{path};}}"
    ))
    .unwrap();
    assert!(p.functions[0].blocks[0].statements.iter().any(|s|matches!(s,Statement::Assign{place:Place::Field{path,..},..} if path.len()==MAX_RECORD_DEPTH)));
    let p=lower_src("struct S{x:u64,y:u64} #[total] fn run(n:u64)->u64{let mut s=new S{x:0,y:7};while s.x<n invariant{s.x<=n&&s.y==7} decreases{n-s.x}{s.x=s.x+1;}return s.y;}").unwrap();
    let f = &p.functions[0];
    assert!(f.blocks.iter().any(|b| b.decreases.is_some()));
    assert!(
        f.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(s,Statement::Assign{place:Place::Field{path,..},..} if path==&[0]))
    );
}

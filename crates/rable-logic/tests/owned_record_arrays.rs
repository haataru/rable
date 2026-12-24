use rable_logic::{Report, Verdict, certify_linear, verify};
use rable_mir::{Expr, ExprKind, Local, Place, Program, Statement, Ty, lower};
fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
fn check(src: &str) -> Report {
    verify(&mir(src))
}
fn good(src: &str) {
    let r = check(src);
    assert!(r.verified.is_some(), "{src}\n{:?}", r.findings);
}
const DEFS: &str = "struct Storage{data:[i64;4]} struct Buffer{inner:Storage,tag:bool}";
const UPDATE: &str = "struct Storage{data:[i64;4]} struct Buffer{inner:Storage,tag:bool} #[total] fn update(a:Buffer,i:u64,v:i64)->Buffer requires{i<4} ensures{result.inner.data[i]==v && result.tag==old(a).tag} ensures{forall k:u64 in 0..4{k==i || result.inner.data[k]==old(a).inner.data[k]}}{let mut b:Buffer=a;b.inner.data[i]=v;return b;}";

#[test]
fn dynamic_nested_array_write_preserves_all_other_cells_and_old() {
    good(&format!(
        "{UPDATE} fn f(a:Buffer)->i64 ensures{{result==a.inner.data[3]}}{{let b:Buffer=update(a,1,42);assert(b.inner.data[1]==42);assert(b.tag==a.tag);return b.inner.data[3];}}"
    ));
    good(&format!(
        "{DEFS} fn f(p:Buffer,i:i64)->i64 requires{{0<=i && i<4}} ensures{{result==p.inner.data[0]}}{{let mut q:Buffer=p;let snapshot:[i64;4]=q.inner.data;q.inner.data[i]=42;return snapshot[0];}}"
    ));
}
#[test]
fn whole_nested_array_assignment_is_deep_value_snapshot() {
    good(
        "struct Storage{data:[i64;2]} struct Buffer{inner:Storage,other:[i64;2],tag:bool} fn f(p:Buffer)->i64 ensures{result==p.other[1]}{let mut q:Buffer=p;q.inner.data=q.other;q.other[1]=42;assert(q.tag==p.tag);return q.inner.data[1];}",
    );
}
#[test]
fn rhs_snapshot_precedes_effectful_index_evaluation() {
    good(
        "struct Buffer{data:[i64;2],tag:bool} #[total] fn make(a:&mut [i64;1])->i64 ensures{(*a)[0]==1 && result==10}{(*a)[0]=1;return 10;} #[total] fn index(a:&mut [i64;1])->u64 requires{(*a)[0]==1} ensures{(*a)[0]==2 && result==0}{(*a)[0]=2;return 0;} fn f()->i64 ensures{result==10}{let mut s:Buffer=new Buffer{data:[0,0],tag:true};let mut aux:[i64;1]=[0];s.data[index(&mut aux)]=make(&mut aux);assert(aux[0]==2);assert(s.tag);return s.data[0];}",
    );
}
#[test]
fn empty_field_layout_has_no_cells_and_cannot_be_indexed() {
    good(
        "struct Empty{data:[i64;0],tag:bool} fn f(a:Empty)->u64 ensures{result==0}{let mut b:Empty=a;b.data=[];assert(b.tag==a.tag);return b.data.len();}",
    );
    let r = check(
        "struct Empty{data:[i64;0],tag:bool} fn bad(a:Empty)->bool{let mut b:Empty=a;b.data[0]=42;return b.tag;}",
    );
    assert!(r.verified.is_none());
    assert!(
        r.findings.iter().any(|f| f.verdict == Verdict::Refuted),
        "{:?}",
        r.findings
    );
}
#[test]
fn typed_false_indexed_frame_replays_nested_dot_index_witness() {
    let r = check(&format!(
        "{DEFS} fn bad(p:Buffer,i:u64)->i64 requires{{i==1 && p.inner.data[0]==4 && p.inner.data[1]==7 && p.inner.data[2]==8 && p.inner.data[3]==9 && p.tag}} ensures{{result==old(p).inner.data[i]}}{{let mut q:Buffer=p;q.inner.data[i]=42;return q.inner.data[i];}}"
    ));
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(
        f.counterexample,
        [
            ("p.inner.data[0]".into(), "4".into()),
            ("p.inner.data[1]".into(), "7".into()),
            ("p.inner.data[2]".into(), "8".into()),
            ("p.inner.data[3]".into(), "9".into()),
            ("p.tag".into(), "true".into()),
            ("i".into(), "1".into())
        ]
    );
}
#[test]
fn loop_havoc_root_and_explicit_array_frame_invariant() {
    good(
        "struct Buffer{data:[u8;2],tag:bool} #[total] fn f(n:u8,flag:bool)->u8 ensures{result==0}{let mut q:Buffer=new Buffer{data:[n,7],tag:flag};while q.data[0]>0 invariant{q.data[1]==7 && q.tag==flag} decreases{q.data[0]}{q.data[0]=q.data[0]-1;}assert(q.data[1]==7 && q.tag==flag);return q.data[0];}",
    );
    let r = check(
        "struct Buffer{data:[u8;2]} #[total] fn bad(n:u8)->u8 ensures{result==0}{let mut q:Buffer=new Buffer{data:[0,0]};let mut k:u8=n;while k>0 invariant{true} decreases{k}{q.data[1]=1;k=k-1;}return q.data[1];}",
    );
    assert!(r.verified.is_none());
}
#[test]
fn literal_cell_update_has_independent_linear_certificate() {
    let p = mir(
        "struct Buffer{data:[i64;2],tag:bool} #[total] fn f(a:Buffer,v:i64)->Buffer ensures{result.data[0]==old(a).data[0]} ensures{result.data[1]==v} ensures{result.tag==old(a).tag}{let mut q:Buffer=a;q.data[1]=v;return q;}",
    );
    let cert = certify_linear(&p).expect("linear exact nested array update");
    assert!(!cert.certificates().is_empty());
}
fn field_stmt(p: &mut Program) -> &mut Statement {
    p.functions[0]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.statements)
        .find(|s| {
            matches!(
                s,
                Statement::Assign {
                    place: Place::FieldIndex { .. },
                    ..
                }
            )
        })
        .expect("indexed field statement")
}
#[test]
fn malformed_direct_mir_relative_field_path_and_element_types_reject() {
    let p = mir(UPDATE);
    for invalid in [vec![], vec![9], vec![0], vec![0, 0, 0], vec![1]] {
        let mut bad = p.clone();
        let Statement::Assign {
            place: Place::FieldIndex { path, .. },
            ..
        } = field_stmt(&mut bad)
        else {
            unreachable!()
        };
        *path = invalid;
        assert!(verify(&bad).verified.is_none());
    }
    let mut bad = p.clone();
    let Statement::Assign {
        place: Place::FieldIndex { index, .. },
        ..
    } = field_stmt(&mut bad)
    else {
        unreachable!()
    };
    *index = Expr {
        ty: Ty::U8,
        kind: ExprKind::Int(0),
    };
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let id = bad.functions[0].params[2];
    let Statement::Assign {
        place: Place::FieldIndex { index, .. },
        ..
    } = field_stmt(&mut bad)
    else {
        unreachable!()
    };
    // A forged u64 annotation does not change the declared i64 local.
    *index = Expr {
        ty: Ty::U64,
        kind: ExprKind::Local(id),
    };
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let Statement::Assign { value, .. } = field_stmt(&mut bad) else {
        unreachable!()
    };
    *value = Expr {
        ty: Ty::Bool,
        kind: ExprKind::Bool(false),
    };
    assert!(verify(&bad).verified.is_none());
    // Physical parent has a tag cell after data[3]. Index 4 is still
    // outside this exact array, even if a flattened address would fit.
    let mut bad = p.clone();
    let Statement::Assign {
        place: Place::FieldIndex { index, .. },
        ..
    } = field_stmt(&mut bad)
    else {
        unreachable!()
    };
    *index = Expr {
        ty: Ty::U64,
        kind: ExprKind::Int(4),
    };
    assert!(verify(&bad).verified.is_none());
    let mut bad = p;
    let mut dead = bad.functions[0].blocks[0].clone();
    dead.statements.retain(|s| {
        matches!(
            s,
            Statement::Assign {
                place: Place::FieldIndex { .. },
                ..
            }
        )
    });
    for s in &mut dead.statements {
        if let Statement::Assign {
            place: Place::FieldIndex { path, .. },
            ..
        } = s
        {
            path.push(77);
        }
    }
    bad.functions[0].blocks.push(dead);
    assert!(verify(&bad).verified.is_none());
}
#[test]
fn malformed_record_index_owner_and_array_layout_fail_closed() {
    let p = mir(UPDATE);
    let mut bad = p.clone();
    let Statement::Assign {
        place: Place::FieldIndex { local, .. },
        ..
    } = field_stmt(&mut bad)
    else {
        unreachable!()
    };
    let owner = *local;
    bad.functions[0].locals[owner].mutable = false;
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let param = bad.functions[0].params[0];
    let Statement::Assign {
        place: Place::FieldIndex { local, .. },
        ..
    } = field_stmt(&mut bad)
    else {
        unreachable!()
    };
    *local = param;
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let f = &mut bad.functions[0];
    let id = f.locals.len();
    let ty = f.locals[owner].ty.clone();
    f.locals.push(Local {
        name: "uninitialized".into(),
        ty,
        mutable: true,
    });
    let Statement::Assign {
        place: Place::FieldIndex { local, .. },
        ..
    } = field_stmt(&mut bad)
    else {
        unreachable!()
    };
    *local = id;
    assert!(verify(&bad).verified.is_none());
    for fields in [
        vec![("empty".into(), Ty::Array(Box::new(Ty::I64), 0))],
        vec![("too_wide".into(), Ty::Array(Box::new(Ty::I64), 33))],
        vec![(
            "nested".into(),
            Ty::Array(Box::new(Ty::Array(Box::new(Ty::I64), 1)), 1),
        )],
        vec![(
            "records".into(),
            Ty::Array(
                Box::new(Ty::Record {
                    name: "Leaf".into(),
                    fields: vec![("x".into(), Ty::U64)],
                }),
                33,
            ),
        )],
    ] {
        let mut bad = p.clone();
        bad.functions[0].locals.push(Local {
            name: "unused".into(),
            ty: Ty::Record {
                name: "Invalid".into(),
                fields,
            },
            mutable: false,
        });
        assert!(verify(&bad).verified.is_none());
    }
}
#[test]
fn array_field_extent_is_part_of_exact_field_type() {
    let mut p = mir(
        "struct B{data:[i64;2]} fn f(a:B,src:[i64;2],other:[i64;1])->i64 {let mut q:B=a;q.data=src;return q.data[0];}",
    );
    let id = p.functions[0].params[2];
    let ty = p.functions[0].locals[id].ty.clone();
    for block in &mut p.functions[0].blocks {
        for s in &mut block.statements {
            if let Statement::Assign {
                place: Place::Field { .. },
                value,
            } = s
            {
                *value = Expr {
                    ty: ty.clone(),
                    kind: ExprKind::Local(id),
                };
            }
        }
    }
    assert!(verify(&p).verified.is_none());
}
#[test]
fn bounded_fifo_wrap_full_empty_and_fifo_order() {
    let src = r#"
 struct Queue{data:[i64;2],head:u64,used:u64}
 #[total] fn push(q:Queue,v:i64)->Queue
   requires{q.head<2 && q.used<=2}
   ensures{result.head==q.head && result.used<=2}
   ensures{q.used==2 || result.used==q.used+1}
   ensures{q.used!=2 || (result.used==2 && result.data[0]==q.data[0] && result.data[1]==q.data[1])}
   ensures{q.used==2 || !(q.head+q.used==0 || q.head+q.used==2) || (result.data[0]==v && result.data[1]==q.data[1])}
   ensures{q.used==2 || q.head+q.used!=1 || (result.data[1]==v && result.data[0]==q.data[0])}
 {
   let mut out:Queue=q;
   if q.used<2{
      let mut tail:u64=q.head+q.used;
      if tail>=2{tail=tail-2;}
      out.data[tail]=v;
      out.used=q.used+1;
   }
   return out;
 }
 #[total] fn pop(q:Queue)->Queue
   requires{q.head<2 && q.used<=2}
   ensures{result.head<2 && result.used<=2}
   ensures{result.data[0]==q.data[0] && result.data[1]==q.data[1]}
   ensures{q.used!=0 || (result.head==q.head && result.used==0)}
   ensures{q.used==0 || (result.used==q.used-1 && result.head==1-q.head)}
 {
   let mut out:Queue=q;
   if q.used>0{out.head=1-q.head;out.used=q.used-1;}
   return out;
 }
 #[total] fn front(q:Queue)->i64 requires{q.head<2 && 0<q.used && q.used<=2} ensures{result==q.data[q.head]}{return q.data[q.head];}
 fn main()->i64 ensures{result==33}{
   let empty:Queue=new Queue{data:[0,0],head:1,used:0};
   let a:Queue=push(empty,11);
   let b:Queue=push(a,22);
   let full:Queue=push(b,99);
   let first:i64=front(full);
   let c:Queue=pop(full);
   let second:i64=front(c);
   let d:Queue=pop(c);
   let still_empty:Queue=pop(d);
   assert(still_empty.used==0 && still_empty.head==empty.head);
   return first+second;
 }
 "#;
    let p = mir(src);
    let r = verify(&p);
    assert!(r.verified.is_some(), "{:?}", r.findings);
    assert_eq!(
        rable_semantics::execute(&p, "main", &[], 200_000),
        rable_semantics::Outcome::Returned(rable_semantics::Value::I64(33))
    );
}

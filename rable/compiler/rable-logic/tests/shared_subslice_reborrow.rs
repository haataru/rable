use rable_logic::{Verdict, verify};
use rable_mir::{
    BasicBlock, Expr, ExprKind, Function, Local, Place, Program, Statement, Terminator, Ty, lower,
};

const FIRST: &str = "#[total] fn first(r:&[i64])->i64 requires {0<(*r).len()} ensures {result==old(*r)[0]} {return (*r)[0];}";
const SIZE: &str =
    "#[total] fn size(r:&[i64])->u64 ensures {result==(*r).len()} {return (*r).len();}";
const WINDOW: &str = "#[total] fn window(r:&[i64],lo:u64,hi:u64)->i64 requires {lo<hi && hi<=(*r).len()} ensures {result==(*r)[lo]} {return first(&(*r)[lo..hi]);}";

fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).unwrap()).unwrap()
}
fn good(src: &str) {
    let report = verify(&mir(src));
    assert!(report.verified.is_some(), "{src}\n{:?}", report.findings);
}
fn u(n: i128) -> Expr {
    Expr {
        ty: Ty::U64,
        kind: ExprKind::Int(n),
    }
}
fn local(id: usize) -> Expr {
    Expr {
        ty: Ty::U64,
        kind: ExprKind::Local(id),
    }
}
fn call_arg(f: &mut Function) -> &mut Expr {
    f.blocks
        .iter_mut()
        .flat_map(|b| &mut b.statements)
        .find_map(|s| {
            if let Statement::Call { args, .. } = s {
                args.iter_mut()
                    .find(|a| matches!(a.kind, ExprKind::BorrowSharedSubslice { .. }))
            } else {
                None
            }
        })
        .unwrap()
}
fn find_f<'a>(p: &'a mut Program, name: &str) -> &'a mut Function {
    p.functions.iter_mut().find(|f| f.name == name).unwrap()
}

#[test]
fn dynamic_projection_into_nonzero_parent_and_composed_subview() {
    good(&format!(
        "{FIRST} {WINDOW} fn main()->i64 ensures{{result==30}}{{let a:[i64;4]=[10,20,30,40];return window(&a[1..4],1,2);}}"
    ));
    good(&format!(
        "{FIRST} #[total] fn middle(r:&[i64])->i64 requires{{2<=(*r).len()}} ensures{{result==old(*r)[1]}}{{return first(&(*r)[1..2]);}} #[total] fn outer(r:&[i64],lo:u64)->i64 requires{{lo+2<=(*r).len()}} ensures{{result==(*r)[lo+1]}}{{return middle(&(*r)[lo..lo+2]);}} fn main()->i64 ensures{{result==40}}{{let a:[i64;4]=[10,20,30,40];return outer(&a[1..4],1);}}"
    ));
}

#[test]
fn empty_endpoint_full_cap_and_parent_frame_are_exact() {
    good(&format!(
        "{SIZE} #[total] fn end(r:&[i64])->u64 ensures{{result==0}}{{return size(&(*r)[(*r).len()..(*r).len()]);}} fn main()->u64 ensures{{result==0}}{{let a:[i64;0]=[];return end(&a[0..0]);}}"
    ));
    good(&format!(
        "{SIZE} #[total] fn full(r:&[i64])->u64 requires{{(*r).len()==64}} ensures{{result==64}}{{return size(&(*r)[0..64]);}} fn f(a:[i64;256])->u64 ensures{{result==64}}{{return full(&a[192..256]);}}"
    ));
    good(&format!(
        "{FIRST} #[total] fn parent(r:&[i64])->i64 requires{{(*r).len()>=2}} ensures{{result==old(*r)[0]}}{{let x:i64=first(&(*r)[1..2]);assert(x==(*r)[1]);return (*r)[0];}}"
    ));
}

#[test]
fn same_parent_shared_aliases_and_left_to_right_capture() {
    good(
        "#[total] fn pair(a:&[i64],b:&[i64])->bool requires{(*a).len()>0 && (*b).len()>0} ensures{result==((*a)[0]==(*b)[0])}{return (*a)[0]==(*b)[0];} #[total] fn same(r:&[i64])->bool requires{(*r).len()>=1} ensures{result}{return pair(&(*r)[0..1],r);}",
    );
    good(&format!(
        "{SIZE} #[total] fn bump(x:&mut u64)->u64 ensures{{*x==2 && result==3}}{{*x=2;return 3;}} #[total] fn window(r:&[i64])->u64 requires{{(*r).len()>=3}} ensures{{result==2}}{{let mut lo:u64=1;return size(&(*r)[lo..bump(&mut lo)]);}}"
    ));
}

#[test]
fn source_wrong_tail_reversed_and_false_child_contract_never_admit() {
    for source in [
        format!(
            "{SIZE} #[total] fn f(r:&[i64])->u64 requires{{(*r).len()==1}}{{return size(&(*r)[1..2]);}}"
        ),
        format!(
            "{SIZE} #[total] fn f(r:&[i64])->u64 requires{{(*r).len()==3}}{{return size(&(*r)[2..1]);}}"
        ),
        format!("{FIRST} #[total] fn f(r:&[i64])->i64{{return first(&(*r)[0..0]);}}"),
        format!(
            "{FIRST} #[total] fn f(r:&[i64])->i64 requires{{(*r).len()==2 && (*r)[0]==10 && (*r)[1]==20}} ensures{{result==(*r)[0]}}{{return first(&(*r)[1..2]);}}"
        ),
    ] {
        let report = verify(&mir(&source));
        assert!(report.verified.is_none(), "{source}\n{:?}", report.findings);
        assert!(
            report
                .findings
                .iter()
                .any(|f| matches!(f.verdict, Verdict::Refuted | Verdict::Unknown))
        );
    }
}

fn base() -> Program {
    mir(&format!(
        "{SIZE} #[total] fn f(r:&[i64])->u64 requires{{(*r).len()==1 && (*r)[0]==7}} ensures{{result==1}}{{return size(&(*r)[0..1]);}}"
    ))
}

#[test]
fn raw_mir_rechecks_current_relative_extent_not_stale_source_guard() {
    let mut p = base();
    let f = find_f(&mut p, "f");
    if let ExprKind::BorrowSharedSubslice { start, len, .. } = &mut call_arg(f).kind {
        **start = u(0);
        **len = u(1);
    } else {
        unreachable!()
    }
    assert!(verify(&p).verified.is_some());
    let f = find_f(&mut p, "f");
    if let ExprKind::BorrowSharedSubslice { start, .. } = &mut call_arg(f).kind {
        // Original source guard allows [0,1); forged raw MIR would expose
        // physical cell 1 even though parent active length is only one.
        **start = u(1);
    }
    let report = verify(&p);
    assert!(report.verified.is_none(), "{:?}", report.findings);
    let finding = report
        .findings
        .iter()
        .find(|f| f.obligation.contains("call size arg[0]") && f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    assert_eq!(
        finding.counterexample,
        [("r.len".into(), "1".into()), ("r[0]".into(), "7".into()),]
    );
    use rable_semantics::{Outcome, Value, execute};
    assert_eq!(
        execute(&p, "f", &[Value::SharedSlice(vec![Value::I64(7)])], 5000),
        Outcome::Trapped("shared subslice extent out of bounds".into())
    );
}

#[test]
fn malformed_capture_shape_and_parent_are_rejected_even_in_dead_mir() {
    for mutation in 0..5 {
        let mut p = base();
        let f = find_f(&mut p, "f");
        let mut dead = f.blocks[0].clone();
        let arg = dead
            .statements
            .iter_mut()
            .find_map(|s| {
                if let Statement::Call { args, .. } = s {
                    args.iter_mut()
                        .find(|a| matches!(a.kind, ExprKind::BorrowSharedSubslice { .. }))
                } else {
                    None
                }
            })
            .unwrap();
        let ExprKind::BorrowSharedSubslice { parent, start, len } = &mut arg.kind else {
            unreachable!()
        };
        match mutation {
            0 => *parent = usize::MAX,
            1 => **start = u(-1),
            2 => **len = u(u64::MAX as i128 + 1),
            3 => {
                **start = Expr {
                    ty: Ty::I64,
                    kind: ExprKind::Int(0),
                }
            }
            _ => {
                arg.ty = Ty::Ref {
                    mutable: true,
                    inner: Box::new(Ty::Slice(Box::new(Ty::I64))),
                }
            }
        }
        f.blocks.push(dead);
        assert!(verify(&p).verified.is_none(), "mutation {mutation}");
    }
}

#[test]
fn capture_requires_immutable_declared_u64_and_definite_initialization() {
    let mut p = base();
    let f = find_f(&mut p, "f");
    let id = f.locals.len();
    f.locals.push(Local {
        name: "missing_capture".into(),
        ty: Ty::U64,
        mutable: false,
    });
    if let ExprKind::BorrowSharedSubslice { start, .. } = &mut call_arg(f).kind {
        **start = local(id);
    }
    let report = verify(&p);
    assert!(report.verified.is_none());
    assert!(report.findings.iter().any(|f| {
        f.obligation
            .contains("uninitialized shared subslice coordinate")
    }));

    let f = find_f(&mut p, "f");
    // A prior assignment in only one syntactic predecessor does not
    // initialize this captured local at the join, even if a branch is
    // infeasible under the current function preconditions.
    let old_entry = f.entry;
    let entry = f.blocks.len();
    f.entry = entry;
    f.blocks.push(BasicBlock {
        statements: vec![],
        invariants: vec![],
        decreases: None,
        terminator: Terminator::Branch {
            condition: Expr {
                ty: Ty::Bool,
                kind: ExprKind::Bool(true),
            },
            then_block: entry + 1,
            else_block: entry + 2,
        },
    });
    f.blocks.push(BasicBlock {
        statements: vec![Statement::Assign {
            place: Place::Local(id),
            value: u(0),
        }],
        invariants: vec![],
        decreases: None,
        terminator: Terminator::Goto(old_entry),
    });
    f.blocks.push(BasicBlock {
        statements: vec![],
        invariants: vec![],
        decreases: None,
        terminator: Terminator::Goto(old_entry),
    });
    assert!(verify(&p).verified.is_none());
    let f = find_f(&mut p, "f");
    f.blocks[entry + 2].statements.push(Statement::Assign {
        place: Place::Local(id),
        value: u(0),
    });
    assert!(verify(&p).verified.is_some());
    find_f(&mut p, "f").locals[id].mutable = true;
    assert!(verify(&p).verified.is_none());
}

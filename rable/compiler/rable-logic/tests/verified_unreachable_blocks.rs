//! Reachability metadata is derived only from complete admitted proof traversal.
//! It is separate from individual check obligations and never serialized as trust.
use rable_logic::{Verdict, check_portable, generate_portable, verify};
use rable_mir::{Expr, ExprKind, Program, Statement, Ty, lower};
fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
const SOURCE: &str = "fn f(x:u64,a:[i64;2])->i64 requires{x==1} ensures{result==a[1]}{if x==0{return a[2];}else{return a[1];}}";
#[test]
fn dead_unvisited_check_not_proved_and_reachable_check_proved() {
    let p = mir(SOURCE);
    let r = verify(&p);
    let v = r.verified.unwrap_or_else(|| panic!("{:?}", r.findings));
    let f = &p.functions[0];
    let mut dead = 0;
    let mut live = 0;
    for (bb, b) in f.blocks.iter().enumerate() {
        for s in &b.statements {
            if let Statement::Check { id, .. } = s {
                if v.block_unreachable(&f.name, bb) {
                    dead += 1;
                    assert!(!v.check_proved(&f.name, *id));
                } else {
                    live += 1;
                    assert!(v.check_proved(&f.name, *id));
                }
            }
        }
    }
    assert!(dead > 0 && live > 0);
    assert!(!v.block_unreachable(&f.name, f.entry));
    assert!(!v.block_unreachable(&f.name, usize::MAX));
    assert!(!v.block_unreachable("absent", 0));
}
#[test]
fn portable_replays_same_block_complement_and_exact_proof_ids() {
    let p = mir(SOURCE);
    let ordinary = verify(&p).verified.unwrap();
    let cert = generate_portable(&p).expect("linear nonvacuity and infeasible branch");
    let replay = check_portable(&p, &cert).expect("regenerate exact token");
    for f in &p.functions {
        for (bb, b) in f.blocks.iter().enumerate() {
            assert_eq!(
                ordinary.block_unreachable(&f.name, bb),
                replay.block_unreachable(&f.name, bb)
            );
            for s in &b.statements {
                if let Statement::Check { id, .. } = s {
                    assert_eq!(
                        ordinary.check_proved(&f.name, *id),
                        replay.check_proved(&f.name, *id)
                    );
                }
            }
        }
    }
    let mut bad = cert.clone();
    bad.queries.pop();
    assert!(check_portable(&p, &bad).is_err());
}
#[test]
fn reachable_false_check_never_yields_token_even_with_dead_blocks() {
    let p = mir("fn f(a:[i64;2])->i64{if false{return a[3];}else{return a[2];}}");
    let r = verify(&p);
    assert!(r.verified.is_none());
    assert!(r.findings.iter().any(|f| f.verdict == Verdict::Refuted));
}
#[test]
fn dormant_duplicate_ids_and_nonboolean_predicate_fail_closed() {
    let p = mir(SOURCE);
    let v = verify(&p).verified.unwrap();
    let f = &p.functions[0];
    let dead = f
        .blocks
        .iter()
        .enumerate()
        .find_map(|(bb, b)| {
            v.block_unreachable(&f.name, bb)
                .then(|| {
                    b.statements.iter().find_map(|s| {
                        if let Statement::Check { id, .. } = s {
                            Some((bb, *id))
                        } else {
                            None
                        }
                    })
                })
                .flatten()
        })
        .unwrap();
    let mut bad = p.clone();
    let f = &mut bad.functions[0];
    let stmt = f.blocks[dead.0]
        .statements
        .iter_mut()
        .find(|s| matches!(s,Statement::Check{id,..} if *id==dead.1))
        .unwrap();
    let Statement::Check { predicate, .. } = stmt else {
        unreachable!()
    };
    *predicate = Expr {
        ty: Ty::U64,
        kind: ExprKind::Int(0),
    };
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let f = &mut bad.functions[0];
    let duplicate = f.blocks[dead.0]
        .statements
        .iter()
        .find(|s| matches!(s,Statement::Check{id,..} if *id==dead.1))
        .unwrap()
        .clone();
    f.blocks[dead.0].statements.push(duplicate);
    assert!(verify(&bad).verified.is_none());
}
#[test]
fn loop_havoc_covers_branches_not_taken_in_first_iteration() {
    let p = mir(
        "#[total] fn f()->i64{let mut i:u64=2;let a:[i64;2]=[5,7];let mut answer:i64=0;while i>0 invariant{i<=2} decreases{i}{if i==1{answer=a[1];}if i>2{answer=a[3];}i=i-1;}return answer;}",
    );
    let r = verify(&p);
    let v = r.verified.unwrap_or_else(|| panic!("{:?}", r.findings));
    let f = &p.functions[0];
    let mut dead = 0;
    let mut live = 0;
    for (bb, b) in f.blocks.iter().enumerate() {
        for s in &b.statements {
            if let Statement::Check {
                kind: rable_mir::CheckKind::Bounds,
                id,
                ..
            } = s
            {
                if v.block_unreachable(&f.name, bb) {
                    dead += 1;
                    assert!(!v.check_proved(&f.name, *id));
                } else {
                    live += 1;
                    assert!(v.check_proved(&f.name, *id));
                }
            }
        }
    }
    assert_eq!((dead, live), (1, 1));
}
#[test]
fn callee_contract_proves_dead_match_arm_without_check_identity_grant() {
    let p = mir(
        "struct S{x:i64} enum R{Ok(S),List([S;1])} #[total] fn pack(x:S)->R ensures{is_variant(result,R::Ok)} ensures{payload(result,R::Ok,0).x==x.x}{return R::Ok(x);} fn main()->i64 ensures{result==42}{let r=pack(new S{x:42});match r{R::Ok(s)=>{return s.x;},R::List(xs)=>{return xs[0].x;},}}",
    );
    let r = verify(&p);
    let v = r.verified.unwrap_or_else(|| panic!("{:?}", r.findings));
    let f = p.functions.iter().find(|f| f.name == "main").unwrap();
    assert!(f.blocks.iter().enumerate().any(|(bb, b)| {
        v.block_unreachable("main", bb)
            && b.statements
                .iter()
                .any(|s| matches!(s,Statement::Check{id,..} if !v.check_proved("main",*id)))
    }));
}

use rable_mir::*;

fn low(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn fail(src: &str, needle: &str) {
    let errors = low(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "{src}: expected {needle:?}, got {errors:?}"
    );
}
fn header(f: &Function) -> (BlockId, &BasicBlock) {
    f.blocks
        .iter()
        .enumerate()
        .find(|(_, b)| b.decreases.is_some())
        .expect("loop header")
}
fn goto(b: &BasicBlock) -> BlockId {
    let Terminator::Goto(id) = b.terminator else {
        panic!("expected goto: {b:?}")
    };
    id
}
fn branch(b: &BasicBlock) -> (BlockId, BlockId) {
    let Terminator::Branch {
        then_block,
        else_block,
        ..
    } = b.terminator
    else {
        panic!("expected branch: {b:?}")
    };
    (then_block, else_block)
}
fn increment_counter(f: &Function, block: BlockId, header: BlockId) -> LocalId {
    let b = &f.blocks[block];
    assert_eq!(goto(b), header);
    let mut ids = vec![];
    for s in &b.statements {
        if let Statement::Check {
            kind: CheckKind::Overflow,
            predicate:
                Expr {
                    kind: ExprKind::Fits { ty: Ty::U64, value },
                    ..
                },
            ..
        } = s
            && let ExprKind::Binary(BinOp::Add, left, right) = &value.kind
            && let ExprKind::Local(id) = left.kind
            && right.kind == ExprKind::Int(1)
            && f.locals[id].name.starts_with("$range")
        {
            ids.push(id);
        }
    }
    assert_eq!(ids.len(), 1);
    let id = ids[0];
    assert_eq!(
        b.statements
            .iter()
            .filter(|s| matches!(s,Statement::Assign{place:Place::Local(dest),..} if *dest==id))
            .count(),
        1
    );
    id
}

#[test]
fn while_continue_targets_header_and_break_uses_actual_exit() {
    let p = low(r#"
      #[total] fn f(stop:bool)->u64
        ensures{result<=2}
      {
        let mut i:u64=0;
        while i<2 invariant{i<=2} decreases{2-i} {
          i=i+1;
          if stop{break;}
          continue;
        }
        return i;
      }
    "#)
    .unwrap();
    let f = &p.functions[0];
    let (h, b) = header(f);
    let (body, exit) = branch(b);
    let (breaking, not_breaking) = branch(&f.blocks[body]);
    assert_eq!(goto(&f.blocks[breaking]), exit);
    assert!(f.blocks[breaking].statements.is_empty());
    let cont = goto(&f.blocks[not_breaking]);
    assert_eq!(goto(&f.blocks[cont]), h);
    assert!(f.blocks[cont].statements.is_empty());
    assert!(matches!(f.blocks[exit].terminator, Terminator::Return(_)));
    // No false-condition assertion on break; both real paths share the
    // continuation and verifier sees the updated state.
    assert!(
        !f.blocks[breaking]
            .statements
            .iter()
            .any(|s| matches!(s, Statement::Check { .. }))
    );
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
}
#[test]
fn range_continue_and_fallthrough_share_one_checked_step_break_skips_it() {
    let p = low(r#"
      #[total] fn f(skip:bool,stop:bool)->u64{
        let mut n:u64=0;
        for i:u64 in 18446744073709551614..18446744073709551615 invariant{n<=1}{
          if stop{break;}
          if skip{continue;}
          n=n+1;
        }
        return n;
      }
    "#)
    .unwrap();
    let f = &p.functions[0];
    let (h, b) = header(f);
    let (body, exit) = branch(b);
    let (breaking, not_breaking) = branch(&f.blocks[body]);
    assert_eq!(goto(&f.blocks[breaking]), exit);
    let next = goto(&f.blocks[not_breaking]);
    let (continuing, not_continuing) = branch(&f.blocks[next]);
    let step = goto(&f.blocks[continuing]);
    let fallthrough = goto(&f.blocks[not_continuing]);
    assert_eq!(goto(&f.blocks[fallthrough]), step);
    let index = increment_counter(f, step, h);
    assert_eq!(
        f.blocks
            .iter()
            .enumerate()
            .filter(|(k, b)| *k != f.entry
                && b.statements.iter().any(
                    |s| matches!(s,Statement::Assign{place:Place::Local(dest),..} if *dest==index)
                ))
            .count(),
        1
    );
}
#[test]
fn no_step_for_break_only_single_step_for_continue_only() {
    let p = low("#[total] fn f()->u64{for i:u64 in 0..2 {break;}return 42;}").unwrap();
    let f = &p.functions[0];
    let (_, b) = header(f);
    let (body, exit) = branch(b);
    assert_eq!(goto(&f.blocks[body]), exit);
    assert!(
        f.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .all(|s| !matches!(
                s,
                Statement::Check {
                    kind: CheckKind::Overflow,
                    ..
                }
            ))
    );
    let p =
        low("#[total] fn f(){for i:u64 in 18446744073709551614..18446744073709551615 {continue;}}")
            .unwrap();
    let f = &p.functions[0];
    let (h, b) = header(f);
    let (body, exit) = branch(b);
    let step = goto(&f.blocks[body]);
    assert_ne!(step, exit);
    increment_counter(f, step, h);
}
#[test]
fn nested_nearest_loop_and_match_arm_control_edges() {
    let p = low(r#"
      enum Flag{Skip,Take}
      #[total] fn f(flag:Flag)->u64{
        let mut x:u64=0;
        while x<2 invariant{x<=2} decreases{2-x}{
          for i:u64 in 0..2 {
            match flag{
              Flag::Skip=>{continue;},
              Flag::Take=>{break;},
            }
          }
          x=x+1;
          continue;
        }
        return x;
      }
    "#)
    .unwrap();
    let f = &p.functions[0];
    let mut headers = f
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| b.decreases.is_some());
    let (outer, outer_block) = headers.next().unwrap();
    let (inner, inner_block) = headers.next().unwrap();
    assert!(headers.next().is_none());
    let (_, outer_exit) = branch(outer_block);
    let (inner_body, inner_exit) = branch(inner_block);
    assert_ne!(inner_exit, outer_exit);
    let (skip, next) = branch(&f.blocks[inner_body]);
    let (take, unmatched) = branch(&f.blocks[next]);
    let step = goto(&f.blocks[skip]);
    increment_counter(f, step, inner);
    assert_eq!(goto(&f.blocks[take]), inner_exit);
    assert_eq!(f.blocks[unmatched].terminator, Terminator::Unreachable);
    // Outer continue is restored after leaving inner match/loop.
    assert_eq!(goto(&f.blocks[inner_exit]), outer);
    assert!(matches!(
        f.blocks[outer_exit].terminator,
        Terminator::Return(_)
    ));
}
#[test]
fn lexical_loan_scopes_end_on_edges_and_no_escape() {
    let p = low(r#"
      #[total] fn f(skip:bool)->u64{
        let mut a:[u64;1]=[0];
        for i:u64 in 0..2 {
          let r=&mut a;
          (*r)[0]=i;
          if skip{continue;}
          break;
        }
        a[0]=42;
        return a[0];
      }
    "#)
    .unwrap();
    let f = &p.functions[0];
    assert!(f.locals.iter().all(|l| !matches!(l.ty, Ty::Ref { .. })));
    let (h, b) = header(f);
    let (_, exit) = branch(b);
    assert!(f.blocks[exit].statements.iter().any(|s| matches!(
        s,
        Statement::Assign {
            place: Place::Index { .. },
            ..
        }
    )));
    assert!(
        f.blocks
            .iter()
            .any(|b| matches!(b.terminator,Terminator::Goto(id) if id==h))
    );
    fail(
        "fn f(){let mut a:[u64;1]=[0];for i:u64 in 0..2{let r=&mut a;a[0]=42;continue;}}",
        "live exclusive loan",
    );
    fail(
        "fn f(){let mut a:[u64;1]=[0];for i:u64 in 0..2{let r=&mut a;break;}(*r)[0]=42;}",
        "lexical loan",
    );
}
#[test]
fn control_outside_loop_unreachable_statements_and_unused_templates_reject() {
    for (s, n) in [
        (
            "fn f(){break;}",
            "break requires an enclosing executable loop",
        ),
        (
            "fn f(){continue;}",
            "continue requires an enclosing executable loop",
        ),
        (
            "fn f<T>(){if false{break;}}",
            "break requires an enclosing executable loop",
        ),
        (
            "fn f<T>(){if false{continue;}}",
            "continue requires an enclosing executable loop",
        ),
        (
            "fn f(){for i:u64 in 0..1{break;assert(false);}}",
            "unreachable statement",
        ),
        (
            "fn f(){while true{continue;assert(false);}}",
            "unreachable statement",
        ),
        (
            "fn f(){for i:u64 in 0..1 {if false{let n:bool=0;break;}}}",
            "cannot be represented as Bool",
        ),
        (
            "fn f(){while false{} break;}",
            "break requires an enclosing executable loop",
        ),
    ] {
        fail(s, n);
    }
}

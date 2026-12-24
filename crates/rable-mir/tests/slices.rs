use rable_mir::*;
use rable_syntax as ast;

#[test]
fn direct_ast_slice_borrow_lowered_without_reference_slots() {
    let mut p = ast::parse("fn f(a:[i64;3])->i64{let s=&a[1];return s[0];}").unwrap();
    let ast::StmtKind::Let { value, .. } = &mut p.functions[0].body[0].kind else {
        panic!()
    };
    let ast::ExprKind::Borrow { expr, .. } = &mut value.kind else {
        panic!()
    };
    let ast::ExprKind::Index(base, start) = &expr.kind else {
        panic!()
    };
    expr.kind = ast::ExprKind::RangeIndex {
        base: base.clone(),
        start: start.clone(),
        end: Box::new(ast::Expr {
            kind: ast::ExprKind::Int(3),
            span: expr.span,
        }),
    };
    let p = lower(&p).unwrap();
    let f = &p.functions[0];
    let st = &f.blocks[0].statements;
    assert!(f.locals.iter().all(|l| !matches!(l.ty, Ty::Ref { .. })));
    assert!(f.locals.iter().all(|l| l.name != "s"));
    let checks = st
        .iter()
        .filter_map(|s| {
            if let Statement::Check { kind, .. } = s {
                Some(*kind)
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(
        checks,
        [
            CheckKind::Bounds,
            CheckKind::Overflow,
            CheckKind::Bounds,
            CheckKind::Overflow,
            CheckKind::Bounds
        ]
    );
    assert!(st.iter().any(|s|matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Index(base,index),..},..} if base.kind==ExprKind::Local(0)&&index.ty==Ty::U64)));
}

use rable_mir::{
    ExprKind, Place, RawModuleUnit, Statement, Ty,
    pure_stream_transition::{PureStreamTransition, lower_project},
};

fn source(init: &str, extra: &str, ret: &str) -> String {
    format!(
        r#"
        struct State {{ count:u8 }}
        struct Report {{ lo:u64, hi:u64, used:u64 }}
        struct Step {{ next:State, report:Report, status:u8, stop:bool }}
        #[total] #[verified] fn stream_init()->State {{ {init} }}
        #[total] #[verified] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step
            requires{{s.count<=10}}
            requires{{used<=16 && kind<=4}}
            {extra}
        {{ {ret} }}
    "#
    )
}

fn plan(s: &str) -> Result<PureStreamTransition, Vec<rable_mir::Diagnostic>> {
    lower_project(vec![RawModuleUnit {
        path: vec![],
        offset: 0,
        file: rable_syntax::parse_project_module(s)?,
    }])
}

const BODY: &str = "return new Step{next:s,report:new Report{lo,hi,used},status:kind,stop:false};";
const INIT: &str = "return new State{count:0};";

#[test]
fn exact_private_wrapper_preserves_original_requires_and_strengthens_closure() {
    let p = plan(&source(INIT, "requires{kind==0 || s.count==0}", BODY)).unwrap();
    let entries = p.checked_entries().unwrap();
    assert_eq!(entries.init.ensures.len(), 1);
    assert_eq!(entries.original_step.requires.len(), 3);
    assert_eq!(entries.original_step.ensures.len(), 2);
    // One invariant, six completed-read clauses, one empty-EOF exclusion.
    assert_eq!(entries.step.requires.len(), 8);
    assert_eq!(entries.step.ensures.len(), 2);
    assert_eq!(entries.original_step.ret, *entries.transition_ty);
    assert_eq!(entries.init.ret, *entries.state_ty);
    assert_eq!(entries.step.params.len(), 5);
    let calls = entries
        .step
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .filter_map(|s| {
            if let Statement::Call { function, args, .. } = s {
                Some((function, args))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 1);
    assert_eq!(calls[0].0, "stream_step");
    assert_eq!(calls[0].1.len(), 5);
    for (arg, id) in calls[0].1.iter().zip(&entries.step.params) {
        let ExprKind::Local(snapshot) = arg.kind else {
            panic!("expected materialized argument")
        };
        assert!(
            entries
                .step
                .blocks
                .iter()
                .flat_map(|b| &b.statements)
                .any(|s| matches!(s,
                    Statement::Assign { place: Place::Local(dest), value }
                    if *dest == snapshot && value.kind == ExprKind::Local(*id)
                ))
        );
    }
    assert!(matches!(entries.state_ty, Ty::Record { .. }));
}

#[test]
fn rejects_unsupported_invariant_and_entry_shapes() {
    let good = source(INIT, "", BODY);
    for invalid in [
        source(INIT, "requires{s.count+1<=11}", BODY),
        good.replace("count:u8", "count:[u8;1]")
            .replace("count:0", "count:[0]")
            .replace("s.count<=10", "s.count[0]<=10"),
        good.replace(
            "fn stream_init()->State",
            "fn stream_init()->State requires{false}",
        ),
        good.replace("fn stream_step(s:State", "fn stream_step(mut s:State"),
        good.replace("fn stream_step(s:State", "fn stream_step<T>(s:State"),
        good.replace("fn stream_step(s:State", "fn another_step(s:State"),
        good.replace("status:u8, stop:bool", "status:u8, stop:u8")
            .replace("stop:false", "stop:0"),
        good.clone() + "fn main()->u8{return 0;}",
        good.replace("next:State", "next:Other")
            .replace("next:s,", "next:new Other{count:s.count},")
            + "struct Other{count:u8}",
    ] {
        assert!(plan(&invalid).is_err(), "{invalid}");
    }
}

#[test]
fn imported_alias_is_not_a_root_declaration() {
    let child = source(INIT, "", BODY)
        .replace("fn stream_init", "pub fn stream_init")
        .replace("fn stream_step", "pub fn stream_step");
    let root = "mod child; use crate::child::stream_init; use crate::child::stream_step;";
    assert!(
        lower_project(vec![
            RawModuleUnit {
                path: vec![],
                offset: 0,
                file: rable_syntax::parse_project_module(root).unwrap()
            },
            RawModuleUnit {
                path: vec!["child".into()],
                offset: root.len(),
                file: rable_syntax::parse_project_module(&child).unwrap()
            }
        ])
        .is_err()
    );
}

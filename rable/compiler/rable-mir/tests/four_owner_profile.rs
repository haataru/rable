use rable_mir::byte_buffer::{
    Block, BufferFunction, Exit, Issue, LocalType, MAX_OWNERS, Op, Operand, check, check_multi,
    lower_source, lower_source_multi,
};
use rable_mir::ownership::cfg::Location;
use std::collections::BTreeSet;

const FOUR: &str = include_str!("fixtures/byte-buffer/four-owners.rb");
fn lower(s: &str) -> Result<(BufferFunction, Vec<Option<Operand>>), Vec<rable_syntax::Diagnostic>> {
    lower_source_multi(&rable_syntax::parse(s)?)
}
fn rejects(s: &str, message: &str) {
    let d = lower(s).expect_err(s);
    assert!(
        d[0].message.contains(message),
        "expected {message}, got {:?}",
        d[0]
    );
}
fn wrap(body: &str) -> String {
    format!("#[verified] fn main() effects [Alloc] ensures {{true}} {{ {body} return; }}")
}
fn ctor(name: &str) -> String {
    format!("let mut {name}:Vec<u8> = vec_empty::<u8>();")
}

#[test]
fn four_distinct_slots_and_moves_do_not_allocate_another_owner() {
    assert_eq!(MAX_OWNERS, 4);
    let (f, contracts) = lower(FOUR).unwrap();
    assert_eq!(contracts, vec![Some(Operand::U8(11)), Some(Operand::U8(0))]);
    assert_eq!(
        f.locals
            .iter()
            .filter(|ty| **ty == LocalType::Owner)
            .count(),
        MAX_OWNERS
    );
    let ops: Vec<_> = f.blocks.iter().flat_map(|b| &b.ops).collect();
    let empty: BTreeSet<_> = ops
        .iter()
        .filter_map(|op| match op {
            Op::Empty { owner } => Some(*owner),
            _ => None,
        })
        .collect();
    assert_eq!(empty, BTreeSet::from([0, 1, 2, 3]));
    for (owner, byte) in [(0, 11), (1, 22), (2, 33), (3, 44)] {
        assert!(ops.iter().any(
            |op| matches!(op,Op::Push{owner:id,byte:Operand::U8(b),..} if *id==owner && *b==byte)
        ));
    }
    assert!(ops.iter().any(|op| matches!(op, Op::At { owner: 0, .. })));
    check_multi(&f).unwrap();
    // Legacy callers are still blocked until the complete proof/model/native
    // path has switched to the staged gate.
    assert_eq!(check(&f).unwrap_err().issue, Issue::OwnerCount);
    assert!(lower_source(&rable_syntax::parse(FOUR).unwrap()).is_err());
}

#[test]
fn cap_is_declarations_not_only_peak_live_count() {
    let source = (0..5)
        .map(|id| format!("{} vec_drop(v{id});", ctor(&format!("v{id}"))))
        .collect::<String>();
    rejects(&wrap(&source), "at most four distinct");
    let source = (0..4)
        .map(|id| format!("{} vec_drop(v{id});", ctor(&format!("v{id}"))))
        .collect::<String>();
    lower(&wrap(&source)).unwrap();
}

#[test]
fn explicit_cleanup_is_required_for_every_owner_and_return() {
    rejects(&FOUR.replacen("vec_drop(c);", "", 1), "OutstandingOwners");
    rejects(&FOUR.replace("vec_drop(b);", ""), "OutstandingOwners");
    let prefix = format!("{} {}", ctor("a"), ctor("b"));
    rejects(
        &wrap(&format!("{prefix} vec_drop(a);")),
        "OutstandingOwners",
    );
    lower(&wrap(&format!("{prefix} vec_drop(b); vec_drop(a);"))).unwrap();
}

#[test]
fn moving_one_binding_does_not_consume_or_alias_another() {
    let prefix = format!("{} {}", ctor("a"), ctor("b"));
    lower(&wrap(&format!(
        "{prefix} let moved:Vec<u8> = a; let length:u64=vec_len(&b); vec_drop(moved); vec_drop(b);"
    )))
    .unwrap();
    rejects(
        &wrap(&format!(
            "{prefix} let moved:Vec<u8> = a; let next:Vec<u8> = a; vec_drop(moved); vec_drop(b);"
        )),
        "UseAfterMove",
    );
    rejects(
        &wrap(&format!(
            "{prefix} let moved:Vec<u8> = a; vec_drop(a); vec_drop(moved); vec_drop(b);"
        )),
        "UseAfterMove",
    );
    rejects(
        &wrap(&format!(
            "{prefix} let moved:Vec<u8> = a; vec_drop(moved); vec_drop(moved); vec_drop(b);"
        )),
        "ClosedStorage",
    );
    rejects(
        &wrap(&format!(
            "{prefix} let alias:&Vec<u8> = &a; vec_drop(a); vec_drop(b);"
        )),
        "supports only",
    );
}

#[test]
fn branch_moves_and_lexical_shadowing_resolve_distinct_physical_slots() {
    let prefix = format!("{} {}", ctor("a"), ctor("b"));
    let ok = wrap(&format!(
        "{prefix} if true {{ let w:Vec<u8> = a; vec_drop(w); }} else {{ vec_drop(a); }} vec_drop(b);"
    ));
    let (f, _) = lower(&ok).unwrap();
    assert!(
        f.blocks
            .iter()
            .flat_map(|b| &b.ops)
            .any(|op| matches!(op, Op::Drop { owner: 1 }))
    );
    rejects(&ok.replace("vec_drop(w);", ""), "DifferentScopes");
    rejects(
        &ok.replace("vec_drop(b);", "vec_drop(a); vec_drop(b);"),
        "not available",
    );
    let shadow = wrap(&format!(
        "{prefix} if true {{ {} vec_drop(a); }} else {{}} vec_drop(a); vec_drop(b);",
        ctor("a")
    ));
    let (f, _) = lower(&shadow).unwrap();
    assert_eq!(
        f.locals
            .iter()
            .filter(|ty| **ty == LocalType::Owner)
            .count(),
        3
    );
}

#[test]
fn direct_ir_all_owner_slots_checked_independently() {
    let mut f = BufferFunction {
        locals: vec![LocalType::Owner; 4],
        params: vec![],
        return_type: None,
        entry: 0,
        blocks: vec![Block {
            ops: (0..4)
                .map(|owner| Op::Empty { owner })
                .chain((0..4).rev().map(|owner| Op::Drop { owner }))
                .collect(),
            exit: Exit::Return(None),
        }],
    };
    check_multi(&f).unwrap();
    f.blocks[0].ops.pop();
    let d = check_multi(&f).unwrap_err();
    assert_eq!(d.location, Location::Terminator(0));
    f.blocks[0].ops.push(Op::Drop { owner: 3 });
    assert_eq!(
        check_multi(&f).unwrap_err().location,
        Location::Event { block: 0, index: 7 }
    );
    f.locals.push(LocalType::Owner);
    assert_eq!(check_multi(&f).unwrap_err().issue, Issue::OwnerCount);
}

#[test]
fn all_structural_edges_join_all_owner_scopes() {
    let mut f = BufferFunction {
        locals: vec![LocalType::Owner, LocalType::Owner],
        params: vec![],
        return_type: None,
        entry: 0,
        blocks: vec![
            Block {
                ops: vec![Op::Empty { owner: 0 }, Op::Empty { owner: 1 }],
                exit: Exit::Branch {
                    condition: Operand::Bool(true),
                    then_block: 1,
                    else_block: 2,
                },
            },
            Block {
                ops: vec![Op::Drop { owner: 0 }],
                exit: Exit::Goto(3),
            },
            Block {
                ops: vec![Op::Drop { owner: 0 }],
                exit: Exit::Goto(3),
            },
            Block {
                ops: vec![Op::Drop { owner: 1 }],
                exit: Exit::Return(None),
            },
        ],
    };
    check_multi(&f).unwrap();
    f.blocks[2].ops[0] = Op::Drop { owner: 1 };
    assert_eq!(
        check_multi(&f).unwrap_err().location,
        Location::Edge { from: 2, to: 3 }
    );
}

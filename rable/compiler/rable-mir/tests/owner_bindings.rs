use rable_mir::byte_buffer::{BufferFunction, LocalType, Op, Operand, lower_source};

const MOVED: &str = include_str!("fixtures/byte-buffer/moved-owner.rb");

fn lower(s: &str) -> Result<(BufferFunction, Vec<Option<Operand>>), Vec<rable_syntax::Diagnostic>> {
    lower_source(&rable_syntax::parse(s)?)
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
    format!(
        "#[verified] fn main() effects [Alloc] ensures {{true}} {{ let mut v:Vec<u8> = vec_empty::<u8>(); {body} return; }}"
    )
}

#[test]
fn consuming_names_preserve_exact_existing_ir_identity() {
    let (moved, contracts) = lower(MOVED).unwrap();
    // An equivalent program without the moves has identical typed operations
    // and local numbering. Neither lowering creates a second physical owner.
    let original = MOVED
        .replace("let mut moved: Vec<u8> = original;", "")
        .replace("let final_owner: Vec<u8> = moved;", "")
        .replace("&mut moved", "&mut original")
        .replace("&final_owner", "&original")
        .replace("vec_drop(final_owner)", "vec_drop(original)")
        .replace("vec_drop(moved)", "vec_drop(original)");
    let (plain, plain_contracts) = lower(&original).unwrap();
    assert_eq!(contracts, plain_contracts);
    assert_eq!(moved, plain);
    assert_eq!(
        moved
            .locals
            .iter()
            .filter(|ty| **ty == LocalType::Owner)
            .count(),
        1
    );
    assert!(
        moved
            .blocks
            .iter()
            .flat_map(|b| &b.ops)
            .any(|op| matches!(op, Op::At { owner: 0, .. }))
    );
}

#[test]
fn use_after_move_invalidates_all_access_kinds_and_second_move() {
    for statement in [
        "let length:u64=vec_len(&v);",
        "let ok:bool=vec_try_push(&mut v,1);",
        "let capacity:bool=vec_try_reserve(&mut v,1);",
        "let next:Vec<u8> = v;",
        "let byte:u8=vec_at(&v,0);",
        "vec_drop(v);",
    ] {
        rejects(
            &wrap(&format!("let w:Vec<u8> = v; {statement} vec_drop(w);")),
            "UseAfterMove",
        );
    }
}

#[test]
fn move_after_drop_and_double_drop_rejected() {
    rejects(&wrap("vec_drop(v); let w:Vec<u8> = v;"), "ClosedStorage");
    rejects(
        &wrap("let w:Vec<u8> = v; vec_drop(w); vec_drop(w);"),
        "ClosedStorage",
    );
    rejects(&wrap("let w:Vec<u8> = v;"), "OutstandingOwners");
}

#[test]
fn alias_by_copy_scalar_reassignment_or_reference_is_not_a_move() {
    rejects(&wrap("let a:u64=v; vec_drop(v);"), "wrong scalar type");
    rejects(
        &wrap("let mut w:Vec<u8> = v; w = w; vec_drop(w);"),
        "owner must be created",
    );
    rejects(
        &wrap("let mut w:Vec<u8> = &mut v; vec_drop(v);"),
        "expected let mut",
    );
    rejects(&wrap("let a:&Vec<u8> = &v; vec_drop(v);"), "supports only");
    rejects(
        &wrap("let mut w:Vec<u8> = vec_empty::<u8>(); vec_drop(v); vec_drop(w);"),
        "only one",
    );
    rejects(
        &wrap("let p:Vec<u8> = v; let ok:bool=vec_try_push(&mut p,1); vec_drop(p);"),
        "immutable",
    );
}

#[test]
fn branch_moves_are_path_sensitive_and_require_cleanup() {
    let pass = wrap(
        "let flag:bool=true; if flag { let left:Vec<u8> = v; vec_drop(left); } else { let right:Vec<u8> = v; vec_drop(right); }",
    );
    lower(&pass).unwrap();
    rejects(&pass.replace("vec_drop(left);", ""), "DifferentScopes");
    let conditional = wrap(
        "let flag:bool=true; if flag { let w:Vec<u8> = v; } let length:u64=vec_len(&v); vec_drop(v);",
    );
    rejects(&conditional, "not available on all incoming paths");
    let both =
        wrap("let flag:bool=true; if flag { let w:Vec<u8> = v; } else { let w:Vec<u8> = v; }");
    rejects(&both, "OutstandingOwners");
}

#[test]
fn return_edge_does_not_poison_surviving_binding() {
    let (f, _) = lower(MOVED).unwrap();
    // A move and return in the success arm cannot invalidate the false arm.
    assert!(
        f.blocks
            .iter()
            .filter(|b| b.ops.contains(&Op::Drop { owner: 0 }))
            .count()
            >= 2
    );
    lower(&wrap(
        "let flag:bool=true; if flag { let w:Vec<u8> = v; vec_drop(w); return; } vec_drop(v);",
    ))
    .unwrap();
    lower(&wrap("let flag:bool=true; if flag {} else { let w:Vec<u8> = v; vec_drop(w); return; } vec_drop(v);")).unwrap();
}

#[test]
fn lexical_shadowing_does_not_resurrect_consumed_owner() {
    lower(&wrap(
        "if true { let mut v:Vec<u8> = v; vec_drop(v); } else { vec_drop(v); }",
    ))
    .unwrap();
    rejects(
        &wrap(
            "if true { let v:Vec<u8> = v; vec_drop(v); } else { vec_drop(v); } let length:u64=vec_len(&v);",
        ),
        "not available",
    );
    rejects(
        &wrap("let w:Vec<u8> = v; let v:u8=0; vec_drop(w);"),
        "duplicate local",
    );
    rejects(
        &wrap("for i:u64 in 0..1 { let w:Vec<u8> = v; vec_drop(w); }"),
        "inside effect ranges",
    );
}

#[test]
fn conditional_drop_source_move_cannot_erase_invalid_path() {
    rejects(
        &wrap("let flag:bool=true; if flag { vec_drop(v); } let w:Vec<u8> = v; vec_drop(w);"),
        "not available on all incoming paths",
    );
    rejects(
        &wrap(
            "let flag:bool=true; if flag { vec_drop(v); } else { vec_drop(v); } let w:Vec<u8> = v;",
        ),
        "ClosedStorage",
    );
}

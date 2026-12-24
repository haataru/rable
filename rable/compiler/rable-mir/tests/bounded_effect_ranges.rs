use rable_mir::byte_buffer::{BufferFunction, Exit, LocalType, Op, Operand, lower_source};
use std::collections::{BTreeSet, VecDeque};

const PUSH: &str = include_str!("fixtures/byte-buffer/bounded-push.rb");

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
        "#[verified] fn main() effects [Alloc] ensures {{true}} {{ let mut v: Vec<u8> = vec_empty::<u8>(); {body} vec_drop(v); return; }}"
    )
}
fn no_cycles(f: &BufferFunction) {
    let mut degree = vec![0usize; f.blocks.len()];
    let mut succ = vec![vec![]; f.blocks.len()];
    for (id, b) in f.blocks.iter().enumerate() {
        match b.exit {
            Exit::Goto(to) => succ[id].push(to),
            Exit::Branch {
                then_block,
                else_block,
                ..
            } => succ[id].extend([then_block, else_block]),
            Exit::TryIntoText {
                ok_block,
                err_block,
                ..
            } => succ[id].extend([ok_block, err_block]),
            Exit::TryOpenReadonly { .. } => panic!("File exit outside bounded effect ranges"),
            Exit::Return(_) => (),
        }
        for &to in &succ[id] {
            degree[to] += 1;
        }
    }
    let mut queue: VecDeque<_> = (0..degree.len()).filter(|&id| degree[id] == 0).collect();
    let mut count = 0;
    while let Some(id) = queue.pop_front() {
        count += 1;
        for &to in &succ[id] {
            degree[to] -= 1;
            if degree[to] == 0 {
                queue.push_back(to);
            }
        }
    }
    assert_eq!(count, f.blocks.len());
}

#[test]
fn multi_push_has_fresh_induction_ids_and_no_backedges() {
    let (f, allowed) = lower(PUSH).unwrap();
    assert_eq!(allowed, vec![Some(Operand::U8(42)), Some(Operand::U8(0))]);
    no_cycles(&f);
    let ops: Vec<_> = f.blocks.iter().flat_map(|b| &b.ops).collect();
    let indices: Vec<_> = ops
        .iter()
        .filter_map(|op| match op {
            Op::Assign {
                dest,
                value: Operand::U64(n),
            } => Some((*dest, *n)),
            _ => None,
        })
        .collect();
    assert_eq!(
        indices.iter().map(|(_, n)| *n).collect::<Vec<_>>(),
        vec![0, 1, 2, 3]
    );
    assert_eq!(
        indices
            .iter()
            .map(|(id, _)| *id)
            .collect::<BTreeSet<_>>()
            .len(),
        4
    );
    for &(id, _) in &indices {
        assert_eq!(f.locals[id], LocalType::U64);
        assert!(
            ops.iter()
                .any(|op| matches!(op,Op::At{owner:0,index:Operand::Local(i),..} if *i==id))
        );
    }
    assert_eq!(
        ops.iter()
            .filter(|op| matches!(op, Op::Push { .. }))
            .count(),
        4
    );
    assert_eq!(
        ops.iter().filter(|op| matches!(op, Op::At { .. })).count(),
        4
    );
}

#[test]
fn zero_and_reversed_ranges_emit_nothing_but_check_body() {
    for bounds in ["0..0", "8..3"] {
        let s = wrap(&format!(
            "for i:u64 in {bounds} {{ let value:u64=vec_len(&v); }}"
        ));
        let (f, _) = lower(&s).unwrap();
        assert_eq!(f.locals, vec![LocalType::Owner]);
        assert_eq!(
            f.blocks[0].ops,
            vec![Op::Empty { owner: 0 }, Op::Drop { owner: 0 }]
        );
        rejects(
            &s.replace("let value:u64=vec_len(&v);", "let value:u64=unknown();"),
            "unsupported byte-buffer call",
        );
        rejects(
            &s.replace("let value:u64=vec_len(&v);", "break;"),
            "unsupported statement",
        );
        rejects(
            &s.replace("let value:u64=vec_len(&v);", "let x:u8=i;"),
            "wrong scalar type",
        );
    }
}

#[test]
fn near_maximum_and_maximum_iteration_count_are_exact() {
    let (f, _) = lower(&wrap(
        "for i:u64 in 18446744073709551614..18446744073709551615 {}",
    ))
    .unwrap();
    assert!(f.blocks[0].ops.contains(&Op::Assign {
        dest: 1,
        value: Operand::U64(u64::MAX - 1)
    }));
    let (f, _) = lower(&wrap("for i:u64 in 0..32 {}")).unwrap();
    assert_eq!(f.locals.len(), 33);
    assert_eq!(f.blocks[0].ops.len(), 34);
    rejects(&wrap("for i:u64 in 0..33 {}"), "exceeds 32 iterations");
    rejects(
        &wrap("for i:u64 in 0..18446744073709551616 {}"),
        "exact scalar type",
    );
}

#[test]
fn nested_ranges_and_lexical_shadowing() {
    let p = wrap(
        "let i:u8=7; for i:u64 in 0..2 { for j:u64 in 0..2 { let value:u64=j; } let value:u64=i; } let saved:u8=i;",
    );
    let (f, _) = lower(&p).unwrap();
    no_cycles(&f);
    assert_eq!(f.locals.last(), Some(&LocalType::U8));
    let last = f.locals.len() - 1;
    assert!(f.blocks[0].ops.contains(&Op::Assign {
        dest: last,
        value: Operand::Local(1)
    }));
    rejects(
        &wrap("for i:u64 in 0..2 {} let n:u64=i;"),
        "unknown local 'i'",
    );
    rejects(&wrap("for i:u64 in 0..2 { i=7; }"), "immutable binding");
    rejects(
        &wrap("for i:u64 in 0..2 { let i:u64=7; }"),
        "duplicate local",
    );
}

#[test]
fn unsupported_loop_forms_rejected_even_when_empty() {
    for (body, message) in [
        ("for i:u8 in 0..2 {}", "u64 induction"),
        ("let n:u64=2; for i:u64 in 0..n {}", "exact scalar type"),
        ("for i:u64 in 0..0 invariant{true} {}", "invariants"),
        ("for i:u64 in 0..2 { continue; }", "unsupported statement"),
        ("for i:u64 in 0..2 { break; }", "unsupported statement"),
        (
            "for i:u64 in 0..2 { while true invariant{true} {} }",
            "unsupported statement",
        ),
        (
            "for i:u64 in 0..0 { let mut nested:Vec<u8> =vec_empty::<u8>(); }",
            "inside effect ranges",
        ),
    ] {
        rejects(&wrap(body), message);
    }
}

#[test]
fn early_return_stops_expansion_and_preserves_cleanup() {
    let s = "#[verified] fn main() -> u64 effects [Alloc] ensures {result==7} { let mut v:Vec<u8> = vec_empty::<u8>(); for i:u64 in 7..10 { vec_drop(v); return i; } }";
    let (f, _) = lower(s).unwrap();
    assert_eq!(f.locals, vec![LocalType::Owner, LocalType::U64]);
    assert_eq!(f.blocks[0].exit, Exit::Return(Some(Operand::Local(1))));
    rejects(
        &s.replace("vec_drop(v); return i;", "return i;"),
        "OutstandingOwners",
    );
}

#[test]
fn global_expansion_limits_apply_to_nested_and_empty_loops() {
    rejects(
        &wrap("for i:u64 in 0..32 { for j:u64 in 0..32 { for k:u64 in 0..32 {} } }"),
        "expansion limit",
    );
    rejects(
        &wrap(
            "for i:u64 in 0..32 { for j:u64 in 0..32 { for k:u64 in 0..0 { for l:u64 in 0..32 {} } } }",
        ),
        "expansion limit",
    );
    let unit = "let value:bool=true;";
    let s = format!(
        "#[verified] fn main() effects [Alloc] ensures {{true}} {{ let mut v:Vec<u8> =vec_empty::<u8>(); {} vec_drop(v); return; }}",
        unit.repeat(520)
    );
    // Repeated same-scope names reject even before the budget. Distinct names
    // are used to exercise the local cap.
    rejects(&s, "duplicate local");
    let locals = (0..520)
        .map(|id| format!("let scalar{id}:bool=true;"))
        .collect::<String>();
    rejects(&wrap(&locals), "expansion limit");
}

#[test]
fn expanded_stdio_still_respects_one_operation_per_stream() {
    let s = "#[verified] fn main() effects [Io] ensures {true} { for i:u64 in 0..1 { let sent:bool=io_write_byte(7); } return; }";
    lower(s).unwrap();
    rejects(&s.replace("0..1", "0..2"), "IoOperationCount");
    let read = "#[verified] fn main() effects [Io] ensures {true} { let mut byte:u8=0; for i:u64 in 0..2 { let status:u8=io_read_byte(&mut byte); } return; }";
    rejects(read, "IoOperationCount");
}

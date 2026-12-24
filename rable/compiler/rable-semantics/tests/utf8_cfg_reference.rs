use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType, Op, Operand};
use rable_semantics::byte_buffer_cfg::{Rejected, Value, explore_closed_multi};

fn function(bytes: &[u8]) -> BufferFunction {
    let mut ops = vec![
        Op::Empty { owner: 0 },
        Op::ReserveTo {
            owner: 0,
            capacity: Operand::U64(16),
            success: 1,
        },
    ];
    for &byte in bytes {
        ops.push(Op::Push {
            owner: 0,
            byte: Operand::U8(byte),
            success: 1,
        });
    }
    ops.extend([Op::Utf8Valid { owner: 0, dest: 1 }, Op::Drop { owner: 0 }]);
    BufferFunction {
        locals: vec![LocalType::Owner, LocalType::Bool],
        params: vec![],
        return_type: Some(LocalType::Bool),
        entry: 0,
        blocks: vec![Block {
            ops,
            exit: Exit::Return(Some(Operand::Local(1))),
        }],
    }
}

#[test]
fn utf8_queries_cover_both_reservation_outcomes() {
    // Successful reserve -> initialized payload; denied reserve -> empty
    // prefix despite attempted pushes, which remains valid UTF-8.
    let f = function(&[0xed, 0xa0, 0x80]);
    let result = explore_closed_multi(&f, 100).unwrap();
    assert_eq!(result.normal_paths(), 2);
    assert_eq!(
        result.complete_normal_returns(),
        Some(&[Value::Bool(false), Value::Bool(true)][..])
    );
    let f = function(&[0xf4, 0x8f, 0xbf, 0xbf]);
    let result = explore_closed_multi(&f, 100).unwrap();
    assert_eq!(
        result.complete_normal_returns(),
        Some(&[Value::Bool(true)][..])
    );
    assert_eq!(result.normal_paths(), 2);
}

#[test]
fn utf8_query_targets_each_owner_and_rejects_consumed_owner() {
    let mut f = function(&[0xff]);
    f.locals.push(LocalType::Owner);
    let at = f.blocks[0].ops.len() - 2;
    f.blocks[0].ops.insert(at, Op::Empty { owner: 2 });
    f.blocks[0].ops[at + 1] = Op::Utf8Valid { owner: 2, dest: 1 };
    f.blocks[0].ops.push(Op::Drop { owner: 2 });
    assert_eq!(
        explore_closed_multi(&f, 100)
            .unwrap()
            .complete_normal_returns(),
        Some(&[Value::Bool(true)][..])
    );
    f.blocks[0].ops.swap(at + 1, at + 3); // query after the second owner is dropped
    assert!(matches!(
        explore_closed_multi(&f, 100),
        Err(Rejected::Structural(_))
    ));
}

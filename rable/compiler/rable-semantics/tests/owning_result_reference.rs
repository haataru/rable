use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType, Op, Operand};
use rable_semantics::byte_buffer_cfg::{ReadOutcome, Rejected, Value, explore_closed_multi};
use rable_semantics::byte_vec::{
    ByteFrame, Fault, OwnerKind, ReleaseOutcome, ReserveOutcome, Stop, VecOp,
};
use rable_semantics::memory_model::Place;

const A: Place = Place(3);
const B: Place = Place(9);

#[test]
fn owning_conversion_keeps_identity_and_allocation_on_both_outcomes() {
    for bytes in [
        &[][..],
        &[0, b'A'][..],
        &[0xc2, 0x80][..],
        &[0xe0, 0xa0, 0x80][..],
        &[0xf4, 0x8f, 0xbf, 0xbf][..],
        &[0x80][..],
        &[0xc0, 0x80][..],
        &[0xed, 0xa0, 0x80][..],
        &[0xf4, 0x90, 0x80, 0x80][..],
        &[0xc2][..],
    ] {
        let mut frame = ByteFrame::new(&[A, B]).unwrap();
        frame.step(VecOp::Empty(A)).unwrap();
        frame.step(VecOp::Empty(B)).unwrap();
        frame
            .step(VecOp::ReserveTo(B, 3, ReserveOutcome::Available))
            .unwrap();
        frame.step(VecOp::Push(B, 33)).unwrap();
        frame.step(VecOp::IntoText(B)).unwrap();
        if !bytes.is_empty() {
            frame
                .step(VecOp::ReserveTo(A, 64, ReserveOutcome::Available))
                .unwrap();
        }
        for &b in bytes {
            frame.step(VecOp::Push(A, b)).unwrap();
        }
        let before = frame.clone();
        let valid = std::str::from_utf8(bytes).is_ok();
        assert_eq!(frame.try_into_text(A), Ok(valid), "{bytes:?}");
        assert_eq!(
            frame.kind(A),
            Some(if valid {
                OwnerKind::Text
            } else {
                OwnerKind::Bytes
            })
        );
        assert_eq!(frame.observe(A), before.observe(A));
        assert_eq!(frame.kind(B), before.kind(B));
        assert_eq!(frame.observe(B), before.observe(B));
        if valid {
            let text = frame.clone();
            assert_eq!(frame.try_into_text(A), Err(Stop::Fault(Fault::WrongKind)));
            assert_eq!(frame, text);
            frame.step(VecOp::IntoBytes(A)).unwrap();
        }
        // Reverse retag and Err both recover the whole original frame.
        assert_eq!(frame, before);
        frame
            .step(VecOp::Drop(A, ReleaseOutcome::Released))
            .unwrap();
        let dropped = frame.clone();
        assert_eq!(frame.try_into_text(A), Err(Stop::Fault(Fault::NoOwner)));
        assert_eq!(
            frame.try_into_text(Place(77)),
            Err(Stop::Fault(Fault::WrongPlace))
        );
        assert_eq!(frame, dropped);
        frame
            .step(VecOp::Drop(B, ReleaseOutcome::Released))
            .unwrap();
        frame.finish().unwrap();
    }
}

fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn ret(ops: Vec<Op>, value: Operand) -> Block {
    block(ops, Exit::Return(Some(value)))
}
fn convert(ops: Vec<Op>) -> Block {
    block(
        ops,
        Exit::TryIntoText {
            owner: 0,
            ok_block: 1,
            err_block: 2,
        },
    )
}
fn function(blocks: Vec<Block>) -> BufferFunction {
    BufferFunction {
        locals: vec![
            LocalType::Owner,
            LocalType::Bool,
            LocalType::U8,
            LocalType::U8,
            LocalType::Owner,
        ],
        params: vec![],
        return_type: Some(LocalType::U8),
        entry: 0,
        blocks,
    }
}
fn reserve(capacity: u64) -> Op {
    Op::ReserveTo {
        owner: 0,
        capacity: Operand::U64(capacity),
        success: 1,
    }
}
fn push(byte: Operand) -> Op {
    Op::Push {
        owner: 0,
        byte,
        success: 1,
    }
}
fn drop() -> Op {
    Op::Drop { owner: 0 }
}

#[test]
fn ordinary_reservation_denial_remains_empty_valid_and_invalid_data_returns_err() {
    let f = function(vec![
        convert(vec![
            Op::Empty { owner: 0 },
            reserve(1),
            push(Operand::U8(0xff)),
        ]),
        ret(vec![drop()], Operand::U8(1)),
        ret(
            vec![
                Op::At {
                    owner: 0,
                    index: Operand::U64(0),
                    dest: 2,
                },
                drop(),
            ],
            Operand::Local(2),
        ),
    ]);
    let result = explore_closed_multi(&f, 100).unwrap();
    assert_eq!(result.normal_paths(), 2);
    assert_eq!(
        result.complete_normal_returns().unwrap(),
        &[Value::U8(0xff), Value::U8(1)]
    );
}

#[test]
fn every_input_byte_selects_exactly_one_outcome_without_detached_copy() {
    let f = function(vec![
        convert(vec![
            Op::Empty { owner: 0 },
            reserve(2),
            Op::Assign {
                dest: 2,
                value: Operand::U8(0),
            },
            Op::ReadStdinByte { byte: 2, status: 3 },
            push(Operand::Local(2)),
        ]),
        // Text may be reversed and the exact slot reused before cleanup.
        ret(
            vec![Op::IntoBytes { owner: 0 }, push(Operand::U8(b'x')), drop()],
            Operand::U8(1),
        ),
        // Invalid UTF8 still owns the original byte; no new allocation or copy.
        ret(
            vec![
                Op::At {
                    owner: 0,
                    index: Operand::U64(0),
                    dest: 2,
                },
                drop(),
            ],
            Operand::Local(2),
        ),
    ]);
    let result = explore_closed_multi(&f, 10000).unwrap();
    assert_eq!(result.normal_paths(), 516);
    let observations = result.complete_normal_observations().unwrap();
    for b in 0..=u8::MAX {
        let actual: Vec<_> = observations
            .iter()
            .filter(|o| o.read == Some(ReadOutcome::Byte(b)))
            .map(|o| o.return_value)
            .collect();
        if b < 128 {
            assert_eq!(actual, vec![Value::U8(1)], "{b}");
        } else {
            // Reserve denial is Ok; successful reserve preserves raw byte on Err.
            assert_eq!(actual.len(), 2, "{b}");
            assert!(actual.contains(&Value::U8(1)));
            assert!(actual.contains(&Value::U8(b)));
        }
    }
    for outcome in [ReadOutcome::Eof, ReadOutcome::Error] {
        let actual: Vec<_> = observations
            .iter()
            .filter(|o| o.read == Some(outcome))
            .map(|o| o.return_value)
            .collect();
        assert_eq!(actual, vec![Value::U8(1)]);
    }
    assert!(result.stopped().is_empty());
    assert!(
        explore_closed_multi(&f, 5)
            .unwrap()
            .complete_normal_returns()
            .is_none()
    );
}

#[test]
fn structural_failures_are_not_hidden_by_unreachable_runtime_arms() {
    let mut f = function(vec![
        convert(vec![Op::Empty { owner: 0 }]),
        ret(vec![drop()], Operand::U8(1)),
        ret(vec![drop()], Operand::U8(0)),
    ]);
    // Empty is valid, yet both potential CFG edges must satisfy typestate.
    let good = explore_closed_multi(&f, 100).unwrap();
    assert_eq!(good.normal_paths(), 1);
    assert_eq!(good.complete_normal_returns(), Some(&[Value::U8(1)][..]));
    f.blocks[0].ops.push(drop());
    assert!(matches!(
        explore_closed_multi(&f, 100),
        Err(Rejected::Structural(_))
    ));
    f.blocks[0].ops.pop();
    f.blocks[1].ops.insert(0, push(Operand::U8(b'x')));
    assert!(matches!(
        explore_closed_multi(&f, 100),
        Err(Rejected::Structural(_))
    ));
    f.blocks[1].ops.remove(0);
    f.blocks[2].ops.clear(); // leak on even an unreachable Err arm
    assert!(matches!(
        explore_closed_multi(&f, 100),
        Err(Rejected::Structural(_))
    ));
    f.blocks[2].ops.push(drop());
    f.blocks[1] = block(vec![], Exit::Goto(3));
    f.blocks[2] = block(vec![], Exit::Goto(3));
    f.blocks.push(ret(vec![drop()], Operand::U8(1)));
    assert!(matches!(
        explore_closed_multi(&f, 100),
        Err(Rejected::Structural(_))
    ));
}

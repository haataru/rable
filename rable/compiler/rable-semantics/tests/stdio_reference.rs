use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType, Op, Operand};
use rable_semantics::byte_buffer_cfg::{
    Fault, ReadOutcome, Rejected, Stop, Value, WriteObservation, explore_closed,
};
use rable_semantics::byte_vec::{self, Inconclusive};

fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn branch(ops: Vec<Op>, condition: usize, then_block: usize, else_block: usize) -> Block {
    block(
        ops,
        Exit::Branch {
            condition: Operand::Local(condition),
            then_block,
            else_block,
        },
    )
}
fn ret(ops: Vec<Op>, result: Option<Operand>) -> Block {
    block(ops, Exit::Return(result))
}
fn function(return_type: Option<LocalType>, blocks: Vec<Block>) -> BufferFunction {
    BufferFunction {
        locals: vec![
            LocalType::U8,
            LocalType::U8,
            LocalType::Bool,
            LocalType::Owner,
            LocalType::U8,
            LocalType::U64,
        ],
        params: vec![],
        return_type,
        entry: 0,
        blocks,
    }
}
fn read() -> Vec<Op> {
    vec![
        Op::Assign {
            dest: 0,
            value: Operand::U8(99),
        },
        Op::ReadStdinByte { byte: 0, status: 1 },
    ]
}
fn write(value: Operand) -> Op {
    Op::WriteStdoutByte {
        byte: value,
        success: 2,
    }
}
fn eq(dest: usize, left: Operand, right: Operand) -> Op {
    Op::Eq { dest, left, right }
}

#[test]
fn all_258_read_choices_and_exact_zero_on_non_success() {
    let f = function(
        Some(LocalType::U8),
        vec![ret(read(), Some(Operand::Local(0)))],
    );
    let result = explore_closed(&f, 1000).unwrap();
    let obs = result.complete_normal_observations().unwrap();
    assert_eq!(result.normal_paths(), 258);
    assert_eq!(obs.len(), 258);
    assert_eq!(result.complete_normal_returns().unwrap().len(), 256);
    for value in 0..=u8::MAX {
        let row = obs
            .iter()
            .find(|r| r.read == Some(ReadOutcome::Byte(value)))
            .unwrap();
        assert_eq!(row.return_value, Value::U8(value));
        assert_eq!(row.stdout_byte(), None);
    }
    for outcome in [ReadOutcome::Eof, ReadOutcome::Error] {
        let row = obs.iter().find(|r| r.read == Some(outcome)).unwrap();
        assert_eq!(row.return_value, Value::U8(0));
    }
    // Status code is observed independently of the payload.
    let mut f = f;
    f.blocks[0].exit = Exit::Return(Some(Operand::Local(1)));
    let report = explore_closed(&f, 1000).unwrap();
    for row in report.complete_normal_observations().unwrap() {
        let status = match row.read.unwrap() {
            ReadOutcome::Byte(_) => 0,
            ReadOutcome::Eof => 1,
            ReadOutcome::Error => 2,
        };
        assert_eq!(row.return_value, Value::U8(status));
    }
}

fn echo() -> BufferFunction {
    let mut input = read();
    input.push(eq(2, Operand::Local(1), Operand::U8(0)));
    function(
        Some(LocalType::U8),
        vec![
            branch(input, 2, 1, 2),
            branch(vec![write(Operand::Local(0))], 2, 3, 4),
            ret(vec![], Some(Operand::Local(1))),
            ret(vec![], Some(Operand::U8(0))),
            ret(vec![], Some(Operand::U8(2))),
        ],
    )
}

#[test]
fn echo_correlates_each_input_output_and_return_instead_of_cartesian_product() {
    let result = explore_closed(&echo(), 10_000).unwrap();
    let obs = result.complete_normal_observations().unwrap();
    assert_eq!(result.normal_paths(), 514);
    assert_eq!(obs.len(), 514);
    assert_eq!(result.complete_normal_returns().unwrap().len(), 3);
    for value in 0..=u8::MAX {
        for success in [true, false] {
            let row = obs
                .iter()
                .find(|r| {
                    r.read == Some(ReadOutcome::Byte(value))
                        && r.write
                            == Some(WriteObservation {
                                byte: value,
                                success,
                            })
                })
                .unwrap();
            assert_eq!(row.stdout_byte(), success.then_some(value));
            assert_eq!(row.return_value, Value::U8(if success { 0 } else { 2 }));
        }
    }
    for (outcome, code) in [(ReadOutcome::Eof, 1), (ReadOutcome::Error, 2)] {
        let row = obs.iter().find(|r| r.read == Some(outcome)).unwrap();
        assert_eq!(row.return_value, Value::U8(code));
        assert_eq!(row.write, None);
    }
}

#[test]
fn global_fuel_reports_partial_observations_not_complete_effect_claims() {
    let report = explore_closed(&echo(), 8).unwrap();
    assert!(!report.observed_normal_observations().is_empty());
    assert_eq!(report.complete_normal_observations(), None);
    assert_eq!(report.complete_normal_returns(), None);
    assert!(
        report
            .stopped()
            .iter()
            .any(|s| s.reason == Stop::Inconclusive(Inconclusive::Fuel))
    );
}

#[test]
fn write_outcomes_are_distinct_even_if_return_is_ignored() {
    let f = function(None, vec![ret(vec![write(Operand::U8(255))], None)]);
    let result = explore_closed(&f, 10).unwrap();
    assert_eq!(result.complete_normal_returns(), Some(&[Value::Unit][..]));
    assert_eq!(result.normal_paths(), 2);
    let obs = result.complete_normal_observations().unwrap();
    assert_eq!(obs.len(), 2);
    assert!(obs.iter().any(|o| o.stdout_byte() == Some(255)));
    assert!(obs.iter().any(|o| o.stdout_byte().is_none()));
}

#[test]
fn equality_is_typed_and_exact() {
    let mut f = function(
        Some(LocalType::Bool),
        vec![ret(
            vec![eq(2, Operand::U64(u64::MAX), Operand::U64(u64::MAX))],
            Some(Operand::Local(2)),
        )],
    );
    for (left, right, expected) in [
        (Operand::U64(u64::MAX), Operand::U64(u64::MAX), true),
        (Operand::U64(u64::MAX), Operand::U64(0), false),
        (Operand::Bool(false), Operand::Bool(false), true),
        (Operand::U8(0), Operand::U8(255), false),
    ] {
        f.blocks[0].ops[0] = eq(2, left, right);
        assert_eq!(
            explore_closed(&f, 10).unwrap().complete_normal_returns(),
            Some(&[Value::Bool(expected)][..])
        );
    }
    f.blocks[0].ops[0] = eq(2, Operand::U8(1), Operand::U64(1));
    assert!(matches!(
        explore_closed(&f, 10),
        Err(Rejected::Structural(_))
    ));
}

#[test]
fn allocation_and_io_paths_compose_without_mixing_payloads() {
    let mut input = read();
    input.extend([
        Op::Empty { owner: 3 },
        Op::ReserveTo {
            owner: 3,
            capacity: Operand::U64(1),
            success: 2,
        },
    ]);
    let f = function(
        None,
        vec![
            branch(input, 2, 1, 2),
            ret(
                vec![
                    Op::Push {
                        owner: 3,
                        byte: Operand::Local(0),
                        success: 2,
                    },
                    Op::At {
                        owner: 3,
                        index: Operand::U64(0),
                        dest: 4,
                    },
                    write(Operand::Local(4)),
                    Op::Drop { owner: 3 },
                ],
                None,
            ),
            ret(vec![Op::Drop { owner: 3 }], None),
        ],
    );
    let result = explore_closed(&f, 20_000).unwrap();
    let obs = result.complete_normal_observations().unwrap();
    assert_eq!(result.normal_paths(), 774);
    assert_eq!(obs.len(), 774);
    for row in obs {
        let input = match row.read.unwrap() {
            ReadOutcome::Byte(x) => x,
            ReadOutcome::Eof | ReadOutcome::Error => 0,
        };
        if let Some(write) = row.write {
            assert_eq!(write.byte, input);
        }
    }
    assert_eq!(obs.iter().filter(|o| o.write.is_none()).count(), 258);
    assert_eq!(
        obs.iter().filter(|o| o.stdout_byte().is_some()).count(),
        258
    );
}

#[test]
fn faults_preserve_prior_output_observation_and_do_not_return() {
    let f = function(
        None,
        vec![ret(
            vec![
                write(Operand::U8(42)),
                Op::Empty { owner: 3 },
                Op::At {
                    owner: 3,
                    index: Operand::U64(0),
                    dest: 4,
                },
                Op::Drop { owner: 3 },
            ],
            None,
        )],
    );
    let result = explore_closed(&f, 30).unwrap();
    assert_eq!(result.complete_normal_observations(), None);
    assert!(result.observed_normal_observations().is_empty());
    assert_eq!(result.stopped().len(), 2);
    for s in result.stopped() {
        assert_eq!(
            s.reason,
            Stop::Fault(Fault::Memory(byte_vec::Fault::IndexOutsidePrefix))
        );
    }
    assert!(result.stopped().iter().any(|s| s.write
        == Some(WriteObservation {
            byte: 42,
            success: true
        })));
}

#[test]
fn repeated_io_ops_are_rejected_before_path_search() {
    use rable_mir::byte_buffer::Issue;
    let mut ops = read();
    ops.push(Op::ReadStdinByte { byte: 0, status: 1 });
    let f = function(None, vec![ret(ops, None)]);
    assert!(
        matches!(explore_closed(&f,100),Err(Rejected::Structural(d)) if d.issue==Issue::IoOperationCount)
    );
    let f = function(
        None,
        vec![ret(
            vec![write(Operand::U8(1)), write(Operand::U8(2))],
            None,
        )],
    );
    assert!(
        matches!(explore_closed(&f,100),Err(Rejected::Structural(d)) if d.issue==Issue::IoOperationCount)
    );
}

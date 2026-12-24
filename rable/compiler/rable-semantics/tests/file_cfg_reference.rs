use rable_mir::byte_buffer::{Block, BufferFunction, Exit, LocalType, Op, Operand};
use rable_semantics::byte_buffer_cfg::{
    FileOpenOutcome, FileReadOutcome, Rejected, Stop, Value, explore_closed_file,
    explore_closed_multi,
};

const PATH: usize = 0;
const DEST: usize = 1;
const FILE: usize = 2;
const RESERVED: usize = 3;
const ACTUAL: usize = 4;
const STATUS: usize = 5;
const ERROR: usize = 6;
const CLOSED: usize = 7;

fn block(ops: Vec<Op>, exit: Exit) -> Block {
    Block { ops, exit }
}
fn ret(ops: Vec<Op>, value: Operand) -> Block {
    block(ops, Exit::Return(Some(value)))
}
fn drop(owner: usize) -> Op {
    Op::Drop { owner }
}
fn reserve(owner: usize, capacity: u64) -> Op {
    Op::ReserveTo {
        owner,
        capacity: Operand::U64(capacity),
        success: RESERVED,
    }
}
fn push(owner: usize, byte: u8) -> Op {
    Op::Push {
        owner,
        byte: Operand::U8(byte),
        success: RESERVED,
    }
}
fn close() -> Op {
    Op::FileClose {
        file: FILE,
        success: CLOSED,
    }
}
fn open(ok: usize, err: usize) -> Exit {
    Exit::TryOpenReadonly {
        path: PATH,
        file: FILE,
        error: ERROR,
        ok_block: ok,
        err_block: err,
    }
}
fn read(requested: u64) -> Op {
    Op::FileReadInto {
        file: FILE,
        owner: DEST,
        requested: Operand::U64(requested),
        actual: ACTUAL,
        status: STATUS,
    }
}
fn sample(path: u8, requested: u64) -> BufferFunction {
    BufferFunction {
        locals: vec![
            LocalType::Owner,
            LocalType::Owner,
            LocalType::File,
            LocalType::Bool,
            LocalType::U64,
            LocalType::U8,
            LocalType::U8,
            LocalType::Bool,
        ],
        params: vec![],
        return_type: Some(LocalType::U8),
        entry: 0,
        blocks: vec![
            block(
                vec![
                    Op::Empty { owner: PATH },
                    reserve(PATH, 1),
                    push(PATH, path),
                ],
                open(1, 2),
            ),
            block(
                vec![drop(PATH), Op::Empty { owner: DEST }, reserve(DEST, 1)],
                Exit::Branch {
                    condition: Operand::Local(RESERVED),
                    then_block: 3,
                    else_block: 4,
                },
            ),
            ret(vec![drop(PATH)], Operand::Local(ERROR)),
            ret(
                vec![
                    Op::Assign {
                        dest: ACTUAL,
                        value: Operand::U64(0),
                    },
                    read(requested),
                    close(),
                    drop(DEST),
                ],
                Operand::Local(STATUS),
            ),
            ret(vec![close(), drop(DEST)], Operand::U8(5)),
        ],
    }
}

#[test]
fn exact_file_open_read_close_relation_for_all_258_host_read_outcomes() {
    let f = sample(b'x', 1);
    let result = explore_closed_file(&f, 20_000).unwrap();
    // Two path-reservation outcomes, one success/one invalid raw path;
    // valid path either denied or opened; positive dest reserve forks, and
    // every positive read branch has exactly two consuming close outcomes.
    assert_eq!(result.normal_paths(), 520);
    let observed = result.complete_normal_observations().unwrap();
    assert_eq!(observed.len(), 520);
    assert_eq!(observed.iter().filter(|o| o.read.is_some()).count(), 516);
    for o in observed {
        let open = o.open.as_ref().unwrap();
        match open.outcome {
            FileOpenOutcome::Error(3) => {
                assert!(open.path.is_empty());
                assert_eq!(o.return_value, Value::U8(3));
                assert!(o.read.is_none() && o.close.is_none());
            }
            FileOpenOutcome::Error(1) => {
                assert_eq!(open.path, b"x");
                assert_eq!(o.return_value, Value::U8(1));
                assert!(o.read.is_none() && o.close.is_none());
            }
            FileOpenOutcome::Opened => {
                assert_eq!(open.path, b"x");
                assert!(o.close.is_some());
                if let Some(read) = &o.read {
                    assert_eq!((read.destination, read.requested), (DEST, 1));
                    match read.outcome {
                        FileReadOutcome::Data(b) => {
                            assert_eq!(read.prefix_after, &[b]);
                            assert_eq!(o.return_value, Value::U8(0));
                        }
                        FileReadOutcome::Eof => {
                            assert!(read.prefix_after.is_empty());
                            assert_eq!(o.return_value, Value::U8(1));
                        }
                        FileReadOutcome::Error => {
                            assert!(read.prefix_after.is_empty());
                            assert_eq!(o.return_value, Value::U8(2));
                        }
                    }
                } else {
                    assert_eq!(o.return_value, Value::U8(5));
                }
            }
            _ => panic!("impossible slot/token status in fresh profile"),
        }
    }
    for outcome in (0..=u8::MAX)
        .map(FileReadOutcome::Data)
        .chain([FileReadOutcome::Eof, FileReadOutcome::Error])
    {
        for close in [true, false] {
            assert_eq!(
                observed
                    .iter()
                    .filter(|o| o.read.as_ref().is_some_and(|r| r.outcome == outcome)
                        && o.close == Some(close))
                    .count(),
                1
            );
        }
    }
    assert!(matches!(
        explore_closed_multi(&f, 20_000),
        Err(Rejected::Structural(_))
    ));
}

#[test]
fn file_read_keeps_nonempty_initialized_prefix_and_peer_path() {
    let mut f = sample(b'x', 1);
    // Retain a live path owner through the file transfer; cleanup on
    // both reservation arms. Initialize a byte before the file read.
    f.blocks[1].ops = vec![Op::Empty { owner: DEST }, reserve(DEST, 2)];
    f.blocks[3].ops.insert(0, push(DEST, 0x7f));
    f.blocks[3].ops.push(drop(PATH));
    f.blocks[4].ops.push(drop(PATH));
    let report = explore_closed_file(&f, 20_000).unwrap();
    let rows = report.complete_normal_observations().unwrap();
    assert_eq!(report.normal_paths(), 520);
    for o in rows {
        if let Some(read) = &o.read {
            assert_eq!(o.open.as_ref().unwrap().path, b"x");
            match read.outcome {
                FileReadOutcome::Data(byte) => assert_eq!(read.prefix_after, &[0x7f, byte]),
                FileReadOutcome::Eof | FileReadOutcome::Error => {
                    assert_eq!(read.prefix_after, &[0x7f])
                }
            }
        }
    }
}

#[test]
fn raw_non_utf8_open_and_strict_path_valid_are_distinct() {
    let raw = sample(0xff, 1);
    let result = explore_closed_file(&raw, 20_000).unwrap();
    assert!(
        result
            .complete_normal_observations()
            .unwrap()
            .iter()
            .any(|o| o
                .open
                .as_ref()
                .is_some_and(|p| p.path == [0xff] && p.outcome == FileOpenOutcome::Opened))
    );
    // A strict application guard can stop before attempting the raw open.
    let mut guarded = raw;
    guarded.blocks[0].ops.push(Op::PathValid {
        path: PATH,
        dest: RESERVED,
    });
    guarded.blocks[0].exit = Exit::Branch {
        condition: Operand::Local(RESERVED),
        then_block: 5,
        else_block: 6,
    };
    guarded.blocks.push(block(vec![], open(1, 2)));
    guarded.blocks.push(ret(vec![drop(PATH)], Operand::U8(6)));
    let result = explore_closed_file(&guarded, 20_000).unwrap();
    assert_eq!(result.normal_paths(), 2);
    let observations = result.complete_normal_observations().unwrap();
    assert_eq!(observations.len(), 1);
    assert_eq!(observations[0].return_value, Value::U8(6));
    assert!(observations[0].open.is_none());
}

#[test]
fn close_error_is_consumed_and_correlated_with_return_projection() {
    let mut f = sample(b'x', 1);
    f.blocks[3].exit = Exit::Branch {
        condition: Operand::Local(CLOSED),
        then_block: 5,
        else_block: 6,
    };
    f.blocks.push(ret(vec![], Operand::Local(STATUS)));
    f.blocks.push(ret(vec![], Operand::U8(7)));
    let report = explore_closed_file(&f, 20_000).unwrap();
    assert_eq!(report.normal_paths(), 520);
    for o in report.complete_normal_observations().unwrap() {
        if o.read.is_some() && o.close == Some(false) {
            assert_eq!(o.return_value, Value::U8(7));
        }
    }
}

#[test]
fn unsupported_request_is_inconclusive_even_if_other_arms_return() {
    assert!(matches!(
        explore_closed_file(&sample(b'x', 0), 20_000),
        Err(Rejected::Structural(_))
    ));
    for requested in [0, 2] {
        let mut f = sample(b'x', 1);
        let id = f.locals.len();
        f.locals.push(LocalType::U64);
        f.blocks[3].ops.insert(
            1,
            Op::Assign {
                dest: id,
                value: Operand::U64(requested),
            },
        );
        let Op::FileReadInto {
            requested: operand, ..
        } = &mut f.blocks[3].ops[2]
        else {
            panic!("expected read")
        };
        *operand = Operand::Local(id);
        let result = explore_closed_file(&f, 20_000).unwrap();
        assert_eq!(result.complete_normal_observations(), None);
        assert!(
            result
                .stopped()
                .iter()
                .any(|s| s.reason == Stop::FileRequestOutsideProfile(requested))
        );
        assert!(!result.observed_returns().is_empty());
    }
    let short = explore_closed_file(&sample(b'x', 1), 5).unwrap();
    assert_eq!(short.complete_normal_observations(), None);
}

#[test]
fn static_resource_cleanup_and_operation_budgets_are_enforced() {
    let mut f = sample(b'x', 1);
    f.blocks[3].ops.remove(2); // no close on successful read arm
    assert!(matches!(
        explore_closed_file(&f, 20_000),
        Err(Rejected::Structural(_))
    ));
    f.blocks[3].ops.insert(2, close());
    f.blocks[3].ops.insert(2, read(1)); // second static read
    assert!(matches!(
        explore_closed_file(&f, 20_000),
        Err(Rejected::Structural(_))
    ));
    let mut f = sample(b'x', 1);
    f.blocks[3].ops.insert(
        2,
        Op::WriteStdoutByte {
            byte: Operand::U8(7),
            success: CLOSED,
        },
    );
    assert!(matches!(
        explore_closed_file(&f, 20_000),
        Err(Rejected::Structural(_))
    ));
}

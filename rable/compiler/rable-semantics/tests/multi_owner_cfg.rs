use rable_mir::byte_buffer::{
    Block, BufferFunction, Exit, Issue, LocalType, MAX_OWNERS, Op, Operand,
};
use rable_semantics::byte_buffer_cfg::{
    Fault, Rejected, Stop, Value, explore_closed, explore_closed_multi,
};
use rable_semantics::byte_vec::{self, CAPACITY_LIMIT, OWNER_LIMIT};

const OWNERS: [usize; 4] = [0, 2, 4, 6];
const STATUS: [usize; 4] = [1, 3, 5, 7];
const BYTE: usize = 8;
const LEN: usize = 9;
const EQ: usize = 10;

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
fn drop_all() -> Vec<Op> {
    OWNERS.into_iter().map(|owner| Op::Drop { owner }).collect()
}
fn return_mask(mask: u8) -> Block {
    block(drop_all(), Exit::Return(Some(Operand::U8(mask))))
}
fn layout(blocks: Vec<Block>) -> BufferFunction {
    let mut locals = Vec::new();
    for _ in OWNERS {
        locals.extend([LocalType::Owner, LocalType::Bool]);
    }
    locals.extend([LocalType::U8, LocalType::U64, LocalType::Bool]);
    BufferFunction {
        locals,
        params: vec![],
        return_type: Some(LocalType::U8),
        entry: 0,
        blocks,
    }
}

// Build a small branching oracle: all four reservations/pushes occur before
// any reads, then each owner is checked in its own success/denial branch.
// Any wrong payload/length reaches the distinguished bad return 255. Leaves
// encode exactly the actual four success bits.
fn checks(blocks: &mut Vec<Block>, index: usize, mask: u8, bad: usize) -> usize {
    if index == OWNERS.len() {
        let n = blocks.len();
        blocks.push(return_mask(mask));
        return n;
    }
    let test = blocks.len();
    blocks.push(return_mask(255)); // replaced by the status branch
    let yes = blocks.len();
    blocks.push(return_mask(255));
    let no = blocks.len();
    blocks.push(return_mask(255));
    let next_yes = checks(blocks, index + 1, mask | (1 << index), bad);
    let next_no = checks(blocks, index + 1, mask, bad);
    let owner = OWNERS[index];
    let expected = (index as u8 + 1) * 11;
    blocks[test] = branch(vec![], STATUS[index], yes, no);
    blocks[yes] = branch(
        vec![
            Op::At {
                owner,
                index: Operand::U64(0),
                dest: BYTE,
            },
            Op::Eq {
                dest: EQ,
                left: Operand::Local(BYTE),
                right: Operand::U8(expected),
            },
        ],
        EQ,
        next_yes,
        bad,
    );
    blocks[no] = branch(
        vec![
            Op::Len { owner, dest: LEN },
            Op::Eq {
                dest: EQ,
                left: Operand::Local(LEN),
                right: Operand::U64(0),
            },
        ],
        EQ,
        next_no,
        bad,
    );
    test
}

fn four_owners(targets: [u64; 4]) -> BufferFunction {
    let mut blocks = vec![return_mask(255), return_mask(255)];
    let start = checks(&mut blocks, 0, 0, 1);
    let mut ops = vec![];
    for (i, owner) in OWNERS.into_iter().enumerate() {
        ops.extend([
            Op::Empty { owner },
            Op::ReserveTo {
                owner,
                capacity: Operand::U64(targets[i]),
                success: STATUS[i],
            },
            Op::Push {
                owner,
                byte: Operand::U8((i as u8 + 1) * 11),
                success: STATUS[i],
            },
        ]);
    }
    blocks[0] = block(ops, Exit::Goto(start));
    layout(blocks)
}

#[test]
fn all_sixteen_allocation_patterns_verify_exact_owner_payloads_and_cleanup() {
    assert_eq!(OWNER_LIMIT, MAX_OWNERS);
    let f = four_owners([CAPACITY_LIMIT; 4]);
    assert!(
        matches!(explore_closed(&f,10_000),Err(Rejected::Structural(d)) if d.issue==Issue::OwnerCount)
    );
    let result = explore_closed_multi(&f, 10_000).unwrap();
    assert_eq!(result.normal_paths(), 16);
    let got = result.complete_normal_returns().unwrap();
    assert_eq!(got.len(), 16);
    for mask in 0..16 {
        assert!(got.contains(&Value::U8(mask)));
    }
    assert!(!got.contains(&Value::U8(255)));
}

#[test]
fn deterministic_denial_reduces_the_four_owner_return_relation() {
    let f = four_owners([1, CAPACITY_LIMIT + 1, 1, 1]);
    let result = explore_closed_multi(&f, 10_000).unwrap();
    assert_eq!(result.normal_paths(), 8);
    let got = result.complete_normal_returns().unwrap();
    assert_eq!(got.len(), 8);
    for mask in 0..16 {
        assert_eq!(got.contains(&Value::U8(mask)), mask & 2 == 0);
    }
    let partial = explore_closed_multi(&f, 1).unwrap();
    assert_eq!(partial.complete_normal_returns(), None);
}

#[test]
fn reading_empty_peer_cannot_return_a_different_owners_byte() {
    let mut ops = vec![
        Op::Empty { owner: 0 },
        Op::ReserveTo {
            owner: 0,
            capacity: Operand::U64(1),
            success: 1,
        },
        Op::Push {
            owner: 0,
            byte: Operand::U8(42),
            success: 1,
        },
    ];
    for owner in [2, 4, 6] {
        ops.push(Op::Empty { owner });
    }
    ops.push(Op::At {
        owner: 2,
        index: Operand::U64(0),
        dest: BYTE,
    });
    ops.extend(drop_all());
    let f = layout(vec![block(ops, Exit::Return(Some(Operand::Local(BYTE))))]);
    let result = explore_closed_multi(&f, 100).unwrap();
    assert_eq!(result.complete_normal_returns(), None);
    assert_eq!(result.normal_paths(), 0);
    assert!(result.observed_returns().is_empty());
    assert!(
        result
            .stopped()
            .iter()
            .all(|s| s.reason == Stop::Fault(Fault::Memory(byte_vec::Fault::IndexOutsidePrefix)))
    );
    assert_eq!(result.stopped().len(), 1);
}

#[test]
fn owner_limit_invalid_id_leak_and_double_drop_are_structural_errors() {
    let mut f = four_owners([1; 4]);
    f.locals.push(LocalType::Owner);
    assert!(
        matches!(explore_closed_multi(&f,100),Err(Rejected::Structural(d)) if d.issue==Issue::OwnerCount)
    );
    f.locals.pop();
    f.blocks[0].ops[0] = Op::Empty { owner: 99 };
    assert!(
        matches!(explore_closed_multi(&f,100),Err(Rejected::Structural(d)) if d.issue==Issue::InvalidLocal)
    );
    let mut f = four_owners([1; 4]);
    let index = f
        .blocks
        .iter()
        .position(|b| matches!(b.exit, Exit::Return(Some(Operand::U8(0)))))
        .unwrap();
    f.blocks[index].ops.pop();
    assert!(matches!(
        explore_closed_multi(&f, 100),
        Err(Rejected::Structural(_))
    ));
    f.blocks[index]
        .ops
        .extend([Op::Drop { owner: 6 }, Op::Drop { owner: 6 }]);
    assert!(matches!(
        explore_closed_multi(&f, 100),
        Err(Rejected::Structural(_))
    ));
}

#[test]
fn one_owner_existing_entrypoint_agrees_with_staged_profile() {
    let f = BufferFunction {
        locals: vec![LocalType::Owner, LocalType::Bool],
        params: vec![],
        return_type: Some(LocalType::Bool),
        entry: 0,
        blocks: vec![block(
            vec![
                Op::Empty { owner: 0 },
                Op::ReserveTo {
                    owner: 0,
                    capacity: Operand::U64(1),
                    success: 1,
                },
                Op::Drop { owner: 0 },
            ],
            Exit::Return(Some(Operand::Local(1))),
        )],
    };
    assert_eq!(explore_closed(&f, 100), explore_closed_multi(&f, 100));
}

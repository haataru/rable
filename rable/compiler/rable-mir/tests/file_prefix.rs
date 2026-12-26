use rable_mir::byte_buffer::{Exit, LocalType, Op, Operand};
use rable_mir::file_prefix::{
    CopyPrefixIds, FIXED_PATH, FilePrefixError, FilePrefixExit, FilePrefixOp, FilePrefixPlan,
    FilePrefixPostcondition, MAX_PREFIX_BYTES, check,
};
use rable_mir::file_validator::{FileValidatorOp, FileValidatorPlan};

fn acquire(op: Op) -> FilePrefixOp {
    FilePrefixOp::Acquisition(FileValidatorOp::Base(op))
}

#[test]
fn bounded_fixed_path_and_unchanged_common_acquisition() {
    for limit in 0..=MAX_PREFIX_BYTES {
        let p = FilePrefixPlan::canonical(limit).unwrap();
        check(&p).unwrap();
        assert_eq!(p.path, FIXED_PATH);
        assert_eq!(p.limit, limit);
        assert_eq!(p.locals.len(), p.copy.used + 1);
        assert_eq!(&p.locals[p.copy.lo..=p.copy.used], &[LocalType::U64; 3]);
        assert_eq!(
            p.copy,
            CopyPrefixIds {
                lo: p.copy.used - 2,
                hi: p.copy.used - 1,
                used: p.copy.used,
            }
        );
        let old = FileValidatorPlan::canonical(&FIXED_PATH, limit).unwrap();
        rable_mir::file_validator::check(&old).unwrap();
        assert_eq!(p.blocks.len(), old.blocks.len());
        assert_eq!(p.invariants, old.invariants);
        assert_eq!(p.variant, old.variant);
        assert_eq!(p.cutpoints.acquisition, old.cutpoint);

        for b in (0..p.blocks.len()).filter(|b| !matches!(*b, 7 | 21 | 22 | 23 | 25)) {
            assert_eq!(
                p.blocks[b].ops,
                old.blocks[b]
                    .ops
                    .iter()
                    .cloned()
                    .map(FilePrefixOp::Acquisition)
                    .collect::<Vec<_>>(),
                "changed common acquisition block {b}"
            );
            assert_eq!(
                p.blocks[b].exit,
                FilePrefixExit::try_from(old.blocks[b].exit.clone()).unwrap()
            );
        }
        assert_eq!(
            old.blocks[21].ops,
            vec![FileValidatorOp::Base(Op::Utf8Valid {
                owner: old.ids.main,
                dest: old.ids.valid,
            })]
        );
        assert_eq!(
            old.blocks[25].exit,
            Exit::Return(Some(Operand::Local(old.ids.primary)))
        );
        assert!(!p.blocks.iter().flat_map(|b| &b.ops).any(|op| {
            matches!(
                op,
                FilePrefixOp::Acquisition(FileValidatorOp::Base(Op::Utf8Valid { .. }))
            )
        }));
        // Even a zero bound must use a positive, disjoint probe.
        assert!(p.blocks[16].ops.contains(&acquire(Op::FileReadInto {
            file: p.ids.file,
            owner: p.ids.probe,
            requested: Operand::U64(1),
            actual: p.ids.actual,
            status: p.ids.probe_status,
        })));
    }
    assert_eq!(
        FilePrefixPlan::canonical(MAX_PREFIX_BYTES + 1),
        Err(FilePrefixError::Bound)
    );
}

#[test]
fn exact_snapshot_success_cleanup_and_failure_projection() {
    let p = FilePrefixPlan::canonical(16).unwrap();
    let (i, c, cp) = (&p.ids, p.copy, p.cutpoints);
    assert_eq!(
        p.blocks[19].exit,
        FilePrefixExit::Branch {
            condition: Operand::Local(i.complete),
            then_block: cp.snapshot,
            else_block: cp.acquisition.cleanup,
        }
    );
    assert_eq!(
        p.blocks[cp.snapshot].ops,
        vec![
            FilePrefixOp::SnapshotPrefix {
                owner: i.main,
                lo: c.lo,
                hi: c.hi,
                used: c.used,
            },
            acquire(Op::Assign {
                dest: i.primary,
                value: Operand::U8(0),
            }),
        ]
    );
    assert_eq!(
        p.blocks[cp.snapshot].exit,
        FilePrefixExit::Goto(cp.acquisition.cleanup)
    );
    assert_eq!(
        p.blocks[cp.acquisition.cleanup].ops,
        vec![
            acquire(Op::FileClose {
                file: i.file,
                success: i.closed,
            }),
            acquire(Op::Drop { owner: i.probe }),
            acquire(Op::Drop { owner: i.main }),
        ]
    );
    assert_eq!(
        p.blocks[cp.acquisition.cleanup].exit,
        FilePrefixExit::Branch {
            condition: Operand::Local(i.closed),
            then_block: cp.post_close,
            else_block: 26,
        }
    );
    assert_eq!(
        p.blocks[cp.post_close].ops,
        vec![acquire(Op::Eq {
            dest: i.ready,
            left: Operand::Local(i.primary),
            right: Operand::U8(0),
        })]
    );
    assert_eq!(
        p.blocks[cp.post_close].exit,
        FilePrefixExit::Branch {
            condition: Operand::Local(i.ready),
            then_block: cp.ready,
            else_block: cp.failed,
        }
    );
    assert_eq!(
        p.blocks[cp.ready].exit,
        FilePrefixExit::Ready {
            lo: c.lo,
            hi: c.hi,
            used: c.used,
        }
    );
    assert_eq!(
        p.blocks[cp.failed].exit,
        FilePrefixExit::Failed {
            code: Operand::Local(i.primary),
        }
    );
    for (b, code) in [(2, 5), (4, 6), (6, 3), (26, 7), (27, 5)] {
        assert_eq!(
            p.blocks[b].exit,
            FilePrefixExit::Failed {
                code: Operand::U8(code),
            }
        );
    }
    assert_eq!(
        p.blocks
            .iter()
            .filter(|b| matches!(&b.exit, FilePrefixExit::Ready { .. }))
            .count(),
        1
    );
    assert_eq!(
        p.blocks
            .iter()
            .flat_map(|b| &b.ops)
            .filter(|op| matches!(op, FilePrefixOp::SnapshotPrefix { .. }))
            .count(),
        1
    );
    assert_eq!(
        p.postconditions,
        vec![
            FilePrefixPostcondition::ExactOutcome,
            FilePrefixPostcondition::AllResourcesClosed,
        ]
    );
}

#[test]
fn reject_snapshot_owner_lane_order_alias_and_early_copy() {
    let p = FilePrefixPlan::canonical(16).unwrap();
    let b = p.cutpoints.snapshot;
    for (owner, lo, hi, used) in [
        (p.ids.probe, p.copy.lo, p.copy.hi, p.copy.used),
        (p.ids.path, p.copy.lo, p.copy.hi, p.copy.used),
        (p.ids.main, p.copy.hi, p.copy.lo, p.copy.used),
        (p.ids.main, p.copy.lo, p.copy.hi, p.copy.lo),
        (p.ids.main, p.copy.lo, p.copy.hi, p.ids.total),
    ] {
        let mut bad = p.clone();
        bad.blocks[b].ops[0] = FilePrefixOp::SnapshotPrefix {
            owner,
            lo,
            hi,
            used,
        };
        assert_eq!(check(&bad), Err(FilePrefixError::Graph));
    }
    let mut bad = p.clone();
    let snapshot = bad.blocks[b].ops.remove(0);
    bad.blocks[11].ops.push(snapshot);
    assert_eq!(check(&bad), Err(FilePrefixError::Graph));

    let mut bad = p.clone();
    let snapshot = bad.blocks[b].ops.remove(0);
    bad.blocks[p.cutpoints.post_close].ops.insert(0, snapshot);
    assert_eq!(check(&bad), Err(FilePrefixError::Graph));

    let mut bad = p.clone();
    bad.blocks[b].ops.remove(0);
    assert_eq!(check(&bad), Err(FilePrefixError::Graph));
}

#[test]
fn reject_ready_before_close_drop_or_success_and_wrong_errors() {
    let p = FilePrefixPlan::canonical(16).unwrap();
    let cp = p.cutpoints;
    for block in [cp.snapshot, cp.acquisition.cleanup, 8, 26, 27] {
        let mut bad = p.clone();
        bad.blocks[block].exit = FilePrefixExit::Ready {
            lo: p.copy.lo,
            hi: p.copy.hi,
            used: p.copy.used,
        };
        assert_eq!(check(&bad), Err(FilePrefixError::Graph));
    }
    let mut bad = p.clone();
    bad.blocks[cp.acquisition.cleanup].ops.swap(0, 1);
    assert_eq!(check(&bad), Err(FilePrefixError::Graph));
    let mut bad = p.clone();
    bad.blocks[cp.acquisition.cleanup].ops.remove(2);
    assert_eq!(check(&bad), Err(FilePrefixError::Graph));

    let mut bad = p.clone();
    bad.blocks[cp.acquisition.cleanup].exit = FilePrefixExit::Goto(cp.post_close);
    assert_eq!(check(&bad), Err(FilePrefixError::Graph));

    let mut bad = p.clone();
    bad.blocks[cp.post_close].exit = FilePrefixExit::Goto(cp.ready);
    assert_eq!(check(&bad), Err(FilePrefixError::Graph));

    let mut bad = p.clone();
    bad.blocks[cp.failed].exit = FilePrefixExit::Failed {
        code: Operand::U8(0),
    };
    assert_eq!(check(&bad), Err(FilePrefixError::Graph));

    let mut bad = p.clone();
    bad.blocks[26].exit = FilePrefixExit::Failed {
        code: Operand::Local(p.ids.primary),
    };
    assert_eq!(check(&bad), Err(FilePrefixError::Graph));
}

#[test]
fn reject_wrong_path_bounds_roles_and_acquisition_contracts() {
    let p = FilePrefixPlan::canonical(16).unwrap();
    let mut bad = p.clone();
    bad.path[0] = b'x';
    assert_eq!(check(&bad), Err(FilePrefixError::Path));

    let mut bad = p.clone();
    bad.limit = 17;
    assert_eq!(check(&bad), Err(FilePrefixError::Bound));

    let mut bad = p.clone();
    bad.locals[p.copy.used] = LocalType::U8;
    assert_eq!(check(&bad), Err(FilePrefixError::Locals));

    let mut bad = p.clone();
    bad.copy.used = p.copy.hi;
    assert_eq!(check(&bad), Err(FilePrefixError::Locals));

    let mut bad = p.clone();
    bad.blocks[16].ops[0] = acquire(Op::FileReadInto {
        file: p.ids.file,
        owner: p.ids.main,
        requested: Operand::U64(0),
        actual: p.ids.actual,
        status: p.ids.probe_status,
    });
    assert_eq!(check(&bad), Err(FilePrefixError::Graph));

    let mut bad = p.clone();
    bad.blocks[17].ops[0] = acquire(Op::Assign {
        dest: p.ids.primary,
        value: Operand::U8(0),
    });
    assert_eq!(check(&bad), Err(FilePrefixError::Graph));

    let mut bad = p.clone();
    bad.blocks[19].exit = FilePrefixExit::Goto(p.cutpoints.snapshot);
    assert_eq!(check(&bad), Err(FilePrefixError::Graph));

    let mut bad = p.clone();
    bad.invariants.pop();
    assert_eq!(check(&bad), Err(FilePrefixError::Invariants));

    let mut bad = p.clone();
    bad.postconditions.pop();
    assert_eq!(check(&bad), Err(FilePrefixError::Postconditions));

    let mut bad = p.clone();
    bad.variant.limit = 15;
    assert_eq!(check(&bad), Err(FilePrefixError::Variant));
}

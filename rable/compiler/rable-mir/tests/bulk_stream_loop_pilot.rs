use rable_mir::bulk_stream_loop::{
    BulkInvariant, BulkPostcondition, BulkStreamOp, BulkStreamPlan, MAX_BULK_BYTES, check,
    lower_source,
};
use rable_mir::byte_buffer::{Exit, LocalType, Op, Operand};
use rable_mir::stream_loop::{PlanError, StreamOp};

const BULK: &str = include_str!("fixtures/byte-buffer/bulk-stream-loop.rb");
const SCALAR: &str = include_str!("fixtures/byte-buffer/bounded-stream-loop.rb");
fn lower(s: &str) -> Result<BulkStreamPlan, Vec<rable_syntax::Diagnostic>> {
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

#[test]
fn canonical_fixture_contains_exact_one_bulk_read_site_and_real_backedge() {
    let p = lower(BULK).unwrap();
    assert_eq!(p, BulkStreamPlan::canonical(MAX_BULK_BYTES).unwrap());
    check(&p).unwrap();
    assert_eq!(p.blocks.len(), 8);
    assert_eq!(
        p.blocks[p.cutpoint.latch].exit,
        Exit::Goto(p.cutpoint.header)
    );
    assert_eq!(p.locals[p.ids.actual], LocalType::U64);
    assert_eq!(p.locals[p.ids.status], LocalType::U8);
    assert_eq!(
        p.blocks[p.cutpoint.body].ops,
        vec![
            BulkStreamOp::CheckedSubU64 {
                dest: p.ids.requested,
                left: Operand::U64(p.limit),
                right: Operand::Local(p.ids.total)
            },
            BulkStreamOp::ReadBulkStdin {
                owner: p.ids.owner,
                requested: Operand::Local(p.ids.requested),
                actual: p.ids.actual,
                status: p.ids.status
            },
            BulkStreamOp::Base(StreamOp::Buffer(Op::Eq {
                dest: p.ids.good,
                left: Operand::Local(p.ids.status),
                right: Operand::U8(0)
            }))
        ]
    );
    assert_eq!(
        p.blocks[4].ops,
        vec![BulkStreamOp::CheckedAddU64 {
            dest: p.ids.total,
            left: Operand::Local(p.ids.total),
            right: Operand::Local(p.ids.actual)
        }]
    );
}

#[test]
fn bound_zero_and_page_limit_are_constant_size_not_unrolled() {
    for n in [0, 1, 32, 64, 255, 256, 4095, 4096] {
        let p = lower(&BULK.replace("4096", &n.to_string())).unwrap();
        assert_eq!(p.limit, n);
        assert_eq!(p.blocks.len(), 8);
    }
    assert_eq!(BulkStreamPlan::canonical(4097), Err(PlanError::Bound));
    rejects(&BULK.replace("4096", "4097"), "exceeds 4096");
}

#[test]
fn proof_vocabulary_shared_but_profiles_do_not_mix_counts() {
    let scalar = rable_syntax::parse(SCALAR).unwrap();
    assert!(rable_mir::stream_loop::lower_source(&scalar).is_ok());
    let bulk = rable_syntax::parse(BULK).unwrap();
    assert!(rable_mir::stream_loop::lower_source(&bulk).is_err());
    assert!(rable_mir::byte_buffer::lower_source_multi(&bulk).is_err());
    rejects(
        &BULK.replace("proof_read_byte_count()", "proof_read_ok_count()"),
        "postconditions",
    );
    let wrong = SCALAR.replace("proof_read_ok_count()", "proof_read_byte_count()");
    assert!(rable_mir::stream_loop::lower_source(&rable_syntax::parse(&wrong).unwrap()).is_err());
}

#[test]
fn every_invariant_and_postcondition_is_checked_exactly() {
    for clause in [
        "total <= 4096",
        "total == proof_read_byte_count()",
        "proof_read_count() <= total",
        "total == proof_len(&v)",
        "proof_cap(&v) == 4096",
        "proof_matches_successful_reads(&v)",
        "!proof_read_ended()",
    ] {
        rejects(
            &BULK.replace(&format!("invariant {{ {clause} }}"), ""),
            "requires exactly",
        );
        rejects(
            &BULK.replace(&format!("invariant {{ {clause} }}"), "invariant { true }"),
            "requires exactly",
        );
    }
    rejects(
        &BULK.replace("proof_read_count() <= total", "proof_read_count() == total"),
        "requires exactly",
    );
    rejects(
        &BULK.replace("proof_read_count() <= 4096", "proof_read_count() <= 4097"),
        "postconditions",
    );
    rejects(
        &BULK.replace("decreases { 4096 - total }", "decreases { total }"),
        "variant",
    );
    rejects(
        &BULK.replace("decreases { 4096 - total }", ""),
        "decreases clause",
    );
}

#[test]
fn malformed_request_read_status_update_and_break_reject() {
    rejects(
        &BULK.replace("while total < 4096", "while total <= 4096"),
        "guard",
    );
    for requested in ["0", "4096", "4096 + total", "4096 - actual"] {
        rejects(
            &BULK.replace(
                "let requested: u64 = 4096 - total",
                &format!("let requested: u64 = {requested}"),
            ),
            "exactly bound minus total",
        );
    }
    rejects(
        &BULK.replace(
            "io_read_into(&mut v, requested, &mut actual)",
            "io_read_into(&v, requested, &mut actual)",
        ),
        "exclusive owner",
    );
    rejects(
        &BULK.replace(
            "io_read_into(&mut v, requested, &mut actual)",
            "io_read_into(&mut v, requested, &mut total)",
        ),
        "mutable u64 actual",
    );
    rejects(
        &BULK.replace(
            "io_read_into(&mut v, requested, &mut actual)",
            "io_read_into(&mut v, requested, &actual)",
        ),
        "mutable u64 actual",
    );
    rejects(
        &BULK.replace(
            "io_read_into(&mut v, requested, &mut actual)",
            "io_read_into(&mut v, total, &mut actual)",
        ),
        "exact request",
    );
    rejects(
        &BULK.replace("status == 0", "status == 1"),
        "compare exact bulk status",
    );
    rejects(
        &BULK.replace("total = total + actual", "total = total + requested"),
        "exact actual count",
    );
    rejects(
        &BULK.replace("break;", "total=total+actual; break;"),
        "must break",
    );
    rejects(
        &BULK.replace(
            "let good: bool = status == 0;",
            "let good:bool=status==0; let second:u8=io_read_into(&mut v,requested,&mut actual);",
        ),
        "one read",
    );
}

#[test]
fn source_cleanup_alias_and_totality_remain_strict() {
    rejects(
        &BULK.replace("vec_drop(v);\n        return length;", "return length;"),
        "length capture",
    );
    rejects(
        &BULK.replace("vec_drop(v);\n    return 0;", "return 0;"),
        "reserve-denial cleanup",
    );
    rejects(
        &BULK.replace("let mut actual: u64", "let mut total: u64"),
        "distinct lexical",
    );
    rejects(
        &BULK.replace("let mut actual: u64", "let actual: u64"),
        "mutability",
    );
    rejects(
        &BULK.replace("#[verified]", "#[verified] #[total]"),
        "non-total",
    );
    rejects(
        &BULK.replace("effects [Alloc, Io]", "effects [Alloc]"),
        "effects",
    );
    let renamed = BULK
        .replace("total", "bytes_so_far")
        .replace("actual", "got");
    assert_eq!(lower(&renamed).unwrap(), lower(BULK).unwrap());
}

#[test]
fn mutated_typed_metadata_and_graph_rejected() {
    let mut p = BulkStreamPlan::canonical(4096).unwrap();
    p.ids.status = p.ids.actual;
    assert_eq!(check(&p), Err(PlanError::Locals));
    let mut p = BulkStreamPlan::canonical(4096).unwrap();
    p.blocks[3].ops[1] = BulkStreamOp::ReadBulkStdin {
        owner: p.ids.owner,
        requested: Operand::U64(0),
        actual: p.ids.actual,
        status: p.ids.status,
    };
    assert_eq!(check(&p), Err(PlanError::Graph));
    let mut p = BulkStreamPlan::canonical(4096).unwrap();
    p.blocks[6].ops.pop();
    assert_eq!(check(&p), Err(PlanError::Graph));
    let mut p = BulkStreamPlan::canonical(4096).unwrap();
    let extra = p.blocks[3].ops[1].clone();
    p.blocks[3].ops.push(extra);
    assert_eq!(check(&p), Err(PlanError::Graph));
    let mut p = BulkStreamPlan::canonical(4096).unwrap();
    p.invariants
        .retain(|i| !matches!(i, BulkInvariant::RequestsWithinTotal { .. }));
    assert_eq!(check(&p), Err(PlanError::Invariants));
    let mut p = BulkStreamPlan::canonical(4096).unwrap();
    p.postconditions = vec![BulkPostcondition::ResultReadByteCount];
    assert_eq!(check(&p), Err(PlanError::Postconditions));
    let mut p = BulkStreamPlan::canonical(4096).unwrap();
    p.cutpoint.latch = 6;
    assert_eq!(check(&p), Err(PlanError::Cutpoint));
    let mut p = BulkStreamPlan::canonical(4096).unwrap();
    p.variant.limit = 0;
    assert_eq!(check(&p), Err(PlanError::Variant));
}

use rable_mir::byte_buffer::{Exit, LocalType, Op, Operand, lower_source_multi};
use rable_mir::stream_loop::{
    Invariant, MAX_READS, PlanError, Postcondition, StreamLoopPlan, StreamOp, check, lower_source,
};

const SOURCE: &str = include_str!("fixtures/byte-buffer/bounded-stream-loop.rb");
fn lower(s: &str) -> Result<StreamLoopPlan, Vec<rable_syntax::Diagnostic>> {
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
fn canonical_fixture_has_real_back_edge_and_exact_typed_read_path() {
    let p = lower(SOURCE).unwrap();
    assert_eq!(p, StreamLoopPlan::canonical(MAX_READS).unwrap());
    check(&p).unwrap();
    assert_eq!(p.blocks.len(), 9);
    assert_eq!(
        p.blocks[p.cutpoint.latch].exit,
        Exit::Goto(p.cutpoint.header)
    );
    assert_eq!(p.locals[p.ids.owner], LocalType::Owner);
    assert_eq!(p.locals[p.ids.attempts], LocalType::U64);
    assert_eq!(
        p.blocks[p.cutpoint.body].ops,
        vec![
            StreamOp::Buffer(Op::ReadStdinByte {
                byte: p.ids.byte,
                status: p.ids.status
            }),
            StreamOp::CheckedIncU64 {
                dest: p.ids.attempts,
                value: Operand::Local(p.ids.attempts)
            },
            StreamOp::Buffer(Op::Eq {
                dest: p.ids.good,
                left: Operand::Local(p.ids.status),
                right: Operand::U8(0)
            })
        ]
    );
    // This separate route must not weaken current closed acyclic admission.
    assert!(lower_source_multi(&rable_syntax::parse(SOURCE).unwrap()).is_err());
}

#[test]
fn all_literal_bounds_including_zero_are_constant_size() {
    for n in 0..=MAX_READS {
        let s = SOURCE
            .replace("<= 64", &format!("<= {n}"))
            .replace(", 64)", &format!(", {n})"))
            .replace("< 64", &format!("< {n}"))
            .replace("== 64", &format!("== {n}"))
            .replace("64 -", &format!("{n} -"));
        let p = lower(&s).unwrap();
        assert_eq!(p.limit, n);
        assert_eq!(p.blocks.len(), 9);
    }
    assert_eq!(StreamLoopPlan::canonical(65), Err(PlanError::Bound));
    rejects(&SOURCE.replace(", 64)", ", 65)"), "exceeds 64");
}

#[test]
fn alpha_renaming_and_clause_reordering_are_structural_not_text_matching() {
    let renamed = SOURCE
        .replace("attempts", "reads_so_far")
        .replace("reserved", "allocated")
        .replace("v: Vec", "buffer: Vec")
        .replace("&mut v", "&mut buffer")
        .replace("&v", "&buffer")
        .replace("vec_drop(v)", "vec_drop(buffer)");
    let p = lower(&renamed).unwrap();
    assert_eq!(p, lower(SOURCE).unwrap());
    let swapped=SOURCE.replace("            invariant { attempts <= 64 }\n            invariant { attempts == proof_read_count() }",
        "            invariant { attempts == proof_read_count() }\n            invariant { attempts <= 64 }");
    assert_eq!(lower(&swapped).unwrap(), p);
}

#[test]
fn no_missing_weakened_or_extra_proof_clauses() {
    rejects(
        &SOURCE.replace(
            "            invariant { proof_matches_successful_reads(&v) }",
            "",
        ),
        "seven complete",
    );
    rejects(
        &SOURCE.replace("proof_matches_successful_reads(&v)", "true"),
        "invariant must contain",
    );
    rejects(
        &SOURCE.replace("proof_cap(&v) == 64", "proof_cap(&v) >= 64"),
        "invariant must contain",
    );
    rejects(
        &SOURCE.replace(
            "attempts == proof_read_ok_count()",
            "attempts == proof_read_count()",
        ),
        "invariant must contain",
    );
    rejects(
        &SOURCE.replace("!proof_read_ended()", "proof_read_ended()"),
        "invariant must contain",
    );
    rejects(
        &SOURCE.replace("decreases { 64 - attempts }", ""),
        "decreases clause required",
    );
    rejects(
        &SOURCE.replace("decreases { 64 - attempts }", "decreases { attempts }"),
        "variant",
    );
    rejects(
        &SOURCE.replace("result == proof_read_ok_count()", "result <= 64"),
        "postconditions",
    );
    rejects(
        &SOURCE.replace("ensures { proof_read_count() <= 64 }", ""),
        "both exact",
    );
}

#[test]
fn reject_wrong_guard_increment_status_or_byte_and_extra_ops() {
    rejects(
        &SOURCE.replace("while attempts < 64", "while attempts <= 64"),
        "guard",
    );
    rejects(
        &SOURCE.replace("attempts = attempts + 1;", "attempts = attempts + 2;"),
        "exactly once",
    );
    rejects(
        &SOURCE.replace("attempts = attempts + 1;", ""),
        "exactly one read",
    );
    rejects(
        &SOURCE.replace("status == 0", "status == 1"),
        "compare exact read status",
    );
    rejects(
        &SOURCE.replace("vec_try_push(&mut v, byte)", "vec_try_push(&mut v, 65)"),
        "exact read byte",
    );
    rejects(
        &SOURCE.replace("io_read_byte(&mut byte)", "io_read_byte(&byte)"),
        "mutable byte local",
    );
    rejects(
        &SOURCE.replace(
            "let good: bool = status == 0;",
            "let good: bool = status == 0; let alias:bool=good;",
        ),
        "exactly one read",
    );
    rejects(
        &SOURCE.replace("if pushed {", "if pushed { let extra:u8=0;"),
        "unique latch",
    );
    rejects(&SOURCE.replace("break;", "continue;"), "must break");
}

#[test]
fn owner_cleanup_and_metadata_cannot_be_forged() {
    rejects(
        &SOURCE.replace("vec_drop(v);\n                    return 0;", "return 0;"),
        "false-push cleanup",
    );
    rejects(
        &SOURCE.replace("vec_drop(v);\n        return length;", "return length;"),
        "length capture",
    );
    rejects(
        &SOURCE.replace("vec_drop(v);\n    return 0;", "return 0;"),
        "reserve-denial cleanup",
    );
    rejects(
        &SOURCE.replace("let mut byte: u8 = 0;", "let mut attempts: u8 = 0;"),
        "distinct lexical",
    );
    rejects(
        &SOURCE.replace("vec_try_reserve(&mut v, 64)", "vec_try_reserve(&v, 64)"),
        "exclusively borrow",
    );
    rejects(
        &SOURCE.replace("#[verified]", "#[verified] #[total]"),
        "non-total",
    );
    rejects(
        &SOURCE.replace("effects [Alloc, Io]", "effects [Alloc]"),
        "effects",
    );
    let mut p = StreamLoopPlan::canonical(4).unwrap();
    p.invariants.retain(|i| !matches!(i, Invariant::NoNondata));
    assert_eq!(check(&p), Err(PlanError::Invariants));
    let mut p = StreamLoopPlan::canonical(4).unwrap();
    p.postconditions = vec![Postcondition::ResultReadOkCount];
    assert_eq!(check(&p), Err(PlanError::Postconditions));
    let mut p = StreamLoopPlan::canonical(4).unwrap();
    p.ids.status = p.ids.byte;
    assert_eq!(check(&p), Err(PlanError::Locals));
    let mut p = StreamLoopPlan::canonical(4).unwrap();
    p.blocks[7].ops.pop();
    assert_eq!(check(&p), Err(PlanError::Graph));
    let mut p = StreamLoopPlan::canonical(4).unwrap();
    p.cutpoint.latch = 7;
    assert_eq!(check(&p), Err(PlanError::Cutpoint));
    let mut p = StreamLoopPlan::canonical(4).unwrap();
    p.variant.limit = 0;
    assert_eq!(check(&p), Err(PlanError::Variant));
}

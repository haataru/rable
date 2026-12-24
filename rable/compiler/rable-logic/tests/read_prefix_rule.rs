use rable_logic::read_prefix_rule::*;
use rable_logic::vec_contract::{Fact, Number};

fn v(slot: u8, offset: u64) -> Number {
    Number::Input { slot, offset }
}
fn c(n: u64) -> Number {
    Number::Constant(n)
}

#[test]
fn canonical_rule_checks_all_three_host_responses_and_zero_iteration() {
    let rule = counted_read();
    assert_eq!(check_rule(&rule), Ok(()));
    assert_eq!(rule.reads.len(), 3);
    assert_eq!(
        rule.reads[0].after.initialized,
        PrefixExpr::Snoc(ByteExpr::ReadByte)
    );
    assert_eq!(
        rule.reads[0].after.successful_reads,
        rule.reads[0].after.initialized
    );
    assert_eq!(rule.reads[1].after.initialized, PrefixExpr::Prior);
    assert_eq!(rule.reads[2].after.initialized, PrefixExpr::Prior);
    assert_eq!(rule.exhausted.attempts, v(1, 0));
    // Equivalent guard expressed using the other counter is justified by
    // the header invariant, not by accepting just the canonical syntax.
    let mut renamed = rule;
    renamed.guard = Fact::Lt(v(1, 0), v(3, 0));
    assert_eq!(check_rule(&renamed), Ok(()));
}

#[test]
fn incorrect_entry_or_guard_cannot_be_proved() {
    let mut bad = counted_read();
    bad.enter.len = c(1);
    assert_eq!(check_rule(&bad), Err(RuleFailure::Refuted(Stage::Entry)));
    let mut bad = counted_read();
    bad.enter.initialized = PrefixExpr::Prior;
    assert_eq!(
        check_rule(&bad),
        Err(RuleFailure::WrongRelation(Stage::Entry))
    );
    let mut bad = counted_read();
    bad.guard = Fact::Le(v(0, 0), v(3, 0)); // enables one request at N=0
    assert_eq!(check_rule(&bad), Err(RuleFailure::Refuted(Stage::Guard)));
    let mut bad = counted_read();
    bad.guard = Fact::Lt(v(0, 1), v(3, 0)); // silently stops early
    assert_eq!(check_rule(&bad), Err(RuleFailure::Refuted(Stage::Guard)));
    let mut bad = counted_read();
    bad.guard = Fact::Lt(v(4, 0), v(3, 0)); // future read byte cannot choose whether to read
    assert_eq!(
        check_rule(&bad),
        Err(RuleFailure::WrongRelation(Stage::Guard))
    );
}

#[test]
fn exact_append_must_use_the_same_universal_read_byte() {
    let mut bad = counted_read();
    bad.reads[0].after.initialized = PrefixExpr::Snoc(ByteExpr::Literal(0));
    assert_eq!(
        check_rule(&bad),
        Err(RuleFailure::WrongRelation(Stage::Data))
    );
    let mut bad = counted_read();
    bad.reads[0].after.successful_reads = PrefixExpr::Prior;
    assert_eq!(
        check_rule(&bad),
        Err(RuleFailure::WrongRelation(Stage::Data))
    );
    let mut bad = counted_read();
    bad.reads[0].destination_byte = ByteExpr::Literal(37);
    assert_eq!(
        check_rule(&bad),
        Err(RuleFailure::WrongRelation(Stage::Data))
    );
    let mut bad = counted_read();
    bad.reads[0].after.len = v(0, 0);
    assert_eq!(check_rule(&bad), Err(RuleFailure::Refuted(Stage::Data)));
    let mut bad = counted_read();
    bad.reads[0].after.attempts = v(1, 0);
    assert_eq!(check_rule(&bad), Err(RuleFailure::Refuted(Stage::Data)));
    let mut bad = counted_read();
    bad.reads[0].after.cap = v(2, 1);
    assert_eq!(check_rule(&bad), Err(RuleFailure::Refuted(Stage::Data)));
    let mut bad = counted_read();
    bad.reads[0].after.owner_frame = OwnerFrame::Unknown;
    assert_eq!(
        check_rule(&bad),
        Err(RuleFailure::WrongRelation(Stage::Data))
    );
}

#[test]
fn eof_error_and_limit_exits_must_not_consume_or_fabricate_bytes() {
    let mut bad = counted_read();
    bad.reads[1].after.initialized = PrefixExpr::Snoc(ByteExpr::Literal(0));
    assert_eq!(
        check_rule(&bad),
        Err(RuleFailure::WrongRelation(Stage::Eof))
    );
    let mut bad = counted_read();
    bad.reads[1].next = Next::Header;
    assert_eq!(
        check_rule(&bad),
        Err(RuleFailure::WrongRelation(Stage::Eof))
    );
    let mut bad = counted_read();
    bad.reads[2].destination_byte = ByteExpr::ReadByte;
    assert_eq!(
        check_rule(&bad),
        Err(RuleFailure::WrongRelation(Stage::Error))
    );
    let mut bad = counted_read();
    bad.reads[2].after.attempts = v(1, 0);
    assert_eq!(check_rule(&bad), Err(RuleFailure::Refuted(Stage::Error)));
    let mut bad = counted_read();
    bad.exhausted.attempts = v(1, 1);
    assert_eq!(
        check_rule(&bad),
        Err(RuleFailure::Refuted(Stage::Exhausted))
    );
    let mut bad = counted_read();
    bad.exhausted.successful_reads = PrefixExpr::Empty;
    assert_eq!(
        check_rule(&bad),
        Err(RuleFailure::WrongRelation(Stage::Exhausted))
    );
}

#[test]
fn missing_duplicate_or_unsupported_conditions_are_rejected() {
    let mut missing = counted_read();
    missing.reads.pop();
    assert_eq!(
        check_rule(&missing),
        Err(RuleFailure::WrongRelation(Stage::Responses))
    );
    let mut duplicate = counted_read();
    duplicate.reads[2] = duplicate.reads[0];
    assert_eq!(
        check_rule(&duplicate),
        Err(RuleFailure::WrongRelation(Stage::Responses))
    );
    let mut malformed = counted_read();
    malformed.reads[0].after.cap = v(99, 0);
    assert_eq!(
        check_rule(&malformed),
        Err(RuleFailure::Unknown(Stage::Data))
    );
    let mut too_large = counted_read();
    too_large.reads.resize(1000, too_large.reads[0]);
    assert_eq!(
        check_rule(&too_large),
        Err(RuleFailure::WrongRelation(Stage::Responses))
    );
}

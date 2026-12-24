use rable_logic::file_validator_rule::{
    Failure as E, PrefixRelation, Primary, ProbeResponse, Reason, bounded_validator, check_rule,
};

#[test]
fn full_probe_and_main_partial_count_rule_replay() {
    check_rule(&bounded_validator()).unwrap();
}

#[test]
fn probe_must_use_exact_positive_request_and_disjoint_empty_owner() {
    for mutation in 0..5 {
        let mut rule = bounded_validator();
        match mutation {
            0 => rule.probe.requested = 0,
            1 => rule.probe.requested = 2,
            2 => rule.probe.capacity = 2,
            3 => rule.probe.initialized = 1,
            _ => rule.probe.distinct_probe = false,
        }
        assert_eq!(check_rule(&rule), Err(E::ProbeShape));
    }
    let mut rule = bounded_validator();
    rule.probe.after_full_header_only = false;
    assert_eq!(check_rule(&rule), Err(E::ProbeShape));
}

#[test]
fn probe_status_count_frame_and_trace_are_exact() {
    for mutation in 0..6 {
        let mut rule = bounded_validator();
        let data = rule
            .probe
            .responses
            .iter_mut()
            .find(|e| e.response == ProbeResponse::Data)
            .unwrap();
        match mutation {
            0 => data.actual = 0,
            1 => data.status = 1,
            2 => data.main = PrefixRelation::AppendFreshProbeByte,
            3 => data.probe = PrefixRelation::Preserved,
            4 => data.acknowledged_probe = PrefixRelation::Preserved,
            _ => {
                data.primary = Primary::StrictMainUtf8 {
                    valid: 0,
                    invalid: 1,
                }
            }
        }
        assert_eq!(
            check_rule(&rule),
            Err(E::ProbeRelation(ProbeResponse::Data))
        );
    }
    let mut rule = bounded_validator();
    let error = rule
        .probe
        .responses
        .iter_mut()
        .find(|e| e.response == ProbeResponse::Error)
        .unwrap();
    error.cursor_known = true;
    assert_eq!(
        check_rule(&rule),
        Err(E::ProbeRelation(ProbeResponse::Error))
    );
}

#[test]
fn both_eof_and_error_must_have_exact_distinct_classification() {
    let mut rule = bounded_validator();
    rule.probe.responses.pop();
    assert_eq!(check_rule(&rule), Err(E::ProbeResponses));
    let mut rule = bounded_validator();
    let eof = rule
        .exits
        .iter_mut()
        .find(|e| e.reason == Reason::MainEof)
        .unwrap();
    eof.primary = Primary::Fixed(0);
    assert_eq!(check_rule(&rule), Err(E::ExitRelation(Reason::MainEof)));
    let mut rule = bounded_validator();
    let error = rule
        .exits
        .iter_mut()
        .find(|e| e.reason == Reason::MainError)
        .unwrap();
    error.primary = Primary::StrictMainUtf8 {
        valid: 0,
        invalid: 1,
    };
    assert_eq!(check_rule(&rule), Err(E::ExitRelation(Reason::MainError)));
}

#[test]
fn cleanup_edges_and_close_error_projection_cannot_be_omitted() {
    let mut rule = bounded_validator();
    rule.exits.pop();
    assert_eq!(check_rule(&rule), Err(E::ExitCoverage));
    let mut rule = bounded_validator();
    let denied = rule
        .exits
        .iter_mut()
        .find(|e| e.reason == Reason::OpenDenied)
        .unwrap();
    denied.close_attempts = 1;
    assert_eq!(check_rule(&rule), Err(E::ExitRelation(Reason::OpenDenied)));
    let mut rule = bounded_validator();
    let denied = rule
        .exits
        .iter_mut()
        .find(|e| e.reason == Reason::ProbeReserveDenied)
        .unwrap();
    denied.dropped[2] = 0;
    assert_eq!(
        check_rule(&rule),
        Err(E::ExitRelation(Reason::ProbeReserveDenied))
    );
    let mut rule = bounded_validator();
    let ok = rule
        .exits
        .iter_mut()
        .find(|e| e.reason == Reason::ProbeEof)
        .unwrap();
    ok.close_attempts = 2;
    assert_eq!(check_rule(&rule), Err(E::ExitRelation(Reason::ProbeEof)));
    let mut rule = bounded_validator();
    rule.close.failure_code = 2;
    assert_eq!(check_rule(&rule), Err(E::Close));
    let mut rule = bounded_validator();
    rule.close.consumes_on_error = false;
    assert_eq!(check_rule(&rule), Err(E::Close));
}

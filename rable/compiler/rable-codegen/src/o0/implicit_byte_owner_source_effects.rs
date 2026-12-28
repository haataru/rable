//! Source-only full reply-history catalog for the future distinct decoded
//! implicit byte-owner effect observer. No machine/model execution here;
//! does not convert the threshold-only gate into complete effect evidence.
use super::implicit_byte_owner_threshold::Case;
use rable_logic::{ProofReadOutcome, ProofValue, ProofWriteObservation};
use rable_semantics::byte_buffer_cfg::ReadOutcome;
use rable_semantics::byte_buffer_cfg::implicit_trace::{
    AllocationChoice as A, Completion, Effect, Need, Replies, enumerate, replay,
};
use rable_semantics::byte_vec::{OwnerKind, Value};
#[test]
fn exact_original_fixed_source_owner_chronology_and_complete_reply_catalog() {
    let mut total = 0;
    let mut denied = 0;
    let mut retags = 0;
    let mut releases = 0;
    for case in Case::ALL {
        let proof = case.proof().unwrap();
        let histories = enumerate(proof.function()).unwrap();
        let mut complete = 0;
        let mut missing = 0;
        let mut max_responses = 0;
        for h in &histories {
            assert_eq!(h, &replay(proof.function(), h.replies.clone()).unwrap());
            max_responses = max_responses.max(h.replies.allocations.len());
            match &h.completion {
                Completion::Returned(obs) => {
                    complete += 1;
                    assert!(h.events.last().unwrap().after.live_owners.is_empty());
                    let ret = match obs.return_value {
                        Value::Unit => ProofValue::Unit,
                        Value::U8(v) => ProofValue::U8(v),
                        Value::U64(v) => ProofValue::U64(v),
                        Value::Bool(v) => ProofValue::Bool(v),
                    };
                    let read = obs.read.map(|v| match v {
                        ReadOutcome::Byte(v) => ProofReadOutcome::Byte(v),
                        ReadOutcome::Eof => ProofReadOutcome::Eof,
                        ReadOutcome::Error => ProofReadOutcome::Error,
                    });
                    let write = obs.write.map(|v| ProofWriteObservation {
                        byte: v.byte,
                        success: v.success,
                    });
                    let expected = proof
                        .observed_normal_observations()
                        .iter()
                        .any(|o| o.return_value == ret && o.read == read && o.write == write);
                    assert!(expected);
                }
                Completion::Missing { state, need, .. } => {
                    missing += 1;
                    if let Need::Allocation { requested } = need {
                        assert!((1..=64).contains(requested));
                    }
                    if let Some(previous) = h.events.last() {
                        assert_eq!(state, &previous.after);
                    }
                }
            }
            for pair in h.events.windows(2) {
                assert_eq!(pair[0].after, pair[1].before);
            }
            for e in &h.events {
                if matches!(
                    e.effect,
                    Effect::Allocation {
                        response: A::Denied,
                        ..
                    }
                ) {
                    assert_eq!(e.before.live_owners, e.after.live_owners);
                    denied += 1;
                }
                for old in &e.before.live_owners {
                    match e
                        .after
                        .live_owners
                        .iter()
                        .find(|o| o.logical == old.logical)
                    {
                        None => releases += 1,
                        Some(new) if old.kind != new.kind => {
                            assert_eq!(old.capacity, new.capacity);
                            assert_eq!(old.initial, new.initial);
                            assert_eq!(old.local, new.local);
                            assert!(matches!(
                                (old.kind, new.kind),
                                (OwnerKind::Bytes, OwnerKind::Text)
                                    | (OwnerKind::Text, OwnerKind::Bytes)
                            ));
                            retags += 1;
                        }
                        Some(new) => {
                            assert_eq!(old.local, new.local);
                            assert!(new.initial.starts_with(&old.initial));
                            assert!(new.capacity >= old.capacity);
                        }
                    }
                }
            }
        }
        assert_eq!(complete, proof.normal_paths());
        assert!(max_responses <= 4);
        if case == Case::FourOwners {
            assert_eq!((complete, missing, max_responses), (16, 15, 4));
        }
        if case == Case::IoWithEmptyOwner {
            assert_eq!((complete, missing, max_responses), (514, 257, 0));
        }
        eprintln!(
            "implicit source-only {case:?}: {complete} complete, {missing} missing exact responses, max {max_responses} allocation choices"
        );
        total += histories.len();
    }
    assert!(total > 800);
    assert!(denied > 0 && retags > 0 && releases > 0);
}
#[test]
fn reject_tail_responses_and_missing_source_state_is_exact() {
    let p = Case::Closed.proof().unwrap();
    let h = replay(p.function(), Replies::default()).unwrap();
    let Completion::Missing {
        need: Need::Allocation { requested },
        state,
        ..
    } = h.completion
    else {
        panic!("first reserve prefix")
    };
    assert_eq!(requested, 16);
    assert_eq!(state.live_owners.len(), 1);
    assert_eq!(state.live_owners[0].capacity, 0);
    assert!(state.live_owners[0].initial.is_empty());
    assert!(
        replay(
            p.function(),
            Replies {
                allocations: vec![A::Available, A::Denied],
                read: None,
                write: None
            }
        )
        .is_err()
    );
    assert!(
        replay(
            p.function(),
            Replies {
                allocations: vec![A::Available; 5],
                read: None,
                write: None
            }
        )
        .is_err()
    );
}

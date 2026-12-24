use rable_semantics::{ElfObservation, Outcome, Value, compare_linux_exit, compare_model_return};

#[test]
fn matching_wait_status_is_not_a_full_word_match() {
    let obs = ElfObservation {
        exit: 42,
        exit_arg: 298,
        instructions: 9,
    };
    assert!(compare_model_return(&Outcome::Returned(Value::I64(298)), &obs).is_ok());
    let wrong = Outcome::Returned(Value::I64(42));
    assert!(compare_linux_exit(&wrong, obs.exit.into()).is_ok());
    assert!(compare_model_return(&wrong, &obs).is_err());
}

#[test]
fn full_exit_arg_distinguishes_sign_extended_from_truncated_narrow_result() {
    let signed = [
        Outcome::Returned(Value::I8(-1)),
        Outcome::Returned(Value::I16(-1)),
        Outcome::Returned(Value::I32(-1)),
    ];
    for value in signed {
        let correct = ElfObservation {
            exit: 255,
            exit_arg: u64::MAX,
            instructions: 0,
        };
        let incorrect = ElfObservation {
            exit: 255,
            exit_arg: 255,
            instructions: 0,
        };
        assert!(compare_model_return(&value, &correct).is_ok());
        assert!(compare_model_return(&value, &incorrect).is_err());
        assert!(compare_linux_exit(&value, 255).is_ok());
    }
    for value in [
        Outcome::Returned(Value::U8(255)),
        Outcome::Returned(Value::U16(255)),
        Outcome::Returned(Value::U32(255)),
    ] {
        assert!(
            compare_model_return(
                &value,
                &ElfObservation {
                    exit: 255,
                    exit_arg: 255,
                    instructions: 0
                }
            )
            .is_ok()
        );
        assert!(
            compare_model_return(
                &value,
                &ElfObservation {
                    exit: 255,
                    exit_arg: u64::MAX,
                    instructions: 0
                }
            )
            .is_err()
        );
    }
}

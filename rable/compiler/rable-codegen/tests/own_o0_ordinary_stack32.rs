#![cfg(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
use rable_codegen::{
    OwnO0Error, OwnO0PublishError, OwnO0Route, compile_experimental_own_o0,
    publish_experimental_own_o0,
};
use rable_logic::VerifiedProgram;
use rable_semantics::{
    O0CallEvent, Value, execute_closed_o0_stack32_calls, execute_closed_o0_wide_calls,
};
use std::{fs, os::unix::fs::PermissionsExt};

fn proof(source: &str) -> VerifiedProgram {
    let mir = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&mir);
    report
        .verified
        .unwrap_or_else(|| panic!("{source}: {:?}", report.findings))
}

fn nested_source(arity: usize) -> (String, Vec<u64>) {
    // All eight integer widths and Bool; in particular 7th and final stack
    // arguments are signed canonical words, not just low-width bit patterns.
    let pattern = [
        ("u8", "255", 255u64),
        ("i16", "-12345", (-12345i64) as u64),
        ("u32", "4294967295", u32::MAX as u64),
        ("bool", "true", 1),
        ("i64", "-9223372036854775808", i64::MIN as u64),
        ("u64", "18446744073709551615", u64::MAX),
        ("i8", "-128", (-128i64) as u64),
        ("u16", "65535", 65535),
        ("i32", "-2147483648", i32::MIN as i64 as u64),
    ];
    let mut formals = vec![];
    let mut names = vec![];
    let mut args = vec![];
    let mut words = vec![];
    for i in 0..arity {
        let (ty, literal, word) = if i + 1 == arity {
            ("i16", "-32768", (-32768i64) as u64)
        } else {
            pattern[i % pattern.len()]
        };
        formals.push(format!("a{i}:{ty}"));
        names.push(format!("a{i}"));
        args.push(literal);
        words.push(word);
    }
    let params = formals.join(",");
    let forwarded = names.join(",");
    let last = names.last().unwrap();
    let actuals = args.join(",");
    let source = format!(
        "#[verified] #[total] fn leaf({params})->i16 ensures{{result=={last}}}{{return {last};}}
         #[verified] #[total] fn main()->i16 ensures{{result==-32768}}{{return relay({actuals});}}
         #[verified] #[total] fn relay({params})->i16 ensures{{result=={last}}}{{return leaf({forwarded});}}"
    );
    (source, words)
}

#[test]
fn explicit_ordinary_main_stack32_nested_mixed_words_and_full_return() {
    for n in [7, 8, 32] {
        let (source, words) = nested_source(n);
        let p = proof(&source);
        let artifact = compile_experimental_own_o0(&p, OwnO0Route::WideDirectStack32).unwrap();
        assert_eq!(artifact.route(), OwnO0Route::WideDirectStack32);
        assert_eq!(artifact.full_return_word(), (-32768i64) as u64);
        assert_eq!(artifact.modeled_exit_status(), 0);
        let (value, reference) = execute_closed_o0_stack32_calls(p.program(), 100_000).unwrap();
        assert_eq!(value, Value::I16(-32768));
        let machine = artifact.direct_observation().unwrap();
        assert_eq!(machine.events, reference);
        assert_eq!(machine.max_depth, 3);
        // Original main is source ID 1, not first declaration or synthetic
        // selected-object entry. Both nested argument packets stay ordered.
        let entered = machine
            .events
            .iter()
            .filter_map(|event| match event {
                O0CallEvent::Enter { function, args, .. } => Some((*function, args.as_slice())),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(
            entered,
            vec![(1, &[][..]), (2, words.as_slice()), (0, words.as_slice())]
        );
        assert!(execute_closed_o0_wide_calls(p.program(), 100_000).is_err());
        assert!(matches!(
            compile_experimental_own_o0(&p, OwnO0Route::WideDirect),
            Err(OwnO0Error::RouteRejected(_))
        ));
        assert!(matches!(
            artifact.check_binding(&p, OwnO0Route::WideDirect),
            Err(OwnO0Error::BindingRejected(_))
        ));
    }
}

#[test]
fn stack32_publication_rebinds_exact_original_token_route_and_bytes() {
    let (source, _) = nested_source(8);
    let p = proof(&source);
    let duplicate = proof(&source);
    let artifact = compile_experimental_own_o0(&p, OwnO0Route::WideDirectStack32).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("stack32");
    assert!(matches!(
        publish_experimental_own_o0(
            &artifact,
            &duplicate,
            OwnO0Route::WideDirectStack32,
            &output
        ),
        Err(OwnO0PublishError::BindingRejected(_))
    ));
    assert!(matches!(
        publish_experimental_own_o0(&artifact, &p, OwnO0Route::WideDirect, &output),
        Err(OwnO0PublishError::BindingRejected(_))
    ));
    assert!(!output.exists());
    publish_experimental_own_o0(&artifact, &p, OwnO0Route::WideDirectStack32, &output).unwrap();
    assert_eq!(fs::read(&output).unwrap(), artifact.bytes());
    assert_eq!(
        fs::metadata(&output).unwrap().permissions().mode() & 0o7777,
        0o400
    );
    assert!(matches!(
        publish_experimental_own_o0(&artifact, &p, OwnO0Route::WideDirectStack32, &output),
        Err(OwnO0PublishError::OutputRejected(_))
    ));
    assert_eq!(fs::read(&output).unwrap(), artifact.bytes());
    assert_eq!(
        fs::metadata(&output).unwrap().permissions().mode() & 0o7777,
        0o400
    );
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
}

#[test]
fn whole_original_graph_arity_bound_and_existing_register6_route_remain_strict() {
    let (source, _) = nested_source(33);
    // The established MIR ABI rejects 33 original call words before
    // issuing a proof token. Do not expect this unsupported source to
    // reach the new backend or bypass the original admission policy.
    let syntax = rable_syntax::parse(&source).unwrap();
    let diagnostics = rable_mir::lower(&syntax).unwrap_err();
    for callee in ["relay", "leaf"] {
        let expected = format!("callee '{callee}' exceeds 32 flattened ABI words");
        assert!(diagnostics.iter().any(|d| d.message.contains(&expected)));
    }
    let (source, _) = nested_source(7);
    let disconnected =
        proof(&(source + " #[verified] #[total] fn unused()->u64 ensures{result==0}{return 0;}"));
    assert!(matches!(
        compile_experimental_own_o0(&disconnected, OwnO0Route::WideDirectStack32),
        Err(OwnO0Error::RouteRejected(_))
    ));
    let (source, _) = nested_source(6);
    let p = proof(&source);
    let old = compile_experimental_own_o0(&p, OwnO0Route::WideDirect).unwrap();
    let stack = compile_experimental_own_o0(&p, OwnO0Route::WideDirectStack32).unwrap();
    assert_eq!(old.full_return_word(), stack.full_return_word());
    assert_eq!(old.direct_observation(), stack.direct_observation());
    assert_eq!(old.bytes(), stack.bytes());
    assert!(
        old.check_binding(&p, OwnO0Route::WideDirectStack32)
            .is_err()
    );
    assert!(stack.check_binding(&p, OwnO0Route::WideDirect).is_err());
}

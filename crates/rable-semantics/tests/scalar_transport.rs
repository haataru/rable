use rable_mir::{Program, Terminator, Ty};
use rable_semantics::{ScalarObservation, execute_scalar_entry};

fn source(source: &str) -> Program {
    let ast = rable_syntax::parse(source).expect("fixture syntax");
    rable_mir::lower(&ast).expect("fixture MIR")
}
fn passed(word: u64) -> ScalarObservation {
    ScalarObservation {
        status: 0,
        value: word,
    }
}
const INVALID: ScalarObservation = ScalarObservation {
    status: 1,
    value: 0,
};
fn check(p: &Program, name: &str, words: &[u64], expected: ScalarObservation) {
    assert_eq!(
        execute_scalar_entry(p, name, words, 1000).unwrap(),
        expected,
        "{name} {words:?}"
    );
}
fn identity(ty: &str) -> Program {
    source(&format!(
        "#[verified] #[total] fn selected(x:{ty})->{ty} requires{{true}} ensures{{result==old(x)}} {{return x;}}"
    ))
}

#[test]
fn every_canonical_eight_bit_word_and_noncanonical_upper_bits() {
    let signed = identity("i8");
    let unsigned = identity("u8");
    for n in i8::MIN..=i8::MAX {
        let bits = n as i64 as u64;
        check(&signed, "selected", &[bits], passed(bits));
        check(&signed, "selected", &[bits ^ (1 << 8)], INVALID);
        check(&signed, "selected", &[bits ^ (1 << 63)], INVALID);
    }
    for n in u8::MIN..=u8::MAX {
        let bits = u64::from(n);
        check(&unsigned, "selected", &[bits], passed(bits));
        check(&unsigned, "selected", &[bits | (1 << 8)], INVALID);
        check(&unsigned, "selected", &[bits | (1 << 63)], INVALID);
    }
}

#[test]
fn all_fixed_widths_extrema_and_canonical_sign_or_zero_extension() {
    for (ty, words, first_unused_bit) in [
        (
            "i16",
            vec![
                i16::MIN as u64,
                -301i16 as u64,
                -1i16 as u64,
                0,
                1,
                i16::MAX as u64,
            ],
            16,
        ),
        (
            "i32",
            vec![
                i32::MIN as u64,
                -301i32 as u64,
                -1i32 as u64,
                0,
                1,
                i32::MAX as u64,
            ],
            32,
        ),
        ("u16", vec![0, 1, 255, 256, u16::MAX as u64], 16),
        ("u32", vec![0, 1, 65535, 65536, u32::MAX as u64], 32),
    ] {
        let p = identity(ty);
        for bits in words {
            check(&p, "selected", &[bits], passed(bits));
            check(
                &p,
                "selected",
                &[bits ^ (1u64 << first_unused_bit)],
                INVALID,
            );
            check(&p, "selected", &[bits ^ (1u64 << 63)], INVALID);
        }
    }
    // A negative signed value encoded as a narrow *unsigned* word does not
    // have the canonical full-width signed transport.
    check(&identity("i8"), "selected", &[255], INVALID);
    check(&identity("i16"), "selected", &[65535], INVALID);
    check(&identity("i32"), "selected", &[4294967295], INVALID);

    // Every bit pattern is a valid full-width input for i64 and u64, merely
    // interpreted in the selected source type. Sample both signs and bytes.
    for ty in ["i64", "u64"] {
        let p = identity(ty);
        for bits in [
            0,
            1,
            255,
            256,
            i64::MAX as u64,
            i64::MIN as u64,
            u64::MAX,
            0x123456789abcdef0,
        ] {
            check(&p, "selected", &[bits], passed(bits));
        }
    }
}

#[test]
fn bool_and_unit_and_zero_argument_transport() {
    let p = identity("bool");
    for word in [0, 1] {
        check(&p, "selected", &[word], passed(word));
    }
    for word in [2, 255, 1 << 63, u64::MAX] {
        check(&p, "selected", &[word], INVALID);
    }
    let p = source(
        "#[verified] #[total] fn procedure(x:i16) {} #[verified] #[total] fn noargs()->i64 {return -301;}",
    );
    check(&p, "procedure", &[-301i16 as u64], passed(0));
    check(&p, "procedure", &[65535], INVALID);
    check(&p, "noargs", &[], passed(-301i64 as u64));
}

#[test]
fn eight_words_are_in_declared_order_and_all_are_validated_even_if_unused() {
    let p = source(
        r#"
#[verified] #[total] fn selected(a:i8,b:i16,c:i32,d:u8,e:u16,f:u32,g:bool,h:u64)->u64
    ensures{result==old(h)}
{return h;}
"#,
    );
    let valid = [
        i8::MIN as u64,
        i16::MIN as u64,
        i32::MIN as u64,
        255,
        65535,
        u32::MAX as u64,
        1,
        u64::MAX,
    ];
    check(&p, "selected", &valid, passed(u64::MAX));
    let invalid = [128, 32768, 2147483648, 256, 65536, 4294967296, 2];
    for (i, bad) in invalid.into_iter().enumerate() {
        let mut words = valid;
        words[i] = bad;
        check(&p, "selected", &words, INVALID);
    }
    // Parameter vector ordering, not local-table storage ordering,
    // determines the mathematical transport signature.
    let mut reordered = source(
        "#[verified] #[total] fn ordered(a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64,h:u64)->u64 {return h;}",
    );
    let words = [11, 22, 33, 44, 55, 66, 77, 88];
    check(&reordered, "ordered", &words, passed(88));
    reordered.functions[0].params.swap(0, 7);
    check(&reordered, "ordered", &words, passed(11));
    assert!(
        execute_scalar_entry(&p, "selected", &valid[..7], 1000)
            .unwrap_err()
            .contains("arity mismatch")
    );
    let mut nine = valid.to_vec();
    nine.push(0);
    assert!(
        execute_scalar_entry(&p, "selected", &nine, 1000)
            .unwrap_err()
            .contains("arity mismatch")
    );
}

#[test]
fn invalid_transport_never_executes_body_and_later_invalid_word_is_checked() {
    // The following deliberately unadmitted reference-only MIR fixture
    // traps if its body is executed. It is not emitted as a verified object.
    // It lets the independent model witness that invalid transport bypasses
    // the body, even if the remaining fuel is zero.
    let mut p =
        source("#[verified] #[total] fn selected(first:u64, last:bool)->u64{return first;}");
    p.functions[0].blocks[0].terminator = Terminator::Unreachable;
    assert_eq!(
        execute_scalar_entry(&p, "selected", &[99, 2], 0).unwrap(),
        INVALID
    );
    assert_eq!(
        execute_scalar_entry(&p, "selected", &[99, 2], 1000).unwrap(),
        INVALID
    );
    assert!(
        execute_scalar_entry(&p, "selected", &[99, 1], 1000)
            .unwrap_err()
            .contains("trapped")
    );
    assert!(
        execute_scalar_entry(&p, "selected", &[99, 1], 0)
            .unwrap_err()
            .contains("step limit")
    );
}

#[test]
fn policy_errors_have_no_scalar_observation() {
    let mut p = identity("u64");
    assert!(execute_scalar_entry(&p, "missing", &[0], 1000).is_err());
    p.functions[0].verified = false;
    assert!(
        execute_scalar_entry(&p, "selected", &[0], 1000)
            .unwrap_err()
            .contains("#[verified]")
    );
    p.functions[0].verified = true;
    p.functions[0].total = false;
    assert!(
        execute_scalar_entry(&p, "selected", &[0], 1000)
            .unwrap_err()
            .contains("#[total]")
    );
    p.functions[0].total = true;
    p.functions[0].locals[0].mutable = true;
    assert!(
        execute_scalar_entry(&p, "selected", &[0], 1000)
            .unwrap_err()
            .contains("immutable")
    );
    p.functions[0].locals[0].mutable = false;
    p.functions[0].params.push(0);
    assert!(
        execute_scalar_entry(&p, "selected", &[0, 0], 1000)
            .unwrap_err()
            .contains("duplicate")
    );
    p.functions[0].params.pop();
    p.functions[0].params[0] = usize::MAX;
    assert!(
        execute_scalar_entry(&p, "selected", &[0], 1000)
            .unwrap_err()
            .contains("out of range")
    );
    p.functions[0].params[0] = 0;
    p.functions[0].ret = Ty::Array(Box::new(Ty::U64), 2);
    assert!(
        execute_scalar_entry(&p, "selected", &[0], 1000)
            .unwrap_err()
            .contains("result type")
    );
    p.functions[0].ret = Ty::U64;
    p.functions[0].locals[0].ty = Ty::Unit;
    assert!(
        execute_scalar_entry(&p, "selected", &[0], 1000)
            .unwrap_err()
            .contains("parameter must be scalar")
    );
    p.functions[0].locals[0].ty = Ty::U64;
    p.functions[0].name = "__rable_module_3_lib_8_selected".into();
    assert!(
        execute_scalar_entry(&p, &p.functions[0].name, &[0], 1000)
            .unwrap_err()
            .contains("source identifier")
    );

    let conditional =
        source("#[verified] #[total] fn selected(x:u64)->u64 requires{x>=0} {return x;}");
    assert!(
        execute_scalar_entry(&conditional, "selected", &[0], 1000)
            .unwrap_err()
            .contains("literal-true")
    );
    let too_many = source(
        "#[verified] #[total] fn many(a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64,h:u64,i:u64)->u64{return i;}",
    );
    assert!(
        execute_scalar_entry(&too_many, "many", &[0; 9], 1000)
            .unwrap_err()
            .contains("at most 8")
    );
}

#[test]
fn signed_input_word_is_interpreted_as_signed_not_merely_echoed() {
    let p = source(
        r#"
#[verified] #[total] fn negative(x:i8)->bool ensures{result==(x<0)} {return x<0;}
#[verified] #[total] fn widen(x:i16)->i64 ensures{result==cast::<i64>(x)} {return cast::<i64>(x);}
"#,
    );
    check(&p, "negative", &[i8::MIN as u64], passed(1));
    check(&p, "negative", &[i8::MAX as u64], passed(0));
    check(&p, "negative", &[0xff], INVALID);
    check(
        &p,
        "widen",
        &[i16::MIN as u64],
        passed(i16::MIN as i64 as u64),
    );
    check(
        &p,
        "widen",
        &[i16::MAX as u64],
        passed(i16::MAX as i64 as u64),
    );
}

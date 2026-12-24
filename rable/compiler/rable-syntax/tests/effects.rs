use rable_syntax::{Effect, parse};

#[test]
fn effect_declarations_are_explicit_and_unambiguous() {
    let p = parse("fn main() -> u64 effects [Alloc, Io] ensures { result == 0 } { return 0; }")
        .unwrap();
    assert_eq!(p.functions[0].effects, [Effect::Alloc, Effect::Io]);
    let empty = parse("fn f() effects [] {} fn g() {}").unwrap();
    assert!(empty.functions.iter().all(|f| f.effects.is_empty()));
    for input in [
        "fn f() effects [Alloc, Alloc] {}",
        "fn f() effects [Net] {}",
        "fn f() effects [] effects [] {}",
    ] {
        assert!(parse(input).is_err(), "{input}");
    }
}

#[test]
fn effects_is_contextual_and_preserves_existing_module_names() {
    let source = rable_syntax::parse_module("mod effects; fn effects() effects [] {}").unwrap();
    assert_eq!(source.modules[0].name, "effects");
    assert_eq!(source.program.functions[0].name, "effects");
}

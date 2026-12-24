use rable_mir::lower;
use rable_syntax::parse;

#[test]
fn effect_declarations_cannot_be_erased_to_pure_mir() {
    assert!(lower(&parse("fn main() -> u64 effects [] { return 0; }").unwrap()).is_ok());
    for input in [
        "fn main() -> u64 effects [Io] { return 0; }",
        "fn unused<T>(x:T) effects [Alloc] {} fn main() -> u64 { return 0; }",
        "fn main() -> u64 { return 0; } fn unreachable() effects [Io] {}",
    ] {
        let err = lower(&parse(input).unwrap()).unwrap_err();
        assert!(
            err[0].message.contains("nonempty effects"),
            "{input}: {err:?}"
        );
    }
}

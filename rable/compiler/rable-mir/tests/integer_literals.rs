use rable_mir::{Statement, lower};
use rable_syntax::parse;

fn lower_source(source: &str) -> rable_mir::Program {
    lower(&parse(source).unwrap()).unwrap()
}

#[test]
fn explicit_radices_preserve_the_same_typed_mir_and_checks_as_decimal() {
    let radix = "fn main()->u64{let a:u64=0xf000_0000_0000_0000;let b:u64=0b1010_0101;let c:u64=0o12;return a|(b+c);}";
    let decimal =
        "fn main()->u64{let a:u64=17293822569102704640;let b:u64=165;let c:u64=10;return a|(b+c);}";
    let mut radix = lower_source(radix);
    let mut decimal = lower_source(decimal);
    for p in [&mut radix, &mut decimal] {
        for f in &mut p.functions {
            for b in &mut f.blocks {
                for s in &mut b.statements {
                    if let Statement::Check { span, .. } = s {
                        *span = Default::default();
                    }
                }
            }
        }
    }
    assert_eq!(radix, decimal);
}

#[test]
fn radix_does_not_change_contextual_range_or_implicit_conversion() {
    for source in [
        "fn main()->u8{return 0x100;}",
        "fn main()->i8{return 0xff;}",
        "fn main()->i64{return 0xffff_ffff_ffff_ffff;}",
    ] {
        let errors = lower(&parse(source).unwrap()).unwrap_err();
        assert!(
            errors
                .iter()
                .any(|e| e.message.contains("cannot be represented")),
            "{errors:?}"
        );
    }
    lower_source("fn main()->i64{return -0x8000_0000_0000_0000;}");
}

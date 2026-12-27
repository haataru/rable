//! Verify the actual reusable slice cursor module and compare its independent
//! typed interpreter with Rust's ordinary slice indexing. No native launch.
use rable_logic::{Verdict, verify};
use rable_mir::{
    Program, RawModuleUnit, Ty, decode_program, encode_program, lower, resolve_project_modules,
};
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::parse_project_module;

const CURSOR: &str = include_str!("../../../library/slice_cursor.rb");
const OUTCOME: &str = include_str!("../../../library/outcome.rb");
const EXAMPLE: &str = include_str!("../../../library/slice_cursor_example.rb");
const HEADER: &str = "mod outcome; mod slice_cursor; use crate::outcome::Option; use crate::slice_cursor::SliceItem; use crate::slice_cursor::next;";
fn program(root: &str, cursor: &str) -> Program {
    let units = vec![
        RawModuleUnit {
            path: vec![],
            offset: 0,
            file: parse_project_module(root).unwrap(),
        },
        RawModuleUnit {
            path: vec!["outcome".into()],
            offset: 100_000,
            file: parse_project_module(OUTCOME).unwrap(),
        },
        RawModuleUnit {
            path: vec!["slice_cursor".into()],
            offset: 200_000,
            file: parse_project_module(cursor).unwrap(),
        },
    ];
    lower(&resolve_project_modules(units).expect("ordinary library modules")).expect("cursor MIR")
}
fn wrappers(types: &[&str]) -> String {
    let mut root = HEADER.to_owned();
    for ty in types {
        use std::fmt::Write as _;
        writeln!(&mut root,
            "#[verified] #[total] fn probe_{ty}(view:&[{ty}],pos:u64)->Option<SliceItem<{ty}>>{{return next::<{ty}>(view,pos);}}"
        ).unwrap();
    }
    root
}
fn fixture_values() -> Vec<(&'static str, Vec<Value>)> {
    use Value::*;
    vec![
        ("i8", vec![I8(i8::MIN), I8(-1), I8(0), I8(i8::MAX)]),
        ("i16", vec![I16(i16::MIN), I16(-1), I16(0), I16(i16::MAX)]),
        ("i32", vec![I32(i32::MIN), I32(-1), I32(0), I32(i32::MAX)]),
        ("i64", vec![I64(i64::MIN), I64(-1), I64(0), I64(i64::MAX)]),
        ("u8", vec![U8(0), U8(1), U8(128), U8(u8::MAX)]),
        ("u16", vec![U16(0), U16(1), U16(32768), U16(u16::MAX)]),
        ("u32", vec![U32(0), U32(1), U32(1 << 31), U32(u32::MAX)]),
        ("u64", vec![U64(0), U64(1), U64(1 << 63), U64(u64::MAX)]),
        (
            "bool",
            vec![Bool(false), Bool(true), Bool(true), Bool(false)],
        ),
    ]
}
fn expected(ret: &Ty, input: &[Value], pos: u64) -> Value {
    let Ty::Sum { name, variants } = ret else {
        panic!("expected Option result")
    };
    if let Some(value) = usize::try_from(pos).ok().and_then(|i| input.get(i)) {
        let (_, payload) = variants.iter().find(|(n, _)| n == "Some").expect("Some");
        let [Ty::Record { name: record, .. }] = payload.as_slice() else {
            panic!("expected SliceItem payload")
        };
        Value::Sum {
            name: name.clone(),
            variant: "Some".into(),
            fields: vec![Value::Record {
                name: record.clone(),
                fields: vec![value.clone(), Value::U64(pos + 1)],
            }],
        }
    } else {
        Value::Sum {
            name: name.clone(),
            variant: "None".into(),
            fields: vec![],
        }
    }
}
#[test]
fn borrowed_cursor_all_scalar_extents_match_reference_and_proof() {
    let cases = fixture_values();
    let types = cases.iter().map(|(ty, _)| *ty).collect::<Vec<_>>();
    let original = program(&wrappers(&types), CURSOR);
    let replay = decode_program(&encode_program(&original).unwrap()).unwrap();
    assert_eq!(original, replay);
    let checked = verify(&replay);
    assert!(
        checked.verified.is_some(),
        "{:?}",
        checked
            .findings
            .iter()
            .filter(|f| f.verdict != Verdict::Proved)
            .collect::<Vec<_>>()
    );
    assert!(
        checked
            .findings
            .iter()
            .all(|f| f.verdict == Verdict::Proved)
    );
    let checked = checked.verified.as_ref().unwrap();
    assert_eq!(checked.program(), &replay);
    let mut count = 0;
    for (ty, pattern) in cases {
        let name = format!("probe_{ty}");
        let ret = &replay
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap()
            .ret;
        for len in 0..=64usize {
            let input = pattern
                .iter()
                .cycle()
                .take(len)
                .cloned()
                .collect::<Vec<_>>();
            // Every in-range offset, both just-past edges and u64::MAX.
            for pos in (0..=len as u64 + 1).chain([u64::MAX]) {
                let expected = expected(ret, &input, pos);
                assert_eq!(
                    execute(
                        checked.program(),
                        &name,
                        &[Value::SharedSlice(input.clone()), Value::U64(pos)],
                        5000
                    ),
                    Outcome::Returned(expected),
                    "{ty}, len={len}, pos={pos}"
                );
                count += 1;
            }
        }
    }
    assert_eq!(count, 9 * (65 * 32 + 65 * 3));
    let example = program(EXAMPLE, CURSOR);
    let proof = verify(&example);
    assert!(
        proof.verified.is_some(),
        "{:?}",
        proof
            .findings
            .iter()
            .filter(|f| f.verdict != Verdict::Proved)
            .collect::<Vec<_>>()
    );
    assert_eq!(
        execute(
            proof.verified.as_ref().unwrap().program(),
            "main",
            &[],
            20_000
        ),
        Outcome::Returned(Value::U64(42))
    );
}
#[test]
fn cursor_false_exhaustion_value_or_progress_claims_refute() {
    let root = wrappers(&["i16"]);
    for changed in [
        CURSOR.replace(
            "position < old(*view).len()",
            "position >= old(*view).len()",
        ),
        CURSOR.replace(
            ".value == old(*view)[position]",
            ".value != old(*view)[position]",
        ),
        CURSOR.replace(".next == position + 1", ".next == position"),
    ] {
        assert_ne!(changed, CURSOR);
        let p = program(&root, &changed);
        let checked = verify(&p);
        assert!(checked.verified.is_none());
        assert!(
            checked
                .findings
                .iter()
                .any(|f| f.verdict == Verdict::Refuted),
            "{:?}",
            checked.findings
        );
    }
}

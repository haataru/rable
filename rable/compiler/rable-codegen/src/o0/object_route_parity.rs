//! Transitional object route coverage against the established original ABI
//! and serialized metadata contract. The legacy backend is never invoked:
//! the old read-only ELF validator is a compatibility oracle only. Actual own
//! bytes are checked by the existing independent source/model object gates.
//! No publication, linker, generated host or public/default route change.
use super::{freestanding_object, scalar_wide_object};
use rable_logic::VerifiedProgram;
use rable_mir::Ty;
use rable_semantics::{ScalarObservation, execute_scalar_entry};
fn proof(source: &str) -> VerifiedProgram {
    let ast = rable_syntax::parse(source).unwrap();
    let program = rable_mir::lower(&ast).unwrap();
    let report = rable_logic::verify(&program);
    report
        .verified
        .unwrap_or_else(|| panic!("object route source proof: {:?}", report.findings))
}
#[test]
fn original_closed_export_metadata_and_full_selected_result_without_launch() {
    let p = proof(
        "#[verified] #[total] fn unused()->u64 ensures{result==42}{return 42;} #[verified] #[total] fn selected()->u64 ensures{result==298}{return 298;}",
    );
    let selected = rable_mir::freestanding_entry(p.program(), "selected").unwrap();
    assert!(std::ptr::eq(selected, &p.program().functions[1]));
    let c = freestanding_object::Candidate::build(&p, "selected").unwrap();
    crate::freestanding::validate(c.bytes()).unwrap();
    assert!(crate::freestanding::validate_scalar(c.bytes()).is_err());
    assert_eq!(c.observe(&p, "selected").unwrap().exit_arg, 298);
    assert!(c.check_binding(&p, "unused").is_err());
    let direct = proof(
        "#[verified] #[total] fn leaf(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn selected()->u64 ensures{result==298}{return leaf(298);}",
    );
    let c = freestanding_object::DirectCandidate::build(&direct, "selected").unwrap();
    crate::freestanding::validate(c.bytes()).unwrap();
    assert!(crate::freestanding::validate_scalar(c.bytes()).is_err());
    let observed = c.observe(&direct, "selected").unwrap();
    assert_eq!(observed.elf.exit_arg, 298);
    assert_eq!(observed.max_depth, 2);
    assert!(freestanding_object::Candidate::build(&direct, "selected").is_err());
}
#[test]
fn original_checked_export_metadata_and_raw_stack_order_without_launch() {
    let p = proof(
        "#[verified] #[total] fn unused()->u64 ensures{result==42}{return 42;} #[verified] #[total] fn selected(a:bool,b:i8,c:u8,d:i16,e:u16,f:u32,g:i32,h:u64)->u64 ensures{result==h}{return h;}",
    );
    let selected = rable_mir::freestanding_scalar_entry(p.program(), "selected").unwrap();
    assert!(std::ptr::eq(selected, &p.program().functions[1]));
    assert_eq!(selected.params.len(), 8);
    let c = scalar_wide_object::Candidate::build(&p, "selected").unwrap();
    crate::freestanding::validate_scalar(c.bytes()).unwrap();
    assert!(crate::freestanding::validate(c.bytes()).is_err());
    let valid = [
        1,
        (-128i64) as u64,
        255,
        (-32768i64) as u64,
        65535,
        u32::MAX as u64,
        (i32::MIN as i64) as u64,
        u64::MAX,
    ];
    let mut cases = vec![(
        valid,
        ScalarObservation {
            status: 0,
            value: u64::MAX,
        },
    )];
    for (pos, bad) in [
        (0, 2),
        (1, 128),
        (2, 256),
        (3, 65535),
        (4, 65536),
        (5, 1u64 << 32),
        (6, 0x80000000),
    ] {
        let mut words = valid;
        words[pos] = bad;
        cases.push((
            words,
            ScalarObservation {
                status: 1,
                value: 0,
            },
        ));
    }
    let mut alternate = valid;
    alternate[7] = 298;
    cases.push((
        alternate,
        ScalarObservation {
            status: 0,
            value: 298,
        },
    ));
    for (words, expected) in cases {
        assert_eq!(
            execute_scalar_entry(p.program(), "selected", &words, 100000).unwrap(),
            expected
        );
        assert_eq!(c.observe(&p, "selected", &words).unwrap(), expected);
    }
    assert!(c.observe(&p, "selected", &valid[..7]).is_err());
    assert!(c.check_binding(&p, "unused").is_err());
    assert_eq!(
        c.bytes(),
        scalar_wide_object::Candidate::build(&p, "selected")
            .unwrap()
            .bytes()
    );
}
/// These source contracts are admitted by the original external entry policy
/// but have not yet been implemented in the corresponding own object route.
/// Each explicit migration gap is tracked separately from proof rejection;
/// later support changes this table to positive model/ABI acceptance.
#[test]
fn original_object_entry_policy_does_not_equal_current_own_body_parity() {
    let unit = proof("#[verified] #[total] fn selected() {}");
    assert_eq!(
        rable_mir::freestanding_entry(unit.program(), "selected")
            .unwrap()
            .ret,
        Ty::Unit
    );
    assert_eq!(
        rable_mir::freestanding_scalar_entry(unit.program(), "selected")
            .unwrap()
            .ret,
        Ty::Unit
    );
    assert!(freestanding_object::Candidate::build(&unit, "selected").is_err());
    let checked = scalar_wide_object::Candidate::build(&unit, "selected").unwrap();
    assert_eq!(
        checked.observe(&unit, "selected", &[]).unwrap(),
        ScalarObservation {
            status: 0,
            value: 0
        }
    );
    let nonempty = proof("#[verified] #[total] fn selected(){let n:u64=1;}");
    assert!(scalar_wide_object::Candidate::build(&nonempty, "selected").is_err());
    let width =
        proof("#[verified] #[total] fn selected()->i16 ensures{result==-32768}{return -32768;}");
    assert_eq!(
        rable_mir::freestanding_entry(width.program(), "selected")
            .unwrap()
            .ret,
        Ty::I16
    );
    assert!(freestanding_object::Candidate::build(&width, "selected").is_err());
    // The checked wrapper supports the same width, but is a DIFFERENT export
    // and ABI; accepting it cannot silently fulfill the closed object route.
    let c = scalar_wide_object::Candidate::build(&width, "selected").unwrap();
    assert_eq!(
        c.observe(&width, "selected", &[]).unwrap(),
        ScalarObservation {
            status: 0,
            value: (-32768i64) as u64
        }
    );
    assert!(crate::freestanding::validate(c.bytes()).is_err());
    let call = proof(
        "#[verified] #[total] fn leaf(x:i16)->i16 ensures{result==x}{return x;} #[verified] #[total] fn selected(x:i16)->i16 ensures{result==x}{return leaf(x);}",
    );
    assert!(rable_mir::freestanding_scalar_entry(call.program(), "selected").is_ok());
    assert!(scalar_wide_object::Candidate::build(&call, "selected").is_err());
    let conditional = proof(
        "#[verified] #[total] fn selected()->u64 requires{1==1} ensures{result==42}{return 42;}",
    );
    assert!(rable_mir::freestanding_entry(conditional.program(), "selected").is_err());
    assert!(rable_mir::freestanding_scalar_entry(conditional.program(), "selected").is_err());
    assert!(freestanding_object::Candidate::build(&conditional, "selected").is_err());
    assert!(scalar_wide_object::Candidate::build(&conditional, "selected").is_err());
}

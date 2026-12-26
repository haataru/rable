use rable_logic::{
    ProofNormalObservation, ProofReadOutcome, ProofValue, ProofWriteObservation,
    verify_pure_byte_io,
};
use rable_mir::{RawModuleUnit, freestanding_scalar_entry, pure_byte_io::lower_project};

const UPPER: &str = include_str!("../../../library/ascii_case.rb");
const ROOT: &str = include_str!("../../../library/uppercase_stdio_example.rb");
const IDENTITY: &str =
    "#[verified] #[total] pub fn uppercase_ascii(x:u8)->u8 ensures{result==x}{return x;}";

fn unit(path: &[&str], source: &str, offset: usize) -> RawModuleUnit {
    RawModuleUnit {
        path: path.iter().map(|p| p.to_string()).collect(),
        file: rable_syntax::parse_project_module(source).unwrap(),
        offset,
    }
}

fn base(root: &str, helper: &str) -> Vec<RawModuleUnit> {
    vec![unit(&[], root, 0), unit(&["ascii_case"], helper, 10000)]
}

#[test]
fn import_alias_binds_exact_graph_with_same_named_functions_and_private_dependencies() {
    let source = ROOT.replace("mod ascii_case;", "mod ascii_case;\nmod other;");
    // The exported transform is implemented by a private, separately
    // verified ordinary dependency in its own module. A same-spelled
    // public function in another module remains in the proof graph.
    let helper = r#"
        #[verified] #[total] fn private_map(x:u8)->u8 ensures{result==255-x}{return 255-x;}
        #[verified] #[total] pub fn uppercase_ascii(x:u8)->u8 ensures{result==255-x}{return private_map(x);}
    "#;
    let project = |root: &str| {
        let mut units = base(root, helper);
        units.push(unit(&["other"], IDENTITY, 20000));
        units
    };
    let plan = lower_project(project(&source)).unwrap();
    assert!(plan.helper_name().starts_with("__rable_module_"));
    assert!(plan.helper_name().contains("ascii_case"));
    assert_eq!(plan.ordinary().functions.len(), 3);
    assert_eq!(
        plan.checked_helper().unwrap(),
        &plan.ordinary().functions[plan.helper_index()]
    );
    // The imported canonical name is not an external source --entry name.
    assert!(freestanding_scalar_entry(plan.ordinary(), plan.helper_name()).is_err());
    let proof = verify_pure_byte_io(&plan).unwrap();
    assert_eq!(proof.normal_paths(), 514);
    assert!(proof.observations().contains(&ProofNormalObservation {
        read: Some(ProofReadOutcome::Byte(97)),
        write: Some(ProofWriteObservation {
            byte: 158,
            success: true
        }),
        return_value: ProofValue::U8(0),
    }));

    let other_source = source.replace(
        "crate::ascii_case::uppercase_ascii",
        "crate::other::uppercase_ascii",
    );
    let other = lower_project(project(&other_source)).unwrap();
    assert_ne!(other.helper_name(), plan.helper_name());
    let other_proof = verify_pure_byte_io(&other).unwrap();
    assert!(
        other_proof
            .observations()
            .contains(&ProofNormalObservation {
                read: Some(ProofReadOutcome::Byte(97)),
                write: Some(ProofWriteObservation {
                    byte: 97,
                    success: true
                }),
                return_value: ProofValue::U8(0),
            })
    );
    assert_eq!(other.ordinary(), plan.ordinary());
}

#[test]
fn module_visibility_reserved_names_and_ordinary_resolver_are_preserved() {
    assert!(lower_project(base(ROOT, &UPPER.replace("pub fn", "fn"))).is_err());
    assert!(lower_project(base(&ROOT.replace("::uppercase_ascii", "::missing"), UPPER)).is_err());
    assert!(
        lower_project(base(
            &ROOT
                .replace("as normalize", "as io_read_byte")
                .replace("normalize(byte)", "io_read_byte(byte)"),
            UPPER
        ))
        .is_err()
    );
    let hidden = format!("{UPPER}\n#[verified] #[total] fn io_write_byte(x:u8)->u8 {{return x;}}");
    assert!(lower_project(base(ROOT, &hidden)).is_err());
    let effect = UPPER.replace("-> u8", "-> u8 effects [Io]");
    assert!(lower_project(base(ROOT, &effect)).is_err());
    let impure = format!("{UPPER}\nfn unused(x:u8)->u8 {{return x;}}");
    assert!(lower_project(base(ROOT, &impure)).is_err());
    // Intrinsics are not in ordinary resolver namespaces, not even when an
    // ordinary source happens to be the root of an existing typed I/O plan.
    assert!(rable_mir::resolve_project_modules(base(ROOT, UPPER)).is_err());
    let pure = "fn main()->u8 { let mut byte:u8=0; return io_read_byte(&mut byte); }";
    assert!(rable_mir::resolve_project_modules(vec![unit(&[], pure, 0)]).is_err());
    let contract = ROOT.replace(
        "ensures { result == 0",
        "requires { io_write_byte(0) }\n    ensures { result == 0",
    );
    assert!(lower_project(base(&contract, UPPER)).is_err());
    // An ordinary function in either the imported module or the root
    // after main must not inherit main's intrinsic resolution privilege.
    let leaked = "#[verified] #[total] fn ordinary(x:u8)->u8 { let mut byte:u8=x; return io_read_byte(&mut byte); }";
    assert!(lower_project(base(ROOT, &format!("{UPPER}\n{leaked}"))).is_err());
    assert!(lower_project(base(&format!("{ROOT}\n{leaked}"), UPPER)).is_err());
    let duplicate = ROOT.replace(
        "let output:u8",
        "let extra:u8=normalize(byte);\n        let output:u8",
    );
    assert!(lower_project(base(&duplicate, UPPER)).is_err());
}

#[test]
fn imported_false_or_weak_contract_and_unrelated_false_proof_are_rejected() {
    let false_graph = UPPER.replace("return value - 32;", "return value;");
    let plan = lower_project(base(ROOT, &false_graph)).unwrap();
    assert!(verify_pure_byte_io(&plan).is_err());
    let weak = "#[verified] #[total] pub fn uppercase_ascii(x:u8)->u8 ensures{true}{return x;}";
    let plan = lower_project(base(ROOT, weak)).unwrap();
    assert!(verify_pure_byte_io(&plan).is_err());
    let unrelated = format!(
        "{UPPER}\n#[verified] #[total] fn unrelated(x:u8)->u8 ensures{{result==0}}{{return x;}}"
    );
    let plan = lower_project(base(ROOT, &unrelated)).unwrap();
    assert!(verify_pure_byte_io(&plan).is_err());
}

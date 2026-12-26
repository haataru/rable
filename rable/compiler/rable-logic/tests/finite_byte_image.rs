//! External diagnostic API: evidence is recomputed for the provided graph,
//! including its concrete dependencies, never looked up by function name.
use rable_logic::{check_finite_byte_image, verify};

fn checked(source: &str) -> [u8; 256] {
    let mir = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let verified = verify(&mir).verified.unwrap();
    check_finite_byte_image(&verified, "normalize").unwrap()
}

#[test]
fn same_name_in_different_verified_graphs_has_no_shared_evidence() {
    let identity = "#[verified] #[total] fn normalize(x:u8)->u8 ensures{result==x}{return x;}";
    let indirect = r#"
        #[verified] #[total] fn invert(x:u8)->u8 ensures{result==255-x}{return 255-x;}
        #[verified] #[total] fn normalize(x:u8)->u8 ensures{result==255-x}{return invert(x);}
    "#;
    assert_eq!(checked(indirect), std::array::from_fn(|i| 255 - i as u8));
    assert_eq!(checked(identity), std::array::from_fn(|i| i as u8));
}

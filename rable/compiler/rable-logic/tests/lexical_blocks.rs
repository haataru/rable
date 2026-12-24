use rable_logic::verify;
use rable_mir::lower;
fn checked(source: &str) -> bool {
    let program = lower(&rable_syntax::parse(source).unwrap()).unwrap();
    verify(&program).verified.is_some()
}
#[test]
fn scoped_fixed_loans_preserve_exact_value_and_bounds() {
    assert!(checked(
        "#[verified] #[total] fn main()->u8 ensures{result==12}{let mut a:[u8;3]=[1,2,3];{let v=&mut a[0..2];v[0]=4;v[1]=8;}return a[0]+a[1];}"
    ));
    assert!(checked(
        "#[verified] #[total] fn main()->i64 ensures{result==9}{let mut x:i64=0;{let r=&mut x;*r=8;}x=x+1;return x;}"
    ));
}
#[test]
fn nested_scope_mutation_is_not_hidden_from_loop_invariant() {
    let source = "#[verified] #[total] fn main()->u64 ensures{result==3}{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{{let r=&mut x;*r=*r+1;}}return x;}";
    assert!(checked(source));
    assert!(!checked(
        &source.replace("invariant{x<=3}", "invariant{x==0}")
    ));
}

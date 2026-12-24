use rable_semantics::{Outcome, Value, execute};
fn eval(source: &str) -> Outcome {
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    execute(&p, "main", &[], 5000)
}
#[test]
fn scoped_view_and_scalar_shadow_produce_exact_outer_value() {
    assert_eq!(
        eval(
            "fn main()->i64{let mut a:[i64;3]=[1,2,3]; {let s=&mut a[0..2];s[1]=9;}let outer:i64=3;let mut x:i64=0;{let outer:i64=4;x=outer;}return a[1]+outer+x;}"
        ),
        Outcome::Returned(Value::I64(16))
    );
}
#[test]
fn nested_scopes_return_and_release_loop_body_aliases() {
    assert_eq!(
        eval(
            "fn main()->u64{let mut x:u64=0;for i:u64 in 0..3 {{let r=&mut x;*r=*r+1;if i==0{continue;}break;}}return x;}"
        ),
        Outcome::Returned(Value::U64(2))
    );
    assert_eq!(
        eval("fn main()->i64{{{let x:i64=7;return x;}}}"),
        Outcome::Returned(Value::I64(7))
    );
}

use rable_mir::*;
use rable_syntax as ast;

fn low(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&ast::parse(src).expect("fixture parses"))
}
fn fail(src: &str, needle: &str) {
    let errors = low(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "{src}: expected {needle:?}, got {errors:?}"
    );
}
#[test]
fn scopes_release_local_loans_without_fake_control_flow_or_reference_slots() {
    let p=low("fn main()->i64{let mut x:i64=1;{let r=&mut x;*r=4;}x=x+2;{let r=&x;let z:i64=*r;}return x;}").unwrap();
    let f = &p.functions[0];
    assert_eq!(f.blocks.len(), 1);
    let id = f.locals.iter().position(|l| l.name == "x").unwrap();
    let b = &f.blocks[0];
    assert!(b.statements.iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(dest),value} if *dest==id&&value.kind==ExprKind::Int(4))));
    assert!(
        f.locals
            .iter()
            .all(|l| !matches!(l.ty, Ty::Ref { .. } | Ty::Slice(..)))
    );
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
}
#[test]
fn hidden_outer_loan_lives_until_its_own_scope_ends() {
    fail(
        "fn f()->i64{let mut x:i64=0;let r=&mut x;{let r:u64=0;x=1;}return *r;}",
        "live exclusive loan",
    );
    fail(
        "fn f()->i64{let mut x:i64=0;let r=&x;{let r:u64=0;x=1;}return *r;}",
        "live shared loan",
    );
    fail(
        "fn f()->i64{let mut a:[i64;2]=[0,0];{let r=&mut a[0..0];let s=&a[1..2];}return a[1];}",
        "live exclusive loan",
    );
    low("fn f()->i64{let mut x:i64=0;let r=&mut x;{let r:u64=0;}*r=5;return *r;}").unwrap();
    low("fn f()->i64{let mut a:[i64;2]=[0,0];{let r=&mut a[0..1];r[0]=4;}{let r=&a[0..1];let n:i64=r[0];}return a[0];}").unwrap();
}
#[test]
fn block_names_do_not_escape_and_shadowing_uses_distinct_slots() {
    fail("fn f()->i64{{let x:i64=1;}return x;}", "unknown local");
    fail(
        "fn f()->i64{{let mut x:i64=0;let r=&mut x;}return *r;}",
        "lexical loan",
    );
    fail(
        "fn f()->i64{{let x:i64=0;let x:i64=1;return x;}}",
        "duplicate local",
    );
    fail(
        "fn f(){let mut x:i64=0;let r=&mut x;{let mut y:i64=1;r=&mut y;}}",
        "lexical loan",
    );
    let p = low("fn f()->i64{let x:i64=2;let mut sum:i64=0;{let x:i64=x+1;sum=x;}return sum+x;}")
        .unwrap();
    let f = &p.functions[0];
    assert_eq!(f.locals.iter().filter(|l| l.name == "x").count(), 2);
}
#[test]
fn nested_scope_is_not_loop_target_and_unreachable_followup_rejected() {
    for src in [
        "fn f()->u64{let mut x:u64=0;while x<3 invariant{x<=3} decreases{3-x}{{let r=&mut x;*r=*r+1;continue;}}return x;}",
        "fn f()->u64{let mut x:u64=0;for i:u64 in 0..3 {{let r=&mut x;*r=*r+1;if i==0{continue;}break;}}return x;}",
        "fn f()->i64{{{let x:i64=1;return x;}}}",
    ] {
        low(src).unwrap();
    }
    fail("fn f(){ {break;} }", "loop");
    fail("fn f(){ {continue;} }", "loop");
    fail("fn f()->i64{{return 1;}return 2;}", "unreachable");
    fail("fn f(){while true{{break;} let x:i64=0;}}", "unreachable");
}
#[test]
fn module_and_const_generic_walkers_recurse_with_scopes() {
    let units=[
        ModuleUnit {path:vec![],offset:0,file:ast::parse_module("mod a; use crate::a::CAP as SIZE; use crate::a::id; fn main()->u64{let mut x:u64=0;{let SIZE:u64=SIZE+1;x=id::<u64,const 2>(SIZE);}return x+SIZE;}").unwrap()},
        ModuleUnit {path:vec!["a".into()],offset:300,file:ast::parse_module("pub const CAP:u64=9; #[total] pub fn id<T,const N:u64>(x:T)->T { {let y:T=x;let n:u64=N;return y;} }").unwrap()},
    ];
    let flat = resolve_modules(&units).unwrap();
    let p = lower(&flat).unwrap();
    assert!(
        p.functions
            .iter()
            .any(|f| f.name.starts_with("__rable_mono_fn_const")
                && f.locals.iter().any(|l| l.name == "n" && l.ty == Ty::U64))
    );
    assert_eq!(p, lower(&flat).unwrap());
    fail("fn f<T>(x:T)->T{{let y:T=x;}return y;}", "unknown local");
    fail(
        "fn f<const N:u64>()->u64{{let N:u64=1;}return N;}",
        "shadows a const parameter",
    );
}
#[test]
fn restricted_owned_program_routes_do_not_erase_blocks() {
    let p=ast::parse("#[verified] fn main()->u8 effects [Alloc] ensures{result==0}{{let v:Vec<u8>=vec_empty::<u8>();vec_drop(v);}return 0;}").unwrap();
    assert!(resource_program::lower_source(&p).is_err());
    assert!(byte_buffer::lower_source_multi(&p).is_err());
    assert!(lower(&p).is_err());
}

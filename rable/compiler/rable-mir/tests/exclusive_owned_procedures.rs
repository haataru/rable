use rable_mir::{
    Diagnostic, Program, Ty, decode_program, encode_program, freestanding_scalar_entry, lower,
};

fn compile(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn reject(src: &str, needle: &str) {
    let ds = compile(src).unwrap_err();
    assert!(
        ds.iter().any(|d| d.message.contains(needle)),
        "{needle}: {ds:?}\n{src}"
    );
}
const DEF: &str = "struct R<T>{v:T} struct S<T>{v:T}
    #[total] fn update(p:&mut R<u8>,n:u8){(*p).v=n;}
    #[total] fn read(p:&R<u8>)->u8{return (*p).v;}";
#[test]
fn exclusive_procedure_normalizes_to_owned_result_and_exact_input() {
    let p = compile(include_str!(
        "../../../examples/exclusive-owned-procedures/main.rb"
    ))
    .unwrap();
    let f = &p.functions[0];
    assert!(matches!(f.ret, Ty::Record { .. }));
    assert_eq!(f.ret, f.locals[f.params[0]].ty);
    assert!(!f.locals[f.params[0]].mutable);
    assert!(freestanding_scalar_entry(&p, "replace").is_err());
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
}
#[test]
fn procedure_boundary_rejects_alias_escape_invalid_shape_and_nonunit_result() {
    for (helper, needle) in [
        (
            "#[total] fn bad(p:&mut R<u8>)->u8{return 0;}",
            "exclusive owned procedure",
        ),
        (
            "#[total] fn bad(p:&mut R<u8>,q:&mut R<u8>){}",
            "exactly one reference",
        ),
        (
            "#[total] fn bad(p:&mut R<u8>,q:&u8){}",
            "exactly one reference",
        ),
        (
            "#[total] fn bad(p:&mut R<u8>){let owned:R<u8> = p;}",
            "not first-class",
        ),
        (
            "#[total] fn bad(p:&mut R<u8>){let r=&p;}",
            "not first-class",
        ),
        ("#[total] fn bad(p:&mut R<u8>){return *p;}", "expected Unit"),
        (
            "#[total] fn bad(p:&mut R<u8>)->&mut R<u8>{return p;}",
            "references",
        ),
        ("#[total] fn bad(p:&mut [R<u8>;33]){}", "references"),
        ("fn not_total(p:&mut R<u8>){}", "#[total]"),
        ("#[total] fn main(p:&mut R<u8>){}", "entrypoint"),
    ] {
        reject(&format!("{DEF} {helper}"), needle);
    }
    reject(
        &format!("{DEF} #[total] fn bad(p:&mut R<u8>,a:[u8;16],b:[u8;15]){{}}"),
        "32 flattened ABI words",
    );
}
#[test]
fn original_owner_reserved_while_later_actuals_are_evaluated() {
    for (body, needle) in [
        (
            "let mut q=new R<u8>{v:1};update(&mut q,q.v);",
            "reservation",
        ),
        (
            "let mut q=new R<u8>{v:1};update(&mut q,read(&q));",
            "reservation",
        ),
        (
            "let mut q=new R<u8>{v:1};let r=&q;update(&mut q,7);",
            "live shared loan",
        ),
        ("let q=new R<u8>{v:1};update(&mut q,7);", "immutable"),
        (
            "let mut q=new S<u8>{v:1};update(&mut q,7);",
            "expected Record",
        ),
        (
            "let mut q=new R<i8>{v:1};update(&mut q,7);",
            "expected Record",
        ),
        (
            "let mut q=new R<u8>{v:1};update(&mut q.v,7);",
            "whole mutable owner",
        ),
    ] {
        reject(&format!("{DEF} fn f(){{{body}}}"), needle);
    }
    reject(
        &format!("{DEF} #[total] fn relay(p:&mut R<u8>){{update(p,(*p).v);}}"),
        "reservation",
    );
    compile(&format!(
        "{DEF} fn f(){{let mut q=new R<u8>{{v:1}};let v=q.v;update(&mut q,v);}}"
    ))
    .unwrap();
}

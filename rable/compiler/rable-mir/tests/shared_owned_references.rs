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
    #[total] fn inspect(p:&R<u8>)->u8 {return (*p).v;}
    #[total] fn inspect_array(p:&[R<u8>;1])->u8 {return (*p)[0].v;}";

#[test]
fn exact_owned_snapshot_abi_and_source_distinction_are_preserved() {
    let p = compile(include_str!("../../../examples/shared-owned-refs/main.rb")).unwrap();
    let f = &p.functions[0];
    assert!(matches!(f.locals[f.params[0]].ty, Ty::Record { .. }));
    assert!(!f.locals[f.params[0]].mutable);
    assert!(freestanding_scalar_entry(&p, "read").is_err());
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
    for (body, needle) in [
        ("let q=new R<u8>{v:1};inspect(q);", "matching shared loan"),
        ("let q=new S<u8>{v:1};inspect(&q);", "expected Record"),
        ("let q=new R<i8>{v:1};inspect(&q);", "expected Record"),
        (
            "let q:[R<u8>;2]=[new R<u8>{v:1},new R<u8>{v:2}];inspect_array(&q);",
            "expected Array",
        ),
        (
            "let mut q=new R<u8>{v:1};inspect(&mut q);",
            "explicit shared borrow",
        ),
        ("let q=new R<u8>{v:1};inspect(&q.v);", "whole owned local"),
    ] {
        reject(&format!("{DEF} fn f(){{{body}}}"), needle);
    }
}
#[test]
fn reference_values_do_not_escape_or_masquerade_as_owned_locals() {
    for (helper, needle) in [
        ("#[total] fn bad(p:&R<u8>)->&R<u8>{return p;}", "references"),
        (
            "#[total] fn bad(p:&R<u8>)->R<u8>{return p;}",
            "not first-class",
        ),
        (
            "#[total] fn bad(p:&R<u8>)->u8{return p.v;}",
            "not first-class",
        ),
        ("#[total] fn bad(p:&R<u8>){let mut q=p;}", "not first-class"),
        ("#[total] fn bad(p:&R<u8>){let q=&p;}", "not first-class"),
        (
            "#[total] fn bad(p:&R<u8>){*p=new R<u8>{v:1};}",
            "shared record reference",
        ),
        (
            "#[total] fn bad(p:&mut R<u8>)->u8{return 0;}",
            "exclusive owned procedure",
        ),
        ("#[total] fn bad(p:&[R<u8>;33]){}", "references"),
        ("fn main(p:&R<u8>)->u8{return (*p).v;}", "entrypoint"),
        ("fn not_total(p:&R<u8>){}", "#[total]"),
    ] {
        reject(&format!("{DEF} {helper}"), needle);
    }
    // Dereferencing to obtain a copied owned value is allowed.
    compile(&format!(
        "{DEF} #[total] fn snapshot(p:&R<u8>)->R<u8>{{return *p;}}"
    ))
    .unwrap();
}
#[test]
fn lexical_shared_reservations_cover_aggregate_owners_and_shadowing() {
    for body in [
        "let a=&r;r.v=2;",
        "let a=&r;let b=&r;r=new R<u8>{v:3};",
        "let a=&r;if true {let a:u8=9;r.v=4;}",
        "let a=&r;*a=new R<u8>{v:2};",
    ] {
        let source = format!("{DEF} fn f(){{let mut r=new R<u8>{{v:1}};{body}}}");
        let ds = compile(&source).unwrap_err();
        assert!(
            ds.iter().any(
                |d| d.message.contains("live shared loan") || d.message.contains("shared loan")
            ),
            "{body}: {ds:?}"
        );
    }
    compile(&format!("{DEF} fn f(){{let mut r=new R<u8>{{v:1}};if true{{let a=&r;let b=&r;inspect(a);inspect(b);}}r.v=2;}}")).unwrap();
}
#[test]
fn copied_reference_width_counts_against_private_abi() {
    let defs = "struct R {a:[u8;32]}";
    compile(&format!("{defs} #[total] fn exact(p:&R){{}}")).unwrap();
    reject(
        &format!("{defs} #[total] fn too_wide(p:&R, b:bool){{}}"),
        "32 flattened ABI words",
    );
}

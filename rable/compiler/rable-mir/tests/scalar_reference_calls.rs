use rable_mir::{
    Diagnostic, Program, Ty, decode_program, encode_program, freestanding_scalar_entry, lower,
};

fn compile(source: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(source).expect("fixture parses"))
}
fn reject(source: &str, expected: &str) {
    let ds = compile(source).unwrap_err();
    assert!(
        ds.iter().any(|d| d.message.contains(expected)),
        "{expected}: {ds:?}\n{source}"
    );
}

#[test]
fn scalar_ref_params_are_private_singleton_cells_not_first_class_results() {
    let source = include_str!("../../../examples/scalar-reference-calls/main.rb");
    let p = compile(source).unwrap();
    let f = &p.functions[0];
    assert_eq!(
        f.locals[f.params[0]].ty.borrowed_array(),
        Some((&Ty::U8, 1, true))
    );
    assert!(freestanding_scalar_entry(&p, "replace").is_err());
    assert_eq!(decode_program(&encode_program(&p).unwrap()).unwrap(), p);
    reject("#[total] fn escape(p:&u8)->&u8{return p;}", "references");
    reject(
        "#[total] fn bad(p:&u8)->u8{let r=p;return *r;}",
        "not first-class",
    );
    reject("#[total] fn main(p:&u8)->u8{return *p;}", "entrypoint");
    reject("fn bad(p:&u8){}", "#[total]");
}

#[test]
fn array_and_scalar_ref_are_not_source_substitutes_even_when_layout_matches() {
    let defs =
        "#[total] fn cell(x:&u8)->u8{return *x;} #[total] fn array(x:&[u8;1])->u8{return (*x)[0];}";
    reject(
        &format!("{defs} #[total] fn bad(x:&u8)->u8{{return array(x);}}"),
        "not a one-element",
    );
    reject(
        &format!("{defs} #[total] fn bad(x:&[u8;1])->u8{{return cell(x);}}"),
        "not a one-element",
    );
    reject(
        &format!("{defs} fn main()->u8{{let x:[u8;1]=[1];return cell(&x);}}"),
        "expected",
    );
    reject(
        &format!("{defs} fn main()->u8{{let x:u8=1;return array(&x);}}"),
        "fixed scalar array",
    );
    reject(
        "#[total] fn bad(x:&u8)->u8{return (*x)[0];}",
        "indexing requires",
    );
    reject(
        "#[total] fn bad(x:&mut u8){(*x)[0]=1;}",
        "cannot be indexed",
    );
    reject(
        "#[total] fn bad(x:&u8)->u64{return (*x).len();}",
        "len requires",
    );
    reject("#[total] fn bad(x:&u8){*x=1;}", "shared scalar reference");
}

#[test]
fn reservations_follow_original_places_through_nested_calls_and_lexical_loans() {
    let defs = "#[total] fn write(p:&mut u8)->u8{*p=0;return 0;}
              #[total] fn both(a:&mut u8,b:&mut u8){}
              #[total] fn observe(a:&u8,b:u8)->u8{return b;}";
    for body in [
        "both(&mut x,&mut x);return x;",
        "return observe(&x,write(&mut x));",
        "let r=&mut x;both(r,r);return 0;",
        "let r=&x;return write(&mut x);",
    ] {
        let ds = compile(&format!("{defs} fn main()->u8{{let mut x:u8=0;{body}}}")).unwrap_err();
        assert!(
            ds.iter().any(
                |d| d.message.contains("reservation") || d.message.contains("live shared loan")
            ),
            "{body}: {ds:?}"
        );
    }
    reject(
        &format!("{defs} fn main()->u8{{let x:u8=2;return write(&mut x);}}"),
        "immutable",
    );
}

#[test]
fn private_abi_counts_cell_pointer_and_preserves_exact_width_and_mutability() {
    compile("#[total] fn exact(x:&u8,a:[u8;16],b:[u8;15]){}").unwrap();
    reject(
        "#[total] fn excess(x:&u8,a:[u8;16],b:[u8;16]){}",
        "32 flattened ABI words",
    );
    reject(
        "#[total] fn read(p:&u8)->u8{return *p;} fn main()->u8{let x:i8=0;return read(&x);}",
        "expected",
    );
    reject(
        "#[total] fn read(p:&u8)->u8{return *p;} #[total] fn bad(p:&mut u8)->u8{return read(p);}",
        "expected",
    );
}

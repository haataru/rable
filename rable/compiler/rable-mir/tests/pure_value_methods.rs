use rable_mir::lower;
use rable_syntax::parse;

fn lower_source(source: &str) -> rable_mir::Program {
    lower(&parse(source).unwrap()).unwrap()
}

const RECORD: &str = "struct A{n:u8}";
const METHOD: &str = "impl A{#[total] fn get(self:A,x:u8)->u8{return self.n+x;}}";

#[test]
fn elaborated_method_and_ordinary_function_have_identical_mir() {
    let method = format!("{RECORD} {METHOD} fn f(a:A)->u8{{return a.get(2);}}");
    let ordinary = format!(
        "{RECORD} #[total] fn __rable_value_method_1_A_3_get(self:A,x:u8)->u8{{return self.n+x;}} fn f(a:A)->u8{{return __rable_value_method_1_A_3_get(a,2);}}"
    );
    let mut method = lower_source(&method);
    let mut ordinary = lower_source(&ordinary);
    method.functions.sort_by(|a, b| a.name.cmp(&b.name));
    ordinary.functions.sort_by(|a, b| a.name.cmp(&b.name));
    // The test uses addition (which emits a checked overflow obligation)
    // so the only intentional difference is source location of obligations.
    for p in [&mut method, &mut ordinary] {
        for f in &mut p.functions {
            for b in &mut f.blocks {
                for s in &mut b.statements {
                    if let rable_mir::Statement::Check { span, .. } = s {
                        *span = Default::default();
                    }
                }
            }
        }
    }
    assert_eq!(method, ordinary);
}

#[test]
fn method_calls_use_ordinary_arity_type_and_cycle_diagnostics() {
    for (suffix, message) in [
        ("fn f(a:A)->u8{return a.get();}", "expects 2 arguments"),
        ("fn f(a:A)->u8{return a.get(true);}", "expected U8"),
    ] {
        let p = parse(&format!("{RECORD} {METHOD} {suffix}")).unwrap();
        let es = lower(&p).unwrap_err();
        assert!(es.iter().any(|e| e.message.contains(message)), "{es:?}");
    }
    let p = parse(&format!(
        "{RECORD} impl A{{#[total] fn get(self:A)->u8{{return self.get();}}}}"
    ))
    .unwrap();
    let es = lower(&p).unwrap_err();
    assert!(es.iter().any(|e| e.message.contains("recursive")), "{es:?}");
}

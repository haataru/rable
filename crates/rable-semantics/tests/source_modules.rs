use rable_mir::{ModuleUnit, resolve_modules};
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::{Diagnostic, Program as SourceProgram, Span, parse, parse_module};

fn unit(path: &[&str], source: &str, offset: usize) -> ModuleUnit {
    ModuleUnit {
        path: path.iter().map(|name| (*name).to_owned()).collect(),
        file: parse_module(source).expect("fixture module syntax"),
        offset,
    }
}
fn resolved(units: &[ModuleUnit]) -> SourceProgram {
    resolve_modules(units).unwrap_or_else(|e| panic!("module resolution failed: {e:?}"))
}
fn lower(source: &SourceProgram) -> rable_mir::Program {
    rable_mir::lower(source).unwrap_or_else(|e| panic!("lowering failed: {e:?}"))
}
fn error_in(diagnostics: &[Diagnostic], expected: Span) -> &Diagnostic {
    diagnostics
        .iter()
        .find(|diagnostic| {
            diagnostic.span.start >= expected.start
                && diagnostic.span.end <= expected.end
                && diagnostic.span.start < diagnostic.span.end
        })
        .unwrap_or_else(|| panic!("no diagnostic in {expected:?}: {diagnostics:?}"))
}

// These modules deliberately reuse private names and generic declarations.
// The independent flat fixture below uses human-selected distinct names,
// never the resolver's automatically generated namespace or flattening.
const ROOT: &str = r#"
mod left;
mod right;
mod types;
mod effects;
use crate::left::compute as left_value;
use crate::right::compute as right_value;
use crate::types::Box as Container;
use crate::types::Result as Reading;
use crate::types::pack as make_box;
use crate::effects::inner::bump as change;

#[total] fn read_value(r:Reading)->i64
    ensures{!is_variant(r,Reading::Ready) || result == payload(r,Reading::Ready,0)}
    ensures{!is_variant(r,Reading::Empty) || result == 0}
{
    match r {
        Reading::Empty=>{return 0;},
        Reading::Ready(v)=>{return v;},
    }
}
#[total] fn calculate(x:i64)->i64
    requires{0 <= x && x <= 10}
    ensures{result == old(x)+9}
{
    let mut buffer:[i64;2]=[x,5];
    change(&mut buffer);
    let box_value:Container<i64> = make_box::<i64>(left_value(buffer[0])+right_value(buffer[1]));
    let reading:Reading=Reading::Ready(box_value.value);
    return read_value(reading);
}
fn main()->i64 ensures{result==12} {return calculate(3);}
"#;

const LEFT: &str = r#"
struct Hidden{value:i64}
#[total] fn step(x:i64)->i64
    requires{0 <= x && x <= 100}
    ensures{result == old(x)+1}
{let h:Hidden=new Hidden{value:x+1}; return h.value;}
#[total] pub fn compute(x:i64)->i64
    requires{0 <= x && x <= 100}
    ensures{result == old(x)+1}
{
    let mut remaining:i64=x;
    while remaining>0
        invariant{0<=remaining && remaining<=x}
        decreases{remaining}
    {remaining=remaining-1;}
    return step(x)+remaining;
}
"#;

const RIGHT: &str = r#"
struct Hidden{value:i64}
#[total] fn step(x:i64)->i64
    requires{0 <= x && x <= 100}
    ensures{result == old(x)+2}
{let h:Hidden=new Hidden{value:x+2}; return h.value;}
#[total] pub fn compute(x:i64)->i64
    requires{0 <= x && x <= 100}
    ensures{result == old(x)+2}
{ return step(x); }
"#;

const TYPES: &str = r#"
pub struct Box<T>{value:T}
pub enum Result{Empty,Ready(i64)}
#[total] fn identity<T>(v:T)->T ensures{result==old(v)} {return v;}
#[total] pub fn pack<T>(v:T)->Box<T> ensures{result.value==old(v)}
{return new Box<T>{value:identity::<T>(v)};}
"#;

const EFFECTS: &str = "mod inner;";
const INNER: &str = r#"
#[total] pub fn bump(r:&mut [i64;2])
    requires{0<=(*r)[0] && (*r)[0]<=10}
    ensures{(*r)[0]==old(*r)[0]+1}
    ensures{(*r)[1]==old(*r)[1]}
{(*r)[0]=(*r)[0]+1;}
"#;

const FLAT: &str = r#"
struct LeftHidden{value:i64}
struct RightHidden{value:i64}
struct ContainerValue<T>{value:T}
enum ReadingValue{Empty,Ready(i64)}
#[total] fn left_step(x:i64)->i64
    requires{0<=x && x<=100}
    ensures{result==old(x)+1}
{let h:LeftHidden=new LeftHidden{value:x+1};return h.value;}
#[total] fn right_step(x:i64)->i64
    requires{0<=x && x<=100}
    ensures{result==old(x)+2}
{let h:RightHidden=new RightHidden{value:x+2};return h.value;}
#[total] fn left_value(x:i64)->i64
    requires{0<=x && x<=100}
    ensures{result==old(x)+1}
{
    let mut remaining:i64=x;
    while remaining>0
        invariant{0<=remaining && remaining<=x}
        decreases{remaining}
    {remaining=remaining-1;}
    return left_step(x)+remaining;
}
#[total] fn right_value(x:i64)->i64
    requires{0<=x && x<=100}
    ensures{result==old(x)+2}
{return right_step(x);}
#[total] fn id<T>(v:T)->T ensures{result==old(v)} {return v;}
#[total] fn make_box<T>(v:T)->ContainerValue<T> ensures{result.value==old(v)}
{return new ContainerValue<T>{value:id::<T>(v)};}
#[total] fn change(r:&mut [i64;2])
    requires{0<=(*r)[0] && (*r)[0]<=10}
    ensures{(*r)[0]==old(*r)[0]+1}
    ensures{(*r)[1]==old(*r)[1]}
{(*r)[0]=(*r)[0]+1;}
#[total] fn read_value(r:ReadingValue)->i64
    ensures{!is_variant(r,ReadingValue::Ready) || result == payload(r,ReadingValue::Ready,0)}
    ensures{!is_variant(r,ReadingValue::Empty) || result == 0}
{
    match r {
        ReadingValue::Empty=>{return 0;},
        ReadingValue::Ready(v)=>{return v;},
    }
}
#[total] fn calculate(x:i64)->i64
    requires{0<=x && x<=10}
    ensures{result==old(x)+9}
{
    let mut buffer:[i64;2]=[x,5];
    change(&mut buffer);
    let box_value:ContainerValue<i64> = make_box::<i64>(left_value(buffer[0])+right_value(buffer[1]));
    let reading:ReadingValue=ReadingValue::Ready(box_value.value);
    return read_value(reading);
}
fn main()->i64 ensures{result==12} {return calculate(3);}
"#;

fn project() -> Vec<ModuleUnit> {
    vec![
        unit(&[], ROOT, 0),
        unit(&["left"], LEFT, 4096),
        unit(&["right"], RIGHT, 8192),
        unit(&["types"], TYPES, 12288),
        unit(&["effects"], EFFECTS, 16384),
        unit(&["effects", "inner"], INNER, 20480),
    ]
}

#[test]
fn resolved_module_program_matches_manual_flattening_on_all_admitted_inputs() {
    let source = resolved(&project());
    let linked = lower(&source);
    let manual = lower(&parse(FLAT).unwrap());

    // At least the two module-private step declarations must be distinct.
    // The test intentionally does not assume the resolver's name encoding.
    let steps = linked
        .functions
        .iter()
        .filter(|f| f.name.ends_with("_step"))
        .count();
    assert_eq!(steps, 2);
    for input in 0..=10 {
        let args = [Value::I64(input)];
        let actual = execute(&linked, "calculate", &args, 10000);
        let reference = execute(&manual, "calculate", &args, 10000);
        assert_eq!(actual, Outcome::Returned(Value::I64(input + 9)));
        assert_eq!(actual, reference);
    }
    for input in [-1, 11] {
        let args = [Value::I64(input)];
        assert_eq!(
            execute(&linked, "calculate", &args, 10000),
            execute(&manual, "calculate", &args, 10000)
        );
        assert_eq!(
            execute(&linked, "calculate", &args, 10000),
            Outcome::Trapped("precondition false".into())
        );
    }
    assert_eq!(
        execute(&linked, "main", &[], 10000),
        Outcome::Returned(Value::I64(12))
    );
    assert_eq!(
        execute(&manual, "main", &[], 10000),
        Outcome::Returned(Value::I64(12))
    );
    assert_eq!(
        execute(&linked, "calculate", &[Value::I64(10)], 8),
        Outcome::StepLimit
    );
}

#[test]
fn module_input_order_does_not_change_resolved_program_or_execution() {
    let mut units = project();
    let expected = resolved(&units);
    for _ in 0..units.len() {
        units.rotate_left(1);
        assert_eq!(resolved(&units), expected);
    }
    units.reverse();
    let reversed = resolved(&units);
    assert_eq!(reversed, expected);
    let linked = lower(&reversed);
    assert_eq!(
        execute(&linked, "calculate", &[Value::I64(4)], 10000),
        Outcome::Returned(Value::I64(13))
    );
}

#[test]
fn same_named_module_types_remain_distinct_even_with_identical_shapes() {
    let a = "pub struct Token{value:i64}";
    let b = "pub struct Token{value:i64}";
    let ok = r#"
mod a; mod b;
use crate::a::Token as LeftToken;
use crate::b::Token as RightToken;
fn main()->i64 {
    let left:LeftToken=new LeftToken{value:17};
    let right:RightToken=new RightToken{value:25};
    return left.value+right.value;
}
"#;
    let linked = lower(&resolved(&[
        unit(&[], ok, 0),
        unit(&["a"], a, 4096),
        unit(&["b"], b, 8192),
    ]));
    assert_eq!(
        execute(&linked, "main", &[], 1000),
        Outcome::Returned(Value::I64(42))
    );
    let distinct = linked.functions[0]
        .locals
        .iter()
        .filter_map(|l| match &l.ty {
            rable_mir::Ty::Record { name, .. } => Some(name.as_str()),
            _ => None,
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(distinct.len(), 2);

    let wrong = r#"
mod a; mod b;
use crate::a::Token as LeftToken;
use crate::b::Token as RightToken;
fn main()->i64 {
    let left:LeftToken=new RightToken{value:42};
    return left.value;
}
"#;
    let linked = resolved(&[
        unit(&[], wrong, 0),
        unit(&["a"], a, 4096),
        unit(&["b"], b, 8192),
    ]);
    let errors = rable_mir::lower(&linked).expect_err("nominal mismatch must fail");
    let start = wrong.find("new RightToken").unwrap();
    let range = Span {
        start,
        end: start + "new RightToken{value:42}".len(),
    };
    error_in(&errors, range);
}

#[test]
fn private_import_alias_collisions_and_unknown_symbols_fail_in_correct_file() {
    let root = "mod left; mod right; fn main()->i64{return 0;}";
    let left =
        "#[total] fn private()->i64{return 1;} #[total] pub fn visible()->i64{return private();}";
    for child in [
        "/* 🧮 */ use crate::left::private as bad; fn f()->i64{return bad();}",
        "/* 🧮 */ use crate::left::missing as bad; fn f()->i64{return bad();}",
        "/* 🧮 */ use crate::left::visible as f; fn f()->i64{return 2;}",
        "/* 🧮 */ use crate::left::visible as same; use crate::left::visible as same; fn f()->i64{return 2;}",
    ] {
        let errors = resolve_modules(&[
            unit(&[], root, 0),
            unit(&["left"], left, 4096),
            unit(&["right"], child, 8192),
        ])
        .expect_err("bad module import");
        let use_start = 8192 + child.find("use ").unwrap();
        error_in(
            &errors,
            Span {
                start: use_start,
                end: 8192 + child.len(),
            },
        );
    }
    // A typechecking failure in a child must retain that child's actual
    // shifted UTF-8 byte coordinates, not the root file's location.
    let bad_child = "/* é */ pub fn wrong()->i64 { return true; }";
    let source = resolved(&[
        unit(&[], root, 0),
        unit(&["left"], left, 4096),
        unit(&["right"], bad_child, 8192),
    ]);
    let errors = rable_mir::lower(&source).expect_err("unused invalid child must not be ignored");
    let start = 8192 + bad_child.find("true").unwrap();
    error_in(
        &errors,
        Span {
            start,
            end: start + "true".len(),
        },
    );
}

#[test]
fn malformed_module_graph_is_rejected_without_executing_any_function() {
    let root = "mod left; fn main()->i64{return 42;}";
    assert!(resolve_modules(&[unit(&[], root, 0)]).is_err());
    let child = "fn private()->i64{return 0;}";
    assert!(
        resolve_modules(&[
            unit(&[], root, 0),
            unit(&["left"], child, 4096),
            unit(&["left"], child, 8192)
        ])
        .is_err()
    );
    assert!(
        resolve_modules(&[
            unit(&[], root, 0),
            unit(&["left"], child, 4096),
            unit(&["orphan"], child, 8192)
        ])
        .is_err()
    );
}

#[test]
fn malformed_public_catalog_and_span_offsets_fail_closed() {
    let mut invalid = unit(&[], "fn main()->i64{return 42;}", 0);
    invalid.file.public.insert("missing".into());
    assert!(resolve_modules(&[invalid]).is_err());
    let invalid = unit(&[], "fn main()->i64{return 42;}", usize::MAX);
    assert!(resolve_modules(&[invalid]).is_err());
}

#[test]
fn bound_generic_type_and_local_names_are_not_rewritten_as_imports() {
    // The imported name T is a type in the root module; the type parameter T
    // inside identity instead denotes its own lexical binder. Likewise a
    // variable named helper is not a function name in an expression.
    let root = r#"
mod child;
use crate::child::Token as T;
use crate::child::source as helper;
#[total] fn identity<T>(v:T)->T ensures{result==old(v)} {return v;}
fn main()->i64 {
    let owned:T=new T{value:helper()};
    let helper:i64=identity::<i64>(owned.value);
    return helper;
}
"#;
    let child = r#"
pub struct Token{value:i64}
#[total] pub fn source()->i64 ensures{result==42} {return 42;}
"#;
    let linked = lower(&resolved(&[
        unit(&[], root, 0),
        unit(&["child"], child, 4096),
    ]));
    assert_eq!(
        execute(&linked, "main", &[], 1000),
        Outcome::Returned(Value::I64(42))
    );
}

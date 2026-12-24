use rable_mir::{ModuleUnit, Program, Ty, resolve_modules};
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::{parse, parse_module};

fn source(source: &str) -> Program {
    let ast = parse(source).unwrap_or_else(|e| panic!("syntax errors: {e:?}"));
    rable_mir::lower(&ast).unwrap_or_else(|e| panic!("MIR errors: {e:?}"))
}
fn return_name<'a>(program: &'a Program, function: &str) -> &'a str {
    let ty = &program
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap_or_else(|| panic!("missing {function}"))
        .ret;
    let Ty::Sum { name, .. } = ty else {
        panic!("{function} must return a concrete sum: {ty:?}");
    };
    name
}
fn param_name<'a>(program: &'a Program, function: &str) -> &'a str {
    let f = program
        .functions
        .iter()
        .find(|f| f.name == function)
        .unwrap();
    let Ty::Sum { name, .. } = &f.locals[f.params[0]].ty else {
        panic!("{function} must accept a concrete sum");
    };
    name
}
fn tagged(name: &str, variant: &str, fields: Vec<Value>) -> Value {
    Value::Sum {
        name: name.into(),
        variant: variant.into(),
        fields,
    }
}
fn check_sum(
    program: &Program,
    producer: &str,
    args: &[Value],
    variant: &str,
    fields: &[Value],
) -> Value {
    let expected = tagged(return_name(program, producer), variant, fields.to_vec());
    assert_eq!(
        execute(program, producer, args, 5000),
        Outcome::Returned(expected.clone())
    );
    expected
}
fn assert_trap(outcome: Outcome, expected: &str) {
    match outcome {
        Outcome::Trapped(reason) => assert!(reason.contains(expected), "{reason:?}"),
        actual => panic!("expected trap {expected:?}; got {actual:?}"),
    }
}

// Generic implementations exercise explicit variant paths, old/result
// contracts, equality, generic calls and match on type parameters.
const GENERIC: &str = r#"
enum Option<T>{None,Some(T)}
enum Result<T,E>{Ok(T),Err(E)}

#[total] fn unwrap<T>(x:Option<T>,default:T)->T
    ensures{!is_variant(x,Option::<T>::Some) || result==payload(old(x),Option::<T>::Some,0)}
    ensures{!is_variant(x,Option::<T>::None) || result==old(default)}
{
    match x {
        Option::<T>::None=>{return default;},
        Option::<T>::Some(value)=>{return value;},
    }
}
#[total] fn echo<T,E>(x:Result<T,E>)->Result<T,E>
    ensures{result==old(x)}
{return x;}

#[total] fn option_i8(x:i8,present:bool)->Option<i8>
    ensures{!present || (is_variant(result,Option::<i8>::Some) && payload(result,Option::<i8>::Some,0)==old(x))}
    ensures{present || is_variant(result,Option::<i8>::None)}
{if present{return Option::<i8>::Some(x);}else{return Option::<i8>::None;}}

#[total] fn option_u64(x:u64,present:bool)->Option<u64>
    ensures{!present || (is_variant(result,Option::<u64>::Some) && payload(result,Option::<u64>::Some,0)==old(x))}
    ensures{present || is_variant(result,Option::<u64>::None)}
{if present{return Option::<u64>::Some(x);}else{return Option::<u64>::None;}}

#[total] fn inspect_i8(x:Option<i8>)->i8
    ensures{!is_variant(x,Option::<i8>::Some)||result==payload(old(x),Option::<i8>::Some,0)}
    ensures{!is_variant(x,Option::<i8>::None)||result==-1}
{return unwrap::<i8>(x,-1);}

#[total] fn inspect_u64(x:Option<u64>)->u64
    ensures{!is_variant(x,Option::<u64>::Some)||result==payload(old(x),Option::<u64>::Some,0)}
    ensures{!is_variant(x,Option::<u64>::None)||result==0}
{return unwrap::<u64>(x,0);}

#[total] fn result_i8(x:i8,err:u8,success:bool)->Result<i8,u8>
    ensures{!success || (is_variant(result,Result::<i8,u8>::Ok) && payload(result,Result::<i8,u8>::Ok,0)==old(x))}
    ensures{success || (is_variant(result,Result::<i8,u8>::Err) && payload(result,Result::<i8,u8>::Err,0)==old(err))}
{
    if success{return echo::<i8,u8>(Result::<i8,u8>::Ok(x));}
    else{return echo::<i8,u8>(Result::<i8,u8>::Err(err));}
}
#[total] fn inspect_result_i8(r:Result<i8,u8>)->i16
    ensures{!is_variant(r,Result::<i8,u8>::Ok) || result==cast::<i16>(payload(old(r),Result::<i8,u8>::Ok,0))}
    ensures{!is_variant(r,Result::<i8,u8>::Err) || result==cast::<i16>(payload(old(r),Result::<i8,u8>::Err,0))}
{
    match r {
        Result::<i8,u8>::Ok(value)=>{return cast::<i16>(value);},
        Result::<i8,u8>::Err(value)=>{return cast::<i16>(value);},
    }
}

#[total] fn result_u64(x:u64,err:bool,success:bool)->Result<u64,bool>
    ensures{!success || (is_variant(result,Result::<u64,bool>::Ok) && payload(result,Result::<u64,bool>::Ok,0)==old(x))}
    ensures{success || (is_variant(result,Result::<u64,bool>::Err) && payload(result,Result::<u64,bool>::Err,0)==old(err))}
{
    if success{return echo::<u64,bool>(Result::<u64,bool>::Ok(x));}
    else{return echo::<u64,bool>(Result::<u64,bool>::Err(err));}
}
#[total] fn inspect_result_u64(r:Result<u64,bool>)->u64
    ensures{!is_variant(r,Result::<u64,bool>::Ok)||result==payload(old(r),Result::<u64,bool>::Ok,0)}
    ensures{!is_variant(r,Result::<u64,bool>::Err)||!payload(r,Result::<u64,bool>::Err,0)||result==1}
    ensures{!is_variant(r,Result::<u64,bool>::Err)||payload(r,Result::<u64,bool>::Err,0)||result==0}
{
    match r {
        Result::<u64,bool>::Ok(value)=>{return value;},
        Result::<u64,bool>::Err(flag)=>{if flag{return 1;}else{return 0;}},
    }
}
"#;

// Deliberately hand-specialized, unrelated nominal names. This is not a
// textual substitution of generated MIR or a call to the monomorphizer.
const FLAT: &str = r#"
enum SignedMaybe{None,Some(i8)}
enum WideMaybe{None,Some(u64)}
enum SmallResult{Ok(i8),Err(u8)}
enum WideResult{Ok(u64),Err(bool)}

#[total] fn option_i8(x:i8,present:bool)->SignedMaybe
{if present{return SignedMaybe::Some(x);}else{return SignedMaybe::None;}}
#[total] fn option_u64(x:u64,present:bool)->WideMaybe
{if present{return WideMaybe::Some(x);}else{return WideMaybe::None;}}
#[total] fn inspect_i8(x:SignedMaybe)->i8 {
    match x {SignedMaybe::Some(v)=>{return v;},SignedMaybe::None=>{return -1;},}
}
#[total] fn inspect_u64(x:WideMaybe)->u64 {
    match x {WideMaybe::Some(v)=>{return v;},WideMaybe::None=>{return 0;},}
}
#[total] fn result_i8(x:i8,err:u8,success:bool)->SmallResult
{if success{return SmallResult::Ok(x);}else{return SmallResult::Err(err);}}
#[total] fn inspect_result_i8(r:SmallResult)->i16 {
    match r {
        SmallResult::Ok(v)=>{return cast::<i16>(v);},
        SmallResult::Err(v)=>{return cast::<i16>(v);},
    }
}
#[total] fn result_u64(x:u64,err:bool,success:bool)->WideResult
{if success{return WideResult::Ok(x);}else{return WideResult::Err(err);}}
#[total] fn inspect_result_u64(r:WideResult)->u64 {
    match r {
        WideResult::Ok(v)=>{return v;},
        WideResult::Err(flag)=>{if flag{return 1;}else{return 0;}},
    }
}
"#;

#[test]
fn generic_option_results_match_hand_specialized_active_values_at_width_extrema() {
    let generic = source(GENERIC);
    let concrete = source(FLAT);
    assert_ne!(
        return_name(&generic, "option_i8"),
        return_name(&generic, "option_u64")
    );
    for (producer, consumer, default, values) in [
        (
            "option_i8",
            "inspect_i8",
            Value::I8(-1),
            vec![
                Value::I8(i8::MIN),
                Value::I8(-1),
                Value::I8(0),
                Value::I8(i8::MAX),
            ],
        ),
        (
            "option_u64",
            "inspect_u64",
            Value::U64(0),
            vec![Value::U64(0), Value::U64(1), Value::U64(u64::MAX)],
        ),
    ] {
        for value in values {
            for present in [false, true] {
                let args = [value.clone(), Value::Bool(present)];
                let (tag, fields, expected) = if present {
                    ("Some", vec![value.clone()], value.clone())
                } else {
                    ("None", vec![], default.clone())
                };
                for program in [&generic, &concrete] {
                    let produced = check_sum(program, producer, &args, tag, &fields);
                    assert_eq!(
                        return_name(program, producer),
                        param_name(program, consumer)
                    );
                    assert_eq!(
                        execute(program, consumer, &[produced], 5000),
                        Outcome::Returned(expected.clone())
                    );
                }
            }
        }
    }
}

#[test]
fn generic_result_active_payload_and_old_contracts_match_manual_specializations() {
    let generic = source(GENERIC);
    let concrete = source(FLAT);
    assert_ne!(
        return_name(&generic, "result_i8"),
        return_name(&generic, "result_u64")
    );
    for x in [i8::MIN, 0, i8::MAX] {
        for err in [0, u8::MAX] {
            for success in [false, true] {
                let args = [Value::I8(x), Value::U8(err), Value::Bool(success)];
                let (tag, fields, expected) = if success {
                    ("Ok", vec![Value::I8(x)], Value::I16(i16::from(x)))
                } else {
                    ("Err", vec![Value::U8(err)], Value::I16(i16::from(err)))
                };
                for program in [&generic, &concrete] {
                    let r = check_sum(program, "result_i8", &args, tag, &fields);
                    assert_eq!(
                        execute(program, "inspect_result_i8", &[r], 5000),
                        Outcome::Returned(expected.clone())
                    );
                }
            }
        }
    }
    for x in [0, 1, u64::MAX] {
        for err in [false, true] {
            for success in [false, true] {
                let args = [Value::U64(x), Value::Bool(err), Value::Bool(success)];
                let (tag, fields, expected) = if success {
                    ("Ok", vec![Value::U64(x)], Value::U64(x))
                } else {
                    ("Err", vec![Value::Bool(err)], Value::U64(u64::from(err)))
                };
                for program in [&generic, &concrete] {
                    let r = check_sum(program, "result_u64", &args, tag, &fields);
                    assert_eq!(
                        execute(program, "inspect_result_u64", &[r], 5000),
                        Outcome::Returned(expected.clone())
                    );
                }
            }
        }
    }
}

#[test]
fn same_layout_phantom_sum_instances_never_share_nominal_identity() {
    let program = source(
        r#"
enum Marker<T>{Empty,Data(i16)}
#[total] fn signed()->Marker<i8> {return Marker::<i8>::Data(-301);}
#[total] fn unsigned()->Marker<u8> {return Marker::<u8>::Data(-301);}
#[total] fn read_signed(r:Marker<i8>)->i16 {
    match r {Marker::<i8>::Empty=>{return 0;},Marker::<i8>::Data(v)=>{return v;},}
}
#[total] fn read_unsigned(r:Marker<u8>)->i16 {
    match r {Marker::<u8>::Empty=>{return 0;},Marker::<u8>::Data(v)=>{return v;},}
}
"#,
    );
    let signed = return_name(&program, "signed");
    let unsigned = return_name(&program, "unsigned");
    assert_ne!(signed, unsigned);
    // The physical layouts are deliberately identical.
    let layout = |function: &str| {
        let f = program
            .functions
            .iter()
            .find(|f| f.name == function)
            .unwrap();
        let Ty::Sum { variants, .. } = &f.ret else {
            panic!()
        };
        variants.clone()
    };
    assert_eq!(layout("signed"), layout("unsigned"));
    let a = tagged(signed, "Data", vec![Value::I16(-301)]);
    let b = tagged(unsigned, "Data", vec![Value::I16(-301)]);
    assert_eq!(
        execute(&program, "signed", &[], 1000),
        Outcome::Returned(a.clone())
    );
    assert_eq!(
        execute(&program, "unsigned", &[], 1000),
        Outcome::Returned(b.clone())
    );
    assert_eq!(
        execute(&program, "read_signed", std::slice::from_ref(&a), 1000),
        Outcome::Returned(Value::I16(-301))
    );
    assert_eq!(
        execute(&program, "read_unsigned", std::slice::from_ref(&b), 1000),
        Outcome::Returned(Value::I16(-301))
    );
    assert_trap(
        execute(&program, "read_signed", &[b], 1000),
        "sum argument type mismatch",
    );
    assert_trap(
        execute(&program, "read_unsigned", &[a], 1000),
        "sum argument type mismatch",
    );
}

#[test]
fn typed_sum_input_rejects_nonexistent_tag_wrong_payload_and_inactive_cells() {
    let program = source(GENERIC);
    let expected = param_name(&program, "inspect_i8");
    for (input, message) in [
        (tagged(expected, "Unknown", vec![]), "unknown sum variant"),
        (
            tagged(expected, "Some", vec![]),
            "sum argument payload shape mismatch",
        ),
        (
            tagged(expected, "Some", vec![Value::U8(7)]),
            "argument type mismatch",
        ),
        (
            tagged(expected, "None", vec![Value::I8(7)]),
            "sum argument payload shape mismatch",
        ),
    ] {
        assert_trap(execute(&program, "inspect_i8", &[input], 1000), message);
    }
    let mut malformed = program;
    let f = malformed
        .functions
        .iter_mut()
        .find(|f| f.name == "option_i8")
        .unwrap();
    if let Ty::Sum { variants, .. } = &mut f.ret {
        variants.push(variants[0].clone());
    } else {
        panic!()
    }
    assert_trap(
        execute(&malformed, "inspect_i8", &[], 1000),
        "unsupported aggregate return type",
    );
}

#[test]
fn generic_module_alias_constructors_contracts_and_matches_keep_concrete_identity() {
    let root = r#"
mod lib;
use crate::lib::Option as Maybe;
use crate::lib::wrap as pack;
use crate::lib::unwrap as unpack;
#[total] fn consume(x:Maybe<i16>)->i16
    ensures{!is_variant(x,Maybe::<i16>::Some)||result==payload(old(x),Maybe::<i16>::Some,0)}
    ensures{!is_variant(x,Maybe::<i16>::None)||result==0}
{
    match x {
        Maybe::<i16>::None=>{return 0;},
        Maybe::<i16>::Some(v)=>{return unpack::<i16>(Maybe::<i16>::Some(v),0);},
    }
}
fn main()->i16 ensures{result==-301} {
    let p:Maybe<i16> = pack::<i16>(-301);
    return consume(p);
}
"#;
    let lib = r#"
pub enum Option<T>{None,Some(T)}
#[total] pub fn wrap<T>(x:T)->Option<T>
    ensures{is_variant(result,Option::<T>::Some)&&payload(result,Option::<T>::Some,0)==old(x)}
{return Option::<T>::Some(x);}
#[total] pub fn unwrap<T>(x:Option<T>,default:T)->T
    ensures{!is_variant(x,Option::<T>::Some)||result==payload(old(x),Option::<T>::Some,0)}
    ensures{!is_variant(x,Option::<T>::None)||result==old(default)}
{match x{Option::<T>::Some(v)=>{return v;},Option::<T>::None=>{return default;},}}
"#;
    let units = [
        ModuleUnit {
            path: vec![],
            file: parse_module(root).unwrap(),
            offset: 0,
        },
        ModuleUnit {
            path: vec!["lib".into()],
            file: parse_module(lib).unwrap(),
            offset: 4096,
        },
    ];
    let ast = resolve_modules(&units).expect("module generic enum resolution");
    let linked = rable_mir::lower(&ast).expect("generic enum specialization");
    assert_eq!(
        execute(&linked, "main", &[], 5000),
        Outcome::Returned(Value::I16(-301))
    );
    let name = param_name(&linked, "consume");
    assert!(name.contains("Option"));
    assert_eq!(
        execute(&linked, "consume", &[tagged(name, "None", vec![])], 5000),
        Outcome::Returned(Value::I16(0))
    );
}

#[test]
fn wrong_specializations_and_unused_malformed_templates_reject_before_execution() {
    for source in [
        "enum Option<T>{None,Some(T)} fn main()->i8{let m:Option<i8> = Option::<u8>::Some(1);return 0;}",
        "enum Option<T>{None,Some(T)} fn main()->i8{match Option::<i8>::Some(1){Option::<u8>::Some(v)=>{return 0;},Option::<i8>::None=>{return 0;},}}",
        "enum Option<T>{None,Some(T)} #[total] fn f(x:Option<i8>)->i8 ensures{!is_variant(x,Option::<u8>::Some)}{return 0;}",
        "enum Option<T>{None,Some(T)} #[total] fn f(x:Option<i8>)->i8 ensures{payload(x,Option::<u8>::Some,0)==0}{return 0;}",
        "enum Broken<T>{Same,Same(T)} fn main()->i64{return 42;}",
        "enum Broken<T>{Wrong(Unknown)} fn main()->i64{return 42;}",
        "enum Broken<T>{Nested(Broken<T>)} fn main()->i64{return 42;}",
        "enum Boxed<T>{Data(T)} fn main()->i64{let bad:Boxed<[[i64;2];2]> = Boxed::<[[i64;2];2]>::Data([[1,2],[3,4]]);return 0;}",
    ] {
        let ast = parse(source).unwrap_or_else(|e| panic!("fixture syntax {source}: {e:?}"));
        assert!(
            rable_mir::lower(&ast).is_err(),
            "admitted malformed generic sum: {source}"
        );
    }
}

#[test]
fn newly_supported_owned_array_specialization_executes() {
    let p = source(
        "enum Boxed<T>{Data(T)} fn main()->i64{let x:Boxed<[i64;2]> = Boxed::<[i64;2]>::Data([1,42]);match x{Boxed::<[i64;2]>::Data(a)=>{return a[1];},}}",
    );
    assert_eq!(
        execute(&p, "main", &[], 1000),
        Outcome::Returned(Value::I64(42))
    );
}

#[test]
fn false_generic_postcondition_is_observed_on_actual_active_payload() {
    let program = source(
        r#"
enum Option<T>{None,Some(T)}
#[total] fn wrong<T>(x:T)->Option<T>
    requires{x==7}
    ensures{is_variant(result,Option::<T>::Some)&&payload(result,Option::<T>::Some,0)==old(x)}
{return Option::<T>::Some(42);}
#[total] fn replay(x:i64)->Option<i64> requires{x==7} {return wrong::<i64>(x);}
"#,
    );
    assert_trap(execute(&program, "replay", &[Value::I64(7)], 1000), "call ");
    assert_trap(
        execute(&program, "replay", &[Value::I64(7)], 1000),
        "postcondition false",
    );
}

#[test]
fn same_unit_enum_tags_from_distinct_scalar_instantiations_are_not_interchangeable() {
    let program = source(
        r#"
enum State<T>{Idle,Ready}
#[total] fn produce_signed()->State<i8>{return State::<i8>::Ready;}
#[total] fn produce_flag()->State<bool>{return State::<bool>::Ready;}
#[total] fn consume_signed(v:State<i8>)->bool {
    return is_variant(v,State::<i8>::Ready);
}
#[total] fn consume_flag(v:State<bool>)->bool {
    return is_variant(v,State::<bool>::Ready);
}
"#,
    );
    let name = |function: &str| {
        let f = program
            .functions
            .iter()
            .find(|f| f.name == function)
            .unwrap();
        let Ty::Enum { name, .. } = &f.ret else {
            panic!("unit-only generic enum must retain scalar enum representation")
        };
        name.clone()
    };
    let signed = name("produce_signed");
    let flag = name("produce_flag");
    assert_ne!(signed, flag);
    let a = Value::Enum {
        name: signed,
        variant: "Ready".into(),
    };
    let b = Value::Enum {
        name: flag,
        variant: "Ready".into(),
    };
    assert_eq!(
        execute(&program, "produce_signed", &[], 1000),
        Outcome::Returned(a.clone())
    );
    assert_eq!(
        execute(&program, "produce_flag", &[], 1000),
        Outcome::Returned(b.clone())
    );
    assert_eq!(
        execute(&program, "consume_signed", std::slice::from_ref(&a), 1000),
        Outcome::Returned(Value::Bool(true))
    );
    assert_eq!(
        execute(&program, "consume_flag", std::slice::from_ref(&b), 1000),
        Outcome::Returned(Value::Bool(true))
    );
    assert_trap(
        execute(&program, "consume_signed", &[b], 1000),
        "enum argument type mismatch",
    );
    assert_trap(
        execute(&program, "consume_flag", &[a], 1000),
        "enum argument type mismatch",
    );
}

#[test]
fn imported_root_generic_sum_name_does_not_capture_child_type_parameter() {
    // The root's nominal name T and the child's generic parameter T are
    // deliberately identical before namespace flattening. Wrapped is an
    // import alias referring to the root nominal, not to the scalar binder.
    let root = r#"
mod child;
use crate::child::wrap;
pub enum T<U>{None,Some(U)}
fn main()->i16 ensures{result==-301} {
    let v:T<i16> = wrap::<i16>(-301);
    match v {T::<i16>::Some(x)=>{return x;},T::<i16>::None=>{return 0;},}
}
"#;
    let child = r#"
use crate::T as Wrapped;
#[total] pub fn wrap<T>(x:T)->Wrapped<T>
    ensures{is_variant(result,Wrapped::<T>::Some)&&payload(result,Wrapped::<T>::Some,0)==old(x)}
{return Wrapped::<T>::Some(x);}
"#;
    let units = [
        ModuleUnit {
            path: vec![],
            file: parse_module(root).unwrap(),
            offset: 0,
        },
        ModuleUnit {
            path: vec!["child".into()],
            file: parse_module(child).unwrap(),
            offset: 4096,
        },
    ];
    let ast = resolve_modules(&units).expect("hygienic generic sum import");
    let linked = rable_mir::lower(&ast).expect("root nominal must not be captured");
    assert_eq!(
        execute(&linked, "main", &[], 5000),
        Outcome::Returned(Value::I16(-301))
    );
}

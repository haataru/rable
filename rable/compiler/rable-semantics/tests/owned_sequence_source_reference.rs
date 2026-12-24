//! Source-level correspondence tests for the separate closed finite
//! sequence profile. Expected values and ordinary outcomes are written
//! independently of source lowering and graph evaluation.
use rable_mir::Ty;
use rable_mir::owned_sequence::{SequenceProgram, Value, lower_source};
use rable_semantics::owned_sequence_reference::{
    Completion, Event, Fault, Incomplete, Report, run,
};
use rable_semantics::resource_reference::ReserveResponse as R;

const FUEL: u64 = 1_000_000;

fn lower(source: &str) -> (SequenceProgram, Vec<Option<Value>>) {
    let source = rable_syntax::parse(source).expect("parse source");
    lower_source(&source).expect("lower source")
}

fn observe(p: &SequenceProgram, schedule: &[R]) -> Report {
    run(p, schedule, FUEL).expect("checked typed graph")
}

fn returned(report: &Report, expected: Value) {
    assert_eq!(report.completion, Completion::Returned(Some(expected)));
    assert!(report.live.is_empty());
}

fn retired_prefix(report: &Report, expected: &[Value]) {
    let retired = report
        .steps
        .iter()
        .filter_map(|step| match &step.event {
            Event::Drop { retired } => Some(retired),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(retired.len(), 1);
    assert_eq!(retired[0].initialized, expected);
}

/// Independent scalar endpoints for all supported integer widths and bool.
/// Full push must preserve the exact first value; copying it and then
/// reassigning the source local cannot mutate the stored sequence.
#[test]
fn scalar_boundaries_exact_values_and_statuses() {
    let cases = [
        (
            "i8",
            "-128",
            "127",
            Ty::I8,
            Value::I8(i8::MIN),
            Value::I8(i8::MAX),
        ),
        (
            "i16",
            "-32768",
            "32767",
            Ty::I16,
            Value::I16(i16::MIN),
            Value::I16(i16::MAX),
        ),
        (
            "i32",
            "-2147483648",
            "2147483647",
            Ty::I32,
            Value::I32(i32::MIN),
            Value::I32(i32::MAX),
        ),
        (
            "i64",
            "-9223372036854775808",
            "9223372036854775807",
            Ty::I64,
            Value::I64(i64::MIN),
            Value::I64(i64::MAX),
        ),
        ("u8", "255", "0", Ty::U8, Value::U8(u8::MAX), Value::U8(0)),
        (
            "u16",
            "65535",
            "0",
            Ty::U16,
            Value::U16(u16::MAX),
            Value::U16(0),
        ),
        (
            "u32",
            "4294967295",
            "0",
            Ty::U32,
            Value::U32(u32::MAX),
            Value::U32(0),
        ),
        (
            "u64",
            "18446744073709551615",
            "0",
            Ty::U64,
            Value::U64(u64::MAX),
            Value::U64(0),
        ),
        (
            "bool",
            "true",
            "false",
            Ty::Bool,
            Value::Bool(true),
            Value::Bool(false),
        ),
    ];
    for (name, first, second, ty, a, b) in cases {
        let source = format!(
            r#"
#[verified] fn main()->{name} effects [Alloc]
ensures {{result=={first} || result=={second}}}
{{
    let mut v:Vec<{name}>=vec_empty::<{name}>();
    let reserved:bool=vec_try_reserve(&mut v,1);
    if reserved {{
        let mut item:{name}={first};
        let pushed:bool=vec_try_push(&mut v,item);
        item={second};
        let full:bool=vec_try_push(&mut v,item);
        if pushed {{
            if full {{vec_drop(v);return {second};}}
            else {{
                let w:Vec<{name}>=v;
                let x:{name}=vec_at(&w,0);
                vec_drop(w);
                return x;
            }}
        }} else {{vec_drop(v);return {second};}}
    }} else {{vec_drop(v);return {second};}}
}}"#
        );
        let (p, allowed) = lower(&source);
        assert_eq!(p.shapes[p.result.unwrap()], ty);
        assert_eq!(allowed, [Some(a.clone()), Some(b.clone())]);
        let success = observe(&p, &[R::Available]);
        returned(&success, a.clone());
        retired_prefix(&success, std::slice::from_ref(&a));
        let fail = observe(&p, &[R::Denied]);
        returned(&fail, b);
        retired_prefix(&fail, &[]);
        assert_eq!(success.reserves_consumed, 1);
        assert_eq!(fail.reserves_consumed, 1);
        let pushes: Vec<_> = success
            .steps
            .iter()
            .filter_map(|step| match &step.event {
                Event::Push { success, .. } => Some(*success),
                _ => None,
            })
            .collect();
        assert_eq!(pushes, [true, false]);
        let m = success
            .steps
            .iter()
            .find(|step| matches!(&step.event, Event::Move { .. }))
            .unwrap();
        let initial_identity = success.steps.first().unwrap().live[0].id;
        assert_eq!(m.live.len(), 1);
        assert_eq!(m.live[0].id, initial_identity);
        assert_eq!(m.live[0].initialized, [a]);
    }
}

/// Same bool local is simultaneously a pre-state copy operand and
/// a post-state status destination. The read precedes the status update.
#[test]
fn copy_operand_is_sampled_before_status_assignment() {
    let (p, _) = lower(
        r#"
#[verified] fn main()->bool effects [Alloc] ensures {result==true || result==false}
{
    let mut v:Vec<bool>=vec_empty::<bool>();
    let ready:bool=vec_try_reserve(&mut v,1);
    if ready {
        let mut flag:bool=false;
        flag=vec_try_push(&mut v,flag);
        if flag {
            flag=vec_try_push(&mut v,flag);
            if flag {vec_drop(v);return true;}
            else {
                let x:bool=vec_at(&v,0);
                vec_drop(v);
                return x;
            }
        } else {vec_drop(v);return true;}
    } else {vec_drop(v);return true;}
}"#,
    );
    let ok = observe(&p, &[R::Available]);
    returned(&ok, Value::Bool(false));
    retired_prefix(&ok, &[Value::Bool(false)]);
    let operations = ok
        .steps
        .iter()
        .filter_map(|step| match &step.event {
            Event::Push { value, success, .. } => Some((value.value.clone(), *success)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        operations,
        [(Value::Bool(false), true), (Value::Bool(true), false)]
    );
    returned(&observe(&p, &[R::Denied]), Value::Bool(true));
}

/// Separate owner scopes may shadow local names and consume different
/// identities, while a continuing CFG join retains only the original
/// peer. The shared const type resolution must use the exact specialization.
#[test]
fn generic_const_shape_branch_scopes_and_peer_frame() {
    let (p, allowed) = lower(
        r#"
const N:u64=2;
const X:i16=-7;
struct Sample<T,const N:u64>{reading:T,tag:[u8;N]}
#[verified] fn main()->Sample<i16,const N> effects [Alloc]
ensures {result==new Sample<i16,const N>{tag:[1,2],reading:-7}}
{
    let item:Sample<i16,const N>=new Sample<i16,const N>{tag:[1,2],reading:X};
    let mut mainbuf:Vec<Sample<i16,const N>>=vec_empty::<Sample<i16,const N>>();
    let reserved:bool=vec_try_reserve(&mut mainbuf,1);
    let mut peer:Vec<u16>=vec_empty::<u16>();
    let choose:bool=vec_try_reserve(&mut peer,1);
    if choose {
        let item:u16=65535;
        let done:bool=vec_try_push(&mut peer,item);
        let w:Vec<u16>=peer;
        vec_drop(w);
    } else {
        vec_drop(peer);
    }
    let mut observed:Sample<i16,const N>=item;
    if reserved {
        let good:bool=vec_try_push(&mut mainbuf,item);
        if good {
            let item:Sample<i16,const N>=new Sample<i16,const N>{reading:9,tag:[0,0]};
            observed=vec_at(&mainbuf,0);
        }
    }
    vec_drop(mainbuf);
    return observed;
}"#,
    );
    let result_shape = p.result.unwrap();
    let Ty::Record { name, fields } = &p.shapes[result_shape] else {
        panic!("record")
    };
    assert_eq!(
        fields,
        &[
            ("reading".into(), Ty::I16),
            ("tag".into(), Ty::Array(Box::new(Ty::U8), 2))
        ]
    );
    let exact = Value::Record {
        name: name.clone(),
        fields: vec![
            Value::I16(-7),
            Value::Array(vec![Value::U8(1), Value::U8(2)]),
        ],
    };
    assert_eq!(allowed, [Some(exact.clone())]);
    for a in [R::Available, R::Denied] {
        for b in [R::Available, R::Denied] {
            let r = observe(&p, &[a, b]);
            returned(&r, exact.clone());
            assert_eq!(r.reserves_consumed, 2);
            assert_eq!(r.peak_owners, 2);
            let peak = 3 * u64::from(a == R::Available) + u64::from(b == R::Available);
            assert_eq!(r.peak_cells, peak);
            let mut retired = r.steps.iter().filter_map(|s| match &s.event {
                Event::Drop { retired } => Some(retired),
                _ => None,
            });
            let peer = retired.next().unwrap();
            let primary = retired.next().unwrap();
            assert!(retired.next().is_none());
            assert_ne!(peer.id, primary.id);
            assert_eq!(
                peer.initialized,
                if b == R::Available {
                    vec![Value::U16(u16::MAX)]
                } else {
                    vec![]
                }
            );
            assert_eq!(primary.shape, result_shape);
            assert_eq!(
                primary.initialized,
                if a == R::Available {
                    vec![exact.clone()]
                } else {
                    vec![]
                }
            );
            // Removing the peer must leave the entire primary frame unchanged.
            let peer_drop = r
                .steps
                .iter()
                .position(|s| matches!(&s.event, Event::Drop { retired } if retired.id == peer.id))
                .unwrap();
            let old = r.steps[peer_drop - 1]
                .live
                .iter()
                .find(|s| s.id == primary.id)
                .unwrap();
            assert_eq!(
                r.steps[peer_drop].live.as_slice(),
                std::slice::from_ref(old)
            );
        }
    }
}

/// Source structural rejection is distinct from a concrete checked graph
/// that reaches a fault, unsupported bound or non-entailed return.
#[test]
fn rejection_and_non_proof_observations_are_distinct() {
    let source = r#"
#[verified] fn main()->u8 effects [Alloc] ensures {result==42}
{
    let mut v:Vec<u8>=vec_empty::<u8>();
    let ready:bool=vec_try_reserve(&mut v,1);
    if ready {
        let ok:bool=vec_try_push(&mut v,42);
        let value:u8=vec_at(&v,0);
        vec_drop(v);
        return value;
    } else {vec_drop(v);return 0;}
}"#;
    let (p, allowed) = lower(source);
    assert_eq!(allowed, [Some(Value::U8(42))]);
    returned(&observe(&p, &[R::Available]), Value::U8(42));
    // The result declaration does not magically validate the denials.
    returned(&observe(&p, &[R::Denied]), Value::U8(0));
    assert!(!allowed.contains(&Some(Value::U8(0))));
    let (p, _) = lower(&source.replace("vec_at(&v,0)", "vec_at(&v,1)"));
    assert_eq!(
        observe(&p, &[R::Available]).completion,
        Completion::Fault(Fault::IndexOutsidePrefix)
    );
    let (p, _) = lower(&source.replace("vec_try_reserve(&mut v,1)", "vec_try_reserve(&mut v,65)"));
    assert_eq!(
        observe(&p, &[R::Denied]).completion,
        Completion::Incomplete(Incomplete::OutsideProfile)
    );
    let (p, _) = lower(source);
    assert_eq!(
        observe(&p, &[]).completion,
        Completion::Incomplete(Incomplete::MissingReserveResponse)
    );

    let rejects = [
        source.replace("vec_at(&v,0)", "vec_at(&v,-1)"),
        source.replace("vec_at(&v,0)", "vec_at(&mut v,0)"),
        source.replace("vec_at(&v,0)", "vec_at(&v,0).field"),
        source.replace("return value;", "return v;"),
        source.replace("vec_drop(v);return 0;", "return 0;"),
        source.replace("vec_try_push(&mut v,42)", "vec_try_push(&mut v,256)"),
    ];
    for s in rejects {
        let parsed = rable_syntax::parse(&s).expect("rejected example parses");
        assert!(
            lower_source(&parsed).is_err(),
            "unexpected accepted source: {s}"
        );
    }
    // Empty values with the same representation are still different exact types.
    let parsed = rable_syntax::parse(
        r#"
#[verified] fn main()->[u8;0] effects [Alloc] ensures {result==[]}
{
    let mut v:Vec<[u8;0]>=vec_empty::<[u8;0]>();
    let a:[u16;0]=[];
    let ready:bool=vec_try_reserve(&mut v,1);
    let good:bool=vec_try_push(&mut v,a);
    vec_drop(v);
    return [];
}"#,
    )
    .unwrap();
    assert!(lower_source(&parsed).is_err());
}

//! Actual finite sequence source with direct initialized local.field
//! reads. Compare complete typed observations against independent pure
//! source; no native execution or proof token is claimed.
use rable_mir::Ty;
use rable_mir::owned_sequence as seq;
use rable_semantics::owned_sequence_reference::{
    Completion, Event, ModuleArgument, ModuleCompletion, ModuleEvent, ModuleResult, run, run_module,
};
use rable_semantics::resource_reference::ReserveResponse as R;
use rable_semantics::{Outcome, Value as PureValue, execute};

const FUEL: u64 = 65_536;
const PREFIX: &str = r#"
const N:u64=0;
struct Reading<T>{value:T,ready:bool}
struct Packet<T,const N:u64>{reading:Reading<T>,tag:u64,empty:[u8;N]}
"#;
const ORIGINAL: &str = "new Packet<i16,const N>{empty:[],tag:18446744073709551615,reading:new Reading<i16>{ready:true,value:-7}}";
const CHANGED: &str =
    "new Packet<i16,const N>{tag:0,empty:[],reading:new Reading<i16>{value:9,ready:false}}";

fn pure_expected() -> (Ty, PureValue) {
    let source = format!(
        r#"
{PREFIX}
#[total] fn construct()->Packet<i16,const N>{{return {ORIGINAL};}}
#[total] fn selected()->i16{{
 let mut packet:Packet<i16,const N>=construct();
 let reading:Reading<i16>=packet.reading;
 packet={CHANGED};
 return reading.value;
}}
"#
    );
    let parsed = rable_syntax::parse(&source).unwrap();
    let pure = rable_mir::lower(&parsed).unwrap();
    let ty = pure
        .functions
        .iter()
        .find(|f| f.name == "construct")
        .unwrap()
        .ret
        .clone();
    let Outcome::Returned(value) = execute(&pure, "selected", &[], FUEL) else {
        panic!()
    };
    assert_eq!(value, PureValue::I16(-7));
    (ty, value)
}

#[test]
fn actual_single_frame_some_fields_match_pure_ordinary_projection() {
    let source = format!(
        r#"
{PREFIX}
#[verified] fn main()->i16 effects [Alloc] ensures{{result==-7||result==0}}
{{
 let mut packet:Packet<i16,const N>={ORIGINAL};
 let mut v:Vec<Packet<i16,const N>>=vec_empty::<Packet<i16,const N>>();
 let reserved:bool=vec_try_reserve(&mut v,1);
 if reserved {{
  let pushed:bool=vec_try_push(&mut v,packet);
  match vec_try_pop(&mut v) {{
   Option::<Packet<i16,const N>>::Some(previous)=>{{
    let reading:Reading<i16>=previous.reading;
    packet={CHANGED};
    let selected:i16=reading.value;
    let tag:u64=previous.tag;
    let empty:[u8;0]=previous.empty;
    let marker:bool=reading.ready;
    vec_drop(v);
    return selected;
   }},
   Option::<Packet<i16,const N>>::None=>{{vec_drop(v);return 0;}},
  }}
 }} else {{vec_drop(v);return 0;}}
}}"#
    );
    let parsed = rable_syntax::parse(&source).unwrap();
    let (p, allowed) = seq::lower_source(&parsed).unwrap();
    assert_eq!(
        allowed,
        [Some(seq::Value::I16(-7)), Some(seq::Value::I16(0))]
    );
    let (ty, pure) = pure_expected();
    let Ty::Record { fields, .. } = &ty else {
        panic!()
    };
    let Ty::Record { name, .. } = &fields[0].1 else {
        panic!()
    };
    let sequence = run(&p, &[R::Available], FUEL).unwrap();
    assert_eq!(
        sequence.completion,
        Completion::Returned(Some(seq::Value::I16(-7)))
    );
    assert_eq!(pure, PureValue::I16(-7));
    let observed = sequence
        .steps
        .iter()
        .filter_map(|s| match &s.event {
            Event::Project {
                source,
                field,
                value,
                ..
            } => {
                let seq::LocalKind::Value(source_shape) = p.locals[*source].kind else {
                    panic!()
                };
                Some((
                    *field,
                    &p.shapes[source_shape],
                    &p.shapes[value.shape],
                    value.value.clone(),
                ))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        observed,
        [
            (
                0,
                &ty,
                &fields[0].1,
                seq::Value::Record {
                    name: name.clone(),
                    fields: vec![seq::Value::I16(-7), seq::Value::Bool(true)]
                }
            ),
            (0, &fields[0].1, &Ty::I16, seq::Value::I16(-7)),
            (1, &ty, &Ty::U64, seq::Value::U64(u64::MAX)),
            (
                2,
                &ty,
                &Ty::Array(Box::new(Ty::U8), 0),
                seq::Value::Array(vec![])
            ),
            (1, &fields[0].1, &Ty::Bool, seq::Value::Bool(true)),
        ]
    );
    assert!(sequence.live.is_empty());
    let denied = run(&p, &[R::Denied], FUEL).unwrap();
    assert_eq!(
        denied.completion,
        Completion::Returned(Some(seq::Value::I16(0)))
    );
    assert!(
        !denied
            .steps
            .iter()
            .any(|s| matches!(s.event, Event::Project { .. }))
    );
    assert!(denied.live.is_empty());
}

#[test]
fn actual_module_field_reads_feed_copy_arguments_result_and_collection() {
    let source = format!(
        r#"
{PREFIX}
#[verified] fn select(input:Reading<i16>)->i16 effects [] ensures{{result==-7}}
{{return input.value;}}
#[verified] fn visit(input:[u8;0]) effects [] ensures{{true}}{{return;}}
#[verified] fn main()->i16 effects [Alloc] ensures{{result==-7}}
{{
 let packet:Packet<i16,const N>={ORIGINAL};
 let mut v:Vec<u64>=vec_empty::<u64>();
 let reserved:bool=vec_try_reserve(&mut v,1);
 let selected:i16=select(packet.reading);
 visit(packet.empty);
 let pushed:bool=vec_try_push(&mut v,packet.tag);
 vec_drop(v);
 return selected;
}}"#
    );
    let parsed = rable_syntax::parse(&source).unwrap();
    let p = seq::lower_module(&parsed).unwrap();
    let (ty, pure) = pure_expected();
    let Ty::Record { fields, .. } = &ty else {
        panic!()
    };
    let Ty::Record { name, .. } = &fields[0].1 else {
        panic!()
    };
    let reading = seq::Value::Record {
        name: name.clone(),
        fields: vec![seq::Value::I16(-7), seq::Value::Bool(true)],
    };
    assert_eq!(pure, PureValue::I16(-7));
    let select = p.functions.iter().position(|f| f.name == "select").unwrap();
    let visit = p.functions.iter().position(|f| f.name == "visit").unwrap();
    for response in [R::Available, R::Denied] {
        let r = run_module(&p, &[response], FUEL).unwrap();
        assert_eq!(
            r.completion,
            ModuleCompletion::Returned(Some(seq::Value::I16(-7)))
        );
        assert_eq!(r.reserves_consumed, 1);
        let mut projections = Vec::new();
        let mut helper_results = Vec::new();
        let mut retained = None;
        for step in &r.steps {
            match &step.event {
                ModuleEvent::Operation(Event::Project { value, .. }) => {
                    projections.push(value.value.clone())
                }
                ModuleEvent::Call { callee, .. } if *callee == select => {
                    retained = Some(step.live.clone())
                }
                ModuleEvent::Return {
                    arguments,
                    value,
                    relation_holds,
                    ..
                } if step.site.function == select || step.site.function == visit => {
                    assert!(*relation_holds);
                    assert_eq!(&step.live, retained.as_ref().unwrap());
                    let [ModuleArgument::Copy(actual)] = arguments.as_slice() else {
                        panic!()
                    };
                    helper_results.push((step.site.function, actual.value.clone(), value.clone()));
                }
                ModuleEvent::Operation(Event::Push { value, success, .. }) => {
                    assert_eq!(value.value, seq::Value::U64(u64::MAX));
                    assert_eq!(*success, response == R::Available);
                }
                _ => (),
            }
        }
        assert_eq!(
            projections,
            [
                reading.clone(),
                seq::Value::I16(-7),
                seq::Value::Array(vec![]),
                seq::Value::U64(u64::MAX)
            ]
        );
        assert_eq!(helper_results.len(), 2);
        assert_eq!(helper_results[0].0, select);
        assert_eq!(helper_results[0].1, reading);
        assert!(
            matches!(&helper_results[0].2,ModuleResult::Copy(v) if v.value==seq::Value::I16(-7))
        );
        assert_eq!(
            helper_results[1],
            (visit, seq::Value::Array(vec![]), ModuleResult::Unit)
        );
        assert!(r.live.is_empty());
    }
}

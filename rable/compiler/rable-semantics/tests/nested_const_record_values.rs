//! Independent ordinary values from nested const-bearing record templates.
//! Multiple concrete instances coexist in the same source/type catalog;
//! equal layout never establishes equal nominal identity.
use rable_mir::Ty;
use rable_mir::owned_sequence as seq;
use rable_semantics::owned_sequence_reference::{Completion, Event, run};
use rable_semantics::resource_reference::ReserveResponse as R;
use rable_semantics::{Outcome, Value as PValue, execute};

const FUEL: u64 = 65_536;
const DECLS: &str = r#"
const ZERO:u64=0;
const TWO:u64=2;
const ALIAS:u64=TWO;
const FIXED:u64=1;
const N:u64=3;
struct Cell<T,const K:u64>{data:[T;K],live:bool}
struct Envelope<T,const N:u64>{direct:Cell<T,const N>,fixed:Cell<T,const FIXED>,tag:u8}
struct Bank<T,const N:u64>{rows:[Cell<T,const N>;2],env:Envelope<T,const N>,id:u16}
struct FixedEnvelope<T,const M:u64>{global_part:Cell<T,const N>,own_part:Cell<T,const M>}
"#;

const ZERO_I: &str = "new Envelope<i16,const ZERO>{tag:0,fixed:new Cell<i16,const FIXED>{live:false,data:[-1]},direct:new Cell<i16,const 0>{live:true,data:[]}}";
const ONE_I: &str = "new Envelope<i16,const 1>{fixed:new Cell<i16,const 1>{data:[42],live:false},tag:1,direct:new Cell<i16,const 1>{data:[-7],live:true}}";
const TWO_I: &str = "new Envelope<i16,const 2>{direct:new Cell<i16,const ALIAS>{data:[-32768,32767],live:true},tag:2,fixed:new Cell<i16,const FIXED>{data:[-12],live:true}}";
const ZERO_U: &str = "new Envelope<u16,const 0>{direct:new Cell<u16,const ZERO>{data:[],live:true},fixed:new Cell<u16,const FIXED>{data:[65535],live:false},tag:0}";

fn fields(ty: &Ty) -> &[(String, Ty)] {
    let Ty::Record { fields, .. } = ty else {
        panic!("expected record {ty:?}")
    };
    fields
}
fn record(ty: &Ty, values: Vec<PValue>) -> PValue {
    let Ty::Record { name, fields } = ty else {
        panic!()
    };
    assert_eq!(fields.len(), values.len());
    PValue::Record {
        name: name.clone(),
        fields: values,
    }
}
fn cell(ty: &Ty, items: Vec<PValue>, ready: bool) -> PValue {
    assert_eq!(
        fields(ty)
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["data", "live"]
    );
    record(ty, vec![PValue::Array(items), PValue::Bool(ready)])
}
fn envelope(ty: &Ty, items: Vec<PValue>, fixed: PValue, fixed_ready: bool, tag: u8) -> PValue {
    let f = fields(ty);
    assert_eq!(
        f.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>(),
        ["direct", "fixed", "tag"]
    );
    record(
        ty,
        vec![
            cell(&f[0].1, items, true),
            cell(&f[1].1, vec![fixed], fixed_ready),
            PValue::U8(tag),
        ],
    )
}
fn bank(ty: &Ty, n: u64) -> PValue {
    let f = fields(ty);
    assert_eq!(
        f.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>(),
        ["rows", "env", "id"]
    );
    let Ty::Array(row, 2) = &f[0].1 else { panic!() };
    let Ty::Array(inner, extent) = &fields(row)[0].1 else {
        panic!()
    };
    assert_eq!(**inner, Ty::I16);
    assert_eq!(*extent, n as usize);
    let (rows, env, id) = if n == 0 {
        (
            vec![cell(row, vec![], true), cell(row, vec![], false)],
            envelope(&f[1].1, vec![], PValue::I16(-1), false, 0),
            9,
        )
    } else {
        (
            vec![
                cell(row, vec![PValue::I16(1), PValue::I16(2)], true),
                cell(row, vec![PValue::I16(-3), PValue::I16(-4)], false),
            ],
            envelope(
                &f[1].1,
                vec![PValue::I16(i16::MIN), PValue::I16(i16::MAX)],
                PValue::I16(-12),
                true,
                2,
            ),
            42,
        )
    };
    record(ty, vec![PValue::Array(rows), env, PValue::U16(id)])
}
fn expected(i: usize, ty: &Ty) -> PValue {
    match i {
        0 => envelope(ty, vec![], PValue::I16(-1), false, 0),
        1 => envelope(ty, vec![PValue::I16(-7)], PValue::I16(42), false, 1),
        2 | 3 => envelope(
            ty,
            vec![PValue::I16(i16::MIN), PValue::I16(i16::MAX)],
            PValue::I16(-12),
            true,
            2,
        ),
        4 => envelope(ty, vec![], PValue::U16(u16::MAX), false, 0),
        5 => bank(ty, 0),
        6 => bank(ty, 2),
        7 => {
            let f = fields(ty);
            record(
                ty,
                vec![
                    cell(
                        &f[0].1,
                        vec![PValue::I16(1), PValue::I16(2), PValue::I16(3)],
                        true,
                    ),
                    cell(&f[1].1, vec![], false),
                ],
            )
        }
        _ => panic!(),
    }
}
fn convert(value: &seq::Value) -> PValue {
    use seq::Value as S;
    match value {
        S::I8(v) => PValue::I8(*v),
        S::I16(v) => PValue::I16(*v),
        S::I32(v) => PValue::I32(*v),
        S::I64(v) => PValue::I64(*v),
        S::U8(v) => PValue::U8(*v),
        S::U16(v) => PValue::U16(*v),
        S::U32(v) => PValue::U32(*v),
        S::U64(v) => PValue::U64(*v),
        S::Bool(v) => PValue::Bool(*v),
        S::Record { name, fields } => PValue::Record {
            name: name.clone(),
            fields: fields.iter().map(convert).collect(),
        },
        S::Array(items) => PValue::Array(items.iter().map(convert).collect()),
    }
}

type Case = (&'static str, &'static str, String);
type Sources = (Vec<Case>, String, String);

fn sources() -> Sources {
    let bank0 = format!(
        "new Bank<i16,const ZERO>{{id:9,env:{ZERO_I},rows:[new Cell<i16,const 0>{{data:[],live:true}},new Cell<i16,const ZERO>{{live:false,data:[]}}]}}"
    );
    let bank2 = format!(
        "new Bank<i16,const ALIAS>{{env:{TWO_I},rows:[new Cell<i16,const TWO>{{live:true,data:[1,2]}},new Cell<i16,const 2>{{data:[-3,-4],live:false}}],id:42}}"
    );
    let entries=vec![
        ("zero_i","Envelope<i16,const ZERO>",ZERO_I.into()),
        ("one_i","Envelope<i16,const 1>",ONE_I.into()),
        ("two_i","Envelope<i16,const TWO>",TWO_I.into()),
        ("two_alias","Envelope<i16,const ALIAS>",TWO_I.into()),
        ("zero_u","Envelope<u16,const ZERO>",ZERO_U.into()),
        ("bank_zero","Bank<i16,const ZERO>",bank0),
        ("bank_two","Bank<i16,const ALIAS>",bank2),
        ("global_zero","FixedEnvelope<i16,const ZERO>","new FixedEnvelope<i16,const 0>{own_part:new Cell<i16,const ZERO>{data:[],live:false},global_part:new Cell<i16,const N>{data:[1,2,3],live:true}}".into()),
    ];
    let pure_functions = entries
        .iter()
        .map(|(name, ty, literal)| format!("#[total] fn {name}()->{ty}{{return {literal};}}\n"))
        .collect::<String>();
    let pure_source = format!(
        r#"
{DECLS}{pure_functions}
#[total] fn same(x:Envelope<i16,const TWO>)->Envelope<i16,const ALIAS>{{return x;}}
#[total] fn identity<const N:u64>(x:FixedEnvelope<i16,const N>)->FixedEnvelope<i16,const N>{{return x;}}
#[total] fn capture()->FixedEnvelope<i16,const ZERO>{{return identity::<const ZERO>(global_zero());}}
"#
    );
    let local_definitions = entries
        .iter()
        .map(|(name, ty, literal)| format!("let {name}:{ty}={literal};\n"))
        .collect::<String>();
    let last = &entries[6].2;
    let sequence_source = format!(
        r#"
{DECLS}
#[verified] fn main()->Bank<i16,const TWO> effects [Alloc] ensures{{result=={last}}}
{{
{local_definitions}
 let alias_copy:Envelope<i16,const 2>=two_alias;
 let zero_cell:Cell<i16,const 0>=zero_i.direct;
 let empty:[i16;0]=zero_cell.data;
 let fixed:Cell<i16,const 1>=two_i.fixed;
 let rows:[Cell<i16,const ALIAS>;2]=bank_two.rows;
 let mut v:Vec<Bank<i16,const TWO>>=vec_empty::<Bank<i16,const ALIAS>>();
 let reserved:bool=vec_try_reserve(&mut v,1);
 if reserved {{
  let pushed:bool=vec_try_push(&mut v,bank_two);
  let picked:Bank<i16,const ALIAS>=vec_at(&v,0);
  vec_drop(v);
  return picked;
 }}else{{vec_drop(v);return bank_two;}}
}}"#
    );
    (entries, pure_source, sequence_source)
}

#[test]
fn nested_const_instantiations_share_exact_type_catalog_and_full_values() {
    let (entries, pure_source, sequence_source) = sources();
    let pure = rable_mir::lower(&rable_syntax::parse(&pure_source).unwrap()).unwrap();
    let exact = entries
        .iter()
        .map(|(name, _, _)| {
            pure.functions
                .iter()
                .find(|f| f.name == *name)
                .unwrap()
                .ret
                .clone()
        })
        .collect::<Vec<_>>();
    let values = exact
        .iter()
        .enumerate()
        .map(|(i, ty)| expected(i, ty))
        .collect::<Vec<_>>();
    for ((name, _, _), value) in entries.iter().zip(&values) {
        assert_eq!(
            execute(&pure, name, &[], FUEL),
            Outcome::Returned(value.clone())
        );
    }
    assert_eq!(
        execute(&pure, "same", std::slice::from_ref(&values[2]), FUEL),
        Outcome::Returned(values[3].clone())
    );
    assert_eq!(exact[2], exact[3]); // alias and literal specialization
    // A caller's const generic N must not capture the declaration's
    // global N when specializing FixedEnvelope<M=0>.
    assert_eq!(
        pure.functions
            .iter()
            .find(|f| f.name == "capture")
            .unwrap()
            .ret,
        exact[7]
    );
    assert_eq!(
        execute(&pure, "capture", &[], FUEL),
        Outcome::Returned(values[7].clone())
    );
    let fixed = fields(&exact[7]);
    assert_eq!(fields(&fixed[0].1)[0].1, Ty::Array(Box::new(Ty::I16), 3));
    assert_eq!(fields(&fixed[1].1)[0].1, Ty::Array(Box::new(Ty::I16), 0));
    assert_ne!(exact[0], exact[1]);
    assert_ne!(exact[1], exact[2]);
    assert_ne!(exact[0], exact[4]);
    assert_eq!(exact[0].record_layout(), exact[4].record_layout());
    // Parent const argument selects the declared child, while the
    // global fixed argument is identical across all i16 parents.
    for (i, n) in [(0, 0usize), (1, 1), (2, 2), (3, 2), (4, 0)] {
        let f = fields(&exact[i]);
        let cell_fields = fields(&f[0].1);
        assert_eq!(
            cell_fields[0].1,
            Ty::Array(Box::new(if i == 4 { Ty::U16 } else { Ty::I16 }), n)
        );
        assert_eq!(
            fields(&f[1].1)[0].1,
            Ty::Array(Box::new(if i == 4 { Ty::U16 } else { Ty::I16 }), 1)
        );
    }
    assert_eq!(fields(&exact[0])[1].1, fields(&exact[1])[0].1);
    assert_eq!(fields(&exact[2])[1].1, fields(&exact[0])[1].1);
    for (i, env) in [(5, 0), (6, 2)] {
        let f = fields(&exact[i]);
        assert_eq!(f[1].1, exact[env]);
        assert_eq!(
            f[0].1,
            Ty::Array(Box::new(fields(&exact[env])[0].1.clone()), 2)
        );
    }

    let parsed = rable_syntax::parse(&sequence_source).unwrap();
    let (p, allowed) = seq::lower_source(&parsed).unwrap();
    assert_eq!(p.shapes[p.result.unwrap()], exact[6]);
    for ty in &exact {
        assert_eq!(
            p.shapes.iter().filter(|t| *t == ty).count(),
            1,
            "shared exact catalog"
        );
    }
    assert_eq!(allowed.len(), 1);
    assert_eq!(convert(allowed[0].as_ref().unwrap()), values[6]);
    for response in [R::Available, R::Denied] {
        let report = run(&p, &[response], FUEL).unwrap();
        let Completion::Returned(Some(actual)) = &report.completion else {
            panic!("{report:?}")
        };
        assert_eq!(convert(actual), values[6]);
        assert_eq!(report.reserves_consumed, 1);
        assert!(report.live.is_empty());
        let copies = report
            .steps
            .iter()
            .filter_map(|s| match &s.event {
                Event::Copy { value, .. } => Some((&p.shapes[value.shape], convert(&value.value))),
                _ => None,
            })
            .take(entries.len())
            .collect::<Vec<_>>();
        assert_eq!(
            copies,
            exact.iter().zip(values.iter().cloned()).collect::<Vec<_>>()
        );
        let projections = report
            .steps
            .iter()
            .filter_map(|s| match &s.event {
                Event::Project { value, .. } => {
                    Some((&p.shapes[value.shape], convert(&value.value)))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        let PValue::Record {
            fields: zero_fields,
            ..
        } = &values[0]
        else {
            panic!()
        };
        let PValue::Record {
            fields: two_fields, ..
        } = &values[2]
        else {
            panic!()
        };
        let PValue::Record {
            fields: bank_fields,
            ..
        } = &values[6]
        else {
            panic!()
        };
        assert_eq!(
            projections,
            [
                (&fields(&exact[0])[0].1, zero_fields[0].clone()),
                (&Ty::Array(Box::new(Ty::I16), 0), PValue::Array(vec![])),
                (&fields(&exact[2])[1].1, two_fields[1].clone()),
                (&fields(&exact[6])[0].1, bank_fields[0].clone()),
            ]
        );
        let retired = report
            .steps
            .iter()
            .find_map(|s| match &s.event {
                Event::Drop { retired } => Some(retired),
                _ => None,
            })
            .unwrap();
        assert_eq!(retired.capacity, u64::from(response == R::Available));
        assert_eq!(
            retired.initialized.iter().map(convert).collect::<Vec<_>>(),
            if response == R::Available {
                vec![values[6].clone()]
            } else {
                vec![]
            }
        );
    }
}

#[test]
fn nested_child_nominal_and_const_mismatches_reject_both_source_profiles() {
    let wrong_const = ZERO_I.replace(
        "direct:new Cell<i16,const 0>{live:true,data:[]}",
        "direct:new Cell<i16,const 1>{live:true,data:[0]}",
    );
    let wrong_empty_type = ZERO_I.replace(
        "direct:new Cell<i16,const 0>{live:true,data:[]}",
        "direct:new Cell<u16,const 0>{live:true,data:[]}",
    );
    let wrong_fixed = ZERO_I.replace(
        "fixed:new Cell<i16,const FIXED>{live:false,data:[-1]}",
        "fixed:new Cell<i16,const 0>{live:false,data:[]}",
    );
    for literal in [wrong_const, wrong_empty_type, wrong_fixed] {
        assert_ne!(literal, ZERO_I);
        let source =
            format!("{DECLS} #[total] fn observe()->Envelope<i16,const ZERO>{{return {literal};}}");
        assert!(rable_mir::lower(&rable_syntax::parse(&source).unwrap()).is_err());
        let source = format!(
            "{DECLS} #[verified] fn main()->u8 effects [Alloc] ensures{{result==0}}{{let invalid:Envelope<i16,const ZERO>={literal}; let v:Vec<u8>=vec_empty::<u8>();vec_drop(v);return 0;}}"
        );
        assert!(seq::lower_source(&rable_syntax::parse(&source).unwrap()).is_err());
    }
}

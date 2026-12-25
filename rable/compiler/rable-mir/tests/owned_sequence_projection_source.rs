use rable_mir::Ty;
use rable_mir::owned_sequence::*;

fn lower(
    text: &str,
) -> Result<(SequenceProgram, Vec<Option<Value>>), Vec<rable_syntax::Diagnostic>> {
    lower_source(&rable_syntax::parse(text)?)
}
fn module(text: &str) -> Result<SequenceModule, Vec<rable_syntax::Diagnostic>> {
    lower_module(&rable_syntax::parse(text)?)
}
fn rejects(text: &str, needle: &str) {
    let diagnostics = lower(text).unwrap_err();
    assert!(
        diagnostics.iter().any(|d| d.message.contains(needle)),
        "expected {needle:?}, got {diagnostics:?} for {text}"
    );
}

const SINGLE: &str = r#"
struct Inner { number:i16 }
struct Sample<T,const N:u64>{active:bool,reading:T,meta:Inner,tags:[u8;N]}
#[verified] fn main()->i16 effects [Alloc] ensures{result==-7||result==0}
{
 let mut v:Vec<Sample<i16,const 0>>=vec_empty::<Sample<i16,const 0>>();
 let ok:bool=vec_try_reserve(&mut v,1);
 if ok {
  let added:bool=vec_try_push(&mut v,new Sample<i16,const 0>{tags:[],meta:new Inner{number:-3},reading:-7,active:true});
  match vec_try_pop(&mut v) {
   Option::<Sample<i16,const 0>>::Some(previous)=>{
    let tags:[u8;0]=previous.tags;
    let meta:Inner=previous.meta;
    let reading:i16=previous.reading;
    if previous.active {} else {vec_drop(v);return 0;}
    vec_drop(v);
    return previous.reading;
   },
   Option::<Sample<i16,const 0>>::None=>{vec_drop(v);return 0;},
  }
 } else {vec_drop(v);return 0;}
}
"#;

#[test]
fn direct_record_field_is_captured_in_exact_fresh_copy_slot() {
    let (p, returned) = lower(SINGLE).unwrap();
    assert_eq!(returned, [Some(Value::I16(-7)), Some(Value::I16(0))]);
    let project_ops: Vec<_> = p
        .blocks
        .iter()
        .flat_map(|b| &b.ops)
        .filter_map(|op| match op {
            Op::Project {
                source,
                field,
                dest,
            } => Some((*source, *field, *dest)),
            _ => None,
        })
        .collect();
    assert_eq!(
        project_ops.iter().map(|(_, f, _)| *f).collect::<Vec<_>>(),
        [3, 2, 1, 0, 1]
    );
    let expected = [
        Ty::Array(Box::new(Ty::U8), 0),
        Ty::Record {
            name: "Inner".into(),
            fields: vec![("number".into(), Ty::I16)],
        },
        Ty::I16,
        Ty::Bool,
        Ty::I16,
    ];
    for ((source, _, dest), ty) in project_ops.iter().zip(expected) {
        let LocalKind::Value(source_shape) = p.locals[*source].kind else {
            panic!()
        };
        let LocalDecl {
            kind: LocalKind::Value(dest_shape),
            mutable: false,
        } = p.locals[*dest]
        else {
            panic!()
        };
        assert!(matches!(p.shapes[source_shape], Ty::Record { .. }));
        assert_eq!(p.shapes[dest_shape], ty);
    }
    assert!(p.blocks.iter().any(|block| matches!(block.exit, Exit::Return(Some(Operand::Local(id))) if id == project_ops[4].2)));
    assert_eq!(check(&p).unwrap().peak_owners, 1);
    // The same builder operates on the separately checked module route.
    let m = module(SINGLE).unwrap();
    assert_eq!(m.functions[m.entry].blocks, p.blocks);
}

const MODULE: &str = r#"
struct Sample { number:i16, mark:[u8;0] }
#[verified] fn echo(v:i16)->i16 effects [] ensures{result==v}
{ return v; }
#[verified] fn visit(v:[u8;0]) effects [] ensures{true}
{ return; }
#[verified] fn main()->i16 effects [Alloc] ensures{result==-7||result==0}
{
 let item:Sample=new Sample{number:-7,mark:[]};
 let mut saved:i16=echo(item.number);
 visit(item.mark);
 let mut v:Vec<i16>=vec_empty::<i16>();
 let ready:bool=vec_try_reserve(&mut v,1);
 if ready {
  let pushed:bool=vec_try_push(&mut v,item.number);
  match vec_try_replace(&mut v,0,item.number) {
   Option::<i16>::Some(previous)=>{saved=echo(item.number);vec_drop(v);return saved;},
   Option::<i16>::None=>{vec_drop(v);return 0;},
  }
 } else {vec_drop(v);return 0;}
}
"#;

#[test]
fn projection_is_evaluated_before_copy_call_or_primitive_operand() {
    let p = module(MODULE).unwrap();
    let main = &p.functions[p.entry];
    let mut matched = 0;
    for b in &main.blocks {
        for window in b.ops.windows(2) {
            match window {
                [Op::Project { dest, .. }, Op::Call { args, .. }] => {
                    assert_eq!(args, &[CallArg::Copy(Operand::Local(*dest))]);
                    matched += 1;
                }
                [Op::Project { dest, .. }, Op::Push { value, .. }] => {
                    assert_eq!(value, &Operand::Local(*dest));
                    matched += 1;
                }
                _ => {}
            }
        }
        if let Exit::TryReplace { value, .. } = &b.exit {
            assert!(
                matches!(b.ops.last(), Some(Op::Project { dest, .. }) if value == &Operand::Local(*dest))
            );
            matched += 1;
        }
    }
    assert_eq!(matched, 5);
    assert_eq!(check_module(&p).unwrap().peak_owners, 1);
}

#[test]
fn narrow_ordinary_field_read_grammar_and_exact_type_unchanged() {
    rejects(
        &SINGLE.replace("previous.reading", "previous.missing"),
        "unknown field",
    );
    rejects(
        &SINGLE.replace(
            "let reading:i16=previous.reading;",
            "let reading:u16=previous.reading;",
        ),
        "exact copy value type",
    );
    rejects(
        &SINGLE.replace("previous.meta;", "previous.meta.number;"),
        "expected direct local",
    );
    rejects(
        &SINGLE.replace(
            "let reading:i16=previous.reading;",
            "let reading:i16=v.reading;",
        ),
        "not an owner",
    );
    rejects(
        &SINGLE.replace("return previous.reading;", "return reading.number;"),
        "copy record local",
    );
    rejects(
        &SINGLE.replace("return previous.reading;", "previous.reading=1;return 0;"),
        "expected direct local",
    );
    rejects(
        &SINGLE.replace("result==-7||result==0", "result==previous.reading"),
        "expected complete owned sequence literal",
    );
    rejects(
        &SINGLE.replace(
            "vec_drop(v);return 0;},\n  }",
            "vec_drop(v);return previous.reading;},\n  }",
        ),
        "unknown owned sequence local",
    );
}

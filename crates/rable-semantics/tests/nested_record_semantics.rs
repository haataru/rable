use rable_mir::{
    BasicBlock, Expr, ExprKind, Function, Local, ModuleUnit, Program, Terminator, Ty,
    resolve_modules,
};
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::{parse, parse_module};

fn source(source: &str) -> Program {
    let ast = parse(source).unwrap_or_else(|e| panic!("fixture syntax: {e:?}"));
    rable_mir::lower(&ast).unwrap_or_else(|e| panic!("fixture MIR: {e:?}"))
}
fn record_value(name: &str, fields: Vec<Value>) -> Value {
    Value::Record {
        name: name.into(),
        fields,
    }
}
fn record_ty(name: &str, fields: Vec<(&str, Ty)>) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: fields.into_iter().map(|(n, t)| (n.into(), t)).collect(),
    }
}
fn expr(ty: Ty, kind: ExprKind) -> Expr {
    Expr { ty, kind }
}
fn plain(ty: Ty, id: usize) -> Expr {
    expr(ty, ExprKind::Local(id))
}
fn field(ty: Ty, base: Expr, index: usize) -> Expr {
    expr(ty, ExprKind::Field(Box::new(base), index))
}
fn scalar(n: i128) -> Expr {
    expr(Ty::I64, ExprKind::Int(n))
}
fn local(ty: Ty, i: usize) -> Local {
    Local {
        name: format!("p{i}"),
        ty,
        mutable: false,
    }
}
fn basic(terminator: Terminator) -> BasicBlock {
    BasicBlock {
        statements: vec![],
        terminator,
        invariants: vec![],
        decreases: None,
    }
}
fn function(name: &str, params: Vec<Ty>, out: Expr) -> Function {
    let locals = params
        .into_iter()
        .enumerate()
        .map(|(i, ty)| local(ty, i))
        .collect::<Vec<_>>();
    Function {
        name: name.into(),
        params: (0..locals.len()).collect(),
        locals,
        ret: out.ty.clone(),
        entry: 0,
        blocks: vec![basic(Terminator::Return(out))],
        requires: vec![],
        ensures: vec![],
        total: true,
        verified: false,
    }
}
fn assert_trap(outcome: Outcome, expected: &str) {
    match outcome {
        Outcome::Trapped(reason) => assert!(reason.contains(expected), "{reason:?}"),
        actual => panic!("expected {expected:?}; got {actual:?}"),
    }
}

const NESTED: &str = r#"
struct Position{x:i16,y:u64}
struct Metadata{inner:Position,enabled:bool}
struct Envelope{meta:Metadata,tag:u8}
#[total] fn rebuild(p:Envelope)->Envelope
    ensures{result.meta.inner.x==old(p).meta.inner.x}
    ensures{result.meta.inner.y==old(p).meta.inner.y}
    ensures{result.meta.enabled!=old(p).meta.enabled}
    ensures{result.tag==old(p).tag}
{
    let mut copy:Envelope=p;
    copy=new Envelope{
        meta:new Metadata{inner:p.meta.inner,enabled:!p.meta.enabled},
        tag:p.tag
    };
    return copy;
}
#[total] fn observe(x:i16,y:u64,enabled:bool)->i16
    ensures{result==old(x)}
{
    let original:Envelope=new Envelope{meta:new Metadata{inner:new Position{x:x,y:y},enabled:enabled},tag:7};
    let previous:Position=original.meta.inner;
    let changed:Envelope=rebuild(original);
    if changed.meta.enabled!=original.meta.enabled && changed.meta.inner.y==previous.y && changed.tag==original.tag {
        return changed.meta.inner.x;
    }else{return 0;}
}
"#;

const FLAT: &str = r#"
struct Flat{x:i16,y:u64,enabled:bool,tag:u8}
#[total] fn rebuild(p:Flat)->Flat
    ensures{result.x==old(p).x}
    ensures{result.y==old(p).y}
    ensures{result.enabled!=old(p).enabled}
    ensures{result.tag==old(p).tag}
{return new Flat{x:p.x,y:p.y,enabled:!p.enabled,tag:p.tag};}
#[total] fn observe(x:i16,y:u64,enabled:bool)->i16
    ensures{result==old(x)}
{
    let original:Flat=new Flat{x:x,y:y,enabled:enabled,tag:7};
    let before:u64=original.y;
    let changed:Flat=rebuild(original);
    if changed.enabled!=original.enabled && changed.y==before && changed.tag==original.tag{
        return changed.x;
    }else{return 0;}
}
"#;

fn value(x: i16, y: u64, enabled: bool) -> Value {
    record_value(
        "Envelope",
        vec![
            record_value(
                "Metadata",
                vec![
                    record_value("Position", vec![Value::I16(x), Value::U64(y)]),
                    Value::Bool(enabled),
                ],
            ),
            Value::U8(7),
        ],
    )
}
#[test]
fn nested_record_calls_deep_copies_and_old_result_projections_match_manual_flattening() {
    let nested = source(NESTED);
    let flat = source(FLAT);
    for x in [i16::MIN, -301, 0, i16::MAX] {
        for y in [0, 1, u64::MAX] {
            for enabled in [false, true] {
                let args = [Value::I16(x), Value::U64(y), Value::Bool(enabled)];
                let expected = Outcome::Returned(Value::I16(x));
                assert_eq!(execute(&nested, "observe", &args, 5000), expected);
                assert_eq!(execute(&flat, "observe", &args, 5000), expected);
                assert_eq!(
                    execute(&nested, "rebuild", &[value(x, y, enabled)], 5000),
                    Outcome::Returned(value(x, y, !enabled))
                );
                let old = record_value(
                    "Flat",
                    vec![
                        Value::I16(x),
                        Value::U64(y),
                        Value::Bool(enabled),
                        Value::U8(7),
                    ],
                );
                let new = record_value(
                    "Flat",
                    vec![
                        Value::I16(x),
                        Value::U64(y),
                        Value::Bool(!enabled),
                        Value::U8(7),
                    ],
                );
                assert_eq!(
                    execute(&flat, "rebuild", &[old], 5000),
                    Outcome::Returned(new)
                );
            }
        }
    }
}

#[test]
fn nested_record_input_requires_exact_child_identity_shape_and_type() {
    let p = source(NESTED);
    let wrong_child = |child| {
        record_value(
            "Envelope",
            vec![
                record_value("Metadata", vec![child, Value::Bool(true)]),
                Value::U8(7),
            ],
        )
    };
    assert_trap(
        execute(
            &p,
            "rebuild",
            &[wrong_child(record_value(
                "Other",
                vec![Value::I16(-301), Value::U64(7)],
            ))],
            1000,
        ),
        "record argument type mismatch",
    );
    assert_trap(
        execute(
            &p,
            "rebuild",
            &[wrong_child(record_value(
                "Position",
                vec![Value::I16(-301)],
            ))],
            1000,
        ),
        "record argument type mismatch",
    );
    assert_trap(
        execute(
            &p,
            "rebuild",
            &[wrong_child(record_value(
                "Position",
                vec![Value::I16(-301), Value::I64(7)],
            ))],
            1000,
        ),
        "argument type mismatch",
    );
    assert_trap(
        execute(
            &p,
            "rebuild",
            &[wrong_child(Value::Array(vec![
                Value::I16(-301),
                Value::U64(7),
            ]))],
            1000,
        ),
        "argument type mismatch",
    );
}

fn leaf(name: &str, count: usize) -> (Ty, Value) {
    let fields = (0..count).map(|i| (format!("f{i}"), Ty::U8)).collect();
    (
        Ty::Record {
            name: name.into(),
            fields,
        },
        record_value(name, (0..count).map(|i| Value::U8(i as u8)).collect()),
    )
}
#[test]
fn recursive_record_abi_counts_flattened_words_not_immediate_fields() {
    let (a, av) = leaf("Left16", 16);
    let (b, bv) = leaf("Right16", 16);
    let outer = record_ty("ThirtyTwo", vec![("left", a.clone()), ("right", b.clone())]);
    let input = record_value("ThirtyTwo", vec![av.clone(), bv.clone()]);
    let mut f = function(
        "select",
        vec![outer.clone()],
        field(Ty::U8, field(b.clone(), plain(outer.clone(), 0), 1), 15),
    );
    let layout = outer.record_layout().unwrap();
    assert_eq!(layout.words, 32);
    assert_eq!((layout.fields[1].offset, layout.fields[1].words), (16, 16));

    // Call signature validation must also apply to real internal calls.
    let mut wrapper = function("wrapper", vec![outer.clone()], plain(Ty::U8, 1));
    wrapper.locals.push(local(Ty::U8, 1));
    wrapper.blocks[0]
        .statements
        .push(rable_mir::Statement::Call {
            function: "select".into(),
            dest: 1,
            args: vec![plain(outer.clone(), 0)],
        });
    let mut p = Program {
        functions: vec![f.clone(), wrapper],
    };
    assert_eq!(
        execute(&p, "wrapper", std::slice::from_ref(&input), 2000),
        Outcome::Returned(Value::U8(15))
    );
    // Add a 33rd word to the actual edge and signature.
    p.functions[0].locals.push(local(Ty::Bool, 1));
    p.functions[0].params.push(1);
    if let rable_mir::Statement::Call { args, .. } = &mut p.functions[1].blocks[0].statements[0] {
        args.push(expr(Ty::Bool, ExprKind::Bool(true)));
    }
    assert_trap(
        execute(&p, "wrapper", &[input], 2000),
        "call ABI word limit exceeded",
    );

    // A hidden output slot consumes another word. Two immediate children
    // of widths 16+15 admit exact 31 words, but 16+16 do not.
    let (smaller, smallv) = leaf("Right15", 15);
    let ty31 = record_ty("ThirtyOne", vec![("left", a), ("right", smaller)]);
    f = function("echo31", vec![ty31.clone()], plain(ty31, 0));
    let good = record_value("ThirtyOne", vec![av, smallv]);
    assert_eq!(
        execute(
            &Program { functions: vec![f] },
            "echo31",
            std::slice::from_ref(&good),
            2000
        ),
        Outcome::Returned(good)
    );
    f = function("echo32", vec![outer.clone()], plain(outer, 0));
    assert_trap(
        execute(&Program { functions: vec![f] }, "echo32", &[], 2000),
        "call ABI word limit exceeded",
    );
}

#[test]
fn bounded_depth_word_limit_and_nested_nominal_conflicts_fail_closed() {
    let mut ty = record_ty("Leaf", vec![("cell", Ty::I16)]);
    let mut v = record_value("Leaf", vec![Value::I16(-301)]);
    // Root depth 1 plus seven wrapping levels is the precise depth limit.
    for depth in 2..=8 {
        let name = format!("Level{depth}");
        ty = record_ty(&name, vec![("child", ty)]);
        v = record_value(&name, vec![v]);
    }
    assert_eq!(ty.record_layout().unwrap().depth, 8);
    let valid = function("echo", vec![ty.clone()], plain(ty.clone(), 0));
    assert_eq!(
        execute(
            &Program {
                functions: vec![valid]
            },
            "echo",
            std::slice::from_ref(&v),
            2000
        ),
        Outcome::Returned(v)
    );
    let too_deep = record_ty("Level9", vec![("child", ty)]);
    let mut f = function("run", vec![], scalar(42));
    f.locals.push(local(too_deep, 0));
    assert_trap(
        execute(&Program { functions: vec![f] }, "run", &[], 1000),
        "invalid record layout",
    );

    let a = leaf("Leaf16A", 16).0;
    let b = leaf("Leaf16B", 16).0;
    let too_wide = record_ty("ThirtyThree", vec![("a", a), ("b", b), ("extra", Ty::Bool)]);
    let mut f = function("run", vec![], scalar(42));
    f.locals.push(local(too_wide, 0));
    assert_trap(
        execute(&Program { functions: vec![f] }, "run", &[], 1000),
        "invalid record layout",
    );

    // A child declaration's nominal identity is global, not scoped to the
    // enclosing record. Contradictory layouts under distinct outer names
    // trap even when none of these locals is used.
    let left = record_ty(
        "OuterA",
        vec![("child", record_ty("Child", vec![("x", Ty::I8)]))],
    );
    let right = record_ty(
        "OuterB",
        vec![("child", record_ty("Child", vec![("x", Ty::U8)]))],
    );
    let mut f = function("run", vec![], scalar(42));
    f.locals.extend([local(left, 0), local(right, 1)]);
    assert_trap(
        execute(&Program { functions: vec![f] }, "run", &[], 1000),
        "inconsistent nominal record layout",
    );

    for invalid in [
        Ty::Array(Box::new(Ty::I64), 0),
        Ty::Slice(Box::new(Ty::I64)),
        Ty::Ref {
            mutable: false,
            inner: Box::new(Ty::Array(Box::new(Ty::I64), 1)),
        },
        Ty::Enum {
            name: "Mode".into(),
            variants: vec!["A".into()],
        },
        Ty::Sum {
            name: "Maybe".into(),
            variants: vec![("None".into(), vec![]), ("Some".into(), vec![Ty::I64])],
        },
        Ty::Unit,
    ] {
        let mut f = function("run", vec![], scalar(42));
        f.locals
            .push(local(record_ty("Bad", vec![("field", invalid)]), 0));
        assert_trap(
            execute(&Program { functions: vec![f] }, "run", &[], 1000),
            "invalid record layout",
        );
    }
}

#[test]
fn dead_nested_field_retyping_index_and_constructor_fail_before_execution() {
    let child = record_ty("Child", vec![("x", Ty::I64), ("y", Ty::U8)]);
    let parent = record_ty("Parent", vec![("child", child.clone()), ("flag", Ty::Bool)]);
    let input = plain(parent.clone(), 0);
    for (malformed, expected) in [
        (
            field(Ty::I64, input.clone(), 2),
            "record field index out of range",
        ),
        (
            field(Ty::I64, input.clone(), 0),
            "record field type mismatch",
        ),
        (
            expr(
                parent.clone(),
                ExprKind::Record(vec![expr(Ty::Bool, ExprKind::Bool(false))]),
            ),
            "record field type mismatch",
        ),
        (
            plain(
                record_ty("Other", vec![("child", child.clone()), ("flag", Ty::Bool)]),
                0,
            ),
            "record local type mismatch",
        ),
        (
            expr(
                Ty::Bool,
                ExprKind::Binary(
                    rable_mir::BinOp::Eq,
                    Box::new(input.clone()),
                    Box::new(input.clone()),
                ),
            ),
            "equality type mismatch",
        ),
    ] {
        let mut f = function("run", vec![parent.clone()], scalar(42));
        f.blocks.push(basic(Terminator::Return(malformed)));
        assert_trap(
            execute(&Program { functions: vec![f] }, "run", &[], 1000),
            expected,
        );
    }
}

#[test]
fn nested_generic_record_fields_preserve_module_alias_and_effectful_constructor_order() {
    let root = r#"
mod model;
use crate::model::Box as Container;
use crate::model::Meta;
#[total] fn mutate(r:&mut [i16;1])->i16
    ensures{(*r)[0]==42}
    ensures{result==1}
{(*r)[0]=42;return 1;}
fn main()->i16 ensures{result==36} {
    let mut data:[i16;1]=[-7];
    let captured:Meta=new Meta{child:new Container<i16>{value:data[0]},later:mutate(&mut data)};
    return captured.child.value+captured.later+data[0];
}
"#;
    let model = r#"
pub struct Box<T>{value:T}
pub struct Meta{child:Box<i16>,later:i16}
"#;
    let units = [
        ModuleUnit {
            path: vec![],
            file: parse_module(root).unwrap(),
            offset: 0,
        },
        ModuleUnit {
            path: vec!["model".into()],
            file: parse_module(model).unwrap(),
            offset: 4096,
        },
    ];
    let ast = resolve_modules(&units).expect("nested generic record module");
    let linked = rable_mir::lower(&ast).expect("nested generic record lowering");
    assert_eq!(
        execute(&linked, "main", &[], 3000),
        Outcome::Returned(Value::I16(36))
    );
}

#[test]
fn wrong_nested_postcondition_reports_actual_false_observation() {
    let p = source(
        r#"
struct Child{x:i16}
struct Parent{child:Child}
#[total] fn wrong(p:Parent)->Parent
    ensures{result.child.x==old(p).child.x}
{return new Parent{child:new Child{x:42}};}
"#,
    );
    let old = record_value(
        "Parent",
        vec![record_value("Child", vec![Value::I16(-301)])],
    );
    assert_trap(execute(&p, "wrong", &[old], 1000), "postcondition false");
}

#[test]
fn global_record_declaration_budget_includes_nested_child_identities() {
    // Each of 512 outer records embeds a distinct child. The full catalog
    // has exactly 1024 entries even though the locals list has half as many.
    let mut f = function("run", vec![], scalar(42));
    for i in 0..512 {
        let child = record_ty(&format!("Child{i}"), vec![("x", Ty::I8)]);
        f.locals.push(local(
            record_ty(&format!("Outer{i}"), vec![("child", child)]),
            i,
        ));
    }
    assert_eq!(
        execute(
            &Program {
                functions: vec![f.clone()]
            },
            "run",
            &[],
            1000
        ),
        Outcome::Returned(Value::I64(42))
    );
    f.locals
        .push(local(record_ty("Extra", vec![("x", Ty::I8)]), 512));
    assert_trap(
        execute(&Program { functions: vec![f] }, "run", &[], 1000),
        "record declaration limit exceeded",
    );
}

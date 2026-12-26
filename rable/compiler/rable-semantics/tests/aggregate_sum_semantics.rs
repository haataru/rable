use rable_mir::{
    BasicBlock, BinOp, Expr, ExprKind, Function, Local, Place, Program, Statement, Terminator, Ty,
};
use rable_semantics::{Outcome, Value, execute};

fn record(name: &str, fields: Vec<(&str, Ty)>) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: fields.into_iter().map(|(n, t)| (n.into(), t)).collect(),
    }
}
fn array(t: Ty, n: usize) -> Ty {
    Ty::Array(Box::new(t), n)
}
fn sum(name: &str, variants: Vec<(&str, Vec<Ty>)>) -> Ty {
    Ty::Sum {
        name: name.into(),
        variants: variants.into_iter().map(|(n, t)| (n.into(), t)).collect(),
    }
}
fn slot() -> Ty {
    record("Slot", vec![("generation", Ty::U8), ("used", Ty::Bool)])
}
fn table() -> Ty {
    record(
        "Table",
        vec![("slots", array(slot(), 2)), ("marker", Ty::I16)],
    )
}
fn reply() -> Ty {
    sum(
        "Reply",
        vec![
            ("Empty", vec![]),
            ("Ready", vec![table()]),
            ("Bytes", vec![array(Ty::U16, 2)]),
            ("Zero", vec![array(slot(), 0)]),
        ],
    )
}
fn slot_value(generation: u8, used: bool) -> Value {
    Value::Record {
        name: "Slot".into(),
        fields: vec![Value::U8(generation), Value::Bool(used)],
    }
}
fn table_value(gens: [u8; 2], used: [bool; 2], marker: i16) -> Value {
    Value::Record {
        name: "Table".into(),
        fields: vec![
            Value::Array(
                gens.into_iter()
                    .zip(used)
                    .map(|(g, u)| slot_value(g, u))
                    .collect(),
            ),
            Value::I16(marker),
        ],
    }
}
fn value(variant: &str, fields: Vec<Value>) -> Value {
    Value::Sum {
        name: "Reply".into(),
        variant: variant.into(),
        fields,
    }
}
fn e(ty: Ty, kind: ExprKind) -> Expr {
    Expr { ty, kind }
}
fn num(ty: Ty, n: i128) -> Expr {
    e(ty, ExprKind::Int(n))
}
fn local(ty: &Ty, id: usize) -> Expr {
    e(ty.clone(), ExprKind::Local(id))
}
fn tag(ty: &Ty, base: ExprKind) -> Expr {
    e(Ty::U64, ExprKind::SumTag(Box::new(e(ty.clone(), base))))
}
fn payload(ty: &Ty, base: ExprKind, variant: usize, field: usize, ret: Ty) -> Expr {
    e(
        ret,
        ExprKind::SumField {
            base: Box::new(e(ty.clone(), base)),
            variant,
            field,
        },
    )
}
fn bin(op: BinOp, a: Expr, b: Expr) -> Expr {
    e(Ty::Bool, ExprKind::Binary(op, Box::new(a), Box::new(b)))
}
fn block(stmts: Vec<Statement>, out: Expr) -> BasicBlock {
    BasicBlock {
        statements: stmts,
        terminator: Terminator::Return(out),
        invariants: vec![],
        decreases: None,
    }
}
fn function(out: Expr) -> Function {
    Function {
        name: "run".into(),
        locals: vec![],
        params: vec![],
        ret: out.ty.clone(),
        entry: 0,
        blocks: vec![block(vec![], out)],
        requires: vec![],
        ensures: vec![],
        total: true,
        verified: false,
    }
}
fn decl(name: &str, ty: Ty, mutable: bool) -> Local {
    Local {
        name: name.into(),
        ty,
        mutable,
    }
}
fn p(f: Function) -> Program {
    Program { functions: vec![f] }
}
fn trap(p: &Program, args: &[Value], expected: &str) {
    match execute(p, "run", args, 10_000) {
        Outcome::Trapped(s) => assert!(s.contains(expected), "{s:?}, wanted {expected:?}"),
        actual => panic!("{actual:?}, wanted {expected:?}"),
    }
}
#[test]
fn active_recursive_values_and_empty_payload_identity_roundtrip() {
    let ty = reply();
    let layout = ty.sum_layout().unwrap();
    assert!(!layout.scalar_only);
    assert_eq!(layout.words, 8); // tag + Table's 5 words + Bytes' 2 + empty array
    assert_eq!(
        (
            layout.variants[1].fields[0].offset,
            layout.variants[1].fields[0].words
        ),
        (1, 5)
    );
    assert_eq!(
        (
            layout.variants[2].fields[0].offset,
            layout.variants[2].fields[0].words
        ),
        (6, 2)
    );
    assert_eq!(
        (
            layout.variants[3].fields[0].offset,
            layout.variants[3].fields[0].words
        ),
        (8, 0)
    );
    let mut f = function(local(&ty, 0));
    f.locals.push(decl("v", ty.clone(), false));
    f.params = vec![0];
    f.ensures.push(bin(
        BinOp::Eq,
        tag(&ty, ExprKind::Result),
        tag(&ty, ExprKind::Old(0)),
    ));
    let prog = p(f);
    let bytes = rable_mir::encode_program(&prog).unwrap();
    let decoded = rable_mir::decode_program(&bytes).unwrap();
    assert_eq!(decoded, prog);
    for marker in [i16::MIN, -301, 0, i16::MAX] {
        for mask in 0..4 {
            let active = [mask & 1 != 0, mask & 2 != 0];
            for v in [
                value("Ready", vec![table_value([0, 255], active, marker)]),
                value("Empty", vec![]),
                value(
                    "Bytes",
                    vec![Value::Array(vec![Value::U16(0), Value::U16(65535)])],
                ),
                value("Zero", vec![Value::Array(vec![])]),
            ] {
                let out = Outcome::Returned(v.clone());
                assert_eq!(execute(&prog, "run", std::slice::from_ref(&v), 1000), out);
                assert_eq!(
                    execute(&decoded, "run", std::slice::from_ref(&v), 1000),
                    out
                );
            }
        }
    }
    trap(
        &prog,
        &[value("Empty", vec![Value::Array(vec![])])],
        "sum argument payload shape mismatch",
    );
    trap(
        &prog,
        &[value("Zero", vec![])],
        "sum argument payload shape mismatch",
    );
    trap(
        &prog,
        &[value("Zero", vec![Value::Array(vec![slot_value(1, true)])])],
        "argument type mismatch",
    );
    trap(
        &prog,
        &[value(
            "Bytes",
            vec![Value::Array(vec![Value::U8(0), Value::U8(1)])],
        )],
        "argument type mismatch",
    );
    trap(
        &prog,
        &[value(
            "Ready",
            vec![Value::Record {
                name: "Wrong".into(),
                fields: vec![],
            }],
        )],
        "record argument type mismatch",
    );
    trap(&prog, &[value("Unknown", vec![])], "unknown sum variant");
}

#[test]
fn aggregate_projection_checks_tag_before_access_even_in_specs_and_replays_false_post() {
    let ty = reply();
    let projection = payload(&ty, ExprKind::Local(0), 1, 0, table());
    let marker = e(Ty::I16, ExprKind::Field(Box::new(projection), 1));
    let mut f = function(marker.clone());
    f.locals.push(decl("v", ty.clone(), false));
    f.params.push(0);
    let prog = p(f);
    let nonready = value(
        "Bytes",
        vec![Value::Array(vec![Value::U16(1), Value::U16(2)])],
    );
    trap(
        &prog,
        std::slice::from_ref(&nonready),
        "sum payload variant mismatch",
    );
    let ready = value("Ready", vec![table_value([17, 5], [false, true], -301)]);
    assert_eq!(
        execute(&prog, "run", std::slice::from_ref(&ready), 1000),
        Outcome::Returned(Value::I16(-301))
    );

    let mut f = function(num(Ty::I16, 0));
    f.locals.push(decl("v", ty.clone(), false));
    f.params.push(0);
    let compare = bin(BinOp::Eq, marker, num(Ty::I16, 0));
    f.ensures = vec![compare.clone()];
    trap(
        &p(f.clone()),
        std::slice::from_ref(&nonready),
        "sum payload variant mismatch",
    );
    f.ensures = vec![bin(
        BinOp::Or,
        bin(BinOp::Ne, tag(&ty, ExprKind::Local(0)), num(Ty::U64, 1)),
        compare,
    )];
    assert_eq!(
        execute(&p(f.clone()), "run", std::slice::from_ref(&nonready), 1000),
        Outcome::Returned(Value::I16(0))
    );
    trap(&p(f), &[ready], "postcondition false");
}

#[test]
fn inactive_nominal_children_and_zero_width_payloads_validate_full_layout() {
    let layout = reply();
    let conflict = record("Slot", vec![("generation", Ty::I16), ("used", Ty::Bool)]);
    let direct = |bad: Ty| {
        let mut f = function(num(Ty::I64, 0));
        f.locals = vec![
            decl("sum", layout.clone(), false),
            decl("other", bad, false),
        ];
        p(f)
    };
    trap(
        &direct(conflict.clone()),
        &[],
        "inconsistent nominal record layout",
    );
    // Conflict hiding in a zero-length element declaration of an
    // unrelated sum is still invalid even if neither variant is used.
    trap(
        &direct(sum("Other", vec![("Zero", vec![array(conflict, 0)])])),
        &[],
        "inconsistent nominal record layout",
    );
    for invalid in [
        sum("Wide", vec![("A", vec![array(slot(), 16)])]), // 1+32
        sum(
            "IndirectNested",
            vec![("A", vec![array(layout.clone(), 1)])],
        ),
        sum("NestedArray", vec![("A", vec![array(array(Ty::U8, 1), 1)])]),
        sum(
            "Reference",
            vec![(
                "A",
                vec![Ty::Ref {
                    mutable: false,
                    inner: Box::new(array(Ty::U8, 1)),
                }],
            )],
        ),
        sum("Unit", vec![("A", vec![Ty::Unit])]),
        sum("EmptyDeclaration", vec![("A", vec![])]),
        sum("Many", vec![("A", vec![array(slot(), 0); 16])]),
        sum(
            "BadElement",
            vec![("A", vec![array(record("Broken", vec![]), 0)])],
        ),
        sum(
            "SelfNominal",
            vec![(
                "A",
                vec![array(record("SelfNominal", vec![("a", Ty::I64)]), 0)],
            )],
        ),
    ] {
        let mut f = function(num(Ty::I64, 0));
        f.locals.push(decl("invalid", invalid, false));
        trap(&p(f), &[], "invalid sum layout");
    }
}

#[test]
fn aggregate_sum_equality_is_not_inferred_even_for_zero_payload_words_or_dead_nodes() {
    let ty = sum(
        "Marker",
        vec![("Absent", vec![]), ("Present", vec![array(slot(), 0)])],
    );
    let l = e(
        ty.clone(),
        ExprKind::SumVariant {
            variant: 0,
            fields: vec![],
        },
    );
    for op in [BinOp::Eq, BinOp::Ne] {
        let mut f = function(num(Ty::I64, 0));
        let out = bin(op, l.clone(), l.clone());
        f.blocks.push(block(vec![], out));
        trap(&p(f), &[], "equality type mismatch");
    }
    // Preserve scalar-only equality rather than banning all sums.
    let scalar = sum(
        "Scalar",
        vec![("Absent", vec![]), ("Present", vec![Ty::U8])],
    );
    let l = e(
        scalar.clone(),
        ExprKind::SumVariant {
            variant: 1,
            fields: vec![num(Ty::U8, 7)],
        },
    );
    assert_eq!(
        execute(&p(function(bin(BinOp::Eq, l.clone(), l))), "run", &[], 1000),
        Outcome::Returned(Value::Bool(true))
    );
}

#[test]
fn exact_sum_abi_words_include_inactive_slots_and_hidden_result_word() {
    let full = sum(
        "Wide",
        vec![("Empty", vec![]), ("Data", vec![array(Ty::U8, 31)])],
    );
    let trimmed = sum(
        "Small",
        vec![("Empty", vec![]), ("Data", vec![array(Ty::U8, 30)])],
    );
    for (ty, words) in [(full.clone(), 32), (trimmed, 31)] {
        assert_eq!(ty.sum_layout().unwrap().words, words);
        let mut f = function(local(&ty, 0));
        f.locals.push(decl("v", ty.clone(), false));
        f.params.push(0);
        let Ty::Sum { name, .. } = ty else {
            unreachable!()
        };
        let v = Value::Sum {
            name,
            variant: "Empty".into(),
            fields: vec![],
        };
        if words == 32 {
            trap(&p(f), &[v], "call ABI word limit exceeded");
        } else {
            assert_eq!(
                execute(&p(f), "run", std::slice::from_ref(&v), 1000),
                Outcome::Returned(v)
            );
        }
    }
    let mut callee = function(tag(&full, ExprKind::Local(0)));
    callee.name = "read".into();
    callee.locals.push(decl("v", full.clone(), false));
    callee.params.push(0);
    let mut caller = function(local(&Ty::U64, 1));
    caller.locals = vec![decl("v", full.clone(), false), decl("out", Ty::U64, false)];
    caller.params.push(0);
    caller.blocks[0].statements.push(Statement::Call {
        function: "read".into(),
        dest: 1,
        args: vec![local(&full, 0)],
    });
    let prog = Program {
        functions: vec![callee, caller],
    };
    assert_eq!(
        execute(
            &prog,
            "run",
            &[Value::Sum {
                name: "Wide".into(),
                variant: "Empty".into(),
                fields: vec![]
            }],
            1000
        ),
        Outcome::Returned(Value::U64(0))
    );
}

#[test]
fn malformed_aggregate_payload_annotations_reject_even_when_unreachable() {
    let ty = reply();
    let wrong_variant = e(
        ty.clone(),
        ExprKind::SumVariant {
            variant: 999,
            fields: vec![],
        },
    );
    let wrong_payload = e(
        ty.clone(),
        ExprKind::SumVariant {
            variant: 1,
            fields: vec![num(Ty::U8, 0)],
        },
    );
    let zero_missing = e(
        ty.clone(),
        ExprKind::SumVariant {
            variant: 3,
            fields: vec![],
        },
    );
    let empty = ExprKind::SumVariant {
        variant: 0,
        fields: vec![],
    };
    for (wrong, expected) in [
        (wrong_variant, "sum variant out of range"),
        (wrong_payload, "sum constructor payload type mismatch"),
        (zero_missing, "sum constructor payload type mismatch"),
        (
            payload(&ty, empty.clone(), 1, 1, table()),
            "sum payload field index out of range",
        ),
        (
            payload(&ty, empty.clone(), 1, 0, array(slot(), 2)),
            "sum payload field type mismatch",
        ),
    ] {
        let mut f = function(num(Ty::I64, 0));
        f.blocks.push(block(vec![], wrong));
        trap(&p(f), &[], expected);
    }
}

#[test]
fn active_aggregate_projection_is_owned_copy_not_an_alias_to_sum() {
    fn generations(base: Expr, index: u64) -> Expr {
        let arr = e(array(slot(), 2), ExprKind::Field(Box::new(base), 0));
        let cell = e(
            slot(),
            ExprKind::Index(Box::new(arr), Box::new(num(Ty::U64, index.into()))),
        );
        e(Ty::U8, ExprKind::Field(Box::new(cell), 0))
    }
    let ty = reply();
    let mut f = function(e(
        ty.clone(),
        ExprKind::SumVariant {
            variant: 1,
            fields: vec![local(&table(), 1)],
        },
    ));
    f.locals = vec![
        decl("input", ty.clone(), false),
        decl("copy", table(), true),
    ];
    f.params = vec![0];
    f.requires = vec![bin(
        BinOp::Eq,
        tag(&ty, ExprKind::Local(0)),
        num(Ty::U64, 1),
    )];
    f.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(1),
            value: payload(&ty, ExprKind::Local(0), 1, 0, table()),
        },
        Statement::Assign {
            place: Place::FieldIndex {
                local: 1,
                path: vec![0],
                index: num(Ty::U64, 0),
            },
            value: e(
                slot(),
                ExprKind::Record(vec![num(Ty::U8, 42), e(Ty::Bool, ExprKind::Bool(true))]),
            ),
        },
    ];
    let current = payload(&ty, ExprKind::Local(0), 1, 0, table());
    let old = payload(&ty, ExprKind::Old(0), 1, 0, table());
    let result = payload(&ty, ExprKind::Result, 1, 0, table());
    f.ensures = vec![
        bin(
            BinOp::Eq,
            generations(current, 0),
            generations(old.clone(), 0),
        ),
        bin(BinOp::Eq, generations(result.clone(), 0), num(Ty::U8, 42)),
        bin(BinOp::Eq, generations(result, 1), generations(old, 1)),
    ];
    let prog = p(f.clone());
    for first in [0, 7, 255] {
        for second in [0, 99, 255] {
            for active in [false, true] {
                let input = value(
                    "Ready",
                    vec![table_value([first, second], [false, active], -301)],
                );
                assert_eq!(
                    execute(&prog, "run", std::slice::from_ref(&input), 10_000),
                    Outcome::Returned(value(
                        "Ready",
                        vec![table_value([42, second], [true, active], -301)]
                    ))
                );
            }
        }
    }
    f.ensures.push(bin(
        BinOp::Eq,
        generations(payload(&ty, ExprKind::Result, 1, 0, table()), 0),
        generations(payload(&ty, ExprKind::Old(0), 1, 0, table()), 0),
    ));
    trap(
        &p(f),
        &[value(
            "Ready",
            vec![table_value([7, 9], [false, false], -301)],
        )],
        "postcondition false",
    );
}

#[test]
fn actual_source_match_and_payload_copy_with_nominal_arrays_constants_and_old() {
    let source = r#"
const CAP:u64=2;
struct Slot{generation:u8,used:bool}
struct Table{slots:[Slot;CAP],marker:i16}
enum Reply{Empty,Ready(Table),Bytes([u16;2]),Zero([Slot;0])}
#[total] fn change(input:Reply,index:u64,next:u8)->Reply
    requires{index<CAP}
    ensures{is_variant(old(input),Reply::Empty)==is_variant(result,Reply::Empty)}
    ensures{is_variant(old(input),Reply::Ready)==is_variant(result,Reply::Ready)}
    ensures{is_variant(old(input),Reply::Bytes)==is_variant(result,Reply::Bytes)}
    ensures{is_variant(old(input),Reply::Zero)==is_variant(result,Reply::Zero)}
    ensures{!is_variant(old(input),Reply::Ready) ||
        (payload(result,Reply::Ready,0).slots[index].generation==next &&
         payload(result,Reply::Ready,0).slots[index].used &&
         payload(result,Reply::Ready,0).marker==payload(old(input),Reply::Ready,0).marker)}
    ensures{!is_variant(old(input),Reply::Ready) ||
        forall k:u64 in 0..CAP {
           k==index || (payload(result,Reply::Ready,0).slots[k].generation==payload(old(input),Reply::Ready,0).slots[k].generation &&
                        payload(result,Reply::Ready,0).slots[k].used==payload(old(input),Reply::Ready,0).slots[k].used)
        }}
{
    match input {
        Reply::Empty=>{return Reply::Empty;},
        Reply::Ready(t)=>{
            let mut copy:Table=t;
            copy.slots[index]=new Slot{generation:next,used:true};
            return Reply::Ready(copy);
        },
        Reply::Bytes(bytes)=>{return Reply::Bytes(bytes);},
        Reply::Zero(z)=>{return Reply::Zero(z);},
    }
}
#[total] fn read(input:Reply)->i16
    requires{is_variant(input,Reply::Ready)}
    ensures{result==payload(old(input),Reply::Ready,0).marker}
{return payload(input,Reply::Ready,0).marker;}
"#;
    let ast = rable_syntax::parse(source).unwrap_or_else(|e| panic!("fixture syntax: {e:?}"));
    let p = rable_mir::lower(&ast).unwrap_or_else(|e| panic!("fixture MIR: {e:?}"));
    for k in 0..2 {
        for next in [0, 42, 255] {
            for marker in [i16::MIN, -301, 0, i16::MAX] {
                for mask in 0..4 {
                    let before_g = [7, 99];
                    let before_used = [mask & 1 != 0, mask & 2 != 0];
                    let mut after_g = before_g;
                    let mut after_used = before_used;
                    after_g[k] = next;
                    after_used[k] = true;
                    let before = value("Ready", vec![table_value(before_g, before_used, marker)]);
                    assert_eq!(
                        execute(&p, "read", std::slice::from_ref(&before), 10_000),
                        Outcome::Returned(Value::I16(marker))
                    );
                    assert_eq!(
                        execute(
                            &p,
                            "change",
                            &[before, Value::U64(k as u64), Value::U8(next)],
                            10_000
                        ),
                        Outcome::Returned(value(
                            "Ready",
                            vec![table_value(after_g, after_used, marker)]
                        ))
                    );
                }
            }
            for unchanged in [
                value("Empty", vec![]),
                value("Zero", vec![Value::Array(vec![])]),
                value(
                    "Bytes",
                    vec![Value::Array(vec![Value::U16(65535), Value::U16(0)])],
                ),
            ] {
                assert_eq!(
                    execute(
                        &p,
                        "change",
                        &[unchanged.clone(), Value::U64(k as u64), Value::U8(next)],
                        10_000
                    ),
                    Outcome::Returned(unchanged)
                );
            }
        }
    }
    for bad in [
        "struct S{x:i64} enum R{V(S)} fn f(x:R)->bool{return x==x;}",
        "enum R{V([u8;0])} fn f(x:R)->bool{return x!=x;}",
        "struct S{x:i64} enum R{V(S)} fn f(x:R)->i64 {let r=&x;return 0;}",
    ] {
        let ast = rable_syntax::parse(bad).unwrap();
        assert!(
            rable_mir::lower(&ast).is_err(),
            "unexpected admitted source {bad}"
        );
    }
}

// Direct sum children are represented by exact active values, not the
// native union's inactive slots or flattened representation.
fn nested_inner() -> Ty {
    sum(
        "Inner",
        vec![("None", vec![]), ("Value", vec![Ty::I16, Ty::Bool])],
    )
}
fn nested_outer(inner: Ty) -> Ty {
    sum(
        "Envelope",
        vec![
            ("Empty", vec![]),
            ("Wrapped", vec![inner]),
            ("Error", vec![Ty::U8]),
        ],
    )
}
fn tagged(name: &str, variant: &str, fields: Vec<Value>) -> Value {
    Value::Sum {
        name: name.into(),
        variant: variant.into(),
        fields,
    }
}
fn nested_payload(base: ExprKind) -> Expr {
    let inner = nested_inner();
    let outer = nested_outer(inner.clone());
    payload(
        &inner,
        payload(&outer, base, 1, 0, inner.clone()).kind,
        1,
        0,
        Ty::I16,
    )
}

#[test]
fn direct_nested_active_tree_roundtrips_and_constructs_exact_nominal_children() {
    let inner = nested_inner();
    let outer = nested_outer(inner.clone());
    let mut echo = function(local(&outer, 0));
    echo.locals.push(decl("v", outer.clone(), false));
    echo.params.push(0);
    echo.ensures.push(bin(
        BinOp::Eq,
        tag(&outer, ExprKind::Result),
        tag(&outer, ExprKind::Old(0)),
    ));
    let mut callee = echo.clone();
    callee.name = "identity".into();
    let mut caller = function(local(&outer, 1));
    caller.locals = vec![
        decl("input", outer.clone(), false),
        decl("returned", outer.clone(), false),
    ];
    caller.params.push(0);
    caller.blocks[0].statements.push(Statement::Call {
        function: "identity".into(),
        dest: 1,
        args: vec![local(&outer, 0)],
    });
    let via_call = Program {
        functions: vec![callee, caller],
    };
    let program = p(echo);
    for number in [i16::MIN, -301, 0, i16::MAX] {
        for flag in [false, true] {
            let active = tagged(
                "Envelope",
                "Wrapped",
                vec![tagged(
                    "Inner",
                    "Value",
                    vec![Value::I16(number), Value::Bool(flag)],
                )],
            );
            assert_eq!(
                execute(&program, "run", std::slice::from_ref(&active), 1000),
                Outcome::Returned(active.clone())
            );
            assert_eq!(
                execute(&via_call, "run", std::slice::from_ref(&active), 1000),
                Outcome::Returned(active.clone())
            );
            let child = e(
                inner.clone(),
                ExprKind::SumVariant {
                    variant: 1,
                    fields: vec![
                        num(Ty::I16, i128::from(number)),
                        e(Ty::Bool, ExprKind::Bool(flag)),
                    ],
                },
            );
            let constructor = e(
                outer.clone(),
                ExprKind::SumVariant {
                    variant: 1,
                    fields: vec![child],
                },
            );
            assert_eq!(
                execute(&p(function(constructor)), "run", &[], 1000),
                Outcome::Returned(active)
            );
        }
    }
    for active in [
        tagged("Envelope", "Empty", vec![]),
        tagged("Envelope", "Wrapped", vec![tagged("Inner", "None", vec![])]),
        tagged("Envelope", "Error", vec![Value::U8(255)]),
    ] {
        assert_eq!(
            execute(&program, "run", std::slice::from_ref(&active), 1000),
            Outcome::Returned(active)
        );
    }
    for (malformed, why) in [
        (
            tagged(
                "Envelope",
                "Wrapped",
                vec![tagged(
                    "Other",
                    "Value",
                    vec![Value::I16(1), Value::Bool(true)],
                )],
            ),
            "sum argument type mismatch",
        ),
        (
            tagged(
                "Envelope",
                "Wrapped",
                vec![tagged("Inner", "Missing", vec![])],
            ),
            "unknown sum variant",
        ),
        (
            tagged(
                "Envelope",
                "Wrapped",
                vec![tagged("Inner", "None", vec![Value::I16(1)])],
            ),
            "sum argument payload shape mismatch",
        ),
        (
            tagged(
                "Envelope",
                "Wrapped",
                vec![tagged(
                    "Inner",
                    "Value",
                    vec![Value::U16(1), Value::Bool(true)],
                )],
            ),
            "argument type mismatch",
        ),
        (
            tagged("Envelope", "Empty", vec![tagged("Inner", "None", vec![])]),
            "sum argument payload shape mismatch",
        ),
    ] {
        trap(&program, &[malformed], why);
    }
}

#[test]
fn every_projection_demands_its_own_active_tag_and_child_copy_preserves_entry() {
    let inner = nested_inner();
    let outer = nested_outer(inner.clone());
    let empty = tagged("Envelope", "Empty", vec![]);
    let absent = tagged("Envelope", "Wrapped", vec![tagged("Inner", "None", vec![])]);
    let ready = tagged(
        "Envelope",
        "Wrapped",
        vec![tagged(
            "Inner",
            "Value",
            vec![Value::I16(-301), Value::Bool(false)],
        )],
    );
    let mut run = function(nested_payload(ExprKind::Local(0)));
    run.locals.push(decl("v", outer.clone(), false));
    run.params.push(0);
    let program = p(run.clone());
    for bad in [&empty, &absent] {
        trap(
            &program,
            std::slice::from_ref(bad),
            "sum payload variant mismatch",
        );
    }
    assert_eq!(
        execute(&program, "run", std::slice::from_ref(&ready), 1000),
        Outcome::Returned(Value::I16(-301))
    );
    let child = payload(&outer, ExprKind::Local(0), 1, 0, inner.clone());
    run.locals.push(decl("copy", inner.clone(), true));
    run.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(1),
            value: child.clone(),
        },
        Statement::Assign {
            place: Place::Local(1),
            value: e(
                inner.clone(),
                ExprKind::SumVariant {
                    variant: 0,
                    fields: vec![],
                },
            ),
        },
    ];
    run.ensures.push(bin(
        BinOp::Eq,
        e(Ty::I16, ExprKind::Result),
        nested_payload(ExprKind::Old(0)),
    ));
    assert_eq!(
        execute(&p(run), "run", std::slice::from_ref(&ready), 1000),
        Outcome::Returned(Value::I16(-301))
    );

    let mut guarded = function(num(Ty::I16, 0));
    guarded.locals.push(decl("v", outer.clone(), false));
    guarded.params.push(0);
    let predicate = bin(
        BinOp::Eq,
        nested_payload(ExprKind::Local(0)),
        num(Ty::I16, 0),
    );
    guarded.ensures = vec![predicate.clone()];
    trap(
        &p(guarded.clone()),
        std::slice::from_ref(&absent),
        "sum payload variant mismatch",
    );
    guarded.ensures = vec![bin(
        BinOp::Or,
        bin(BinOp::Ne, tag(&outer, ExprKind::Local(0)), num(Ty::U64, 1)),
        bin(
            BinOp::Or,
            bin(
                BinOp::Ne,
                e(Ty::U64, ExprKind::SumTag(Box::new(child))),
                num(Ty::U64, 1),
            ),
            predicate,
        ),
    )];
    for passed in [&empty, &absent] {
        assert_eq!(
            execute(
                &p(guarded.clone()),
                "run",
                std::slice::from_ref(passed),
                1000
            ),
            Outcome::Returned(Value::I16(0))
        );
    }
    trap(&p(guarded), &[ready], "postcondition false");
}

#[test]
fn direct_nested_nominal_conflicts_and_malformed_dead_annotations_are_rejected() {
    let inner = nested_inner();
    let outer = nested_outer(inner.clone());
    let other = sum(
        "Other",
        vec![("None", vec![]), ("Value", vec![Ty::I16, Ty::Bool])],
    );
    let conflict = sum(
        "Inner",
        vec![("None", vec![]), ("Value", vec![Ty::U16, Ty::Bool])],
    );
    let mut root = function(num(Ty::I64, 42));
    root.locals.push(decl("inactive", outer.clone(), false));
    let mut unused = function(num(Ty::I64, 0));
    unused.name = "unused".into();
    unused.locals.push(decl(
        "also_inactive",
        sum(
            "Unrelated",
            vec![("Empty", vec![]), ("Another", vec![conflict])],
        ),
        false,
    ));
    trap(
        &Program {
            functions: vec![root.clone(), unused],
        },
        &[],
        "inconsistent nominal sum layout",
    );

    let other_value = e(
        other,
        ExprKind::SumVariant {
            variant: 0,
            fields: vec![],
        },
    );
    let wrong = e(
        outer.clone(),
        ExprKind::SumVariant {
            variant: 1,
            fields: vec![other_value],
        },
    );
    let absent = ExprKind::SumVariant {
        variant: 0,
        fields: vec![],
    };
    for (bad, why) in [
        (wrong, "sum constructor payload type mismatch"),
        (
            e(
                outer.clone(),
                ExprKind::SumVariant {
                    variant: 99,
                    fields: vec![],
                },
            ),
            "sum variant out of range",
        ),
        (
            payload(&outer, absent.clone(), 1, 1, inner.clone()),
            "sum payload field index out of range",
        ),
        (
            payload(&outer, absent.clone(), 1, 0, Ty::U64),
            "sum payload field type mismatch",
        ),
        (
            bin(
                BinOp::Eq,
                e(outer.clone(), absent.clone()),
                e(outer.clone(), absent.clone()),
            ),
            "equality type mismatch",
        ),
        (
            bin(
                BinOp::Ne,
                e(outer.clone(), absent.clone()),
                e(outer.clone(), absent),
            ),
            "equality type mismatch",
        ),
    ] {
        let mut f = root.clone();
        f.blocks.push(block(vec![], bad));
        trap(&p(f), &[], why);
    }
}

#[test]
fn direct_nested_depth_and_full_word_bounds_and_indirect_positions() {
    fn chain(depth: usize) -> Ty {
        let mut child = sum("Layer0", vec![("Data", vec![Ty::U8])]);
        for i in 1..depth {
            child = sum(&format!("Layer{i}"), vec![("Data", vec![child])]);
        }
        child
    }
    let full = sum(
        "OuterWide",
        vec![(
            "Data",
            vec![sum("WideInner", vec![("Data", vec![array(Ty::U8, 30)])])],
        )],
    );
    for ty in [chain(8), full] {
        let mut f = function(num(Ty::I64, 42));
        f.locals.push(decl("unused", ty, false));
        assert_eq!(
            execute(&p(f), "run", &[], 1000),
            Outcome::Returned(Value::I64(42))
        );
    }
    let inner = nested_inner();
    let overwide = sum(
        "OuterWide",
        vec![(
            "Data",
            vec![sum("WideInner", vec![("Data", vec![array(Ty::U8, 31)])])],
        )],
    );
    for ty in [
        chain(9),
        overwide,
        sum("Indirect", vec![("Data", vec![array(inner.clone(), 1)])]),
        sum(
            "UnitEnumPayload",
            vec![(
                "Data",
                vec![Ty::Enum {
                    name: "UnitOnly".into(),
                    variants: vec!["Tag".into()],
                }],
            )],
        ),
    ] {
        let mut f = function(num(Ty::I64, 42));
        f.locals.push(decl("unused", ty, false));
        trap(&p(f), &[], "invalid sum layout");
    }
    let mut f = function(num(Ty::I64, 42));
    f.locals.push(decl(
        "unused",
        record("ContainsSum", vec![("sum", inner.clone())]),
        false,
    ));
    trap(&p(f), &[], "invalid record layout");
    let mut f = function(num(Ty::I64, 42));
    f.locals.push(decl("unused", array(inner, 1), false));
    trap(&p(f), &[], "nested enums unsupported");
}

use rable_mir::{
    BasicBlock, BinOp, Expr, ExprKind, Function, Local, Place, Program, Statement, Terminator, Ty,
};
use rable_semantics::{Outcome, Value, execute};

fn source(source: &str) -> Program {
    let ast = rable_syntax::parse(source).unwrap_or_else(|e| panic!("fixture syntax: {e:?}"));
    rable_mir::lower(&ast).unwrap_or_else(|e| panic!("fixture MIR: {e:?}"))
}
fn array(t: Ty, n: usize) -> Ty {
    Ty::Array(Box::new(t), n)
}
fn record(name: &str, fields: Vec<(&str, Ty)>) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: fields.into_iter().map(|(n, t)| (n.into(), t)).collect(),
    }
}
fn slot() -> Ty {
    record("Slot", vec![("generation", Ty::U8), ("occupied", Ty::Bool)])
}
fn slot_value(generation: u8, occupied: bool) -> Value {
    Value::Record {
        name: "Slot".into(),
        fields: vec![Value::U8(generation), Value::Bool(occupied)],
    }
}
fn table_value(gens: [u8; 4], occupied: [bool; 4]) -> Value {
    Value::Record {
        name: "Table".into(),
        fields: vec![
            Value::Array(
                gens.into_iter()
                    .zip(occupied)
                    .map(|(g, o)| slot_value(g, o))
                    .collect(),
            ),
            Value::U64(7),
        ],
    }
}
fn e(ty: Ty, kind: ExprKind) -> Expr {
    Expr { ty, kind }
}
fn local(ty: &Ty, id: usize) -> Expr {
    e(ty.clone(), ExprKind::Local(id))
}
fn num(ty: Ty, n: i128) -> Expr {
    e(ty, ExprKind::Int(n))
}
fn slot_expr(generation: u8, occupied: bool) -> Expr {
    e(
        slot(),
        ExprKind::Record(vec![
            num(Ty::U8, generation.into()),
            e(Ty::Bool, ExprKind::Bool(occupied)),
        ]),
    )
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
        params: vec![],
        locals: vec![],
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
const TABLE: &str = r#"
struct Slot{generation:u8,occupied:bool}
struct Table{slots:[Slot;4],marker:u64}
#[total] fn update(input:Table,i:u64,g:u8,occupied:bool)->Table
    requires{i<4}
    ensures{result.marker==old(input).marker}
    ensures{result.slots[i].generation==g && result.slots[i].occupied==occupied}
    ensures{forall k:u64 in 0..4 {
        k==i || (result.slots[k].generation==old(input).slots[k].generation &&
        result.slots[k].occupied==old(input).slots[k].occupied)
    }}
{
    let mut t:Table=input;
    t.slots[i]=new Slot{generation:g,occupied:occupied};
    return t;
}
#[total] fn swap_one(input:[Slot;4],i:u64,from:u64)->[Slot;4]
    requires{i<4 && from<4}
    ensures{result[i].generation==old(input)[from].generation}
    ensures{result[i].occupied==old(input)[from].occupied}
    ensures{forall k:u64 in 0..4 {
        k==i || (result[k].generation==old(input)[k].generation &&
        result[k].occupied==old(input)[k].occupied)
    }}
{
    let mut slots:[Slot;4]=input;
    slots[i]=slots[from];
    return slots;
}
"#;
const FLAT: &str = r#"
struct Flat{generations:[u8;4],active:[bool;4],marker:u64}
#[total] fn update(input:Flat,i:u64,g:u8,occupied:bool)->Flat
    requires{i<4}
    ensures{result.marker==old(input).marker}
    ensures{result.generations[i]==g && result.active[i]==occupied}
    ensures{forall k:u64 in 0..4 {
        k==i || (result.generations[k]==old(input).generations[k] &&
        result.active[k]==old(input).active[k])
    }}
{
    let mut t:Flat=input;
    t.generations[i]=g;t.active[i]=occupied;
    return t;
}
"#;
fn flat_value(gens: [u8; 4], occupied: [bool; 4]) -> Value {
    Value::Record {
        name: "Flat".into(),
        fields: vec![
            Value::Array(gens.into_iter().map(Value::U8).collect()),
            Value::Array(occupied.into_iter().map(Value::Bool).collect()),
            Value::U64(7),
        ],
    }
}
#[test]
fn actual_source_slot_table_whole_cell_replacement_matches_independent_flattening() {
    let table = source(TABLE);
    let flat = source(FLAT);
    for mask in 0..16 {
        let occupied = std::array::from_fn(|i| mask & (1 << i) != 0);
        let gens = [0, 17, 99, 255];
        for i in 0..4 {
            for g in [0, 42, 255] {
                for active in [false, true] {
                    let mut after_g = gens;
                    let mut after_o = occupied;
                    after_g[i] = g;
                    after_o[i] = active;
                    let vars = [Value::U64(i as u64), Value::U8(g), Value::Bool(active)];
                    let mut args = vec![table_value(gens, occupied)];
                    args.extend(vars.clone());
                    let actual = execute(&table, "update", &args, 10_000);
                    assert_eq!(actual, Outcome::Returned(table_value(after_g, after_o)));
                    let mut args = vec![flat_value(gens, occupied)];
                    args.extend(vars);
                    assert_eq!(
                        execute(&flat, "update", &args, 10_000),
                        Outcome::Returned(flat_value(after_g, after_o))
                    );
                }
            }
            for from in 0..4 {
                let mut expected: Vec<_> = gens
                    .into_iter()
                    .zip(occupied)
                    .map(|(g, o)| slot_value(g, o))
                    .collect();
                let input = Value::Array(expected.clone());
                expected[i] = expected[from].clone();
                assert_eq!(
                    execute(
                        &table,
                        "swap_one",
                        &[input, Value::U64(i as u64), Value::U64(from as u64)],
                        10_000
                    ),
                    Outcome::Returned(Value::Array(expected))
                );
            }
        }
    }
}

fn indexed_array_fixture(n: usize, index: Expr, mutable: bool, value: Expr) -> Function {
    let ty = array(slot(), n);
    let mut f = function(local(&ty, 0));
    f.locals.push(decl("slots", ty.clone(), mutable));
    f.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(0),
            value: e(
                ty,
                ExprKind::Array((0..n).map(|i| slot_expr(i as u8, false)).collect()),
            ),
        },
        Statement::Assign {
            place: Place::Index { local: 0, index },
            value,
        },
    ];
    f
}
#[test]
fn direct_relative_store_rejects_empty_negative_far_and_wrong_cell_even_without_checks() {
    for index in [
        num(Ty::I64, -1),
        num(Ty::U64, 2),
        num(Ty::U64, u64::MAX as i128),
    ] {
        trap(
            &p(indexed_array_fixture(2, index, true, slot_expr(42, true))),
            &[],
            "index out of",
        );
    }
    trap(
        &p(indexed_array_fixture(
            0,
            num(Ty::U64, 0),
            true,
            slot_expr(42, true),
        )),
        &[],
        "index out of bounds",
    );
    let good = p(indexed_array_fixture(
        2,
        num(Ty::U64, 1),
        true,
        slot_expr(42, true),
    ));
    assert_eq!(
        execute(&good, "run", &[], 1000),
        Outcome::Returned(Value::Array(vec![
            slot_value(0, false),
            slot_value(42, true)
        ]))
    );
    for (index, mutable, value, message) in [
        (
            num(Ty::U64, 0),
            false,
            slot_expr(42, true),
            "root must be mutable",
        ),
        (
            num(Ty::U8, 0),
            true,
            slot_expr(42, true),
            "assignment type mismatch",
        ),
        (
            num(Ty::U64, 0),
            true,
            num(Ty::U8, 1),
            "assignment type mismatch",
        ),
        (
            num(Ty::U64, 0),
            true,
            e(
                record(
                    "Other",
                    vec![("generation", Ty::U8), ("occupied", Ty::Bool)],
                ),
                ExprKind::Record(vec![num(Ty::U8, 1), e(Ty::Bool, ExprKind::Bool(true))]),
            ),
            "assignment type mismatch",
        ),
    ] {
        let mut f = indexed_array_fixture(2, index, mutable, value);
        let invalid = f.blocks[0].statements.pop().unwrap();
        let out = local(&f.ret, 0);
        f.blocks.push(block(vec![invalid], out));
        trap(&p(f), &[], message);
    }
    let mut f = indexed_array_fixture(2, num(Ty::U64, 0), true, slot_expr(42, true));
    f.blocks[0].statements.remove(0);
    trap(&p(f), &[], "uninitialized array");
}

#[test]
fn recursive_record_array_layout_copy_and_exact_nominal_shape() {
    let slots = array(slot(), 2);
    let batch = record(
        "Batch",
        vec![
            ("slots", slots.clone()),
            ("guard", Ty::Bool),
            ("empty", array(slot(), 0)),
        ],
    );
    let nested = array(batch.clone(), 2);
    let layout = nested.owned_record_array_layout().unwrap();
    assert_eq!(
        (
            layout.length,
            layout.element_words,
            layout.words,
            layout.depth
        ),
        (2, 5, 10, 2)
    );
    let input = Value::Array(vec![
        Value::Record {
            name: "Batch".into(),
            fields: vec![
                Value::Array(vec![slot_value(17, true), slot_value(22, false)]),
                Value::Bool(true),
                Value::Array(vec![]),
            ],
        },
        Value::Record {
            name: "Batch".into(),
            fields: vec![
                Value::Array(vec![slot_value(5, false), slot_value(7, true)]),
                Value::Bool(false),
                Value::Array(vec![]),
            ],
        },
    ]);
    let mut f = function(local(&nested, 0));
    f.locals.push(decl("input", nested.clone(), false));
    f.params = vec![0];
    let prog = p(f.clone());
    assert_eq!(
        execute(&prog, "run", std::slice::from_ref(&input), 10_000),
        Outcome::Returned(input.clone())
    );
    let mut wrong = input;
    let Value::Array(xs) = &mut wrong else {
        unreachable!()
    };
    let Value::Record { fields, .. } = &mut xs[0] else {
        unreachable!()
    };
    let Value::Array(cells) = &mut fields[0] else {
        unreachable!()
    };
    let Value::Record { name, .. } = &mut cells[1] else {
        unreachable!()
    };
    *name = "Other".into();
    trap(&prog, &[wrong], "record argument type mismatch");
    trap(&prog, &[Value::Array(vec![])], "argument type mismatch");

    // A zero length array still declares the nominal element type, and
    // must not bypass cross-global consistency or validation of shape.
    let zero = array(slot(), 0);
    let mut f = function(e(zero.clone(), ExprKind::Array(vec![])));
    f.locals.push(decl(
        "bad",
        record("Slot", vec![("generation", Ty::I8)]),
        false,
    ));
    trap(&p(f), &[], "inconsistent nominal record layout");
    for invalid in [
        array(slot(), 17),
        array(array(slot(), 1), 1),
        array(record("Empty", vec![]), 0),
        array(
            record(
                "Cycle",
                vec![("zero", array(record("Cycle", vec![("n", Ty::I64)]), 0))],
            ),
            1,
        ),
    ] {
        let mut f = function(num(Ty::U64, 0));
        f.locals.push(decl("bad", invalid, false));
        assert!(matches!(
            execute(&p(f), "run", &[], 100),
            Outcome::Trapped(_)
        ));
    }
}

#[test]
fn flattened_abi_words_include_hidden_result_and_zero_element_identity() {
    for (count, ret_extent) in [(16, 0), (15, 0), (15, 1)] {
        let input = array(slot(), count);
        let ret = array(slot(), ret_extent);
        let mut f = function(e(
            ret.clone(),
            ExprKind::Array((0..ret_extent).map(|_| slot_expr(42, true)).collect()),
        ));
        f.locals.push(decl("input", input.clone(), false));
        f.params.push(0);
        let args = [Value::Array(vec![slot_value(0, false); count])];
        if count == 16 {
            trap(&p(f), &args, "call ABI word limit exceeded"); // 32+1 even empty result
        } else {
            assert_eq!(
                execute(&p(f), "run", &args, 1000),
                Outcome::Returned(Value::Array(vec![slot_value(42, true); ret_extent]))
            );
        }
    }
    let full = array(slot(), 16);
    let mut callee = function(num(Ty::U64, 1));
    callee.name = "take".into();
    callee.locals.push(decl("input", full.clone(), false));
    callee.params.push(0);
    let mut caller = function(local(&Ty::U64, 1));
    caller.locals = vec![
        decl("input", full.clone(), false),
        decl("out", Ty::U64, false),
    ];
    caller.params.push(0);
    caller.blocks[0].statements.push(Statement::Call {
        dest: 1,
        function: "take".into(),
        args: vec![local(&full, 0)],
    });
    let prog = Program {
        functions: vec![callee, caller],
    };
    assert_eq!(
        execute(
            &prog,
            "run",
            &[Value::Array(vec![slot_value(0, false); 16])],
            1000
        ),
        Outcome::Returned(Value::U64(1))
    );
}

#[test]
fn malformed_index_type_nominal_equality_and_reference_shape_fail_closed() {
    let ty = array(slot(), 1);
    let initial = e(ty.clone(), ExprKind::Array(vec![slot_expr(1, true)]));
    for malformed in [
        e(
            slot(),
            ExprKind::Index(Box::new(initial.clone()), Box::new(num(Ty::U8, 0))),
        ),
        e(
            Ty::U8,
            ExprKind::Index(Box::new(initial.clone()), Box::new(num(Ty::U64, 0))),
        ),
        e(
            Ty::Bool,
            ExprKind::Binary(
                BinOp::Eq,
                Box::new(initial.clone()),
                Box::new(initial.clone()),
            ),
        ),
        e(ty.clone(), ExprKind::Array(vec![num(Ty::U8, 1)])),
    ] {
        let mut f = function(num(Ty::U64, 0));
        let ty = malformed.ty.clone();
        f.locals.push(decl("dead", ty, false));
        f.blocks.push(block(
            vec![Statement::Assign {
                place: Place::Local(0),
                value: malformed,
            }],
            num(Ty::U64, 0),
        ));
        assert!(matches!(
            execute(&p(f), "run", &[], 1000),
            Outcome::Trapped(_)
        ));
    }
    let mut f = function(num(Ty::U64, 0));
    f.locals.push(decl(
        "r",
        Ty::Ref {
            mutable: false,
            inner: Box::new(ty),
        },
        false,
    ));
    f.params.push(0);
    trap(&p(f), &[], "unsupported shared reference shape");
}

#[test]
fn field_record_array_relative_extent_protects_sibling_and_zero_length() {
    fn fixture(n: usize, index: Expr) -> Function {
        let arr = array(slot(), n);
        let ty = record("Owner", vec![("slots", arr.clone()), ("guard", Ty::U64)]);
        let mut f = function(local(&ty, 0));
        f.locals.push(decl("owner", ty.clone(), true));
        f.blocks[0].statements = vec![
            Statement::Assign {
                place: Place::Local(0),
                value: e(
                    ty,
                    ExprKind::Record(vec![
                        e(
                            arr,
                            ExprKind::Array((0..n).map(|i| slot_expr(i as u8, false)).collect()),
                        ),
                        num(Ty::U64, 99),
                    ]),
                ),
            },
            Statement::Assign {
                place: Place::FieldIndex {
                    local: 0,
                    path: vec![0],
                    index,
                },
                value: slot_expr(42, true),
            },
        ];
        f
    }
    let out = execute(&p(fixture(2, num(Ty::U64, 1))), "run", &[], 1000);
    assert_eq!(
        out,
        Outcome::Returned(Value::Record {
            name: "Owner".into(),
            fields: vec![
                Value::Array(vec![slot_value(0, false), slot_value(42, true)]),
                Value::U64(99)
            ]
        })
    );
    for (n, index) in [
        (2, num(Ty::U64, 2)),
        (2, num(Ty::I64, -1)),
        (0, num(Ty::U64, 0)),
    ] {
        trap(
            &p(fixture(n, index)),
            &[],
            "record array field index out of bounds",
        );
    }
}
#[test]
fn source_rhs_snapshot_precedes_effectful_index_and_owned_copies_do_not_alias() {
    let source = source(
        r#"
struct Slot{generation:u8,occupied:bool}
#[total] fn index(r:&mut [u8;1])->u64
    ensures{(*r)[0]==99 && result==1}
{ (*r)[0]=99; return 1; }
fn run()->u64
{
    let mut slots:[Slot;2]=[new Slot{generation:0,occupied:false},new Slot{generation:1,occupied:false}];
    let backup:[Slot;2]=slots;
    let mut cells:[u8;1]=[7];
    slots[index(&mut cells)] = new Slot{generation:cells[0],occupied:true};
    assert(backup[1].generation==1 && !backup[1].occupied);
    assert(slots[1].occupied);
    assert(slots[1].generation==7 && cells[0]==99);
    return cast::<u64>(slots[1].generation) + cast::<u64>(cells[0]);
}
"#,
    );
    assert_eq!(
        execute(&source, "run", &[], 10_000),
        Outcome::Returned(Value::U64(106))
    );
    for source in [
        "struct S{x:i64} fn run(mut slots:[S;1])->i64{slots[0]=new S{x:7};return 0;}",
        "struct S{x:i64} fn run()->i64{let mut slots:[S;1]=[new S{x:0}];slots[0].x=7;return 0;}",
        "struct S{x:i64} fn run()->i64{let mut slots:[S;1]=[new S{x:0}];let r=&slots;slots[0]=new S{x:7};return 0;}",
        "struct S{x:i64} fn run()->i64{let slots:[S;1]=[new S{x:0}];if slots==slots{return 1;}return 0;}",
    ] {
        let ast = rable_syntax::parse(source).unwrap();
        assert!(
            rable_mir::lower(&ast).is_err(),
            "unexpected admitted source {source}"
        );
    }
}

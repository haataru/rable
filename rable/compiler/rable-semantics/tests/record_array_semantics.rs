use rable_mir::{
    BasicBlock, Expr, ExprKind, Function, Local, ModuleUnit, Place, Program, Statement, Terminator,
    Ty, resolve_modules,
};
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::{parse, parse_module};

fn source(source: &str) -> Program {
    let ast = parse(source).unwrap_or_else(|e| panic!("fixture syntax: {e:?}"));
    rable_mir::lower(&ast).unwrap_or_else(|e| panic!("fixture MIR: {e:?}"))
}
fn rv(name: &str, fields: Vec<Value>) -> Value {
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
fn array_ty(elem: Ty, n: usize) -> Ty {
    Ty::Array(Box::new(elem), n)
}
fn expr(ty: Ty, kind: ExprKind) -> Expr {
    Expr { ty, kind }
}
fn plain(ty: Ty, id: usize) -> Expr {
    expr(ty, ExprKind::Local(id))
}
fn int(n: i128) -> Expr {
    expr(Ty::I64, ExprKind::Int(n))
}
fn uint(n: i128) -> Expr {
    expr(Ty::U64, ExprKind::Int(n))
}
fn local(ty: Ty, mutable: bool) -> Local {
    Local {
        name: "state".into(),
        ty,
        mutable,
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
fn function(out: Expr) -> Function {
    Function {
        name: "run".into(),
        params: vec![],
        locals: vec![],
        ret: out.ty.clone(),
        entry: 0,
        blocks: vec![basic(Terminator::Return(out))],
        requires: vec![],
        ensures: vec![],
        total: true,
        verified: false,
    }
}
fn store(local: usize, path: Vec<usize>, index: Expr, value: Expr) -> Statement {
    Statement::Assign {
        place: Place::FieldIndex { local, path, index },
        value,
    }
}
fn trap(outcome: Outcome, expected: &str) {
    match outcome {
        Outcome::Trapped(reason) => assert!(reason.contains(expected), "{reason:?}"),
        actual => panic!("expected {expected:?}; got {actual:?}"),
    }
}

const QUEUE: &str = r#"
pub struct Buffer{data:[u16;4],head:u64,count:u64}
pub struct Queue{buf:Buffer,guard:bool}
#[total] pub fn enqueue(p:Queue,value:u16)->Queue
    requires{p.buf.head<4 && p.buf.count<=4}
    ensures{result.buf.head==old(p).buf.head && result.guard==old(p).guard}
    ensures{old(p).buf.count==4 || result.buf.count==old(p).buf.count+1}
    ensures{old(p).buf.count!=4 || result.buf.count==4}
    ensures{forall k:u64 in 0..4 {
        (old(p).buf.count<4 &&
          ((old(p).buf.head+old(p).buf.count<4 && k==old(p).buf.head+old(p).buf.count) ||
           (old(p).buf.head+old(p).buf.count>=4 && k==old(p).buf.head+old(p).buf.count-4)))
        || result.buf.data[k]==old(p).buf.data[k]
    }}
    ensures{old(p).buf.count==4 || old(p).buf.head+old(p).buf.count>=4 ||
        result.buf.data[old(p).buf.head+old(p).buf.count]==value}
    ensures{old(p).buf.count==4 || old(p).buf.head+old(p).buf.count<4 ||
        result.buf.data[old(p).buf.head+old(p).buf.count-4]==value}
{
    let mut q:Queue=p;
    if q.buf.count==4{return q;}
    let mut tail:u64=q.buf.head+q.buf.count;
    if tail>=4{tail=tail-4;}
    q.buf.data[tail]=value;
    q.buf.count=q.buf.count+1;
    return q;
}
#[total] pub fn dequeue(p:Queue)->Queue
    requires{p.buf.head<4 && p.buf.count<=4}
    ensures{result.guard==old(p).guard}
    ensures{forall k:u64 in 0..4 {result.buf.data[k]==old(p).buf.data[k]}}
    ensures{old(p).buf.count!=0 || (result.buf.head==old(p).buf.head && result.buf.count==0)}
    ensures{old(p).buf.count==0 || result.buf.count==old(p).buf.count-1}
    ensures{old(p).buf.count==0 || old(p).buf.head==3 || result.buf.head==old(p).buf.head+1}
    ensures{old(p).buf.count==0 || old(p).buf.head!=3 || result.buf.head==0}
{
    let mut q:Queue=p;
    if q.buf.count==0{return q;}
    q.buf.head=q.buf.head+1;
    if q.buf.head==4{q.buf.head=0;}
    q.buf.count=q.buf.count-1;
    return q;
}
#[total] pub fn peek(p:Queue)->u16
    requires{p.buf.head<4 && p.buf.count<=4}
    ensures{old(p).buf.count!=0 || result==0}
    ensures{old(p).buf.count==0 || result==old(p).buf.data[old(p).buf.head]}
{if p.buf.count==0{return 0;}else{return p.buf.data[p.buf.head];}}
"#;

// The independently written flat implementation never uses FieldIndex;
// it updates an ordinary array value, then constructs the flat state.
const FLAT: &str = r#"
struct Flat{data:[u16;4],head:u64,count:u64,guard:bool}
#[total] fn enqueue(p:Flat,value:u16)->Flat
    requires{p.head<4 && p.count<=4}
{
    if p.count==4{return p;}
    let mut data:[u16;4]=p.data;
    let tail:u64=(p.head+p.count)%4;
    data[tail]=value;
    return new Flat{data:data,head:p.head,count:p.count+1,guard:p.guard};
}
#[total] fn dequeue(p:Flat)->Flat
    requires{p.head<4 && p.count<=4}
{
    if p.count==0{return p;}
    return new Flat{data:p.data,head:(p.head+1)%4,count:p.count-1,guard:p.guard};
}
#[total] fn peek(p:Flat)->u16
    requires{p.head<4 && p.count<=4}
{if p.count==0{return 0;}else{return p.data[p.head];}}
"#;

fn data_value(data: [u16; 4]) -> Value {
    Value::Array(data.into_iter().map(Value::U16).collect())
}
fn queue_value(data: [u16; 4], head: u64, len: u64, guard: bool, nested: bool) -> Value {
    let fields = vec![data_value(data), Value::U64(head), Value::U64(len)];
    if nested {
        rv("Queue", vec![rv("Buffer", fields), Value::Bool(guard)])
    } else {
        let mut all = fields;
        all.push(Value::Bool(guard));
        rv("Flat", all)
    }
}
#[test]
fn bounded_queue_all_head_length_states_match_manual_flat_array_updates() {
    let queue = source(QUEUE);
    let flat = source(FLAT);
    let initial = [10, 20, 30, 40];
    for head in 0u64..4 {
        for len in 0u64..=4 {
            for guard in [false, true] {
                for value in [0, u16::MAX] {
                    let mut after = initial;
                    if len < 4 {
                        after[((head + len) % 4) as usize] = value;
                    }
                    let new_len = (len + 1).min(4);
                    let new_head = if len == 0 { head } else { (head + 1) % 4 };
                    let pop_len = len.saturating_sub(1);
                    for (program, nested) in [(&queue, true), (&flat, false)] {
                        let input = queue_value(initial, head, len, guard, nested);
                        assert_eq!(
                            execute(
                                program,
                                "enqueue",
                                &[input.clone(), Value::U16(value)],
                                10000
                            ),
                            Outcome::Returned(queue_value(after, head, new_len, guard, nested))
                        );
                        assert_eq!(
                            execute(program, "dequeue", std::slice::from_ref(&input), 10000),
                            Outcome::Returned(queue_value(
                                initial, new_head, pop_len, guard, nested
                            ))
                        );
                        let front = if len == 0 { 0 } else { initial[head as usize] };
                        assert_eq!(
                            execute(program, "peek", &[input], 10000),
                            Outcome::Returned(Value::U16(front))
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn actual_multimodule_queue_wraps_and_preserves_owned_snapshots() {
    let root = r#"
mod queue;
use crate::queue::Queue;
use crate::queue::Buffer;
use crate::queue::enqueue;
use crate::queue::dequeue;
use crate::queue::peek;
fn main()->u16 ensures{result==42} {
    let empty:Queue=new Queue{buf:new Buffer{data:[0,0,0,0],head:3,count:0},guard:true};
    let first:Queue=enqueue(empty,17);
    let second:Queue=enqueue(first,25);
    let front:u16=peek(second);
    let rest:Queue=dequeue(second);
    let next:u16=peek(rest);
    if empty.buf.count==0 && first.buf.count==1 && second.buf.count==2 &&
        second.buf.data[3]==17 && second.buf.data[0]==25 && rest.buf.head==0 && rest.guard {
        return front+next;
    }else{return 0;}
}
"#;
    let units = [
        ModuleUnit {
            path: vec![],
            file: parse_module(root).unwrap(),
            offset: 0,
        },
        ModuleUnit {
            path: vec!["queue".into()],
            file: parse_module(QUEUE).unwrap(),
            offset: 4096,
        },
    ];
    let ast = resolve_modules(&units).expect("queue project resolution");
    let linked = rable_mir::lower(&ast).expect("queue lowering");
    assert_eq!(
        execute(&linked, "main", &[], 10000),
        Outcome::Returned(Value::U16(42))
    );
}

#[test]
fn whole_array_copy_and_effectful_index_snapshot_preserve_fields() {
    let p = source(
        r#"
struct Cells{data:[i16;2],guard:bool}
#[total] fn choose(r:&mut [i16;1])->u64
    ensures{(*r)[0]==42}
    ensures{result==1}
{(*r)[0]=42;return 1;}
fn main()->i16 ensures{result==49}{
    let mut extra:[i16;1]=[7];
    let mut state:Cells=new Cells{data:[1,2],guard:true};
    let original:[i16;2]=state.data;
    state.data[choose(&mut extra)]=extra[0];
    let changed:[i16;2]=state.data;
    state.data=original;
    if original[1]==2 && changed[0]==1 && state.data[1]==2 && state.guard{
        return changed[1]+extra[0];
    }else{return 0;}
}
"#,
    );
    assert_eq!(
        execute(&p, "main", &[], 3000),
        Outcome::Returned(Value::I16(49))
    );
}

fn initialized_array_owner(
    extent: usize,
    index: Expr,
    mutable: bool,
    path: Vec<usize>,
    value: Expr,
) -> Function {
    let data = array_ty(Ty::I64, extent);
    let owner = record_ty("Owner", vec![("data", data.clone()), ("guard", Ty::I64)]);
    let initial = expr(
        owner.clone(),
        ExprKind::Record(vec![
            expr(
                data,
                ExprKind::Array((0..extent).map(|i| int(i as i128)).collect()),
            ),
            int(99),
        ]),
    );
    let mut f = function(plain(owner.clone(), 0));
    f.locals.push(local(owner, mutable));
    f.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(0),
            value: initial,
        },
        store(0, path, index, value),
    ];
    f
}
#[test]
fn direct_indexed_write_checks_relative_extent_even_when_sibling_word_is_present() {
    let good = initialized_array_owner(2, uint(1), true, vec![0], int(42));
    assert_eq!(
        execute(
            &Program {
                functions: vec![good]
            },
            "run",
            &[],
            1000
        ),
        Outcome::Returned(rv(
            "Owner",
            vec![
                Value::Array(vec![Value::I64(0), Value::I64(42)]),
                Value::I64(99)
            ]
        ))
    );
    for index in [int(-1), uint(2), uint(u64::MAX as i128)] {
        let f = initialized_array_owner(2, index, true, vec![0], int(42));
        trap(
            execute(&Program { functions: vec![f] }, "run", &[], 1000),
            "record array field index out of bounds",
        );
    }
    let empty = initialized_array_owner(0, uint(0), true, vec![0], int(42));
    trap(
        execute(
            &Program {
                functions: vec![empty],
            },
            "run",
            &[],
            1000,
        ),
        "record array field index out of bounds",
    );
    let mut empty = initialized_array_owner(0, uint(0), true, vec![0], int(42));
    empty.blocks[0].statements[1] = Statement::Assign {
        place: Place::Field {
            local: 0,
            path: vec![0],
        },
        value: expr(array_ty(Ty::I64, 0), ExprKind::Array(vec![])),
    };
    assert_eq!(
        execute(
            &Program {
                functions: vec![empty]
            },
            "run",
            &[],
            1000
        ),
        Outcome::Returned(rv("Owner", vec![Value::Array(vec![]), Value::I64(99)]))
    );
}

#[test]
fn invalid_indexed_field_shapes_fail_even_in_dead_mir_and_uninitialized_owner_traps() {
    for (index, mutable, path, value, expected) in [
        (
            uint(0),
            false,
            vec![0],
            int(42),
            "record field assignment root must be mutable owned non-parameter",
        ),
        (
            uint(0),
            true,
            vec![],
            int(42),
            "record field assignment path invalid",
        ),
        (
            uint(0),
            true,
            vec![2],
            int(42),
            "record field assignment path invalid",
        ),
        (
            uint(0),
            true,
            vec![0, 0],
            int(42),
            "record field assignment path invalid",
        ),
        (
            uint(0),
            true,
            vec![1],
            int(42),
            "record array field index type mismatch",
        ),
        (
            expr(Ty::U8, ExprKind::Int(0)),
            true,
            vec![0],
            int(42),
            "record array field index type mismatch",
        ),
        (
            uint(0),
            true,
            vec![0],
            uint(42),
            "record array field index type mismatch",
        ),
    ] {
        let mut f = initialized_array_owner(2, index, mutable, path, value);
        let invalid = f.blocks[0].statements.pop().unwrap();
        let ret = f.blocks[0].terminator.clone();
        let mut dead = basic(ret);
        dead.statements.push(invalid);
        f.blocks.push(dead);
        trap(
            execute(&Program { functions: vec![f] }, "run", &[], 1000),
            expected,
        );
    }
    let mut f = initialized_array_owner(2, uint(0), true, vec![0], int(42));
    f.blocks[0].statements.remove(0);
    trap(
        execute(&Program { functions: vec![f] }, "run", &[], 1000),
        "uninitialized record field owner",
    );
    let mut f = initialized_array_owner(2, uint(0), true, vec![0], int(42));
    f.params.push(0);
    f.locals[0].mutable = false;
    trap(
        execute(&Program { functions: vec![f] }, "run", &[], 1000),
        "assignment to callee parameter",
    );
}

#[test]
fn field_array_layout_and_abi_count_exact_cells_including_zero_storage_fields() {
    let full = record_ty(
        "Full",
        vec![
            ("data", array_ty(Ty::U8, 32)),
            ("empty", array_ty(Ty::U64, 0)),
        ],
    );
    let layout = full.record_layout().unwrap();
    assert_eq!(layout.words, 32);
    assert_eq!((layout.fields[1].offset, layout.fields[1].words), (32, 0));
    assert_eq!(
        full.record_field_path(&[1]),
        Some((32, &array_ty(Ty::U64, 0)))
    );
    let packed = rv(
        "Full",
        vec![Value::Array(vec![Value::U8(7); 32]), Value::Array(vec![])],
    );
    let mut f = function(expr(
        Ty::U8,
        ExprKind::Index(
            Box::new(expr(
                array_ty(Ty::U8, 32),
                ExprKind::Field(Box::new(plain(full.clone(), 0)), 0),
            )),
            Box::new(uint(31)),
        ),
    ));
    f.name = "select".into();
    f.locals.push(local(full.clone(), false));
    f.params = vec![0];
    let mut caller = function(plain(Ty::U8, 1));
    caller.locals = vec![local(full.clone(), false), local(Ty::U8, true)];
    caller.params = vec![0];
    caller.blocks[0].statements.push(Statement::Call {
        function: "select".into(),
        dest: 1,
        args: vec![plain(full.clone(), 0)],
    });
    let mut p = Program {
        functions: vec![f, caller],
    };
    assert_eq!(
        execute(&p, "run", std::slice::from_ref(&packed), 1000),
        Outcome::Returned(Value::U8(7))
    );
    p.functions[0].params.push(1);
    p.functions[0].locals.push(local(Ty::Bool, false));
    if let Statement::Call { args, .. } = &mut p.functions[1].blocks[0].statements[0] {
        args.push(expr(Ty::Bool, ExprKind::Bool(true)));
    }
    trap(
        execute(&p, "run", &[packed], 1000),
        "call ABI word limit exceeded",
    );

    for bad in [
        record_ty("TooWide", vec![("data", array_ty(Ty::I64, 33))]),
        record_ty("Zero", vec![("data", array_ty(Ty::I64, 0))]),
        record_ty(
            "Overflow",
            vec![("a", array_ty(Ty::I64, 32)), ("guard", Ty::Bool)],
        ),
        record_ty(
            "NestedArray",
            vec![("data", array_ty(array_ty(Ty::I64, 2), 1))],
        ),
        record_ty(
            "RecordArray",
            vec![(
                "data",
                array_ty(record_ty("Child", vec![("a", Ty::I64)]), 33),
            )],
        ),
        record_ty(
            "RefArray",
            vec![(
                "data",
                array_ty(
                    Ty::Ref {
                        mutable: false,
                        inner: Box::new(array_ty(Ty::I64, 1)),
                    },
                    1,
                ),
            )],
        ),
    ] {
        let mut f = function(int(0));
        f.locals.push(local(bad, true));
        trap(
            execute(&Program { functions: vec![f] }, "run", &[], 1000),
            "invalid record layout",
        );
    }
}

#[test]
fn source_wrong_element_immutable_loaned_and_non_array_fields_reject() {
    for input in [
        "struct S{data:[i64;2]} fn main()->i64{let s:S=new S{data:[1,2]};s.data[0]=42;return 0;}",
        "struct S{data:[i64;2]} fn main()->i64{let mut s:S=new S{data:[1,2]};let r=&s;s.data[0]=42;return 0;}",
        "struct S{data:[i64;2]} fn main()->i64{let mut s:S=new S{data:[1,2]};let r=&mut s;s.data[0]=42;return 0;}",
        "struct S{data:[i64;2]} fn main()->i64{let mut s:S=new S{data:[1,2]};s.data[0]=true;return 0;}",
        "struct S{data:[i64;2]} fn main()->i64{let mut s:S=new S{data:[1,2]};s.data=[42];return 0;}",
        "struct S{data:i64} fn main()->i64{let mut s:S=new S{data:1};s.data[0]=42;return 0;}",
    ] {
        let ast = parse(input).unwrap_or_else(|e| panic!("invalid fixture syntax: {input}: {e:?}"));
        assert!(
            rable_mir::lower(&ast).is_err(),
            "admitted invalid record array place: {input}"
        );
    }
}

#[test]
fn dead_array_field_literals_and_projection_annotations_reject_malformed_shapes() {
    // Constructor type annotations can claim the right array shape while
    // carrying too few or incorrectly typed cells; reject these even dead.
    let f = initialized_array_owner(2, uint(0), true, vec![0], int(42));
    for malformed in [
        expr(array_ty(Ty::I64, 2), ExprKind::Array(vec![int(1)])),
        expr(array_ty(Ty::I64, 2), ExprKind::Array(vec![int(1), uint(2)])),
    ] {
        let mut bad = f.clone();
        let mut dead = basic(bad.blocks[0].terminator.clone());
        dead.statements.push(Statement::Assign {
            place: Place::Field {
                local: 0,
                path: vec![0],
            },
            value: malformed,
        });
        bad.blocks.push(dead);
        trap(
            execute(
                &Program {
                    functions: vec![bad],
                },
                "run",
                &[],
                1000,
            ),
            "expression type mismatch",
        );
    }
}

#[test]
fn trailing_zero_width_field_replacement_and_typed_input_validation() {
    let full = record_ty(
        "Full",
        vec![
            ("data", array_ty(Ty::U8, 32)),
            ("empty", array_ty(Ty::U64, 0)),
        ],
    );
    let initial = expr(
        full.clone(),
        ExprKind::Record(vec![
            expr(
                array_ty(Ty::U8, 32),
                ExprKind::Array((0..32).map(|i| expr(Ty::U8, ExprKind::Int(i))).collect()),
            ),
            expr(array_ty(Ty::U64, 0), ExprKind::Array(vec![])),
        ]),
    );
    let mut f = function(plain(full.clone(), 0));
    f.locals.push(local(full.clone(), true));
    f.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(0),
            value: initial,
        },
        Statement::Assign {
            place: Place::Field {
                local: 0,
                path: vec![1],
            },
            value: expr(array_ty(Ty::U64, 0), ExprKind::Array(vec![])),
        },
    ];
    let original = rv(
        "Full",
        vec![
            Value::Array((0..32).map(Value::U8).collect()),
            Value::Array(vec![]),
        ],
    );
    assert_eq!(
        execute(&Program { functions: vec![f] }, "run", &[], 2000),
        Outcome::Returned(original)
    );
    // A standalone scalar reader uses the exact same root shape and cannot
    // import a short data payload or an extra cell in the zero-width field.
    let mut f = function(int(0));
    f.locals.push(local(full, false));
    f.params = vec![0];
    let p = Program { functions: vec![f] };
    for bad in [
        rv(
            "Full",
            vec![Value::Array(vec![Value::U8(7); 31]), Value::Array(vec![])],
        ),
        rv(
            "Full",
            vec![Value::Array(vec![Value::U16(7); 32]), Value::Array(vec![])],
        ),
        rv(
            "Full",
            vec![
                Value::Array(vec![Value::U8(7); 32]),
                Value::Array(vec![Value::U64(0)]),
            ],
        ),
    ] {
        trap(execute(&p, "run", &[bad], 1000), "argument type mismatch");
    }
}

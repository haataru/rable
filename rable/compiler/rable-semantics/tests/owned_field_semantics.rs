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
fn expr(ty: Ty, kind: ExprKind) -> Expr {
    Expr { ty, kind }
}
fn plain(ty: Ty, id: usize) -> Expr {
    expr(ty, ExprKind::Local(id))
}
fn field(ty: Ty, base: Expr, index: usize) -> Expr {
    expr(ty, ExprKind::Field(Box::new(base), index))
}
fn int(n: i128) -> Expr {
    expr(Ty::I64, ExprKind::Int(n))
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
fn store(local: usize, path: Vec<usize>, value: Expr) -> Statement {
    Statement::Assign {
        place: Place::Field { local, path },
        value,
    }
}
fn trap(outcome: Outcome, expected: &str) {
    match outcome {
        Outcome::Trapped(reason) => assert!(reason.contains(expected), "{reason:?}"),
        actual => panic!("expected {expected:?}; got {actual:?}"),
    }
}

const NESTED: &str = r#"
struct Cell{x:i16,y:u64}
struct State{left:Cell,right:Cell,guard:bool}
#[total] fn update(p:State,next:i16)->State
    ensures{result.left.x==old(p).right.x}
    ensures{result.left.y==old(p).right.y}
    ensures{result.right.x==next}
    ensures{result.right.y==old(p).right.y}
    ensures{result.guard==old(p).guard}
{
    let mut copy:State=p;
    copy.left=copy.right;
    copy.right.x=next;
    return copy;
}
#[total] fn observe(x:i16,y:u64,guard:bool,next:i16)->i16
    ensures{result==old(x)}
{
    let original:State=new State{left:new Cell{x:0,y:0},right:new Cell{x:x,y:y},guard:guard};
    let prior:Cell=original.right;
    let changed:State=update(original,next);
    if changed.left.y==prior.y && original.left.x==0 && original.right.x==x
        && changed.right.x==next && changed.guard==guard {
        return changed.left.x;
    }else{return 0;}
}
"#;

const FLAT: &str = r#"
struct Flat{left_x:i16,left_y:u64,right_x:i16,right_y:u64,guard:bool}
#[total] fn update(p:Flat,next:i16)->Flat
    ensures{result.left_x==old(p).right_x}
    ensures{result.left_y==old(p).right_y}
    ensures{result.right_x==next}
    ensures{result.right_y==old(p).right_y}
    ensures{result.guard==old(p).guard}
{
    let mut copy:Flat=p;
    copy.left_x=copy.right_x;
    copy.left_y=copy.right_y;
    copy.right_x=next;
    return copy;
}
#[total] fn observe(x:i16,y:u64,guard:bool,next:i16)->i16
    ensures{result==old(x)}
{
    let original:Flat=new Flat{left_x:0,left_y:0,right_x:x,right_y:y,guard:guard};
    let prior:u64=original.right_y;
    let changed:Flat=update(original,next);
    if changed.left_y==prior && original.left_x==0 && original.right_x==x
        && changed.right_x==next && changed.guard==guard {
        return changed.left_x;
    }else{return 0;}
}
"#;

fn nested_value(lx: i16, ly: u64, rx: i16, ry: u64, guard: bool) -> Value {
    rv(
        "State",
        vec![
            rv("Cell", vec![Value::I16(lx), Value::U64(ly)]),
            rv("Cell", vec![Value::I16(rx), Value::U64(ry)]),
            Value::Bool(guard),
        ],
    )
}
#[test]
fn nested_subrecord_and_leaf_updates_preserve_sibling_snapshots_and_old_values() {
    let nested = source(NESTED);
    let flat = source(FLAT);
    for x in [i16::MIN, -301, 0, i16::MAX] {
        for y in [0, u64::MAX] {
            for guard in [false, true] {
                for next in [i16::MIN, i16::MAX] {
                    let args = [
                        Value::I16(x),
                        Value::U64(y),
                        Value::Bool(guard),
                        Value::I16(next),
                    ];
                    let expected = Outcome::Returned(Value::I16(x));
                    assert_eq!(execute(&nested, "observe", &args, 5000), expected);
                    assert_eq!(execute(&flat, "observe", &args, 5000), expected);
                    let input = nested_value(0, 0, x, y, guard);
                    let result = nested_value(x, y, next, y, guard);
                    assert_eq!(
                        execute(&nested, "update", &[input, Value::I16(next)], 5000),
                        Outcome::Returned(result)
                    );
                    let input = rv(
                        "Flat",
                        vec![
                            Value::I16(0),
                            Value::U64(0),
                            Value::I16(x),
                            Value::U64(y),
                            Value::Bool(guard),
                        ],
                    );
                    let result = rv(
                        "Flat",
                        vec![
                            Value::I16(x),
                            Value::U64(y),
                            Value::I16(next),
                            Value::U64(y),
                            Value::Bool(guard),
                        ],
                    );
                    assert_eq!(
                        execute(&flat, "update", &[input, Value::I16(next)], 5000),
                        Outcome::Returned(result)
                    );
                }
            }
        }
    }
}

#[test]
fn direct_mir_replaces_only_declared_child_and_never_uses_flattened_leaf_index() {
    let child = record_ty("Child", vec![("offset", Ty::I64), ("flag", Ty::Bool)]);
    let parent = record_ty(
        "Parent",
        vec![
            ("left", child.clone()),
            ("right", child.clone()),
            ("sentinel", Ty::U64),
        ],
    );
    let node = |n, b| {
        expr(
            child.clone(),
            ExprKind::Record(vec![int(n), expr(Ty::Bool, ExprKind::Bool(b))]),
        )
    };
    let initial = expr(
        parent.clone(),
        ExprKind::Record(vec![
            node(1, false),
            node(7, true),
            expr(Ty::U64, ExprKind::Int(99)),
        ]),
    );
    let mut f = function(plain(parent.clone(), 0));
    f.locals = vec![local(parent.clone(), true)];
    f.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(0),
            value: initial,
        },
        store(
            0,
            vec![0],
            field(child.clone(), plain(parent.clone(), 0), 1),
        ),
        store(0, vec![1, 0], int(42)),
    ];
    // Child path [1,0] means right.offset; its flattened word offset is
    // two, which is not an immediate field number inside the child.
    assert_eq!(parent.record_field_path(&[1, 0]), Some((2, &Ty::I64)));
    let expected = rv(
        "Parent",
        vec![
            rv("Child", vec![Value::I64(7), Value::Bool(true)]),
            rv("Child", vec![Value::I64(42), Value::Bool(true)]),
            Value::U64(99),
        ],
    );
    assert_eq!(
        execute(&Program { functions: vec![f] }, "run", &[], 2000),
        Outcome::Returned(expected)
    );
}

#[test]
fn malformed_dead_field_paths_and_roots_fail_closed_before_body_execution() {
    let child = record_ty("Child", vec![("x", Ty::I64), ("flag", Ty::Bool)]);
    let parent = record_ty("Parent", vec![("child", child.clone()), ("spare", Ty::I64)]);
    let expected_root = "record field assignment root must be mutable owned non-parameter";
    let expected_path = "record field assignment path invalid";
    let expected_type = "record field assignment type mismatch";
    for (root, mutable, parameter, path, value, expected) in [
        (parent.clone(), true, false, vec![], int(42), expected_path),
        (parent.clone(), true, false, vec![2], int(42), expected_path),
        (
            parent.clone(),
            true,
            false,
            vec![0, 2],
            int(42),
            expected_path,
        ),
        (
            parent.clone(),
            true,
            false,
            vec![1, 0],
            int(42),
            expected_path,
        ),
        (
            parent.clone(),
            true,
            false,
            vec![0, 0, 0],
            int(42),
            expected_path,
        ),
        (parent.clone(), true, false, vec![0], int(42), expected_type),
        (
            parent.clone(),
            true,
            false,
            vec![0, 0],
            expr(Ty::U64, ExprKind::Int(42)),
            expected_type,
        ),
        (
            parent.clone(),
            false,
            false,
            vec![0, 0],
            int(42),
            expected_root,
        ),
        (
            parent.clone(),
            true,
            true,
            vec![0, 0],
            int(42),
            expected_root,
        ),
        (Ty::I64, true, false, vec![0], int(42), expected_root),
        (
            Ty::Array(Box::new(Ty::I64), 2),
            true,
            false,
            vec![0],
            int(42),
            expected_root,
        ),
        (
            Ty::Ref {
                mutable: true,
                inner: Box::new(Ty::Array(Box::new(Ty::I64), 1)),
            },
            false,
            true,
            vec![0],
            int(42),
            "assignment to callee parameter",
        ),
    ] {
        let mut f = function(int(0));
        f.locals.push(local(root, mutable));
        if parameter {
            f.params.push(0);
        }
        f.blocks.push(basic(Terminator::Return(int(0))));
        f.blocks[1].statements.push(store(0, path, value));
        trap(
            execute(&Program { functions: vec![f] }, "run", &[], 1000),
            expected,
        );
    }
    let mut f = function(int(0));
    f.blocks[0].statements.push(store(0, vec![0], int(1)));
    trap(
        execute(&Program { functions: vec![f] }, "run", &[], 1000),
        "record field assignment root out of range",
    );

    // Wrong nominal subrecord replacement is not layout-compatible.
    let other = record_ty("Other", vec![("x", Ty::I64), ("flag", Ty::Bool)]);
    let mut f = function(int(0));
    f.locals.push(local(parent.clone(), true));
    f.blocks[0].statements.push(store(
        0,
        vec![0],
        expr(
            other,
            ExprKind::Record(vec![int(42), expr(Ty::Bool, ExprKind::Bool(false))]),
        ),
    ));
    trap(
        execute(&Program { functions: vec![f] }, "run", &[], 1000),
        expected_type,
    );

    // All structural information is valid, but the root contains no value.
    let mut f = function(int(0));
    f.locals.push(local(parent, true));
    f.blocks[0].statements.push(store(0, vec![0, 0], int(42)));
    trap(
        execute(&Program { functions: vec![f] }, "run", &[], 1000),
        "uninitialized record field owner",
    );
}

#[test]
fn nested_field_loop_crosses_module_aliases_and_keeps_other_fields_unchanged() {
    let root = r#"
mod model;
use crate::model::advance;
fn main()->u64 ensures{result==42}{return advance(0,42);}
"#;
    let model = r#"
struct Cursor{index:u64,limit:u64}
struct Page{cursor:Cursor,guard:bool}
#[total] pub fn advance(start:u64,limit:u64)->u64
    requires{start<=limit && limit<=100}
    ensures{result==old(limit)}
{
    let mut page:Page=new Page{cursor:new Cursor{index:start,limit:limit},guard:true};
    while page.cursor.index<limit
        invariant{start<=page.cursor.index && page.cursor.index<=limit}
        invariant{page.cursor.limit==limit && page.guard}
        decreases{limit-page.cursor.index}
    {
        page.cursor.index=page.cursor.index+1;
    }
    return page.cursor.index;
}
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
    let ast = resolve_modules(&units).expect("module field paths");
    let linked = rable_mir::lower(&ast).expect("module field lowering");
    assert_eq!(
        execute(&linked, "main", &[], 10000),
        Outcome::Returned(Value::U64(42))
    );
    let name = &linked
        .functions
        .iter()
        .find(|f| f.name.ends_with("_advance"))
        .unwrap()
        .name;
    for (start, limit) in [(0, 0), (1, 3), (50, 50), (91, 100)] {
        assert_eq!(
            execute(
                &linked,
                name,
                &[Value::U64(start), Value::U64(limit)],
                10000
            ),
            Outcome::Returned(Value::U64(limit))
        );
    }
}

#[test]
fn effectful_rhs_snapshot_and_subrecord_assignment_have_source_order() {
    let p = source(
        r#"
struct Cell{x:i16,y:u64}
struct Page{cell:Cell,guard:bool}
#[total] fn mutate(r:&mut [i16;1])->u64
    ensures{(*r)[0]==42}
    ensures{result==1}
{(*r)[0]=42;return 1;}
fn main()->i16 ensures{result==36}{
    let mut data:[i16;1]=[-7];
    let mut page:Page=new Page{cell:new Cell{x:0,y:0},guard:true};
    let before:Cell=page.cell;
    page.cell=new Cell{x:data[0],y:mutate(&mut data)};
    if before.x==0 && before.y==0 && page.guard && page.cell.y==1{
        return page.cell.x+data[0]+1;
    }else{return 0;}
}
"#,
    );
    assert_eq!(
        execute(&p, "main", &[], 3000),
        Outcome::Returned(Value::I16(36))
    );
}

#[test]
fn source_immutable_and_borrowed_roots_are_not_mutable_field_paths() {
    for source in [
        "struct S{x:i64} fn main()->i64{let s:S=new S{x:0};s.x=42;return 0;}",
        "struct S{x:i64} fn main()->i64{let mut s:S=new S{x:0};let shared=&s;s.x=42;return 0;}",
        "struct S{x:i64} fn main()->i64{let mut s:S=new S{x:0};let loan=&mut s;s.x=42;return 0;}",
        "struct S{x:i64} fn main()->i64{let mut s:S=new S{x:0};let loan=&mut s;(*loan).x=42;return 0;}",
        "struct S{x:i64} fn main()->i64{let mut s:S=new S{x:0};s.missing=42;return 0;}",
        "struct S{x:i64} fn main()->i64{let mut s:S=new S{x:0};s.x=true;return 0;}",
    ] {
        let ast = parse(source).unwrap_or_else(|e| panic!("fixture syntax: {source}: {e:?}"));
        assert!(
            rable_mir::lower(&ast).is_err(),
            "admitted invalid mutable place: {source}"
        );
    }
}

#[test]
fn false_frame_contract_observes_changed_nested_field_and_intact_old_snapshot() {
    let p = source(
        r#"
struct Cursor{x:i64,y:i64}
struct State{cursor:Cursor,guard:bool}
#[total] fn wrong(original:State)->State
    ensures{result.cursor.x==old(original).cursor.x}
    ensures{result.cursor.y==old(original).cursor.y}
    ensures{result.guard==old(original).guard}
{
    let mut next:State=original;
    next.cursor.x=42;
    return next;
}
"#,
    );
    let input = rv(
        "State",
        vec![
            rv("Cursor", vec![Value::I64(7), Value::I64(9)]),
            Value::Bool(true),
        ],
    );
    trap(execute(&p, "wrong", &[input], 1000), "postcondition false");
}

#[test]
fn deepest_admitted_owned_field_path_and_disjoint_writes_preserve_nominal_tree() {
    let mut ty = record_ty("Inner", vec![("x", Ty::I64), ("y", Ty::I64)]);
    let mut initial = expr(ty.clone(), ExprKind::Record(vec![int(1), int(2)]));
    let mut expected = rv("Inner", vec![Value::I64(42), Value::I64(301)]);
    for n in 2..=8 {
        let name = format!("Level{n}");
        ty = record_ty(&name, vec![("child", ty), ("sentinel", Ty::Bool)]);
        initial = expr(
            ty.clone(),
            ExprKind::Record(vec![initial, expr(Ty::Bool, ExprKind::Bool(true))]),
        );
        expected = rv(&name, vec![expected, Value::Bool(true)]);
    }
    assert_eq!(ty.record_layout().unwrap().depth, 8);
    let mut left = vec![0; 7];
    left.push(0);
    let mut right = vec![0; 7];
    right.push(1);
    let mut f = function(plain(ty.clone(), 0));
    f.locals.push(local(ty, true));
    f.blocks[0].statements = vec![
        Statement::Assign {
            place: Place::Local(0),
            value: initial,
        },
        store(0, left, int(42)),
        store(0, right, int(301)),
    ];
    // Both independent field paths commute and preserve all other nodes.
    let mut swapped = f.clone();
    swapped.blocks[0].statements.swap(1, 2);
    for f in [f, swapped] {
        assert_eq!(
            execute(&Program { functions: vec![f] }, "run", &[], 2000),
            Outcome::Returned(expected.clone())
        );
    }
}

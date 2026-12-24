use rable_mir::{
    BinOp, Expr, ExprKind, ModuleUnit, Place, Program, Statement, Terminator, Ty, decode_program,
    encode_program, resolve_modules,
};
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::{parse, parse_module};

fn source(source: &str) -> Program {
    let ast = parse(source).unwrap_or_else(|e| panic!("fixture syntax: {e:?}"));
    rable_mir::lower(&ast).unwrap_or_else(|e| panic!("fixture MIR: {e:?}"))
}
fn roundtrip(p: &Program) -> Program {
    let bytes = encode_program(p).expect("canonical encoding");
    assert_eq!(bytes, encode_program(&p.clone()).unwrap());
    assert_eq!(&bytes[..8], b"RABLEMIR");
    let other = decode_program(&bytes).expect("canonical decoding");
    assert_eq!(other, *p, "decoder must preserve the exact typed tree");
    assert_eq!(encode_program(&other).unwrap(), bytes);
    other
}
fn expect(p: &Program, decoded: &Program, f: &str, values: &[Value], fuel: u64, expected: Outcome) {
    let actual = execute(p, f, values, fuel);
    assert_eq!(actual, expected);
    assert_eq!(execute(decoded, f, values, fuel), actual);
}
fn equivalent(p: &Program, decoded: &Program, f: &str, values: &[Value], fuel: u64) -> Outcome {
    let actual = execute(p, f, values, fuel);
    assert_eq!(execute(decoded, f, values, fuel), actual);
    actual
}
fn same_trap(p: &Program, f: &str, values: &[Value], message: &str) {
    let decoded = roundtrip(p);
    match equivalent(p, &decoded, f, values, 20_000) {
        Outcome::Trapped(s) => assert!(s.contains(message), "expected {message:?}, got {s:?}"),
        actual => panic!("expected trap, got {actual:?}"),
    }
}

const WORDS: &str = r#"
struct Bytes{cells:[i8;4],count:u64}
struct State{bytes:Bytes,ready:bool}
#[total] fn update(input:State,n:u64,count:u64,incoming:i8)->State
  requires{n<4 && count<8}
  ensures{result.bytes.cells[n] == (old(incoming) << count)}
  ensures{result.bytes.count == old(input).bytes.count}
  ensures{result.ready==old(input).ready}
  ensures{forall k:u64 in 0..4 { k == n || result.bytes.cells[k] == old(input).bytes.cells[k] }}
{
  let mut q:State=input;
  q.bytes.cells[n] = incoming << count;
  return q;
}
#[total] fn compute(a:i8,b:i8,count:u64)->i8
  requires{count<8}
  ensures{result == ((~(old(a) ^ old(b))) >> count)}
{
  return (~(a ^ b)) >> count;
}
"#;

fn state(cells: [i8; 4], count: u64, ready: bool) -> Value {
    Value::Record {
        name: "State".into(),
        fields: vec![
            Value::Record {
                name: "Bytes".into(),
                fields: vec![
                    Value::Array(cells.into_iter().map(Value::I8).collect()),
                    Value::U64(count),
                ],
            },
            Value::Bool(ready),
        ],
    }
}

#[test]
fn nested_record_array_updates_and_finite_words_preserve_exact_values() {
    let p = source(WORDS);
    let decoded = roundtrip(&p);
    for n in 0..4 {
        for count in 0..8 {
            for new in [i8::MIN, -3, 0, 1, 64, i8::MAX] {
                for ready in [false, true] {
                    let before = [-75, 0, 1, 127];
                    let mut after = before;
                    after[n as usize] = new << count;
                    expect(
                        &p,
                        &decoded,
                        "update",
                        &[
                            state(before, 99, ready),
                            Value::U64(n),
                            Value::U64(count),
                            Value::I8(new),
                        ],
                        20_000,
                        Outcome::Returned(state(after, 99, ready)),
                    );
                }
            }
        }
    }
    for a in i8::MIN..=i8::MAX {
        for b in [-128, -1, 0, 1, 127] {
            for count in [0, 1, 7] {
                expect(
                    &p,
                    &decoded,
                    "compute",
                    &[Value::I8(a), Value::I8(b), Value::U64(count)],
                    1000,
                    Outcome::Returned(Value::I8((!(a ^ b)) >> count)),
                );
            }
        }
    }
    same_trap(
        &p,
        "compute",
        &[Value::I8(1), Value::I8(2), Value::U64(8)],
        "precondition false",
    );
}

const VIEWS: &str = r#"
#[total] fn observe(r:&[i16],other:&[i16],k:u64)->i16
    requires{k<(*r).len() && k<(*other).len()}
    ensures{result==old(*r)[k]}
{ return (*r)[k]; }
#[total] fn relay(r:&[i16],k:u64)->i16
    requires{k<(*r).len()}
    ensures{result==old(*r)[k]}
{ return observe(r,r,k); }
#[total] fn test(start:u64,length:u64,k:u64,value:i16)->[i16;4]
    requires{start<=4 && length<=4 && start+length<=4 && k<length}
{
    let mut a:[i16;4]=[11,22,33,44];
    if true {
        let s=&mut a[start..start+length];
        s[k]=value;
    }
    let observed:i16=relay(&a[start..start+length],k);
    assert(observed==value);
    return a;
}
"#;
#[test]
fn lexical_slice_relative_write_shared_aliases_and_nested_old_snapshots_roundtrip() {
    let p = source(VIEWS);
    let decoded = roundtrip(&p);
    for start in 0..4 {
        for length in 1..=4 - start {
            for k in 0..length {
                for val in [i16::MIN, -301, 0, i16::MAX] {
                    let mut out = [11, 22, 33, 44];
                    out[(start + k) as usize] = val;
                    expect(
                        &p,
                        &decoded,
                        "test",
                        &[
                            Value::U64(start),
                            Value::U64(length),
                            Value::U64(k),
                            Value::I16(val),
                        ],
                        20_000,
                        Outcome::Returned(Value::Array(out.into_iter().map(Value::I16).collect())),
                    );
                }
            }
        }
    }
    same_trap(
        &p,
        "test",
        &[Value::U64(1), Value::U64(2), Value::U64(2), Value::I16(42)],
        "precondition false",
    );
}

#[test]
fn loop_fuel_and_contract_traps_stay_identical() {
    let p = source(
        r#"
#[total] fn countdown(input:u64)->u64
    ensures{result==0 && old(input)==input}
{
    let mut n:u64=input;
    while n>0 invariant{n<=input} decreases{n}
    { n=n-1; }
    return n;
}
fn bad_post(v:i64)->i64 ensures{result==old(v)+1} {return v;}
fn wrong_shift(v:u8,n:u64)->u8 {return v << n;}
fn wrong_index(a:[i64;2],n:u64)->i64 {return a[n];}
"#,
    );
    let decoded = roundtrip(&p);
    for n in 0..=8 {
        for fuel in [0, 1, 10, 20, 50, 100, 200, 1000] {
            assert!(matches!(
                equivalent(&p, &decoded, "countdown", &[Value::U64(n)], fuel),
                Outcome::StepLimit | Outcome::Returned(Value::U64(0))
            ));
        }
        expect(
            &p,
            &decoded,
            "countdown",
            &[Value::U64(n)],
            20_000,
            Outcome::Returned(Value::U64(0)),
        );
        expect(
            &p,
            &decoded,
            "countdown",
            &[Value::U64(n)],
            0,
            Outcome::StepLimit,
        );
    }
    same_trap(&p, "bad_post", &[Value::I64(0)], "postcondition false");
    same_trap(
        &p,
        "wrong_shift",
        &[Value::U8(1), Value::U64(8)],
        "shift check #",
    );
    same_trap(
        &p,
        "wrong_index",
        &[
            Value::Array(vec![Value::I64(1), Value::I64(2)]),
            Value::U64(2),
        ],
        "bounds check #",
    );
}

fn unit(path: &[&str], text: &str, offset: usize) -> ModuleUnit {
    ModuleUnit {
        path: path.iter().map(|x| (*x).into()).collect(),
        file: parse_module(text).unwrap(),
        offset,
    }
}
#[test]
fn source_module_resolution_generic_nominals_payloads_and_spans_preserve_identity() {
    let mut units = vec![
        unit(
            &[],
            r#"
mod child;
use crate::child::Box as Container;
use crate::child::answer as wrapped;
use crate::child::Read as Result;
#[total] fn run(n:i64)->i64
requires{0<=n && n<=20}
ensures{result==old(n)+1}
{
    let b:Container<i64> = wrapped::<i64>(n);
    let r:Result=Result::Ready(b.val);
    match r { Result::Empty=>{return 0;}, Result::Ready(v)=>{return v+1;}, }
}
"#,
            0,
        ),
        unit(
            &["child"],
            r#"
pub struct Box<T>{val:T}
pub enum Read{Empty,Ready(i64)}
#[total] pub fn answer<T>(v:T)->Box<T> ensures{result.val==old(v)} {return new Box<T>{val:v};}
"#,
            4096,
        ),
    ];
    let p = rable_mir::lower(&resolve_modules(&units).unwrap()).unwrap();
    let decoded = roundtrip(&p);
    for n in 0..=20 {
        expect(
            &p,
            &decoded,
            "run",
            &[Value::I64(n)],
            20_000,
            Outcome::Returned(Value::I64(n + 1)),
        );
    }
    units.reverse();
    let reordered = rable_mir::lower(&resolve_modules(&units).unwrap()).unwrap();
    assert_eq!(
        encode_program(&p).unwrap(),
        encode_program(&reordered).unwrap()
    );
    // Byte offsets are intentional canonical identity: the same runtime
    // values do not erase a changed checked-operation source span.
    units[1].offset += 128;
    let root_changed = rable_mir::lower(&resolve_modules(&units).unwrap()).unwrap();
    assert_ne!(root_changed, p);
    assert_ne!(
        encode_program(&root_changed).unwrap(),
        encode_program(&p).unwrap()
    );
    assert_eq!(
        execute(&root_changed, "run", &[Value::I64(2)], 20_000),
        Outcome::Returned(Value::I64(3))
    );
}

#[test]
fn structurally_admitted_but_semantically_invalid_trees_still_fail_closed() {
    // Serialization is not verification. The format intentionally retains
    // malformed typed annotations for ordinary semantic rejection.
    let mut p = source("fn x(v:i8)->i8{return v;}");
    let out = Expr {
        ty: Ty::I8,
        kind: ExprKind::Binary(
            BinOp::BitXor,
            Box::new(Expr {
                ty: Ty::I8,
                kind: ExprKind::Local(0),
            }),
            Box::new(Expr {
                ty: Ty::U8,
                kind: ExprKind::Int(1),
            }),
        ),
    };
    p.functions[0].blocks[0].terminator = Terminator::Return(out);
    same_trap(&p, "x", &[Value::I8(1)], "bitwise operand type mismatch");
    let mut p = source(WORDS);
    let f = p.functions.iter_mut().find(|f| f.name == "update").unwrap();
    let place = f
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.statements)
        .find_map(|s| {
            if let Statement::Assign {
                place: place @ Place::FieldIndex { .. },
                ..
            } = s
            {
                Some(place)
            } else {
                None
            }
        })
        .unwrap();
    if let Place::FieldIndex { path, .. } = place {
        path.push(999);
    }
    same_trap(
        &p,
        "update",
        &[
            state([1, 2, 3, 4], 0, false),
            Value::U64(1),
            Value::U64(0),
            Value::I8(5),
        ],
        "record field",
    );
}

#[test]
fn deterministic_changed_and_truncated_ordinary_artifacts_are_not_same_identity() {
    let p = source("fn main()->i64{return 42;}");
    let baseline = encode_program(&p).unwrap();
    for cut in 0..baseline.len() {
        assert!(
            decode_program(&baseline[..cut]).is_err(),
            "truncation at {cut}"
        );
    }
    let mut trailing = baseline.clone();
    trailing.push(0);
    assert!(decode_program(&trailing).is_err());
    let mut seed = 0x5391_0937_155d_u64;
    // Small deterministic sample of one-byte changes to our own ordinary
    // artifacts. Any structurally valid new Program must have distinct
    // identity and reproduce the new canonical byte encoding exactly.
    for _ in 0..128 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        let index = (seed as usize) % baseline.len();
        let mut changed = baseline.clone();
        changed[index] ^= 1 << (seed >> 61);
        if let Ok(other) = decode_program(&changed) {
            assert_ne!(other, p, "byte change at {index} not reflected in identity");
            assert_eq!(encode_program(&other).unwrap(), changed);
        }
    }
    let changed = source("fn main()->i64{return 43;}");
    assert_ne!(encode_program(&changed).unwrap(), baseline);
    let copy = roundtrip(&changed);
    expect(
        &changed,
        &copy,
        "main",
        &[],
        100,
        Outcome::Returned(Value::I64(43)),
    );
}

#[test]
fn direct_mutable_dynamic_slice_mir_roundtrip_preserves_active_frame_and_traps() {
    use rable_mir::{BasicBlock, Function, Local};
    fn local(name: &str, ty: Ty, mutable: bool) -> Local {
        Local {
            name: name.into(),
            ty,
            mutable,
        }
    }
    fn expr(ty: Ty, kind: ExprKind) -> Expr {
        Expr { ty, kind }
    }
    fn get(ty: &Ty, i: usize) -> Expr {
        expr(ty.clone(), ExprKind::Local(i))
    }
    fn int(ty: Ty, n: i128) -> Expr {
        expr(ty, ExprKind::Int(n))
    }
    fn bin(ty: Ty, op: BinOp, a: Expr, b: Expr) -> Expr {
        expr(ty, ExprKind::Binary(op, Box::new(a), Box::new(b)))
    }
    fn block(statements: Vec<Statement>, ret: Expr) -> BasicBlock {
        BasicBlock {
            statements,
            terminator: Terminator::Return(ret),
            invariants: vec![],
            decreases: None,
        }
    }
    let arr = Ty::Array(Box::new(Ty::I16), 4);
    let slice = Ty::Slice(Box::new(Ty::I16));
    let r = Ty::Ref {
        mutable: true,
        inner: Box::new(slice.clone()),
    };
    let deref = |kind| {
        expr(
            slice.clone(),
            ExprKind::Deref(Box::new(expr(r.clone(), kind))),
        )
    };
    let len = |kind| expr(Ty::U64, ExprKind::Len(Box::new(deref(kind))));
    let at = |kind| {
        expr(
            Ty::I16,
            ExprKind::Index(Box::new(deref(kind)), Box::new(int(Ty::U64, 0))),
        )
    };
    let requirements = vec![bin(
        Ty::Bool,
        BinOp::Gt,
        len(ExprKind::Local(0)),
        int(Ty::U64, 0),
    )];
    let post = vec![
        bin(
            Ty::Bool,
            BinOp::Eq,
            len(ExprKind::Local(0)),
            len(ExprKind::Old(0)),
        ),
        bin(
            Ty::Bool,
            BinOp::Eq,
            at(ExprKind::Local(0)),
            get(&Ty::I16, 1),
        ),
    ];
    let mut helper = Function {
        name: "edit".into(),
        locals: vec![local("r", r.clone(), false), local("value", Ty::I16, false)],
        params: vec![0, 1],
        ret: Ty::Unit,
        entry: 0,
        blocks: vec![block(
            vec![Statement::Assign {
                place: Place::DerefIndex {
                    local: 0,
                    index: int(Ty::U64, 0),
                },
                value: get(&Ty::I16, 1),
            }],
            expr(Ty::Unit, ExprKind::Unit),
        )],
        requires: requirements.clone(),
        ensures: post.clone(),
        total: true,
        verified: false,
    };
    let relay = Function {
        name: "relay".into(),
        locals: vec![
            local("r", r.clone(), false),
            local("value", Ty::I16, false),
            local("done", Ty::Unit, false),
        ],
        params: vec![0, 1],
        ret: Ty::Unit,
        entry: 0,
        blocks: vec![block(
            vec![Statement::Call {
                dest: 2,
                function: "edit".into(),
                args: vec![get(&r, 0), get(&Ty::I16, 1)],
            }],
            get(&Ty::Unit, 2),
        )],
        requires: requirements,
        ensures: post,
        total: true,
        verified: false,
    };
    let caller = Function {
        name: "run".into(),
        locals: vec![
            local("start", Ty::U64, false),
            local("len", Ty::U64, false),
            local("value", Ty::I16, false),
            local("owner", arr.clone(), true),
            local("done", Ty::Unit, false),
        ],
        params: vec![0, 1, 2],
        ret: arr.clone(),
        entry: 0,
        blocks: vec![block(
            vec![
                Statement::Assign {
                    place: Place::Local(3),
                    value: expr(
                        arr.clone(),
                        ExprKind::Array(
                            [11, 22, 33, 44]
                                .into_iter()
                                .map(|n| int(Ty::I16, n))
                                .collect(),
                        ),
                    ),
                },
                Statement::Call {
                    dest: 4,
                    function: "relay".into(),
                    args: vec![
                        expr(
                            r.clone(),
                            ExprKind::BorrowSlice {
                                local: 3,
                                start: Box::new(get(&Ty::U64, 0)),
                                len: Box::new(get(&Ty::U64, 1)),
                            },
                        ),
                        get(&Ty::I16, 2),
                    ],
                },
            ],
            get(&arr, 3),
        )],
        requires: vec![],
        ensures: vec![],
        total: true,
        verified: false,
    };
    let p = Program {
        functions: vec![helper.clone(), relay, caller],
    };
    let decoded = roundtrip(&p);
    for start in 0..4 {
        for length in 1..=4 - start {
            for val in [-32768, -301, 0, 32767] {
                let mut out = [11, 22, 33, 44];
                out[start as usize] = val;
                expect(
                    &p,
                    &decoded,
                    "run",
                    &[Value::U64(start), Value::U64(length), Value::I16(val)],
                    1000,
                    Outcome::Returned(Value::Array(out.into_iter().map(Value::I16).collect())),
                );
            }
        }
    }
    same_trap(
        &p,
        "run",
        &[Value::U64(4), Value::U64(0), Value::I16(1)],
        "precondition false",
    );
    same_trap(
        &p,
        "run",
        &[Value::U64(3), Value::U64(2), Value::I16(1)],
        "exclusive slice borrow extent out of bounds",
    );
    // Make the helper falsely promise preservation of the first cell.
    // Replayed actual effects must expose the violated postcondition.
    helper.ensures.push(bin(
        Ty::Bool,
        BinOp::Eq,
        at(ExprKind::Local(0)),
        at(ExprKind::Old(0)),
    ));
    let mut bad = p;
    bad.functions[0] = helper;
    same_trap(
        &bad,
        "run",
        &[Value::U64(1), Value::U64(1), Value::I16(1)],
        "postcondition false",
    );
}

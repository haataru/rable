//! Actual bounded Rable arena and symbol-table source, independently checked
//! against ordinary Rust word decoding and graph reachability. No host launch.
use rable_logic::{Verdict, verify};
use rable_mir::{
    Program, RawModuleUnit, Ty, decode_program, encode_program, lower, resolve_project_modules,
};
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::parse_project_module;
use std::fmt::Write as _;
const AST: &str = include_str!("../../../library/mini_ast.rb");
const OUTCOME: &str = include_str!("../../../library/outcome.rb");
const HEADER: &str = "mod outcome; mod mini_ast; use crate::outcome::Option; use crate::outcome::Result; use crate::mini_ast::Arena; use crate::mini_ast::AstId; use crate::mini_ast::AstNode; use crate::mini_ast::AstVisit; use crate::mini_ast::Added; use crate::mini_ast::SymbolTable; use crate::mini_ast::SymbolId; use crate::mini_ast::valid; use crate::mini_ast::append; use crate::mini_ast::get; use crate::mini_ast::next; use crate::mini_ast::pack_node; use crate::mini_ast::decode_node; use crate::mini_ast::symbol_lookup; use crate::mini_ast::symbol_declare;";

const SCALAR: &str = "#[verified] #[total] fn packed(t:u8,a:u8,b:u8)->u32{return pack_node(t,a,b);} #[verified] #[total] fn decoded(w:u32)->AstNode{return decode_node(w);} #[verified] #[total] fn lookup(m:u8,n:u8)->Option<SymbolId>{return symbol_lookup(new SymbolTable{mask:m},n);} #[verified] #[total] fn declare(m:u8,n:u8)->Result<SymbolTable,u8>{return symbol_declare(new SymbolTable{mask:m},n);}";

fn root() -> String {
    let mut s = HEADER.to_owned();
    for n in [0, 4, 8] {
        writeln!(s,"#[verified] #[total] fn v{n}(cells:[AstNode;{n}],used:u64)->bool {{ return valid::<const {n}>(new Arena<const {n}>{{nodes:cells,used:used}}); }}").unwrap();
        writeln!(s,"#[verified] #[total] fn a{n}(cells:[AstNode;{n}],used:u64,t:u8,a:u8,b:u8)->Result<Added<const {n}>,u8> {{ return append::<const {n}>(new Arena<const {n}>{{nodes:cells,used:used}},t,a,b); }}").unwrap();
        writeln!(s,"#[verified] #[total] fn g{n}(cells:[AstNode;{n}],used:u64,id:u8)->Option<AstNode> {{ return get::<const {n}>(new Arena<const {n}>{{nodes:cells,used:used}},new AstId{{index:id}}); }}").unwrap();
        writeln!(s,"#[verified] #[total] fn n{n}(cells:[AstNode;{n}],used:u64,p:u64)->Option<AstVisit> {{ return next::<const {n}>(new Arena<const {n}>{{nodes:cells,used:used}},p); }}").unwrap();
    }
    s.push_str(SCALAR);
    s
}
fn program(source: &str, ast: &str) -> Program {
    let units = vec![
        RawModuleUnit {
            path: vec![],
            offset: 0,
            file: parse_project_module(source).unwrap(),
        },
        RawModuleUnit {
            path: vec!["outcome".into()],
            offset: 100_000,
            file: parse_project_module(OUTCOME).unwrap(),
        },
        RawModuleUnit {
            path: vec!["mini_ast".into()],
            offset: 200_000,
            file: parse_project_module(ast).unwrap(),
        },
    ];
    lower(&resolve_project_modules(units).unwrap()).unwrap()
}
fn ret<'a>(p: &'a Program, n: &str) -> &'a Ty {
    &p.functions.iter().find(|f| f.name == n).unwrap().ret
}
fn field<'a>(ty: &'a Ty, name: &str) -> &'a Ty {
    let Ty::Record { fields, .. } = ty else {
        panic!("expected record {ty:?}")
    };
    &fields.iter().find(|(k, _)| k == name).unwrap().1
}
fn rec(ty: &Ty, fields: Vec<Value>) -> Value {
    let Ty::Record { name, .. } = ty else {
        panic!("expected record")
    };
    Value::Record {
        name: name.clone(),
        fields,
    }
}
fn variant<'a>(ty: &'a Ty, tag: &str) -> &'a [Ty] {
    let Ty::Sum { variants, .. } = ty else {
        panic!("sum expected")
    };
    &variants.iter().find(|(n, _)| n == tag).unwrap().1
}
fn sum(ty: &Ty, tag: &str, fields: Vec<Value>) -> Value {
    let Ty::Sum { name, .. } = ty else {
        panic!("sum expected")
    };
    Value::Sum {
        name: name.clone(),
        variant: tag.into(),
        fields,
    }
}
fn run(p: &Program, n: &str, args: &[Value], want: Value) {
    assert_eq!(
        execute(p, n, args, 50_000),
        Outcome::Returned(want),
        "{n} {args:?}"
    );
}
fn arr(p: &Program, w: &[u32]) -> Value {
    Value::Array(w.iter().map(|&v| node(ret(p, "decoded"), v)).collect())
}
fn word(tag: u8, a: u8, b: u8) -> u32 {
    u32::from_le_bytes([a, b, tag, 0])
}
fn well(w: u32, i: usize) -> bool {
    let [a, b, tag, _] = w.to_le_bytes();
    match tag {
        1 => b == 0,
        2 => a < 4 && b == 0,
        3..=5 => (a as usize) < i && (b as usize) < i,
        _ => false,
    }
}
fn valid(w: &[u32], used: u64) -> bool {
    let Ok(n) = usize::try_from(used) else {
        return false;
    };
    w.get(..n)
        .is_some_and(|active| active.iter().enumerate().all(|(i, &w)| well(w, i)))
}
fn independently_acyclic(w: &[u32], used: usize) -> bool {
    fn visit(w: &[u32], i: usize, seen: &mut [bool], done: &mut [bool]) -> bool {
        if i >= w.len() || seen[i] {
            return false;
        }
        if done[i] {
            return true;
        }
        seen[i] = true;
        let [a, b, tag, _] = w[i].to_le_bytes();
        if (3..=5).contains(&tag)
            && (!visit(w, a as usize, seen, done) || !visit(w, b as usize, seen, done))
        {
            return false;
        }
        seen[i] = false;
        done[i] = true;
        true
    }
    let w = &w[..used];
    let mut seen = vec![false; used];
    let mut done = seen.clone();
    (0..used).all(|i| visit(w, i, &mut seen, &mut done))
}
fn node(ty: &Ty, w: u32) -> Value {
    let [a, b, t, _] = w.to_le_bytes();
    rec(ty, vec![Value::U8(t), Value::U8(a), Value::U8(b)])
}
fn check_arena(p: &Program, w: &[u32], used: u64) {
    let n = w.len();
    let v = valid(w, used);
    run(
        p,
        &format!("v{n}"),
        &[arr(p, w), Value::U64(used)],
        Value::Bool(v),
    );
    if v {
        assert!(independently_acyclic(w, used as usize));
    }
    let g = format!("g{n}");
    let t = ret(p, &g);
    let payload = &variant(t, "Some")[0];
    let next = format!("n{n}");
    let nt = ret(p, &next);
    let nv = &variant(nt, "Some")[0];
    for id in (0..=n as u8).chain([255]) {
        let present = v && u64::from(id) < used;
        let expected = if present {
            sum(t, "Some", vec![node(payload, w[id as usize])])
        } else {
            sum(t, "None", vec![])
        };
        run(
            p,
            &g,
            &[arr(p, w), Value::U64(used), Value::U8(id)],
            expected,
        );
        let expected = if present {
            sum(
                nt,
                "Some",
                vec![rec(
                    nv,
                    vec![
                        rec(field(nv, "id"), vec![Value::U8(id)]),
                        node(field(nv, "node"), w[id as usize]),
                        Value::U64(u64::from(id) + 1),
                    ],
                )],
            )
        } else {
            sum(nt, "None", vec![])
        };
        run(
            p,
            &next,
            &[arr(p, w), Value::U64(used), Value::U64(u64::from(id))],
            expected,
        );
    }
    run(
        p,
        &next,
        &[arr(p, w), Value::U64(used), Value::U64(u64::MAX)],
        sum(nt, "None", vec![]),
    );
    let name = format!("a{n}");
    let rt = ret(p, &name);
    let add = &variant(rt, "Ok")[0];
    let arena = field(add, "arena");
    let id = field(add, "id");
    for tag in [0, 1, 2, 3, 4, 5, 6, 255] {
        for (a, b) in [(0, 0), (1, 0), (3, 2), (4, 1), (255, 255)] {
            let wnew = word(tag, a, b);
            let error = if !v {
                1
            } else if used == n as u64 {
                2
            } else if !well(wnew, used as usize) {
                3
            } else {
                0
            };
            let expected = if error == 0 {
                let mut next = w.to_vec();
                next[used as usize] = wnew;
                sum(
                    rt,
                    "Ok",
                    vec![rec(
                        add,
                        vec![
                            rec(arena, vec![arr(p, &next), Value::U64(used + 1)]),
                            rec(id, vec![Value::U8(used as u8)]),
                        ],
                    )],
                )
            } else {
                sum(rt, "Err", vec![Value::U8(error)])
            };
            run(
                p,
                &name,
                &[
                    arr(p, w),
                    Value::U64(used),
                    Value::U8(tag),
                    Value::U8(a),
                    Value::U8(b),
                ],
                expected,
            );
        }
    }
}

#[test]
fn actual_copy_arena_bounds_stable_ids_and_independent_cycle_check() {
    let p = program(&root(), AST);
    let replay = decode_program(&encode_program(&p).unwrap()).unwrap();
    assert_eq!(p, replay);
    let checked = verify(&replay);
    assert!(
        checked.verified.is_some(),
        "{:?}",
        checked
            .findings
            .iter()
            .filter(|f| f.verdict != Verdict::Proved)
            .collect::<Vec<_>>()
    );
    assert!(
        checked
            .findings
            .iter()
            .all(|f| f.verdict == Verdict::Proved)
    );
    let p = checked.verified.as_ref().unwrap().program();
    let cases = [
        [word(1, 7, 0), word(2, 3, 0), word(4, 0, 1), word(5, 2, 2)],
        [word(3, 0, 0), word(1, 0, 0), word(1, 0, 0), 0],
        [word(1, 5, 0), word(3, 2, 0), word(3, 1, 0), 0],
        [word(1, 0, 1), word(2, 4, 0), 0, u32::MAX],
        [word(1, 255, 0), word(6, 255, 0), word(2, 0, 0), 0],
    ];
    for w in cases {
        for used in [0, 1, 2, 3, 4, 5, u64::MAX] {
            check_arena(p, &w, used);
        }
    }
    for used in [0, 1, u64::MAX] {
        check_arena(p, &[], used);
    }
    let mut wide = [0; 8];
    wide[0] = word(1, 255, 0);
    wide[1] = word(2, 0, 0);
    for (i, w) in wide.iter_mut().enumerate().skip(2) {
        *w = word(3, (i - 1) as u8, (i - 2) as u8);
    }
    for used in [0, 7, 8, 9, u64::MAX] {
        check_arena(p, &wide, used);
    }
    wide[7] = word(5, 7, 1);
    check_arena(p, &wide, 8);
}

// Keep all name/mask combinations and all selected serialized node bytes,
// but replay on a scalar-only ordinary module. The interpreter checks the
// complete call graph on every invocation; unrelated AST instantiations
// must not dominate this differential corpus.
#[test]
fn actual_serialization_and_symbol_table_exhaustive_names() {
    let source = format!("{HEADER}{SCALAR}");
    let scalar = program(&source, AST);
    let checked = verify(&scalar);
    assert!(
        checked
            .findings
            .iter()
            .all(|f| f.verdict == Verdict::Proved)
    );
    let p = checked.verified.as_ref().unwrap().program();
    for tag in 0..=255 {
        for (a, b) in [(0, 0), (1, 255), (255, 1), (255, 255)] {
            let w = word(tag, a, b);
            run(
                p,
                "packed",
                &[Value::U8(tag), Value::U8(a), Value::U8(b)],
                Value::U32(w),
            );
            run(
                p,
                "decoded",
                &[Value::U32(w | 0xff000000)],
                node(ret(p, "decoded"), w),
            );
        }
    }
    let lookup = ret(p, "lookup");
    let declare = ret(p, "declare");
    for mask in (0..=16).chain([255]) {
        for n in 0..=255 {
            let id = if (97..=100).contains(&n) {
                Some(n - 97)
            } else {
                None
            };
            let present = mask <= 15 && id.is_some_and(|i| mask & (1 << i) != 0);
            let expected = if present {
                sum(
                    lookup,
                    "Some",
                    vec![rec(
                        &variant(lookup, "Some")[0],
                        vec![Value::U8(id.unwrap())],
                    )],
                )
            } else {
                sum(lookup, "None", vec![])
            };
            run(p, "lookup", &[Value::U8(mask), Value::U8(n)], expected);
            let error = if mask > 15 {
                1
            } else if id.is_none() {
                2
            } else if present {
                3
            } else {
                0
            };
            let expected = if error == 0 {
                sum(
                    declare,
                    "Ok",
                    vec![rec(
                        &variant(declare, "Ok")[0],
                        vec![Value::U8(mask | (1 << id.unwrap()))],
                    )],
                )
            } else {
                sum(declare, "Err", vec![Value::U8(error)])
            };
            run(p, "declare", &[Value::U8(mask), Value::U8(n)], expected);
        }
    }
}

#[test]
fn false_packing_contract_is_refuted() {
    let wrong = AST.replace(
        "result < 16777216 && (result >> 16) == cast::<u32>(tag)",
        "result == 0 && (result >> 16) == cast::<u32>(tag)",
    );
    assert_ne!(wrong, AST);
    let p = program(&root(), &wrong);
    let checked = verify(&p);
    assert!(checked.verified.is_none());
    assert!(
        checked
            .findings
            .iter()
            .any(|f| f.verdict == Verdict::Refuted)
    );
}

#[test]
fn false_self_edge_contract_is_refuted() {
    // Closed counterexample: the only node points to itself twice.
    // The independently proved valid() summary must reject this asserted
    // successful validation, without asking the solver to invent an array.
    let source = format!(
        "{HEADER} #[verified] #[total] fn main()->bool ensures{{result}} {{let node=new AstNode{{tag:3,a:0,b:0}};return valid::<const 1>(new Arena<const 1>{{nodes:[node],used:1}});}}"
    );
    let checked = verify(&program(&source, AST));
    assert!(checked.verified.is_none());
    assert!(
        checked
            .findings
            .iter()
            .any(|f| f.verdict == Verdict::Refuted),
        "{:?}",
        checked.findings
    );
}

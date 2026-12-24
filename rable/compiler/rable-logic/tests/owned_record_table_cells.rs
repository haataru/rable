use rable_logic::{Verdict, certify_linear, verify};
use rable_mir::{BinOp, Expr, ExprKind, Local, Place, Program, Statement, Ty, lower};

fn mir(src: &str) -> Program {
    lower(&rable_syntax::parse(src).expect("parse fixture")).expect("lower fixture")
}
fn good(src: &str) -> Program {
    let p = mir(src);
    let r = verify(&p);
    assert!(r.verified.is_some(), "{src}\n{:?}", r.findings);
    p
}
const DEFS: &str = "struct Payload{words:[u8;2]} struct Slot{generation:u16,used:bool,payload:Payload} struct Table{slots:[Slot;3],tag:bool}";
const UPDATE: &str = "struct Payload{words:[u8;2]} struct Slot{generation:u16,used:bool,payload:Payload} struct Table{slots:[Slot;3],tag:bool} #[total] fn update(t:Table,i:u64,v:u8)->Table requires{i<3} ensures{result.slots[i].payload.words[0]==v && result.slots[i].used && result.tag==old(t).tag} ensures{forall k:u64 in 0..3{(k==i || result.slots[k].payload.words[0]==old(t).slots[k].payload.words[0]) && result.slots[k].payload.words[1]==old(t).slots[k].payload.words[1] && result.slots[k].generation==old(t).slots[k].generation}} {let mut q=t;let cell=q.slots[i];q.slots[i]=new Slot{generation:cell.generation,used:true,payload:new Payload{words:[v,cell.payload.words[1]]}};return q;}";
#[test]
fn dynamic_nested_record_cell_update_preserves_all_other_cells_and_fields() {
    good(UPDATE);
    good(&format!(
        "{UPDATE} fn f(a:Table,v:u8)->u8 ensures{{result==a.slots[2].payload.words[0]}}{{let b=update(a,1,v);assert(b.slots[1].payload.words[0]==v && b.slots[1].used);assert(b.tag==a.tag);return b.slots[2].payload.words[0];}}"
    ));
}
#[test]
fn top_level_array_value_snapshot_and_whole_element_dynamic_assignment() {
    good(&format!(
        "{DEFS} fn f(a:[Slot;3],i:u64)->u16 requires{{i<3}} ensures{{result==old(a)[i].generation}}{{let mut q=a;let snap=q[i];q[i]=new Slot{{generation:0,used:false,payload:new Payload{{words:[0,0]}}}};return snap.generation;}}"
    ));
}
#[test]
fn whole_table_array_return_retains_nominal_layout_and_precise_contract() {
    good(&format!(
        "{DEFS} #[total] fn set(a:[Slot;2],i:u64,v:Slot)->[Slot;2] requires{{i<2}} ensures{{result[i].generation==v.generation && result[i].used==v.used}} ensures{{forall k:u64 in 0..2{{k==i || result[k].generation==old(a)[k].generation}}}}{{let mut q=a;q[i]=v;return q;}} fn f(a:[Slot;2],v:Slot)->u16 ensures{{result==v.generation}}{{return set(a,0,v)[0].generation;}}"
    ));
}
#[test]
fn nested_record_array_of_record_arrays_and_zero_length_field() {
    good(
        "struct S{x:i64} struct Row{slots:[S;2],unused:[S;0]} struct Grid{rows:[Row;2],id:u8} fn f(g:Grid,i:u64,j:u64)->i64 requires{i<2 && j<2} ensures{result==old(g).rows[i].slots[j].x}{let mut a=g;let snap=a.rows[i];let mut row=a.rows[i];row.slots[j]=new S{x:42};a.rows[i]=row;assert(a.id==g.id && a.rows[i].slots[j].x==42 && a.rows[i].unused.len()==0);return snap.slots[j].x;}",
    );
    good(
        "struct S{x:i64} #[total] fn empty()->[S;0]{return [];} fn f()->u64 ensures{result==0}{return empty().len();}",
    );
}
#[test]
fn literal_cell_update_has_independent_linear_certificate() {
    let p = good(
        "struct S{x:i64,flag:bool} #[total] fn set(a:[S;2],v:i64)->[S;2] ensures{result[0].x==old(a)[0].x} ensures{result[0].flag==old(a)[0].flag} ensures{result[1].x==v} ensures{!result[1].flag}{let mut b=a;b[1]=new S{x:v,flag:false};return b;}",
    );
    certify_linear(&p).expect("independent linear cell update certificate");
}
#[test]
fn concrete_false_frame_replays_full_typed_nested_array_cells() {
    let p = mir(
        "struct S{x:i64,flag:bool} struct T{slots:[S;2]} fn bad(t:T,i:u64)->i64 requires{i==1 && t.slots[0].x==4 && !t.slots[0].flag && t.slots[1].x==7 && t.slots[1].flag} ensures{result==old(t).slots[i].x}{let mut q=t;q.slots[i]=new S{x:42,flag:false};return q.slots[i].x;}",
    );
    let r = verify(&p);
    assert!(r.verified.is_none());
    let f = r
        .findings
        .iter()
        .find(|f| f.verdict == Verdict::Refuted)
        .unwrap_or_else(|| panic!("{:?}", r.findings));
    assert_eq!(
        f.counterexample,
        [
            ("t.slots[0].x".into(), "4".into()),
            ("t.slots[0].flag".into(), "false".into()),
            ("t.slots[1].x".into(), "7".into()),
            ("t.slots[1].flag".into(), "true".into()),
            ("i".into(), "1".into())
        ]
    );
}
#[test]
fn empty_and_out_of_cell_bounds_cannot_use_parent_storage() {
    for src in [
        "struct S{x:i64} struct T{slots:[S;0],marker:i64} fn bad(a:T)->i64 {return a.slots[0].x;}",
        "struct S{x:i64} struct T{slots:[S;1],marker:i64} fn bad(a:T)->i64 {let mut b=a;b.slots[1]=new S{x:42};return b.marker;}",
    ] {
        let r = verify(&mir(src));
        assert!(
            r.verified.is_none() && r.findings.iter().any(|f| f.verdict == Verdict::Refuted),
            "{:?}",
            r.findings
        );
    }
}
#[test]
fn malformed_direct_mir_record_cell_wrong_nominal_type_and_mutability() {
    let p = mir("struct S{x:i64} fn f(a:[S;2])->i64 {let mut b=a;b[0]=new S{x:42};return b[0].x;}");
    let owner = p.functions[0]
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .find_map(|s| match s {
            Statement::Assign {
                place: Place::Index { local, .. },
                ..
            } => Some(*local),
            _ => None,
        })
        .unwrap();
    let mut bad = p.clone();
    bad.functions[0].locals[owner].mutable = false;
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let param = bad.functions[0].params[0];
    bad.functions[0].locals[param].mutable = true;
    assert!(verify(&bad).verified.is_none());
    let mut bad = p.clone();
    let st = bad.functions[0]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.statements)
        .find(|s| {
            matches!(
                s,
                Statement::Assign {
                    place: Place::Index { .. },
                    ..
                }
            )
        })
        .unwrap();
    let Statement::Assign { value, .. } = st else {
        unreachable!()
    };
    let Ty::Record { name, .. } = &mut value.ty else {
        unreachable!()
    };
    *name = "Other".into();
    assert!(verify(&bad).verified.is_none());
}
#[test]
fn zero_length_identity_and_whole_record_array_equality_not_erased() {
    let mut p = mir("struct S{x:i64} fn f(a:[S;0])->u64{return a.len();}");
    let a = p.functions[0].params[0];
    let e = Expr {
        ty: p.functions[0].locals[a].ty.clone(),
        kind: ExprKind::Local(a),
    };
    p.functions[0].requires.push(Expr {
        ty: Ty::Bool,
        kind: ExprKind::Binary(BinOp::Eq, Box::new(e.clone()), Box::new(e)),
    });
    assert!(verify(&p).verified.is_none());
    p.functions[0].requires.clear();
    p.functions[0].locals.push(Local {
        name: "dead".into(),
        mutable: false,
        ty: Ty::Array(
            Box::new(Ty::Record {
                name: "S".into(),
                fields: vec![("x".into(), Ty::Bool)],
            }),
            0,
        ),
    });
    assert!(verify(&p).verified.is_none());
}
#[test]
fn loop_havoc_requires_cell_and_sibling_frame_invariant() {
    good(
        "struct S{x:u8,flag:bool} #[total] fn f(n:u8)->u8 ensures{result==0}{let mut a:[S;2]=[new S{x:n,flag:false},new S{x:7,flag:true}];while a[0].x>0 invariant{a[1].x==7 && a[1].flag && !a[0].flag} decreases{a[0].x}{a[0]=new S{x:a[0].x-1,flag:false};}assert(a[1].x==7 && a[1].flag);return a[0].x;}",
    );
    let p = mir(
        "struct S{x:u8} #[total] fn bad(n:u8)->u8 ensures{result==0}{let mut a:[S;2]=[new S{x:0},new S{x:0}];let mut k=n;while k>0 invariant{true} decreases{k}{a[1]=new S{x:1};k=k-1;}return a[1].x;}",
    );
    assert!(verify(&p).verified.is_none());
}
#[test]
fn abi_counts_flattened_record_cells_and_hidden_result_slot() {
    good(
        "struct S{x:u16,flag:bool} #[total] fn read(a:[S;16])->u16 ensures{result==a[15].x}{return a[15].x;} fn f(a:[S;16])->u16 ensures{result==a[15].x}{return read(a);}",
    );
    let p = mir(
        "struct S{x:u16,flag:bool} #[total] fn read(a:[S;16])->u16{return a[15].x;} fn f(a:[S;16])->u16{return read(a);}",
    );
    let mut bad = p.clone();
    let f = &mut bad.functions[0];
    let index = f.locals.len();
    f.locals.push(Local {
        name: "extra".into(),
        ty: Ty::Bool,
        mutable: false,
    });
    f.params.push(index);
    // Even without fixing the call's arity, this cannot be admitted.
    assert!(verify(&bad).verified.is_none());
}

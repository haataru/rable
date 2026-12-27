use rable_mir::Ty;
use rable_mir::owned_sequence::*;

const SCALAR: &str = r#"
#[verified] fn first(v:&Vec<i16>)->i16 effects [Alloc]
ensures{result==-32768}
{let item:i16=vec_at(v,0);return item;}
#[verified] fn append(v:&mut Vec<i16>, item:i16)->bool effects [Alloc]
ensures{result==true || result==false}
{
 let ready:bool=vec_try_reserve(v,2);
 if ready {let added:bool=vec_try_push(v,item);return added;} else {return false;}
}
#[verified] fn main()->u8 effects [Alloc]
ensures{result==17 || result==173}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready {} else {vec_drop(values);return 17;}
 let added:bool=vec_try_push(&mut values,-32768);
 if added {} else {vec_drop(values);return 99;}
 let row:i16=first(&values);
 let changed:bool=append(&mut values,32767);
 let row_again:i16=first(&values);
 let n:u64=vec_len(&values);
 vec_drop(values);
 return 173;
}
"#;

const RECORDS: &str = r#"
struct Reading { code:u8, present:bool, value:i16 }
struct Limit { code:u8, present:bool, value:i16 }
#[verified] fn inspect(v:&Vec<Reading>, other:&mut Vec<Limit>)->u8 effects [Alloc]
ensures{result==42}
{
 let n:u64=vec_len(v);
 let ready:bool=vec_try_reserve(other,1);
 return 42;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==42}
{
 let readings:Vec<Reading>=vec_empty::<Reading>();
 let mut limits:Vec<Limit>=vec_empty::<Limit>();
 let answer:u8=inspect(&readings,&mut limits);
 vec_drop(readings);vec_drop(limits);
 return answer;
}
"#;

const SAME_SHAPE: &str = r#"
#[verified] fn inspect(a:&Vec<i16>, b:&Vec<i16>)->u8 effects [Alloc] ensures{result==42}
{let x:u64=vec_len(a);let y:u64=vec_len(b);return 42;}
#[verified] fn mixed(a:&Vec<i16>, b:Vec<i16>)->u8 effects [Alloc] ensures{result==42}
{let x:u64=vec_len(a);vec_drop(b);return 42;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==42}
{
 let first:Vec<i16>=vec_empty::<i16>();
 let second:Vec<i16>=vec_empty::<i16>();
 let n:u8=inspect(&first,&second);
 let answer:u8=mixed(&first,second);
 vec_drop(first);return answer;
}
"#;

fn lower(text: &str) -> SequenceModule {
    lower_module(&rable_syntax::parse(text).expect("fixture parses"))
        .expect("fixture lowers structurally")
}

fn rejects(text: &str) {
    // All source mutations are rejected either at syntax or at this exact
    // staged typed boundary; no successful lowering can hide a loan error.
    let result = rable_syntax::parse(text).and_then(|ast| lower_module(&ast));
    assert!(result.is_err(), "unexpected admitted loan shape: {text}");
}

fn changed(source: &str, old: &str, new: &str) {
    assert!(source.contains(old), "mutation must change actual source");
    rejects(&source.replace(old, new));
}

fn issue(module: &SequenceModule) -> Issue {
    check_module(module)
        .expect_err("mutated typed graph rejected")
        .issue
}

fn calls(f: &SequenceFunction) -> Vec<(&[CallArg], FunctionId)> {
    f.blocks
        .iter()
        .flat_map(|b| &b.ops)
        .filter_map(|op| match op {
            Op::Call { args, callee, .. } => Some((args.as_slice(), *callee)),
            _ => None,
        })
        .collect()
}

#[test]
fn actual_call_scoped_scalar_loans_keep_exact_mode_and_owner_origin() {
    let program = lower(SCALAR);
    let shape = program.shapes.iter().position(|t| t == &Ty::I16).unwrap();
    let first = &program.functions[0];
    let append = &program.functions[1];
    let main = &program.functions[program.entry];
    assert_eq!(
        first.locals[first.params[0]],
        LocalDecl {
            kind: LocalKind::Shared(shape),
            mutable: false,
        }
    );
    assert_eq!(
        append.locals[append.params[0]],
        LocalDecl {
            kind: LocalKind::Exclusive(shape),
            mutable: false,
        }
    );
    assert_eq!(
        append.locals[append.params[1]].kind,
        LocalKind::Value(shape)
    );
    assert_eq!(
        first.locals[first.params[0]].kind.loan(),
        Some((LoanMode::Shared, shape))
    );
    assert_eq!(
        append.locals[append.params[0]].kind.loan(),
        Some((LoanMode::Exclusive, shape))
    );
    assert!(matches!(first.blocks[0].ops[0], Op::At{owner,..} if owner==first.params[0]));
    assert!(
        append
            .blocks
            .iter()
            .flat_map(|b| &b.ops)
            .any(|op| matches!(op,Op::ReserveTo{owner,..} if *owner==append.params[0]))
    );
    assert!(
        append
            .blocks
            .iter()
            .flat_map(|b| &b.ops)
            .any(|op| matches!(op,Op::Push{owner,..} if *owner==append.params[0]))
    );
    let owner = main
        .locals
        .iter()
        .position(|l| l.kind == LocalKind::Owner(OwnerType::vector(shape)))
        .unwrap();
    let actual = calls(main);
    assert_eq!(actual[0], (&[CallArg::Share(owner)][..], 0));
    assert!(matches!(actual[1], ([CallArg::Mut(o),CallArg::Copy(_)],1) if *o==owner));
    assert_eq!(actual[2], (&[CallArg::Share(owner)][..], 0));
    assert!(
        main.blocks
            .iter()
            .flat_map(|b| &b.ops)
            .any(|op| matches!(op,Op::Drop{owner:o} if *o==owner))
    );
    let checked = check_module(&program).unwrap();
    assert_eq!(
        checked.peak_owners, 1,
        "lent storage is counted exactly once"
    );
    assert_eq!(checked.call_depth, 2);
    assert_eq!(
        check_copy_module(&program).unwrap_err().issue,
        Issue::UnsupportedLoan
    );
}

#[test]
fn exact_nominal_shapes_and_distinct_mixed_loan_take_packets() {
    let nominal = lower(RECORDS);
    let helper = &nominal.functions[0];
    let a = helper.locals[helper.params[0]].kind;
    let b = helper.locals[helper.params[1]].kind;
    assert!(matches!(a, LocalKind::Shared(_)));
    assert!(matches!(b, LocalKind::Exclusive(_)));
    assert_ne!(
        a.shape(),
        b.shape(),
        "same-width nominal records remain distinct"
    );
    assert_eq!(check_module(&nominal).unwrap().peak_owners, 2);
    let mixed = lower(SAME_SHAPE);
    let actual = calls(&mixed.functions[mixed.entry]);
    assert!(matches!(actual[0],([CallArg::Share(a),CallArg::Share(b)],0) if a!=b));
    assert!(matches!(actual[1],([CallArg::Share(a),CallArg::Take(b)],1) if a!=b));
    assert_eq!(check_module(&mixed).unwrap().peak_owners, 2);
    assert!(check_copy_module(&mixed).is_err());
}

#[test]
fn rejects_alias_wrong_nominal_mode_and_lender_liveness() {
    changed(
        SAME_SHAPE,
        "inspect(&first,&second)",
        "inspect(&first,&first)",
    );
    changed(SAME_SHAPE, "mixed(&first,second)", "mixed(&first,first)");
    changed(
        RECORDS,
        "inspect(&readings,&mut limits)",
        "inspect(&limits,&mut readings)",
    );
    changed(
        RECORDS,
        "inspect(&readings,&mut limits)",
        "inspect(&readings,&limits)",
    );
    changed(RECORDS, "let mut limits:", "let limits:");
    changed(SCALAR, "first(&values)", "first(&mut values)");
    changed(
        SCALAR,
        "let row:i16=first(&values);",
        "vec_drop(values);let row:i16=first(&values);",
    );
    changed(
        SCALAR,
        "let row:i16=first(&values);",
        "let moved:Vec<i16>=values;let row:i16=first(&values);",
    );
}

#[test]
fn rejects_forwarding_escaping_moving_dropping_and_shared_mutation() {
    changed(SCALAR, "vec_at(v,0)", "vec_at(&v,0)");
    changed(
        SCALAR,
        "let item:i16=vec_at(v,0);",
        "let item:i16=vec_at(v,0);vec_drop(v);",
    );
    changed(
        SCALAR,
        "let item:i16=vec_at(v,0);",
        "let item:i16=vec_at(v,0);let moved:Vec<i16>=v;",
    );
    changed(
        SCALAR,
        "let item:i16=vec_at(v,0);",
        "let item:i16=vec_at(v,0);let local:&Vec<i16>=v;",
    );
    changed(
        SCALAR,
        "let item:i16=vec_at(v,0);",
        "let item:i16=vec_at(v,0);let denied:bool=vec_try_reserve(v,2);",
    );
    changed(
        SCALAR,
        "let item:i16=vec_at(v,0);",
        "let item:i16=vec_at(v,0);let denied:bool=append(&mut v,item);",
    );
    changed(
        SCALAR,
        "let item:i16=vec_at(v,0);",
        "let item:i16=vec_at(v,0);let forward:i16=first(&v);",
    );
    changed(
        SCALAR,
        "fn first(v:&Vec<i16>)->i16",
        "fn first(v:&Vec<i16>)->&Vec<i16>",
    );
    changed(SCALAR, "fn first(v:&Vec<i16>)", "fn first(mut v:&Vec<i16>)");
    changed(
        SCALAR,
        "fn first(v:&Vec<i16>)->i16 effects [Alloc]",
        "fn first(v:&Vec<i16>)->i16",
    );
    changed(
        SCALAR,
        "let ready:bool=vec_try_reserve(v,2);",
        "match vec_try_pop(v){Option::<i16>::Some(x)=>{return true;},Option::<i16>::None=>{return false;}}",
    );
}

#[test]
fn raw_dead_operations_and_wrong_formals_fail_closed() {
    let p = lower(SCALAR);
    let first = 0;
    let param = p.functions[first].params[0];
    let bool_shape = p.shapes.iter().position(|t| t == &Ty::Bool).unwrap();
    let size_shape = p.shapes.iter().position(|t| t == &Ty::U64).unwrap();
    let mut bad = p.clone();
    let dest = bad.functions[first].locals.len();
    bad.functions[first].locals.push(LocalDecl {
        kind: LocalKind::Value(bool_shape),
        mutable: false,
    });
    // A disconnected dead block is deliberately type-checked before flow.
    let exit = bad.functions[first].blocks[0].exit.clone();
    bad.functions[first].blocks.push(Block {
        ops: vec![Op::ReserveTo {
            owner: param,
            target: Operand::Literal {
                shape: size_shape,
                value: Value::U64(0),
            },
            success: dest,
        }],
        exit,
    });
    assert_eq!(issue(&bad), Issue::UnsupportedLoan);

    let mut bad = p.clone();
    bad.functions[first].locals[param].mutable = true;
    assert!(check_module(&bad).is_err());
    let mut bad = p.clone();
    bad.functions[first].params.clear();
    assert!(check_module(&bad).is_err());
    let mut bad = p.clone();
    let shared = p.functions[first].locals[param].kind;
    bad.functions[p.entry].locals.push(LocalDecl {
        kind: shared,
        mutable: false,
    });
    assert_eq!(issue(&bad), Issue::UnsupportedLoan);

    let mut bad = p.clone();
    let main = &mut bad.functions[p.entry];
    let args = main
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.ops)
        .find_map(|op| match op {
            Op::Call {
                args, callee: 0, ..
            } => Some(args),
            _ => None,
        })
        .unwrap();
    let CallArg::Share(owner) = &args[0] else {
        panic!("shared actual")
    };
    args[0] = CallArg::Mut(*owner);
    assert_eq!(issue(&bad), Issue::WrongType);

    let mut bad = lower(SAME_SHAPE);
    let entry = bad.entry;
    let args = bad.functions[entry]
        .blocks
        .iter_mut()
        .flat_map(|b| &mut b.ops)
        .find_map(|op| match op {
            Op::Call {
                args, callee: 0, ..
            } => Some(args),
            _ => None,
        })
        .unwrap();
    let alias = args[0].clone();
    args[1] = alias;
    assert_eq!(issue(&bad), Issue::Alias);
}

#[test]
fn suspended_loan_counts_once_while_other_local_owner_is_taken_by_nested_call() {
    let source = r#"
#[verified] fn finish(x:Vec<i16>) effects [Alloc] ensures{true}
{vec_drop(x);return;}
#[verified] fn inspect(v:&Vec<i16>) -> u8 effects [Alloc] ensures{result==42}
{
 let temporary:Vec<i16>=vec_empty::<i16>();
 finish(temporary);
 let n:u64=vec_len(v);
 return 42;
}
#[verified] fn main()->u8 effects [Alloc] ensures{result==42}
{
 let first:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<i16>=vec_empty::<i16>();
 let answer:u8=inspect(&first);
 vec_drop(peer);vec_drop(first);return answer;
}
"#;
    let module = lower(source);
    let bounds = check_module(&module).unwrap();
    // Two caller-owned roles, one is lent; nested callee’s distinct
    // locally-created owner is taken, while the loan remains suspended.
    assert_eq!(bounds.peak_owners, 3);
    assert_eq!(bounds.call_depth, 3);
    assert_eq!(bounds.functions[1].peak_owners, 2);
    changed(source, "finish(temporary);", "finish(v);");
}

#[test]
fn exact_generic_nominal_loan_uses_same_concrete_element_shape() {
    let source = r#"
struct Boxed<T>{item:T,code:u8}
#[verified] fn inspect(v:&Vec<Boxed<i16>>) -> u8 effects [Alloc] ensures{result==42}
{let n:u64=vec_len(v);return 42;}
#[verified] fn main()->u8 effects [Alloc] ensures{result==42}
{
 let items:Vec<Boxed<i16>>=vec_empty::<Boxed<i16>>();
 let answer:u8=inspect(&items);
 vec_drop(items);return answer;
}
"#;
    let module = lower(source);
    let formal = module.functions[0].locals[0].kind;
    assert!(matches!(formal, LocalKind::Shared(_)));
    let main = &module.functions[module.entry];
    let actual = calls(main);
    let ([CallArg::Share(owner)], 0) = actual[0] else {
        panic!("exact shared actual")
    };
    assert_eq!(
        main.locals[*owner].kind,
        LocalKind::Owner(OwnerType::vector(formal.shape()))
    );
    let other = source.replace(
        "fn inspect(v:&Vec<Boxed<i16>>)",
        "fn inspect(v:&Vec<Boxed<i32>>)",
    );
    rejects(&other);
}

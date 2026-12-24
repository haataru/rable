use rable_mir::*;

fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn fail(src: &str, needle: &str) {
    let errors = lower_src(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {errors:?} in {src}"
    );
}
const READ: &str = "#[total] fn read(r:&[i64],i:u64)->i64 requires {i<(*r).len()} ensures {result==old(*r)[i]} {return (*r)[i];}";
const LEN: &str =
    "#[total] fn size(r:&[i64])->u64 ensures {result==old(*r).len()} {return (*r).len();}";
const MUTATE: &str = "#[total] fn mutate(r:&mut [i64;2])->u64 {(*r)[0]=7;return 0;}";

#[test]
fn shared_slice_index_has_exact_relative_check_and_old_shape() {
    let p = lower_src(READ).unwrap();
    let f = &p.functions[0];
    assert_eq!(f.locals[0].ty.shared_slice(), Some(&Ty::I64));
    let st = &f.blocks[0].statements;
    let Statement::Check {
        kind: CheckKind::Bounds,
        predicate,
        ..
    } = &st[0]
    else {
        panic!("missing relative bound")
    };
    let ExprKind::Binary(BinOp::Lt, i, limit) = &predicate.kind else {
        panic!("wrong relative bound")
    };
    assert_eq!(i.kind, ExprKind::Local(1));
    let ExprKind::Len(base) = &limit.kind else {
        panic!("expected length")
    };
    assert_eq!(base.ty, Ty::Slice(Box::new(Ty::I64)));
    assert!(matches!(&base.kind,ExprKind::Deref(r) if r.kind==ExprKind::Local(0)));
    let Statement::Assign { value, .. } = &st[1] else {
        panic!()
    };
    assert!(matches!(&value.kind,ExprKind::Index(b,j) if b==base && j==i));
    let ExprKind::Binary(BinOp::Eq, _, result) = &f.ensures[0].kind else {
        panic!()
    };
    assert!(
        matches!(&result.kind,ExprKind::Index(b,j) if j==i && matches!(&b.kind,ExprKind::Deref(r) if r.kind==ExprKind::Old(0)))
    );
    assert!(f.locals.iter().all(|l| !matches!(l.ty, Ty::Slice(..))));
}

#[test]
fn lexical_and_direct_range_calls_preserve_extent_cap_and_forwarding() {
    let src = format!(
        "{READ} #[total] fn relay(r:&[i64],i:u64)->i64 requires{{i<(*r).len()}}{{return read(r,i);}} fn main()->i64{{let data:[i64;4]=[1,2,3,4];let mut lo:u64=1;let s=&data[lo..3];lo=0;let x=relay(s,0);return x+relay(&data[2..4],1);}}"
    );
    let p = lower_src(&src).unwrap();
    let relay = &p.functions[1];
    assert!(relay.blocks[0].statements.iter().any(|s|matches!(s,Statement::Call{function,args,..} if function=="read"&&args[0].kind==ExprKind::Local(0))));
    let f = &p.functions[2];
    let st = &f.blocks[0].statements;
    let backing = f.locals.iter().position(|l| l.name == "data").unwrap();
    let mut loan_args = vec![];
    for (pos, s) in st.iter().enumerate() {
        let Statement::Call { function, args, .. } = s else {
            continue;
        };
        assert_eq!(function, "relay");
        let ExprKind::BorrowSlice { local, start, len } = &args[0].kind else {
            panic!("expected exact borrow")
        };
        assert_eq!(*local, backing);
        let ExprKind::Local(start_id) = start.kind else {
            panic!()
        };
        let ExprKind::Local(len_id) = len.kind else {
            panic!()
        };
        assert!(!f.locals[start_id].mutable && !f.locals[len_id].mutable);
        assert!(
            st[..pos]
                .iter()
                .any(|s| matches!(s,Statement::Assign{place:Place::Local(id),..} if *id==start_id))
        );
        assert!(st[..pos].iter().any(|s|matches!(s,Statement::Assign{place:Place::Local(id),value:Expr{kind:ExprKind::Binary(BinOp::Sub,..),..}} if *id==len_id)));
        assert!(st[..pos].iter().any(|s|matches!(s,Statement::Check{kind:CheckKind::Bounds,predicate:Expr{kind:ExprKind::Binary(BinOp::Le,left,right),..},..} if left.kind==len.kind && right.kind==ExprKind::Int(MAX_SHARED_SLICE_LEN as i128))));
        loan_args.push((start_id, len_id));
    }
    assert_eq!(loan_args.len(), 2);
    assert_ne!(loan_args[0], loan_args[1]);
    assert!(
        f.locals
            .iter()
            .all(|l| !matches!(l.ty, Ty::Ref { .. } | Ty::Slice(..)))
    );
}

#[test]
fn zero_and_large_backing_and_abi_shape() {
    lower_src(&format!(
        "{LEN} fn main()->u64{{let data:[i64;0]=[];return size(&data[0..0]);}}"
    ))
    .unwrap();
    lower_src(&format!(
        "{LEN} fn f(data:[i64;256])->u64{{return size(&data[192..256]);}}"
    ))
    .unwrap();
    fail(
        &format!("{LEN} fn f(data:[i64;257])->u64{{return size(&data[0..1]);}}"),
        "backing array length exceeds 256",
    );
    let params = (0..16)
        .map(|i| format!("s{i}:&[i64]"))
        .collect::<Vec<_>>()
        .join(",");
    lower_src(&format!(
        "#[total] fn f({params})->u64{{return (*s0).len();}}"
    ))
    .unwrap();
    fail(
        &format!("#[total] fn f({params},x:u8)->u64{{return (*s0).len();}}"),
        "exceeds 32",
    );
    fail(
        &format!("#[total] fn f({params})->[u8;1]{{return [0];}}"),
        "exceeds 32",
    );
    lower_src("#[total] fn f(r:&[bool])->[bool;1]{return [(*r)[0]];}").unwrap();
}

#[test]
fn shared_origin_reservations_span_remaining_arguments() {
    let prefix = format!("{MUTATE} {READ}");
    fail(
        &format!(
            "{prefix} fn main()->i64{{let mut a:[i64;2]=[1,2];return read(&a[0..2],mutate(&mut a));}}"
        ),
        "live call-argument reference reservation",
    );
    let pair = "#[total] fn pair(m:&mut [i64;2],s:&[i64])->u64{return (*s).len();}";
    fail(
        &format!("{pair} fn main()->u64{{let mut a:[i64;2]=[1,2];return pair(&mut a,&a[0..2]);}}"),
        "live call-argument reference reservation",
    );
    let pair = "#[total] fn pair(s:&[i64],m:&mut [i64;2])->u64{return (*s).len();}";
    fail(
        &format!("{pair} fn main()->u64{{let mut a:[i64;2]=[1,2];return pair(&a[0..2],&mut a);}}"),
        "live call-argument reference reservation",
    );
    lower_src(&format!("{prefix} fn main()->i64{{let mut a:[i64;2]=[1,2];let mut b:[i64;2]=[1,2];return read(&a[0..2],mutate(&mut b));}}")).unwrap();
    lower_src("#[total] fn pair(x:&[i64],y:&[i64])->u64{return (*x).len()+(*y).len();} fn main()->u64{let a:[i64;2]=[1,2];let s=&a[0..1];return pair(s,&a[1..2]);}").unwrap();
}
#[test]
fn slice_reference_escapes_wrong_types_mutation_and_unsized_values_reject() {
    for (source, needle) in [
        (
            "#[total] fn f(r:&mut [[i64;2]])->u64{return (*r).len();}",
            "only shared or exclusive",
        ),
        (
            "#[total] fn main(r:&[i64])->u64{return (*r).len();}",
            "entrypoint cannot accept",
        ),
        (
            "fn f(r:&[i64])->u64{return (*r).len();}",
            "explicitly #[total]",
        ),
        (
            "#[total] fn f(r:&[[i64;1]])->u64{return (*r).len();}",
            "only shared or exclusive",
        ),
        (
            "#[total] fn f(r:&[i64])->i64{let x=*r;return 0;}",
            "unsized slice values",
        ),
        (
            "#[total] fn f(r:&[i64])->i64{let x=r;return 0;}",
            "not first-class",
        ),
        (
            "#[total] fn f(r:&[i64])->&[i64]{return r;}",
            "references and unsized slices",
        ),
        (
            "#[total] fn f(r:&[i64])->i64{(*r)[0]=1;return 0;}",
            "cannot write through a shared slice",
        ),
        (
            "#[total] fn f(r:&[i64],i:i64)->i64{return (*r)[i];}",
            "expected U64",
        ),
        (
            "#[total] fn f(r:&[i64])->i64{let x=&r;return 0;}",
            "cannot be reborrowed",
        ),
        (
            "#[total] fn f(r:&[i64])->i64{let x=&(*r)[0..1];return 0;}",
            "whole owned local array",
        ),
        (
            "#[total] fn f(r:&[i64])->u64{return old(*r).len();}",
            "old is only valid",
        ),
    ] {
        fail(source, needle);
    }
    for (body, needle) in [
        (
            "let mut a:[i64;2]=[1,2];let s=&mut a[0..1];return read(s,0);",
            "exclusive lexical slice",
        ),
        (
            "let a:[u64;2]=[1,2];return read(&a[0..1],0);",
            "expected I64",
        ),
        (
            "let a:[i64;2]=[1,2];return read(&a,0);",
            "explicit shared range borrow",
        ),
        (
            "let mut a:[i64;2]=[1,2];return read(&mut a[0..1],0);",
            "explicit shared range borrow",
        ),
    ] {
        fail(&format!("{READ} fn main()->i64{{{body}}}"), needle);
    }
}

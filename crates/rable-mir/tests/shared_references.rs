use rable_mir::*;

fn lower_src(src: &str) -> Result<Program, Vec<Diagnostic>> {
    lower(&rable_syntax::parse(src).expect("fixture parses"))
}
fn fail(src: &str, needle: &str) {
    let errors = lower_src(src).unwrap_err();
    assert!(
        errors.iter().any(|e| e.message.contains(needle)),
        "expected {needle:?}, got {errors:?}"
    );
}

#[test]
fn direct_and_lexical_shared_arguments_are_borrows_without_ref_temporaries() {
    let p=lower_src("#[total] fn read(r:&[i16;2])->i16{return (*r)[0];} fn main()->i16{let mut a:[i16;2]=[1,2];let first=read(&a);a[0]=7;if true{let loan=&a;return first+read(loan)+read(&a);}return 0;}").unwrap();
    let callee = &p.functions[0];
    let caller = &p.functions[1];
    let param = &callee.locals[callee.params[0]];
    assert_eq!(param.ty.shared_array(), Some((&Ty::I16, 2)));
    assert!(!param.mutable);
    assert!(callee.blocks[0].statements.iter().any(|s|matches!(s,Statement::Assign{value:Expr{kind:ExprKind::Index(base,_),..},..} if matches!(&base.kind,ExprKind::Deref(reference) if reference.kind==ExprKind::Local(0)))));
    assert!(
        caller
            .locals
            .iter()
            .all(|l| !matches!(l.ty, Ty::Ref { .. }))
    );
    let owner = caller.locals.iter().position(|l| l.name == "a").unwrap();
    let calls = caller
        .blocks
        .iter()
        .flat_map(|b| &b.statements)
        .filter_map(|s| {
            if let Statement::Call { function, args, .. } = s
                && function == "read"
            {
                Some(&args[0])
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(calls.len(), 3);
    for arg in calls {
        assert_eq!(arg.ty, param.ty);
        assert_eq!(
            arg.kind,
            ExprKind::Borrow {
                mutable: false,
                local: owner
            }
        );
    }
}
#[test]
fn forwarding_aliases_and_copy_use_exact_typed_referents() {
    let p=lower_src("#[total] fn pair(a:&[i64;2],b:&[i64;2])->i64{return (*a)[0]+(*b)[1];} #[total] fn relay(r:&[i64;2])->i64{return pair(r,r);} #[total] fn copy(r:&[i64;2])->[i64;2] ensures {result[0]==old(*r)[0]} {return *r;} fn main()->i64{let a:[i64;2]=[1,2];let copy_value=copy(&a);return relay(&a)+copy_value[0];}").unwrap();
    let relay = &p.functions[1];
    let Statement::Call { args, .. } = &relay.blocks[0].statements[0] else {
        panic!()
    };
    assert_eq!(args.len(), 2);
    assert!(
        args.iter()
            .all(|x| x.kind == ExprKind::Local(0) && x.ty == relay.locals[0].ty)
    );
    assert!(
        relay
            .locals
            .iter()
            .enumerate()
            .all(|(id, l)| id == 0 || !matches!(l.ty, Ty::Ref { .. }))
    );
    let copy = &p.functions[2];
    let Terminator::Return(expr) = &copy.blocks[0].terminator else {
        panic!()
    };
    assert_eq!(expr.ty, Ty::Array(Box::new(Ty::I64), 2));
    assert!(matches!(&expr.kind,ExprKind::Deref(reference) if reference.kind==ExprKind::Local(0)));
    let ExprKind::Binary(BinOp::Eq, _, rhs) = &copy.ensures[0].kind else {
        panic!()
    };
    let ExprKind::Index(base, ..) = &rhs.kind else {
        panic!()
    };
    assert!(matches!(&base.kind,ExprKind::Deref(reference) if reference.kind==ExprKind::Old(0)));
    lower_src("#[total] fn byval(a:[i64;2])->i64{return a[0];} #[total] fn copy_then_call(r:&[i64;2])->i64{let a=*r;return byval(a);}").unwrap();
}
#[test]
fn shared_reference_shapes_and_abi_are_bounded() {
    lower_src("#[total] fn f(r:&[i64;0])->u64{return (*r).len();} fn main()->u64{let a:[i64;0]=[];return f(&a);}").unwrap();
    lower_src("#[total] fn f(r:&[bool;256])->u64{return (*r).len();}").unwrap();
    fail(
        "#[total] fn f(r:&[bool;257])->u64{return (*r).len();}",
        "0..=256",
    );
    lower_src("#[total] fn f(r:&mut [i64;2])->i64{return (*r)[0];}").unwrap();
    fail(
        "#[total] fn f(r:&mut [[i64;2]])->i64{return (*r)[0][0];}",
        "only shared or exclusive references",
    );
    fail(
        "#[total] fn f(r:&[[i64;1];1])->i64{return (*r)[0][0];}",
        "only shared or exclusive references",
    );
    fail(
        "#[total] fn f(mut r:&[i64;2])->i64{return (*r)[0];}",
        "must be immutable",
    );
    fail(
        "#[total] fn f(r:&[i64;2],mut x:i64)->i64{return x;}",
        "must be immutable",
    );
    lower_src("#[total] fn f(r:&[i64;2]){}").unwrap();
    fail("#[total] fn f(r:&[i64;2],x:()){}", "scalar");
    fail(
        "fn f(r:&[i64;2])->i64{return (*r)[0];}",
        "explicitly #[total]",
    );
    fail(
        "#[total] fn main(r:&[i64;2])->i64{return (*r)[0];}",
        "entrypoint cannot accept shared references",
    );
    let names = (0..32)
        .map(|i| format!("r{i}:&[i64;256]"))
        .collect::<Vec<_>>()
        .join(",");
    lower_src(&format!(
        "#[total] fn f({names})->u64{{return (*r0).len();}}"
    ))
    .unwrap();
    fail(
        &format!("#[total] fn f({names},extra:u8)->u64{{return (*r0).len();}}"),
        "exceeds 32 flattened ABI words",
    );
}
#[test]
fn conflict_shape_and_escape_rejections() {
    let helper = "#[total] fn read(r:&[i64;2])->i64{return (*r)[0];}";
    let reject = |body: &str, needle: &str| fail(&format!("{helper} {body}"), needle);
    reject(
        "fn f(mut a:[i64;2])->i64{let r=&mut a;return read(r);}",
        "exclusive lexical loan",
    );
    reject(
        "fn f(mut a:[i64;2])->i64{return read(&mut a);}",
        "mutable borrow",
    );
    reject(
        "fn f(mut a:[i64;2])->i64{let r=&mut a;return read(&a);}",
        "live exclusive loan",
    );
    reject(
        "fn f(mut a:[i64;2])->i64{let s=&mut a[0..1];return read(&a);}",
        "live exclusive loan",
    );
    reject(
        "fn f(a:[i64;2])->i64{let s=&a[0..2];return read(s);}",
        "lexical slice",
    );
    reject("fn f(a:[u64;2])->i64{return read(&a);}", "expected Ref");
    reject("fn f(a:[i64;1])->i64{return read(&a);}", "expected Ref");
    reject("fn f(a:[i64;2])->i64{return read(a);}", "explicit borrow");
    reject(
        "fn f()->i64{return read(&[1,2]);}",
        "whole owned local array",
    );
    reject(
        "#[total] fn f(r:&[i64;2])->i64{return read(&*r);}",
        "whole owned local array",
    );
    reject(
        "#[total] fn f(r:&[i64;2])->i64{return read(&r);}",
        "cannot be reborrowed",
    );
    reject(
        "fn f(a:[i64;2])->i64{let r=&a;return read(&r);}",
        "not first-class",
    );
    reject(
        "fn f(a:[i64;2])->i64{if true{let r=&a;}return read(r);}",
        "explicit borrow",
    );
    lower_src(&format!(
        "{helper} fn f(a:[i64;2])->i64{{let s=&a[0..1];return read(&a)+s[0];}}"
    ))
    .unwrap();
}
#[test]
fn reference_values_not_first_class_and_no_referent_mutation() {
    fail(
        "#[total] fn f(r:&[i64;2])->i64{let x=r;return 0;}",
        "not first-class",
    );
    fail(
        "#[total] fn f(r:&[i64;2])->i64{let x:&[i64;2]=r;return 0;}",
        "references and unsized slices",
    );
    fail(
        "#[total] fn f(r:&[i64;2])->i64{let x=&r;return 0;}",
        "cannot be reborrowed",
    );
    fail(
        "#[total] fn f(r:&[i64;2])->i64{let x=&(*r)[0..1];return 0;}",
        "whole owned local array",
    );
    fail(
        "#[total] fn f(r:&[i64;2])->&[i64;2]{return r;}",
        "references",
    );
    fail(
        "#[total] fn f(r:&[i64;2])->i64{(*r)[0]=1;return 0;}",
        "cannot write through a shared reference",
    );
    fail(
        "#[total] fn f(r:&[i64;2])->i64{*r=[1,2];return 0;}",
        "cannot write through a shared reference",
    );
    fail(
        "#[total] fn f(r:&[i64;2])->bool{return r==r;}",
        "cannot compare",
    );
    fail(
        "#[total] fn f(r:&[i64;2])->i64 ensures {old(r)==r}{return 0;}",
        "cannot compare",
    );
    fail(
        "#[total] fn f(r:&[i64;2])->i64 ensures {old(r).len()==0}{return 0;}",
        "old(*r)",
    );
}

#[test]
fn generic_scalar_ref_helpers_remain_concrete_and_old_deref_is_structural() {
    let p=lower_src("#[total] fn first<T>(r:&[T;2])->T ensures {result==old(*r)[0]} {return (*r)[0];} fn main()->i8{let a:[i8;2]=[1,2];return first::<i8>(&a);}").unwrap();
    let f = p
        .functions
        .iter()
        .find(|f| f.name == "__rable_mono_fn_5_first_i8")
        .unwrap();
    assert_eq!(f.locals[0].ty.shared_array(), Some((&Ty::I8, 2)));
    assert_eq!(f.ret, Ty::I8);
}

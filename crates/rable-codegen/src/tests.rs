use super::*;
use rable_mir::*;

fn expr(ty: Ty, kind: ExprKind) -> Expr {
    Expr { ty, kind }
}
fn num(v: i128) -> Expr {
    expr(Ty::I64, ExprKind::Int(v))
}
fn pred(v: bool) -> Expr {
    expr(Ty::Bool, ExprKind::Bool(v))
}
fn local(i: usize, t: Ty) -> Expr {
    expr(t, ExprKind::Local(i))
}
fn bin(op: BinOp, a: Expr, b: Expr, t: Ty) -> Expr {
    expr(t, ExprKind::Binary(op, Box::new(a), Box::new(b)))
}
fn bb(stmts: Vec<Statement>, term: Terminator) -> BasicBlock {
    BasicBlock {
        statements: stmts,
        terminator: term,
        invariants: vec![],
        decreases: None,
    }
}
fn main_return(e: Expr) -> Function {
    Function {
        name: "main".into(),
        locals: vec![],
        params: vec![],
        ret: e.ty.clone(),
        entry: 0,
        blocks: vec![bb(vec![], Terminator::Return(e))],
        requires: vec![],
        ensures: vec![],
        total: false,
        verified: true,
    }
}
fn assign(n: usize, v: Expr) -> Statement {
    Statement::Assign {
        place: Place::Local(n),
        value: v,
    }
}
fn decl(t: Ty) -> Local {
    Local {
        name: "v".into(),
        ty: t,
        mutable: true,
    }
}
fn chk(id: u32, kind: CheckKind, predicate: Expr) -> Statement {
    Statement::Check {
        id,
        kind,
        predicate,
        span: Span::default(),
    }
}
fn bounded(i: Expr, n: i128) -> Expr {
    bin(
        BinOp::And,
        bin(BinOp::Ge, i.clone(), num(0), Ty::Bool),
        bin(BinOp::Lt, i, num(n), Ty::Bool),
        Ty::Bool,
    )
}
fn ir(f: &Function, proved: impl Fn(u32) -> bool) -> Result<String, String> {
    let mut func = ir::Function::new();
    func.signature
        .returns
        .push(ir::AbiParam::new(ir::types::I64));
    let mut ctx = FunctionBuilderContext::new();
    lower::function(
        FunctionBuilder::new(&mut func, &mut ctx),
        f,
        proved,
        &std::collections::BTreeMap::new(),
    )?;
    Ok(func.display().to_string())
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn run_main(f: &Function, proved: impl Fn(u32) -> bool) -> std::process::Output {
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("path with spaces");
    link(&object(f, proved).unwrap(), &file).unwrap();
    Command::new(file).output().unwrap()
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn linux_main_observes_low_eight_bits_and_empty_output() {
    for (v, want) in [
        (num(-1), 255),
        (num(257), 1),
        (expr(Ty::Unit, ExprKind::Unit), 0),
        (pred(true), 1),
    ] {
        let o = run_main(&main_return(v), |_| false);
        assert_eq!(o.status.code(), Some(want));
        assert!(o.stdout.is_empty() && o.stderr.is_empty());
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn signed_unsigned_comparisons_and_checked_ops() {
    let u = |n| expr(Ty::U64, ExprKind::Int(n));
    for (op, a, b, t, expected) in [
        (BinOp::Gt, u(u64::MAX as i128), u(0), Ty::Bool, 1),
        (BinOp::Lt, num(-1), num(0), Ty::Bool, 1),
        (BinOp::Div, num(-7), num(2), Ty::I64, 253),
        (BinOp::Rem, num(-7), num(2), Ty::I64, 255),
        (BinOp::Mul, num(-7), num(-9), Ty::I64, 63),
        (BinOp::Sub, u(8), u(7), Ty::U64, 1),
    ] {
        assert_eq!(
            run_main(&main_return(bin(op, a, b, t)), |_| false)
                .status
                .code(),
            Some(expected)
        );
    }
    for (op, a, b) in [
        (BinOp::Rem, num(i64::MIN.into()), num(-1)),
        (BinOp::Add, num(i64::MAX.into()), num(1)),
        (BinOp::Div, num(3), num(0)),
    ] {
        assert!(
            run_main(&main_return(bin(op, a, b, Ty::I64)), |_| false)
                .status
                .code()
                .is_none()
        );
    }
}

fn indexed() -> Function {
    let array = Ty::Array(Box::new(Ty::I64), 3);
    let i = local(1, Ty::I64);
    let at = expr(
        Ty::I64,
        ExprKind::Index(Box::new(local(0, array.clone())), Box::new(i.clone())),
    );
    let mut f = main_return(at);
    f.locals = vec![decl(array.clone()), decl(Ty::I64)];
    f.blocks[0].statements = vec![
        assign(
            0,
            expr(array, ExprKind::Array(vec![num(8), num(9), num(10)])),
        ),
        assign(1, num(1)),
        chk(7, CheckKind::Bounds, bounded(i, 3)),
    ];
    f
}

#[test]
fn bounds_elision_requires_the_right_proof_at_the_right_point() {
    let mut f = indexed();
    assert!(ir(&f, |_| false).unwrap_err().contains("check #7"));
    assert!(!ir(&f, |id| id == 7).unwrap().contains("trapz"));
    f.blocks[0].statements.push(assign(1, num(8)));
    assert!(
        ir(&f, |_| true).unwrap().contains("trapz"),
        "stale proof after write"
    );
    f.blocks[0].statements.pop();
    f.blocks[0].statements.pop();
    f.blocks[0]
        .statements
        .push(chk(9, CheckKind::Bounds, bounded(local(1, Ty::I64), 30)));
    assert!(
        ir(&f, |_| true).unwrap().contains("trapz"),
        "proof of a different extent"
    );
    f.blocks[0]
        .statements
        .push(chk(9, CheckKind::Assertion, pred(true)));
    assert!(ir(&f, |_| true).unwrap_err().contains("duplicate"));
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn real_array_read_write_copy_and_fallback_bounds_trap() {
    let mut f = indexed();
    assert_eq!(run_main(&f, |_| true).status.code(), Some(9));
    let ty = f.locals[0].ty.clone();
    f.locals.push(decl(ty.clone()));
    f.blocks[0].statements.extend([
        assign(2, local(0, ty.clone())),
        Statement::Assign {
            place: Place::Index {
                local: 0,
                index: num(1),
            },
            value: num(15),
        },
    ]);
    assert_eq!(run_main(&f, |_| true).status.code(), Some(15));
    f.blocks[0].terminator = Terminator::Return(expr(
        Ty::I64,
        ExprKind::Index(Box::new(local(2, ty)), Box::new(local(1, Ty::I64))),
    ));
    assert_eq!(run_main(&f, |_| true).status.code(), Some(9));
    f.blocks[0].statements.push(assign(1, num(-1)));
    assert!(run_main(&f, |_| true).status.code().is_none());
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn loops_merge_ssa_values() {
    let i = local(0, Ty::I64);
    let mut f = main_return(i.clone());
    f.locals = vec![decl(Ty::I64)];
    f.blocks = vec![
        bb(vec![assign(0, num(0))], Terminator::Goto(1)),
        bb(
            vec![],
            Terminator::Branch {
                condition: bin(BinOp::Lt, i.clone(), num(5), Ty::Bool),
                then_block: 2,
                else_block: 3,
            },
        ),
        bb(
            vec![assign(0, bin(BinOp::Add, i.clone(), num(1), Ty::I64))],
            Terminator::Goto(1),
        ),
        bb(vec![], Terminator::Return(i)),
    ];
    assert_eq!(run_main(&f, |_| false).status.code(), Some(5));
}

#[test]
fn rejects_partial_initialization_and_bad_entry() {
    let mut f = main_return(local(0, Ty::I64));
    f.locals = vec![decl(Ty::I64)];
    f.blocks = vec![
        bb(
            vec![],
            Terminator::Branch {
                condition: pred(false),
                then_block: 1,
                else_block: 2,
            },
        ),
        bb(vec![assign(0, num(1))], Terminator::Goto(3)),
        bb(vec![], Terminator::Goto(3)),
        bb(vec![], Terminator::Return(local(0, Ty::I64))),
    ];
    assert!(ir(&f, |_| true).unwrap_err().contains("initialization"));
    f.requires = vec![pred(false)];
    assert!(entry(&Program { functions: vec![f] }).is_err());
    let mut f = main_return(num(0));
    f.blocks[0].terminator = Terminator::Goto(50);
    assert!(ir(&f, |_| true).unwrap_err().contains("CFG"));
}

#[test]
fn output_is_not_clobbered_by_a_link_failure() {
    let dir = tempfile::tempdir().unwrap();
    let out = dir.path().join("saved");
    fs::write(&out, b"unchanged").unwrap();
    assert!(link(b"not an object", &out).is_err());
    assert_eq!(fs::read(out).unwrap(), b"unchanged");
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn admitted_program_passes_public_boundary_and_runs() {
    let program = Program {
        functions: vec![indexed()],
    };
    let report = rable_logic::verify(&program);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("expected proof, got {:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    emit_elf(&sealed, &target).expect("emit verified program");
    let bytes = fs::read(&target).unwrap();
    assert_eq!(&bytes[..7], b"\x7fELF\x02\x01\x01");
    assert_eq!(&bytes[16..20], &[2, 0, 62, 0]); // ET_EXEC, EM_X86_64
    let o = Command::new(&target).output().unwrap();
    assert_eq!(o.status.code(), Some(9));
    assert!(o.stdout.is_empty() && o.stderr.is_empty());
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn literal_branch_eliminates_only_the_unreachable_obligation() {
    for (condition, dead) in [
        ("false", "if false { return a[2]; } return a[1];"),
        ("true", "if true { return a[1]; } return a[2];"),
    ] {
        let source =
            format!("fn main() -> i64 ensures {{result==42}} {{ let a:[i64;2]=[41,42]; {dead} }}");
        let syntax = rable_syntax::parse(&source).unwrap();
        let program = rable_mir::lower(&syntax).unwrap();
        let report = rable_logic::verify(&program);
        let admitted = report
            .verified
            .unwrap_or_else(|| panic!("{condition}: {:?}", report.findings));
        let tmp = tempfile::tempdir().unwrap();
        let target = tmp.path().join("main");
        emit_elf(&admitted, &target).unwrap();
        assert_eq!(Command::new(&target).status().unwrap().code(), Some(42));
    }
}

#[test]
fn literal_branch_pruning_preserves_proof_identity() {
    let mut f = main_return(num(0));
    f.blocks = vec![
        bb(
            vec![],
            Terminator::Branch {
                condition: pred(true),
                then_block: 1,
                else_block: 2,
            },
        ),
        bb(
            vec![chk(7, CheckKind::Assertion, pred(true))],
            Terminator::Return(num(0)),
        ),
        bb(
            vec![chk(7, CheckKind::Assertion, pred(false))],
            Terminator::Return(num(0)),
        ),
    ];
    assert!(ir(&f, |_| true).unwrap_err().contains("duplicate"));
    f.blocks[2].statements = vec![chk(8, CheckKind::Assertion, pred(false))];
    assert!(ir(&f, |id| id == 7).is_ok());
    assert!(ir(&f, |id| id == 8).unwrap_err().contains("check #7"));
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_array_literal_index_is_native() {
    for source in [
        "fn main() -> i64 ensures {result==42} { return [41,42][1]; }",
        "fn main() -> i64 ensures {result==42} { let i:u64=1; return [41,42][i]; }",
        "fn main() -> i64 ensures {result==42} { let mut a:[i64;2]=[41,42]; a[0]=42; return a[0]; }",
    ] {
        let syntax = rable_syntax::parse(source).unwrap();
        let program = rable_mir::lower(&syntax).unwrap();
        let report = rable_logic::verify(&program);
        let admitted = report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings));
        let tmp = tempfile::tempdir().unwrap();
        let target = tmp.path().join("main");
        emit_elf(&admitted, &target).unwrap();
        assert_eq!(Command::new(&target).status().unwrap().code(), Some(42));
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn edge_values_and_lexical_loans_preserve_machine_semantics() {
    // At opposite ends of the machine-word range, signed and unsigned
    // values have the same low bits but different ordered comparisons.
    for source in [
        "fn main() -> bool ensures {result} { let x:u64=18446744073709551615; return x > 9223372036854775807; }",
        "fn main() -> bool ensures {result} { let x:i64=-9223372036854775808; return x < 0; }",
        "fn main() -> bool ensures {result} { let x:u64=18446744073709551615; return x / 9223372036854775808 == 1; }",
        "fn main() -> bool ensures {result} { let x:i64=-9223372036854775808; return x / 2 == -4611686018427387904; }",
        "fn main() -> bool ensures {result} { let x:i64=-9223372036854775808; return x % 3 == -2; }",
        "fn main() -> bool ensures {result} { let a:[bool;2]=[false,true]; return a[1] && !a[0]; }",
        "fn main() -> bool ensures {result} { let a:[i64;0]=[]; return len(a)==0; }",
        "fn main() -> bool ensures {result} { let mut x:i64=0; if true { let r=&mut x; *r=1; } return x==1; }",
    ] {
        let syntax = rable_syntax::parse(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let program = rable_mir::lower(&syntax).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let report = rable_logic::verify(&program);
        let admitted = report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings));
        let tmp = tempfile::tempdir().unwrap();
        let target = tmp.path().join("main");
        emit_elf(&admitted, &target).unwrap_or_else(|e| panic!("{source}: {e}"));
        assert_eq!(
            Command::new(&target).status().unwrap().code(),
            Some(1),
            "{source}"
        );
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn calls_preserve_scalar_abi_and_proved_contracts() {
    // Includes forward references, calls returning bool and u64, nested scalar
    // calls, and arguments beyond the six System V integer registers.
    let source = "
        fn main() -> i64 ensures {result==42} {
            let yes:bool = eq(7,7);
            let u:u64 = identity(18446744073709551615);
            if yes && u==18446744073709551615 {
                return choose(1,2,3,4,5,6,42,8);
            }
            return 0;
        }
        #[total]
        fn identity(x:u64) -> u64 ensures {result==x} { return x; }
        #[total]
        fn eq(x:i64,y:i64) -> bool ensures {result==(x==y)} { return x==y; }
        #[total]
        fn choose(a:i64,b:i64,c:i64,d:i64,e:i64,f:i64,g:i64,h:i64) -> i64
            ensures {result==g} { return echo(g); }
        #[total]
        fn echo(x:i64) -> i64 ensures {result==x} { return x; }
    ";
    let syntax = rable_syntax::parse(source).unwrap();
    let program = rable_mir::lower(&syntax).unwrap();
    let report = rable_logic::verify(&program);
    let admitted = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    emit_elf(&admitted, &target).unwrap();
    let o = Command::new(&target).output().unwrap();
    assert_eq!(o.status.code(), Some(42));
    assert!(o.stdout.is_empty() && o.stderr.is_empty());
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn bounded_helper_checks_use_the_proof_for_that_function() {
    let source = "
        fn main() -> i64 ensures {result==42} { return plus(41); }
        #[total] fn plus(x:i64)->i64 requires{x>=0 && x<100} ensures{result==x+1} {return x+1;}
    ";
    let syntax = rable_syntax::parse(source).unwrap();
    let program = rable_mir::lower(&syntax).unwrap();
    let report = rable_logic::verify(&program);
    let admitted = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    assert!(
        object_program(&program, |name, id| name != "plus"
            && admitted.check_proved(name, id))
        .unwrap_err()
        .contains("plus")
    );
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    emit_elf(&admitted, &target).unwrap();
    assert_eq!(Command::new(&target).status().unwrap().code(), Some(42));
}

#[test]
fn rejects_bad_call_graph_before_native_compilation() {
    let mut f = main_return(local(0, Ty::I64));
    f.locals = vec![decl(Ty::I64)];
    let mut helper = main_return(num(42));
    helper.name = "helper".into();
    helper.total = true;
    f.blocks[0].statements.push(Statement::Call {
        dest: 0,
        function: helper.name.clone(),
        args: vec![],
    });
    let mut program = Program {
        functions: vec![f, helper],
    };
    assert!(graph(&program).is_ok());
    program.functions[1].total = false;
    assert!(graph(&program).is_err());
    program.functions[1].total = true;
    program.functions[1].ret = Ty::U64;
    assert!(graph(&program).is_err());
    program.functions[1].ret = Ty::I64;
    program.functions[1].locals = vec![decl(Ty::I64)];
    program.functions[1].blocks[0]
        .statements
        .push(Statement::Call {
            dest: 0,
            function: "helper".into(),
            args: vec![],
        });
    assert!(graph(&program).is_err());
    program.functions[1].blocks[0].statements.pop();
    program.functions[1].blocks[0]
        .statements
        .push(Statement::Call {
            dest: 0,
            function: "main".into(),
            args: vec![],
        });
    assert!(graph(&program).is_err());
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn mixed_array_parameters_are_copied_and_flattened_in_order() {
    let source = "
        fn main() -> i64 ensures {result==42} {
            let a:[i64;4]=[11,22,33,42];
            let flag:[bool;2]=[false,true];
            let u:[u64;3]=[0,1,18446744073709551615];
            let empty:[i64;0]=[];
            let answer:i64=relay(empty,a,flag,u,99);
            if answer==42 && a[3]==42 { return answer; }
            return 0;
        }
        #[total]
        fn relay(empty:[i64;0], a:[i64;4], flag:[bool;2], u:[u64;3], x:i64)->i64
            requires {flag[1] && !flag[0] && u[2]==18446744073709551615 && x==99}
            ensures {result==a[3]}
        {
            return pick(a,empty,flag,u,x);
        }
        #[total]
        fn pick(a:[i64;4], empty:[i64;0], flag:[bool;2], u:[u64;3], x:i64)->i64
            requires {flag[1] && !flag[0] && u[2]==18446744073709551615 && x==99}
            ensures {result==a[3]}
        {
            let mut copy:[i64;4]=a;
            copy[0]=x;
            return copy[3];
        }
    ";
    let syntax = rable_syntax::parse(source).unwrap();
    let program = rable_mir::lower(&syntax).unwrap();
    let report = rable_logic::verify(&program);
    let admitted = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    emit_elf(&admitted, &target).unwrap();
    assert_eq!(Command::new(&target).status().unwrap().code(), Some(42));
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn exact_flattened_word_limit_and_array_boundaries() {
    let source = "
        fn main() -> i64 ensures {result==42} {
            let a:[i64;16]=[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16];
            let b:[i64;16]=[17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,42];
            return last(a,b);
        }
        #[total] fn last(a:[i64;16], b:[i64;16])->i64 ensures {result==b[15]} {return b[15];}
    ";
    let syntax = rable_syntax::parse(source).unwrap();
    let program = rable_mir::lower(&syntax).unwrap();
    let report = rable_logic::verify(&program);
    let admitted = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    emit_elf(&admitted, &target).unwrap();
    assert_eq!(Command::new(&target).status().unwrap().code(), Some(42));
}

#[test]
fn rejects_invalid_array_call_signature_shapes() {
    let mut helper = main_return(num(0));
    helper.name = "helper".into();
    helper.total = true;
    for (types, ok, words) in [
        (
            vec![
                Ty::Array(Box::new(Ty::I64), 16),
                Ty::Array(Box::new(Ty::Bool), 16),
            ],
            true,
            32,
        ),
        (vec![Ty::Array(Box::new(Ty::I64), 0), Ty::U64], true, 1),
        (vec![Ty::Array(Box::new(Ty::I64), 17)], false, 0),
        (
            vec![
                Ty::Array(Box::new(Ty::I64), 16),
                Ty::Array(Box::new(Ty::Bool), 16),
                Ty::Bool,
            ],
            false,
            0,
        ),
        (
            vec![Ty::Array(Box::new(Ty::Array(Box::new(Ty::I64), 1)), 1)],
            false,
            0,
        ),
    ] {
        helper.locals = types
            .into_iter()
            .map(|ty| Local {
                name: "param".into(),
                ty,
                mutable: false,
            })
            .collect();
        helper.params = (0..helper.locals.len()).collect();
        let sig = signature_words(&helper);
        assert_eq!(sig.is_ok(), ok);
        if ok {
            assert_eq!(sig.unwrap(), words);
        }
    }
    let ty = Ty::Array(Box::new(Ty::I64), 1);
    helper.locals = vec![Local {
        name: "a".into(),
        ty: ty.clone(),
        mutable: false,
    }];
    helper.params = vec![0];
    let mut main = main_return(local(0, Ty::I64));
    main.locals = vec![decl(Ty::I64)];
    main.blocks[0].statements.push(Statement::Call {
        dest: 0,
        function: "helper".into(),
        args: vec![expr(
            Ty::Array(Box::new(Ty::I64), 2),
            ExprKind::Array(vec![num(1), num(2)]),
        )],
    });
    let mut program = Program {
        functions: vec![main, helper],
    };
    assert!(graph(&program).is_err(), "different array length");
    if let Statement::Call { args, .. } = &mut program.functions[0].blocks[0].statements[0] {
        *args = vec![expr(ty, ExprKind::Array(vec![num(1)]))];
    }
    assert!(graph(&program).is_ok());
    program.functions[1].locals[0].mutable = true;
    assert!(graph(&program).is_err(), "mutable array parameter");
    program.functions[1].locals[0].mutable = false;
    program.functions[1].blocks[0]
        .statements
        .push(Statement::Assign {
            place: Place::Index {
                local: 0,
                index: num(0),
            },
            value: num(2),
        });
    assert!(
        graph(&program).is_err(),
        "write to immutable array parameter"
    );
}

fn integer(ty: &Ty, n: i128) -> Expr {
    expr(ty.clone(), ExprKind::Int(n))
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn all_integer_widths_preserve_canonical_full_return_words() {
    // Checking only exit status cannot distinguish sign extension from
    // zero-extension for narrow negative values. Decode the actual ELF
    // independently and check the full syscall argument too.
    let types = [
        Ty::I8,
        Ty::I16,
        Ty::I32,
        Ty::I64,
        Ty::U8,
        Ty::U16,
        Ty::U32,
        Ty::U64,
    ];
    for ty in types {
        let (lo, hi) = ty.integer_bounds().unwrap();
        for n in [lo, hi] {
            let f = main_return(integer(&ty, n));
            let tmp = tempfile::tempdir().unwrap();
            let target = tmp.path().join("main");
            link(&object(&f, |_| false).unwrap(), &target).unwrap();
            let model =
                rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 1000).unwrap();
            assert_eq!(model.exit_arg, n as u64, "{ty:?} value {n}");
            assert_eq!(
                Command::new(&target).status().unwrap().code(),
                Some(n as u8 as i32)
            );
        }
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn fallback_arithmetic_enforces_the_declared_width_without_implicit_casts() {
    for ty in [Ty::I8, Ty::I16, Ty::I32, Ty::U8, Ty::U16, Ty::U32] {
        let (lo, hi) = ty.integer_bounds().unwrap();
        let op = |op, a, b| main_return(bin(op, integer(&ty, a), integer(&ty, b), ty.clone()));
        for (f, want) in [
            (op(BinOp::Add, hi - 1, 1), hi),
            (op(BinOp::Sub, lo + 1, 1), lo),
            (op(BinOp::Mul, 2, 3), 6),
            (op(BinOp::Div, hi, 2), hi / 2),
            (op(BinOp::Rem, hi, 2), hi % 2),
        ] {
            assert_eq!(
                run_main(&f, |_| false).status.code(),
                Some(want as u8 as i32),
                "{ty:?} {f:?}"
            );
        }
        for f in [
            op(BinOp::Add, hi, 1),
            op(BinOp::Sub, lo, 1),
            op(BinOp::Mul, hi, 2),
            op(BinOp::Div, 1, 0),
            op(BinOp::Rem, 1, 0),
        ] {
            assert!(
                run_main(&f, |_| false).status.code().is_none(),
                "{ty:?} {f:?}"
            );
        }
        if ty.is_signed_integer() {
            for op_kind in [BinOp::Div, BinOp::Rem] {
                assert!(
                    run_main(&op(op_kind, lo, -1), |_| false)
                        .status
                        .code()
                        .is_none(),
                    "{ty:?} {op_kind:?}"
                );
            }
            let neg = |n| {
                main_return(expr(
                    ty.clone(),
                    ExprKind::Unary(UnOp::Neg, Box::new(integer(&ty, n))),
                ))
            };
            assert!(run_main(&neg(lo), |_| false).status.code().is_none());
            assert_eq!(run_main(&neg(7), |_| false).status.code(), Some(249));
            assert_eq!(
                run_main(&op(BinOp::Rem, -7, 3), |_| false).status.code(),
                Some(255)
            );
        }
    }
}

#[test]
fn narrow_literals_and_index_types_rejected_at_native_boundary() {
    for ty in [Ty::I8, Ty::U8, Ty::I16, Ty::U16, Ty::I32, Ty::U32] {
        let (lo, hi) = ty.integer_bounds().unwrap();
        assert!(object(&main_return(integer(&ty, lo - 1)), |_| false).is_err());
        assert!(object(&main_return(integer(&ty, hi + 1)), |_| false).is_err());
    }
    let mut f = indexed();
    f.blocks[0].terminator = Terminator::Return(expr(
        Ty::I64,
        ExprKind::Index(
            Box::new(local(0, f.locals[0].ty.clone())),
            Box::new(integer(&Ty::U8, 1)),
        ),
    ));
    assert!(object(&f, |_| true).is_err());
    let f = main_return(bin(
        BinOp::Add,
        integer(&Ty::I8, 1),
        integer(&Ty::I16, 1),
        Ty::I16,
    ));
    assert!(object(&f, |_| false).is_err());
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_narrow_arithmetic_calls_and_arrays_match_full_model() {
    for source in [
        "fn main()->i8 ensures{result == -128} {let x:i8=-127; return x-1;}",
        "fn main()->u16 ensures{result == 65535} {let x:u16=65534; return x+1;}",
        "fn main()->i32 ensures{result == -2147483648} {let x:i32=-1073741824; return x*2;}",
        "fn main()->u32 ensures{result == 4294967295} {let x:u32=4294967290; return x+5;}",
        "
        fn main()->i16 ensures{result == -301}
        {let a:[i16;3]=[-301,2,4]; let u:[u8;2]=[0,255]; return first(a,u);}
        #[total] fn first(a:[i16;3], u:[u8;2])->i16
          requires {u[1]==255} ensures{result==a[0]}
        { if u[1] > u[0] { return a[0]; } return a[0]; }
        ",
        "
        fn main()->u32 ensures{result==4294967295} {return identity(4294967295);}
        #[total] fn identity(x:u32)->u32 ensures{result==x} {return x;}
        ",
    ] {
        let ast = rable_syntax::parse(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let program = rable_mir::lower(&ast).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let report = rable_logic::verify(&program);
        let admitted = report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings));
        let tmp = tempfile::tempdir().unwrap();
        let target = tmp.path().join("main");
        emit_elf(&admitted, &target).unwrap();
        let model = rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 100000).unwrap();
        let expected = rable_semantics::execute(&program, "main", &[], 100000);
        rable_semantics::compare_model_return(&expected, &model)
            .unwrap_or_else(|e| panic!("{source}: {e}"));
        rable_semantics::compare_linux_exit(
            &expected,
            Command::new(&target).status().unwrap().code().unwrap(),
        )
        .unwrap();
    }
}

#[test]
fn narrow_overflow_guard_elision_uses_exact_typed_expression() {
    let a = integer(&Ty::I8, 20);
    let b = integer(&Ty::I8, 30);
    let sum = bin(BinOp::Add, a, b, Ty::I8);
    let mut f = main_return(sum.clone());
    let predicate = expr(
        Ty::Bool,
        ExprKind::Fits {
            ty: Ty::I8,
            value: Box::new(sum.clone()),
        },
    );
    assert!(ir(&f, |_| false).unwrap().contains("trapnz"));
    f.blocks[0].statements = vec![chk(1, CheckKind::Overflow, predicate)];
    assert!(!ir(&f, |id| id == 1).unwrap().contains("trapnz"));
    assert!(ir(&f, |_| false).is_err());
    let predicate = expr(
        Ty::Bool,
        ExprKind::Fits {
            ty: Ty::I16,
            value: Box::new(sum),
        },
    );
    f.blocks[0].statements = vec![chk(1, CheckKind::Overflow, predicate)];
    assert!(ir(&f, |id| id == 1).unwrap().contains("trapnz"));
}

fn cast(target: &Ty, operand: Expr) -> Expr {
    expr(target.clone(), ExprKind::Cast(Box::new(operand)))
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn all_integer_cast_width_pairs_preserve_or_reject_boundary_values() {
    // Test backend fallback separately from verification. Build an unsealed
    // MIR witness inside this crate only, intentionally omitting proof facts.
    // Probe both source limits and both target limits, including neighbors.
    let types = [
        Ty::I8,
        Ty::I16,
        Ty::I32,
        Ty::I64,
        Ty::U8,
        Ty::U16,
        Ty::U32,
        Ty::U64,
    ];
    for src in &types {
        let (slo, shi) = src.integer_bounds().unwrap();
        for dst in &types {
            let (dlo, dhi) = dst.integer_bounds().unwrap();
            let vals = std::collections::BTreeSet::from([
                slo,
                shi,
                dlo - 1,
                dlo,
                dlo + 1,
                dhi - 1,
                dhi,
                dhi + 1,
                0,
                1,
                -1,
            ]);
            for n in vals.into_iter().filter(|n| *n >= slo && *n <= shi) {
                let f = main_return(cast(dst, integer(src, n)));
                let tmp = tempfile::tempdir().unwrap();
                let target = tmp.path().join("main");
                link(&object(&f, |_| false).unwrap(), &target).unwrap();
                let status = Command::new(&target).status().unwrap();
                if (dlo..=dhi).contains(&n) {
                    assert_eq!(status.code(), Some(n as u8 as i32), "{src:?}->{dst:?} {n}");
                    let model = rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 1000)
                        .unwrap();
                    assert_eq!(model.exit_arg, n as u64, "{src:?}->{dst:?} {n}");
                } else {
                    assert!(status.code().is_none(), "{src:?}->{dst:?} {n}");
                }
            }
        }
    }
}

#[test]
fn cast_elision_uses_exact_typed_fit_and_containment() {
    let source = integer(&Ty::I64, 7);
    let value = cast(&Ty::U8, source.clone());
    let mut f = main_return(value.clone());
    assert!(ir(&f, |_| false).unwrap().contains("trapnz"));
    let fact = |t, x| {
        expr(
            Ty::Bool,
            ExprKind::Fits {
                ty: t,
                value: Box::new(x),
            },
        )
    };
    f.blocks[0].statements = vec![chk(3, CheckKind::Overflow, fact(Ty::U8, source.clone()))];
    assert!(!ir(&f, |id| id == 3).unwrap().contains("trapnz"));
    assert!(
        ir(&f, |_| false).is_err(),
        "an explicit but unadmitted proof is not a request for fallback"
    );
    for predicate in [
        fact(Ty::U16, source.clone()),
        fact(Ty::U8, integer(&Ty::I64, 6)),
        fact(Ty::U8, integer(&Ty::I16, 7)),
        fact(Ty::U8, value),
    ] {
        f.blocks[0].statements = vec![chk(3, CheckKind::Overflow, predicate)];
        assert!(ir(&f, |_| true).unwrap().contains("trapnz"));
    }
    f.blocks[0].statements = vec![chk(3, CheckKind::Assertion, fact(Ty::U8, source))];
    assert!(ir(&f, |_| true).unwrap().contains("trapnz"));

    for (a, b) in [
        (Ty::I8, Ty::I64),
        (Ty::U8, Ty::I16),
        (Ty::U32, Ty::U64),
        (Ty::I16, Ty::I16),
    ] {
        let f = main_return(cast(&b, integer(&a, 7)));
        assert!(
            !ir(&f, |_| false).unwrap().contains("trapnz"),
            "{a:?}->{b:?}"
        );
    }
    // A check refers to the value at its statement, not a local's future
    // content. Clear after writes even if the operation has the same AST.
    let mut f = main_return(cast(&Ty::U8, local(0, Ty::I64)));
    f.locals = vec![decl(Ty::I64)];
    f.blocks[0].statements = vec![
        assign(0, num(7)),
        chk(3, CheckKind::Overflow, fact(Ty::U8, local(0, Ty::I64))),
        assign(0, num(300)),
    ];
    assert!(ir(&f, |_| true).unwrap().contains("trapnz"));
}

#[test]
fn rejects_casts_between_noninteger_types_at_native_boundary() {
    for operand in [
        pred(true),
        expr(Ty::Unit, ExprKind::Unit),
        expr(
            Ty::Array(Box::new(Ty::I64), 1),
            ExprKind::Array(vec![num(1)]),
        ),
    ] {
        assert!(object(&main_return(cast(&Ty::I64, operand)), |_| false).is_err());
    }
    for target in [
        Ty::Bool,
        Ty::Unit,
        Ty::Array(Box::new(Ty::I64), 1),
        Ty::Ref {
            mutable: false,
            inner: Box::new(Ty::I64),
        },
    ] {
        assert!(object(&main_return(cast(&target, num(1))), |_| false).is_err());
    }
    assert!(
        object(&main_return(cast(&Ty::I64, integer(&Ty::I8, 128))), |_| {
            false
        })
        .is_err()
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_explicit_casts_survive_calls_arrays_contracts_and_full_native_model() {
    for source in [
        "fn main()->i64 ensures{result == -128} {let x:i8=-128; return cast::<i64>(x);}",
        "fn main()->u8 ensures{result == 255} {let x:i64=255; return cast::<u8>(x);}",
        "fn main()->i16 ensures{result == 255} {let x:u8=255; return cast::<i16>(x);}",
        "fn main()->u64 ensures{result == 4294967295} {let x:u32=4294967295; return cast::<u64>(x);}",
        "fn main()->u32 ensures{result == 3} {let a:[i16;3]=[-1,2,7]; return cast::<u32>(len(a));}",
        "
        fn main()->u8 ensures{result==255} {return narrow(255);}
        #[total] fn narrow(x:i64)->u8 requires{x>=0 && x<=255} ensures{result==cast::<u8>(x)}
          {return cast::<u8>(x);}
        ",
        "
        fn main()->i32 ensures{result == -31} {
          let a:[i8;2]=[-31,2];
          return cast::<i32>(a[0]);
        }
        ",
        "fn main()->i16 ensures{result == -1} {return cast::<i16>(-1);}",
    ] {
        let ast = rable_syntax::parse(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let program = rable_mir::lower(&ast).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let report = rable_logic::verify(&program);
        let admitted = report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings));
        let tmp = tempfile::tempdir().unwrap();
        let target = tmp.path().join("main");
        emit_elf(&admitted, &target).unwrap();
        let model = rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 100000).unwrap();
        let expected = rable_semantics::execute(&program, "main", &[], 100000);
        rable_semantics::compare_model_return(&expected, &model)
            .unwrap_or_else(|e| panic!("{source}: {e}"));
        rable_semantics::compare_linux_exit(
            &expected,
            Command::new(&target).status().unwrap().code().unwrap(),
        )
        .unwrap();
    }
}

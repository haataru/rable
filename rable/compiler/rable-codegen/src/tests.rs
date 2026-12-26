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
    // The ordinary source compilation/link path must not pull in the
    // experimental private heap runtime or its backing state.
    {
        use cranelift_object::object::{Object, ObjectSymbol, read::elf::ElfFile64};
        let elf = ElfFile64::<cranelift_object::object::Endianness>::parse(&*bytes).unwrap();
        assert!(!elf.symbols().any(|sym| {
            sym.name()
                .is_ok_and(|name| name.starts_with("rable_buffer_"))
        }));
    }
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

fn record_ty(name: &str, fields: &[(&str, Ty)]) -> Ty {
    Ty::Record {
        name: name.into(),
        fields: fields
            .iter()
            .map(|(n, t)| ((*n).into(), t.clone()))
            .collect(),
    }
}

fn record(ty: &Ty, items: Vec<Expr>) -> Expr {
    expr(ty.clone(), ExprKind::Record(items))
}

fn field(ty: &Ty, base: Expr, index: usize) -> Expr {
    expr(ty.clone(), ExprKind::Field(Box::new(base), index))
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_record_projection_and_independent_local_copy() {
    let ty = record_ty(
        "Point",
        &[("x", Ty::I16), ("y", Ty::U32), ("ready", Ty::Bool)],
    );
    let a = record(
        &ty,
        vec![
            integer(&Ty::I16, -301),
            integer(&Ty::U32, 4294967295),
            pred(true),
        ],
    );
    let ret = field(&Ty::I16, a.clone(), 0);
    let mut f = main_return(ret);
    assert_eq!(
        run_main(&f, |_| false).status.code(),
        Some((-301i16) as u8 as i32)
    );

    f.locals = vec![decl(ty.clone()), decl(ty.clone())];
    f.blocks[0].statements = vec![
        assign(0, a),
        assign(1, local(0, ty.clone())),
        assign(
            0,
            record(
                &ty,
                vec![integer(&Ty::I16, 9), integer(&Ty::U32, 8), pred(false)],
            ),
        ),
    ];
    f.blocks[0].terminator = Terminator::Return(field(&Ty::I16, local(1, ty), 0));
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    link(&object(&f, |_| false).unwrap(), &target).unwrap();
    assert_eq!(
        Command::new(&target).status().unwrap().code(),
        Some((-301i16) as u8 as i32)
    );
    let model = rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 10000).unwrap();
    assert_eq!(model.exit_arg, (-301i64) as u64);
}

#[test]
fn rejects_malformed_record_layout_and_projection_before_emitting_object() {
    let ty = record_ty("Point", &[("x", Ty::I64), ("ready", Ty::Bool)]);
    let good = record(&ty, vec![num(1), pred(true)]);
    let wrong = record(&ty, vec![pred(true), num(1)]);
    for f in [
        main_return(field(&Ty::I64, good.clone(), 2)),
        main_return(field(&Ty::U64, good.clone(), 0)),
        main_return(field(&Ty::I64, wrong, 0)),
        main_return(field(&Ty::I64, record(&ty, vec![num(1)]), 0)),
        main_return(field(
            &Ty::I64,
            record(&ty, vec![num(1), pred(true), num(9)]),
            0,
        )),
        main_return(field(&Ty::I64, num(1), 0)),
        main_return(good.clone()),
    ] {
        assert!(object(&f, |_| false).is_err(), "{f:?}");
    }

    for t in [
        record_ty("Empty", &[]),
        record_ty("Dup", &[("x", Ty::I64), ("x", Ty::Bool)]),
        record_ty("Bad", &[("unit", Ty::Unit)]),
        record_ty(
            "NestedInvalid",
            &[("record", record_ty("BadInner", &[("unit", Ty::Unit)]))],
        ),
        record_ty(
            "NestedArray",
            &[(
                "array",
                Ty::Array(Box::new(Ty::Array(Box::new(Ty::I64), 1)), 1),
            )],
        ),
        record_ty("BadName", &[("not-valid", Ty::I64)]),
        Ty::Array(Box::new(ty.clone()), 33),
    ] {
        let mut f = main_return(num(0));
        f.locals = vec![decl(t)];
        assert!(object(&f, |_| false).is_err(), "{f:?}");
    }
    let mut f = main_return(field(&Ty::I64, local(0, ty.clone()), 0));
    f.locals = vec![decl(ty.clone())];
    assert!(object(&f, |_| false).is_err(), "uninitialized record field");
    // Same physical layout, different nominal names: copy rejected.
    let other = record_ty("Other", &[("x", Ty::I64), ("ready", Ty::Bool)]);
    f.blocks[0].statements = vec![assign(0, record(&other, vec![num(1), pred(true)]))];
    assert!(object(&f, |_| false).is_err());
    // Repeated nominal name cannot describe contradictory local declarations.
    f.locals.push(decl(record_ty("Point", &[("x", Ty::I32)])));
    assert!(object(&f, |_| false).is_err());
}

#[test]
fn record_abi_rejects_nominal_mismatch_size_and_mutable_parameters() {
    let ty = record_ty("Point", &[("x", Ty::I64), ("ready", Ty::Bool)]);
    let large = Ty::Record {
        name: "Large".into(),
        fields: (0..16).map(|i| (format!("field{i}"), Ty::U16)).collect(),
    };
    assert_eq!(argument_words(&ty).unwrap(), 2);
    assert_eq!(argument_words(&large).unwrap(), 16);
    let mut oversized = large.clone();
    if let Ty::Record { fields, .. } = &mut oversized {
        fields.push(("extra".into(), Ty::Bool));
    }
    assert!(argument_words(&oversized).is_err());
    let mut helper = main_return(num(1));
    helper.name = "helper".into();
    helper.total = true;
    helper.params = vec![0];
    helper.locals = vec![Local {
        name: "point".into(),
        ty: ty.clone(),
        mutable: false,
    }];
    let mut main = main_return(local(0, Ty::I64));
    main.locals = vec![decl(Ty::I64)];
    main.blocks[0].statements.push(Statement::Call {
        dest: 0,
        function: "helper".into(),
        args: vec![record(&ty, vec![num(1), pred(true)])],
    });
    let mut p = Program {
        functions: vec![main, helper],
    };
    assert!(graph(&p).is_ok());
    if let Statement::Call { args, .. } = &mut p.functions[0].blocks[0].statements[0] {
        args[0].ty = record_ty("Other", &[("x", Ty::I64), ("ready", Ty::Bool)]);
    }
    assert!(graph(&p).is_err(), "distinct nominal arg");
    if let Statement::Call { args, .. } = &mut p.functions[0].blocks[0].statements[0] {
        args[0].ty = ty;
    }
    p.functions[1].locals[0].mutable = true;
    assert!(graph(&p).is_err());
    p.functions[1].locals = vec![
        Local {
            name: "a".into(),
            ty: large.clone(),
            mutable: false,
        },
        Local {
            name: "b".into(),
            ty: large,
            mutable: false,
        },
        Local {
            name: "c".into(),
            ty: Ty::Bool,
            mutable: false,
        },
    ];
    p.functions[1].params = vec![0, 1, 2];
    assert!(
        signature_words(&p.functions[1]).is_err(),
        "33 flattened words"
    );
    p.functions[1].params.pop();
    assert_eq!(signature_words(&p.functions[1]).unwrap(), 32);
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_heterogeneous_record_value_calls_cross_register_stack_boundary() {
    let source="
        struct Reading { ready:bool, a:i8, b:u16, c:i32, d:u64, e:u8, payload:i16 }
        fn main()->i16 ensures{result == -301} {
           let mut r:Reading = new Reading { payload:-301, e:255, d:18446744073709551615, c:-99, b:500, a:-1, ready:true };
           let copy:Reading=r;
           r = new Reading { ready:false,a:0,b:0,c:0,d:0,e:0,payload:3 };
           let bytes:[u8;2]=[7,8];
           return read(copy,bytes,42);
        }
        #[total] fn read(r:Reading, bytes:[u8;2], marker:u16)->i16
          requires {r.ready && r.d==18446744073709551615 && r.e==255 && bytes[1]==8 && marker==42}
          ensures {result == r.payload}
        {
          let mut q:Reading = r;
          q = new Reading { ready:false,a:0,b:0,c:0,d:0,e:0,payload:17 };
          return r.payload;
        }
    ";
    let ast = rable_syntax::parse(source).unwrap_or_else(|e| panic!("{e:?}"));
    let program = rable_mir::lower(&ast).unwrap_or_else(|e| panic!("{e:?}"));
    let report = rable_logic::verify(&program);
    let admitted = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    emit_elf(&admitted, &target).unwrap();
    let expected = rable_semantics::execute(&program, "main", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-301i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&target).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn exact_record_abi_word_limit_and_constructor_literal_projection() {
    let source = "
        struct Boxed { n:i32, ready:bool }
        fn main()->i32 ensures {result==-12345} {
          return new Boxed {ready:true,n:-12345}.n;
        }
    ";
    let ast = rable_syntax::parse(source).unwrap();
    let p = rable_mir::lower(&ast).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("literal");
    emit_elf(&sealed, &file).unwrap();
    assert_eq!(
        rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 10000)
            .unwrap()
            .exit_arg,
        (-12345i64) as u64
    );
    assert_eq!(
        Command::new(&file).status().unwrap().code(),
        Some((-12345i64) as u8 as i32)
    );

    let fields = (0..16)
        .map(|i| format!("f{i}:u64"))
        .collect::<Vec<_>>()
        .join(",");
    let a = (0..16)
        .map(|i| format!("f{i}:{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let b = (0..16)
        .rev()
        .map(|i| format!("f{i}:{}", if i == 15 { u64::MAX } else { 100 + i }))
        .collect::<Vec<_>>()
        .join(",");
    let source = format!(
        "
        struct Wide {{{fields}}}
        fn main()->u64 ensures{{result==18446744073709551615}} {{
            let a:Wide=new Wide {{{a}}}; let b:Wide=new Wide {{{b}}};
            return last(a,b);
        }}
        #[total] fn last(a:Wide,b:Wide)->u64
            ensures{{result==old(b).f15}} {{return b.f15;}}
    "
    );
    let ast = rable_syntax::parse(&source).unwrap();
    let program = rable_mir::lower(&ast).unwrap();
    let report = rable_logic::verify(&program);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let file = tmp.path().join("wide");
    emit_elf(&sealed, &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    let expected = rable_semantics::execute(&program, "main", &[], 100000);
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    assert_eq!(Command::new(&file).status().unwrap().code(), Some(255));
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn aggregate_result_slot_is_fresh_and_copied_after_the_call() {
    // Direct private MIR witness: overwrite a source local with a returned
    // value. Even though source lowering normally uses a fresh call temporary,
    // a separate hidden scratch slot keeps the two locations independent.
    let ty = record_ty("Pair", &[("n", Ty::I16), ("u", Ty::U64)]);
    let mut helper = main_return(local(0, ty.clone()));
    helper.name = "copy".into();
    helper.total = true;
    helper.params = vec![0];
    helper.locals = vec![Local {
        name: "p".into(),
        ty: ty.clone(),
        mutable: false,
    }];
    let mut main = main_return(field(&Ty::I16, local(1, ty.clone()), 0));
    main.locals = vec![decl(ty.clone()), decl(ty.clone())];
    main.blocks[0].statements = vec![
        assign(
            0,
            record(
                &ty,
                vec![integer(&Ty::I16, -301), integer(&Ty::U64, u64::MAX as i128)],
            ),
        ),
        Statement::Call {
            dest: 1,
            function: "copy".into(),
            args: vec![local(0, ty.clone())],
        },
        assign(
            0,
            record(&ty, vec![integer(&Ty::I16, 7), integer(&Ty::U64, 0)]),
        ),
        Statement::Call {
            dest: 0,
            function: "copy".into(),
            args: vec![local(0, ty.clone())],
        },
    ];
    let p = Program {
        functions: vec![main, helper],
    };
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
    assert_eq!(
        Command::new(&file).status().unwrap().code(),
        Some((-301i64) as u8 as i32)
    );
    assert_eq!(
        rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 10000)
            .unwrap()
            .exit_arg,
        (-301i64) as u64
    );
}

#[test]
fn aggregate_result_signature_hidden_word_and_shape_validation() {
    let a = Ty::Array(Box::new(Ty::I64), 16);
    let b = Ty::Array(Box::new(Ty::I64), 15);
    let mut helper = main_return(expr(
        Ty::Array(Box::new(Ty::I64), 0),
        ExprKind::Array(vec![]),
    ));
    helper.name = "helper".into();
    helper.total = true;
    helper.locals = vec![
        Local {
            name: "a".into(),
            ty: a.clone(),
            mutable: false,
        },
        Local {
            name: "b".into(),
            ty: b,
            mutable: false,
        },
    ];
    helper.params = vec![0, 1];
    assert_eq!(
        signature_words(&helper).unwrap(),
        32,
        "empty result still consumes hidden pointer"
    );
    helper.locals[1].ty = a;
    assert!(
        signature_words(&helper).is_err(),
        "32 source words plus hidden pointer"
    );
    helper.params.clear();
    helper.ret = Ty::Array(Box::new(Ty::I64), 17);
    assert!(signature_words(&helper).is_err());
    helper.ret = Ty::Array(Box::new(Ty::Array(Box::new(Ty::I64), 1)), 1);
    assert!(signature_words(&helper).is_err());
    helper.ret = record_ty("Empty", &[]);
    assert!(signature_words(&helper).is_err());

    let rec = record_ty("One", &[("value", Ty::I64)]);
    helper = main_return(record(&rec, vec![num(8)]));
    helper.name = "copy".into();
    helper.total = true;
    let mut main = main_return(num(0));
    main.locals = vec![decl(record_ty("Other", &[("value", Ty::I64)]))];
    main.blocks[0].statements.push(Statement::Call {
        dest: 0,
        function: helper.name.clone(),
        args: vec![],
    });
    let mut p = Program {
        functions: vec![main, helper],
    };
    assert!(
        graph(&p).is_err(),
        "aggregate destinations are nominally typed"
    );
    p.functions[0].locals[0].ty = rec.clone();
    assert!(graph(&p).is_ok());
    // Forged/incomplete return or coercion must fail despite an exact signature.
    p.functions[1].blocks[0].terminator = Terminator::Return(record(&rec, vec![]));
    assert!(object_program(&p, |_, _| false).is_err());
    p.functions[1].locals = vec![decl(rec.clone())];
    p.functions[1].blocks[0].terminator = Terminator::Return(local(0, rec));
    assert!(
        object_program(&p, |_, _| false).is_err(),
        "uninitialized return"
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_aggregate_returns_match_full_model() {
    let sources=[
        "
        struct Reading { ready:bool, payload:i16, other:u64 }
        #[total] fn make(x:i16)->Reading ensures{result.payload==x && result.ready && result.other==18446744073709551615} {
            return new Reading { other:18446744073709551615, ready:true, payload:x };
        }
        #[total] fn identity(r:Reading)->Reading
            ensures {result.payload==old(r).payload && result.ready==r.ready && result.other==r.other} { return r; }
        fn main()->i16 ensures{result==-301} {
            let mut a:Reading=make(-301);
            let b:Reading=identity(a);
            a=make(5);
            return b.payload;
        }
        ",
        "
        #[total] fn wrap(x:u64)->[u64;2] ensures{result[0]==x && result[1]==7} {
            return [x,7];
        }
        #[total] fn identity(a:[u64;2])->[u64;2] ensures{result[0]==a[0] && result[1]==a[1]} {return a;}
        fn main()->u64 ensures{result==18446744073709551615} {
            let mut a:[u64;2]=wrap(18446744073709551615);
            let b:[u64;2]=identity(a);
            a=wrap(3);
            return b[0];
        }
        ",
        "
        #[total] fn empty()->[i64;0] ensures{len(result)==0} {return [];}
        fn main()->u64 ensures{result==0} {let a:[i64;0]=empty(); return len(a);}
        ",
        "
        #[total] fn one(x:i16)->[i16;1] ensures{result[0]==x} {return [x];}
        fn main()->i16 ensures{result==-301} {return one(-301)[0];}
        ",
    ];
    for source in sources {
        let ast = rable_syntax::parse(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let p = rable_mir::lower(&ast).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let report = rable_logic::verify(&p);
        let sealed = report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings));
        let tmp = tempfile::tempdir().unwrap();
        let file = tmp.path().join("main");
        emit_elf(&sealed, &file).unwrap();
        let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
        let expected = rable_semantics::execute(&p, "main", &[], 100000);
        rable_semantics::compare_model_return(&expected, &model)
            .unwrap_or_else(|e| panic!("{source}: {e}"));
        rable_semantics::compare_linux_exit(
            &expected,
            Command::new(&file).status().unwrap().code().unwrap(),
        )
        .unwrap();
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn aggregate_return_hidden_pointer_crosses_exact_32_word_abi_boundary() {
    let fields = (0..16)
        .map(|i| format!("f{i}:u64"))
        .collect::<Vec<_>>()
        .join(",");
    let record = (0..16)
        .map(|i| format!("f{i}:{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let array = (0..15)
        .map(|i| {
            if i == 14 {
                u64::MAX.to_string()
            } else {
                i.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let source=format!("
        struct Wide {{{fields}}}
        #[total] fn unpack(a:Wide,b:[u64;15])->[u64;1] ensures{{result[0]==b[14]}} {{return [b[14]];}}
        fn main()->u64 ensures{{result==18446744073709551615}} {{
            let a:Wide=new Wide {{{record}}};
            let b:[u64;15]=[{array}];
            return unpack(a,b)[0];
        }}
    ");
    let p = rable_mir::lower(&rable_syntax::parse(&source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&sealed, &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    assert_eq!(Command::new(&file).status().unwrap().code(), Some(255));
}

fn enumeration(name: &str, variants: &[&str]) -> Ty {
    Ty::Enum {
        name: name.into(),
        variants: variants.iter().map(|n| (*n).into()).collect(),
    }
}
fn variant(ty: &Ty, tag: usize) -> Expr {
    expr(ty.clone(), ExprKind::EnumVariant(tag))
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn all_unit_enum_tags_and_exact_nominal_equality_are_native() {
    let names = (0..16).map(|i| format!("V{i}")).collect::<Vec<_>>();
    let refs = names.iter().map(String::as_str).collect::<Vec<_>>();
    let ty = enumeration("State", &refs);
    for a in 0..16 {
        let f = main_return(bin(BinOp::Eq, variant(&ty, a), variant(&ty, a), Ty::Bool));
        assert_eq!(run_main(&f, |_| false).status.code(), Some(1));
        let f = main_return(bin(
            BinOp::Ne,
            variant(&ty, a),
            variant(&ty, (a + 1) % 16),
            Ty::Bool,
        ));
        assert_eq!(run_main(&f, |_| false).status.code(), Some(1));
    }
}

#[test]
fn rejects_malformed_enum_shapes_tags_scalar_operations_and_nominal_mixing() {
    let ty = enumeration("State", &["Idle", "Ready"]);
    let other = enumeration("Other", &["Idle", "Ready"]);
    let conflicting = enumeration("State", &["Ready", "Idle"]);
    for e in [
        bin(BinOp::Eq, variant(&ty, 2), variant(&ty, 0), Ty::Bool),
        bin(
            BinOp::Eq,
            expr(ty.clone(), ExprKind::Int(1)),
            variant(&ty, 1),
            Ty::Bool,
        ),
        bin(BinOp::Eq, variant(&Ty::I64, 0), num(0), Ty::Bool),
        bin(BinOp::Eq, variant(&ty, 0), variant(&other, 0), Ty::Bool),
        bin(BinOp::Lt, variant(&ty, 0), variant(&ty, 1), Ty::Bool),
        bin(BinOp::Eq, cast(&Ty::I64, variant(&ty, 1)), num(1), Ty::Bool),
        bin(BinOp::Eq, cast(&ty, num(1)), variant(&ty, 1), Ty::Bool),
        bin(
            BinOp::Eq,
            bin(BinOp::Add, variant(&ty, 0), variant(&ty, 1), ty.clone()),
            variant(&ty, 1),
            Ty::Bool,
        ),
    ] {
        assert!(object(&main_return(e.clone()), |_| false).is_err(), "{e:?}");
    }
    assert!(
        object(&main_return(variant(&ty, 0)), |_| false).is_err(),
        "no enum process result"
    );
    for invalid in [
        enumeration("Empty", &[]),
        enumeration("Dup", &["A", "A"]),
        enumeration("Bad", &["bad-name"]),
        Ty::Array(Box::new(ty.clone()), 1),
        record_ty("Nested", &[("s", ty.clone())]),
    ] {
        let mut f = main_return(num(0));
        f.locals = vec![decl(invalid)];
        assert!(object(&f, |_| false).is_err());
    }
    // Same name with conflicting layout, even when both separate comparisons
    // are internally well-typed and one occurs in a literal-dead branch.
    let mut f = main_return(bin(BinOp::Eq, variant(&ty, 0), variant(&ty, 0), Ty::Bool));
    f.blocks = vec![
        bb(
            vec![],
            Terminator::Branch {
                condition: pred(false),
                then_block: 1,
                else_block: 2,
            },
        ),
        bb(
            vec![],
            Terminator::Return(bin(
                BinOp::Eq,
                variant(&conflicting, 0),
                variant(&conflicting, 0),
                Ty::Bool,
            )),
        ),
        bb(
            vec![],
            Terminator::Return(bin(BinOp::Eq, variant(&ty, 0), variant(&ty, 0), Ty::Bool)),
        ),
    ];
    assert!(
        object(&f, |_| false).is_err(),
        "inconsistent global enum layout"
    );
}

#[test]
fn enum_helper_abi_is_one_word_without_allowing_aggregate_nesting() {
    let ty = enumeration("State", &["Idle", "Ready"]);
    assert_eq!(argument_words(&ty).unwrap(), 1);
    assert_eq!(aggregate_result_words(&ty).unwrap(), None);
    assert!(argument_words(&Ty::Array(Box::new(ty.clone()), 1)).is_err());
    assert!(argument_words(&record_ty("Holder", &[("s", ty.clone())])).is_err());
    let mut helper = main_return(variant(&ty, 1));
    helper.name = "ready".into();
    helper.total = true;
    let mut main = main_return(bin(
        BinOp::Eq,
        local(0, ty.clone()),
        variant(&ty, 1),
        Ty::Bool,
    ));
    main.locals = vec![decl(ty)];
    main.blocks[0].statements.push(Statement::Call {
        dest: 0,
        function: "ready".into(),
        args: vec![],
    });
    let mut p = Program {
        functions: vec![main, helper],
    };
    assert!(graph(&p).is_ok());
    p.functions[1].ret = enumeration("Other", &["Idle", "Ready"]);
    assert!(graph(&p).is_err());
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn enum_helper_returns_and_exhaustive_matches_agree_with_full_machine_model() {
    let source = "
        enum State { Idle, Ready, Done }
        #[total] fn next(s:State)->State
          ensures { (old(s)==State::Idle && result==State::Ready)
                 || (old(s)==State::Ready && result==State::Done)
                 || (old(s)==State::Done && result==State::Done) }
        {
          match s {
            State::Idle => { return State::Ready; },
            State::Ready => { return State::Done; },
            State::Done => { return State::Done; },
          }
        }
        fn main()->i32 ensures{result==-301} {
          let mut a:State=State::Idle;
          let b:State=next(a);
          a=next(b);
          match a {
            State::Ready => { return 1; },
            State::Idle => { return 0; },
            State::Done => { return -301; },
          }
        }
    ";
    let ast = rable_syntax::parse(source).unwrap_or_else(|e| panic!("{e:?}"));
    let p = rable_mir::lower(&ast).unwrap_or_else(|e| panic!("{e:?}"));
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&sealed, &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-301i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&file).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

fn sum_ty(name: &str, variants: &[(&str, Vec<Ty>)]) -> Ty {
    Ty::Sum {
        name: name.into(),
        variants: variants
            .iter()
            .map(|(n, ts)| ((*n).into(), ts.clone()))
            .collect(),
    }
}
fn sum_variant(ty: &Ty, variant: usize, fields: Vec<Expr>) -> Expr {
    expr(ty.clone(), ExprKind::SumVariant { variant, fields })
}
fn sum_tag(base: Expr) -> Expr {
    expr(Ty::U64, ExprKind::SumTag(Box::new(base)))
}
fn sum_payload(ty: &Ty, base: Expr, variant: usize, field: usize) -> Expr {
    expr(
        ty.clone(),
        ExprKind::SumField {
            base: Box::new(base),
            variant,
            field,
        },
    )
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn sum_tag_active_payload_and_canonical_inactive_slots() {
    let ty = sum_ty(
        "Reply",
        &[
            ("None", vec![]),
            ("Fail", vec![Ty::U8]),
            ("Ok", vec![Ty::I16, Ty::Bool]),
        ],
    );
    let none = sum_variant(&ty, 0, vec![]);
    let fail = sum_variant(&ty, 1, vec![integer(&Ty::U8, 255)]);
    let ok = sum_variant(&ty, 2, vec![integer(&Ty::I16, -301), pred(true)]);
    for (tag, variant) in [none.clone(), fail.clone(), ok.clone()]
        .into_iter()
        .enumerate()
    {
        let f = main_return(sum_tag(variant.clone()));
        assert_eq!(run_main(&f, |_| false).status.code(), Some(tag as i32));
        let f = main_return(bin(BinOp::Eq, variant.clone(), variant, Ty::Bool));
        assert_eq!(run_main(&f, |_| false).status.code(), Some(1));
    }
    assert_eq!(
        run_main(
            &main_return(sum_payload(&Ty::U8, fail.clone(), 1, 0)),
            |_| false
        )
        .status
        .code(),
        Some(255)
    );
    assert_eq!(
        run_main(
            &main_return(sum_payload(&Ty::I16, ok.clone(), 2, 0)),
            |_| false
        )
        .status
        .code(),
        Some((-301i64) as u8 as i32)
    );
    assert_eq!(
        run_main(
            &main_return(sum_payload(&Ty::Bool, ok.clone(), 2, 1)),
            |_| false
        )
        .status
        .code(),
        Some(1)
    );
    for (a, b) in [
        (none.clone(), fail.clone()),
        (ok.clone(), fail.clone()),
        (
            ok.clone(),
            sum_variant(&ty, 2, vec![integer(&Ty::I16, -300), pred(true)]),
        ),
    ] {
        assert_eq!(
            run_main(&main_return(bin(BinOp::Ne, a, b, Ty::Bool)), |_| false)
                .status
                .code(),
            Some(1)
        );
    }
    // A replacement must overwrite inactive storage with canonical zero, not
    // retain bytes from the previous variant. Whole canonical equality would
    // fail against the fresh literal if stale payloads survived.
    let mut f = main_return(bin(BinOp::Eq, local(0, ty.clone()), none.clone(), Ty::Bool));
    f.locals = vec![decl(ty)];
    f.blocks[0].statements = vec![assign(0, ok), assign(0, fail), assign(0, none)];
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    link(&object(&f, |_| false).unwrap(), &target).unwrap();
    assert_eq!(
        rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 10000)
            .unwrap()
            .exit_arg,
        1
    );
    assert_eq!(Command::new(&target).status().unwrap().code(), Some(1));
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn sum_payload_access_retains_runtime_tag_guard() {
    let ty = sum_ty("Maybe", &[("None", vec![]), ("Some", vec![Ty::I64])]);
    let mut f = main_return(sum_payload(&Ty::I64, local(0, ty.clone()), 1, 0));
    f.locals = vec![decl(ty.clone())];
    f.blocks[0].statements = vec![assign(0, sum_variant(&ty, 0, vec![]))];
    assert!(ir(&f, |_| false).unwrap().contains("trapz"));
    assert!(
        run_main(&f, |_| false).status.code().is_none(),
        "inactive local payload"
    );
    let f = main_return(sum_payload(&Ty::I64, sum_variant(&ty, 0, vec![]), 1, 0));
    assert!(
        run_main(&f, |_| false).status.code().is_none(),
        "inactive literal payload"
    );

    // Even an exact prior assertion does not remove this intrinsic guard.
    let mut f = main_return(sum_payload(&Ty::I64, local(0, ty.clone()), 1, 0));
    f.locals = vec![decl(ty.clone())];
    f.blocks[0].statements = vec![
        assign(0, sum_variant(&ty, 1, vec![num(42)])),
        chk(
            1,
            CheckKind::Assertion,
            bin(
                BinOp::Eq,
                sum_tag(local(0, ty)),
                integer(&Ty::U64, 1),
                Ty::Bool,
            ),
        ),
    ];
    assert!(ir(&f, |id| id == 1).unwrap().contains("trapz"));
    assert_eq!(run_main(&f, |id| id == 1).status.code(), Some(42));
}

fn nested_sum_types() -> (Ty, Ty) {
    let child = sum_ty("MaybeByte", &[("None", vec![]), ("Some", vec![Ty::U8])]);
    let parent = sum_ty(
        "Reading",
        &[("Ok", vec![child.clone()]), ("Err", vec![Ty::U16])],
    );
    (parent, child)
}

#[test]
fn nested_sum_nominal_budget_counts_inactive_metadata_for_every_annotation() {
    let element = record_ty("Element", &[("byte", Ty::U8)]);
    let inner = sum_ty(
        "Inner",
        &[
            ("Empty", vec![]),
            ("Zero", vec![Ty::Array(Box::new(element), 0)]),
        ],
    );
    let outer = sum_ty("Outer", &[("Absent", vec![]), ("Present", vec![inner])]);
    let names = BTreeMap::from([("main", 0)]);
    let mut f = main_return(num(0));
    // Outer, Inner, array, nominal record, scalar; the zero-length
    // payload contributes metadata but no native payload words. Include
    // two more nodes for main's scalar return type and literal.
    f.locals = vec![decl(outer.clone())];
    let mut program = Program { functions: vec![f] };
    assert!(validate_nominals_with_type_budget(&program, &names, 7).is_ok());
    assert!(validate_nominals_with_type_budget(&program, &names, 6).is_err());
    // Repeated nominal annotations still entail their own layout work,
    // even if the global nominal identities were already registered.
    program.functions[0].locals.push(decl(outer));
    assert!(validate_nominals_with_type_budget(&program, &names, 12).is_ok());
    assert!(validate_nominals_with_type_budget(&program, &names, 11).is_err());
    // Existing nonnested accounting: nominal annotation (1), sum layout
    // work (1 + MAX_SUM_WORDS), and the two scalar return occurrences.
    let flat = sum_ty("Flat", &[("Data", vec![Ty::U8])]);
    program.functions[0].locals = vec![decl(flat)];
    let flat_budget = 4 + rable_mir::MAX_SUM_WORDS;
    assert!(validate_nominals_with_type_budget(&program, &names, flat_budget).is_ok());
    assert!(validate_nominals_with_type_budget(&program, &names, flat_budget - 1).is_err());
}

#[test]
fn nested_sum_native_layout_identity_and_private_signature_budget() {
    let (parent, child) = nested_sum_types();
    assert_eq!(sum_words(&parent), Ok(4));
    assert_eq!(sum_field(&parent, 0, 0), Ok((1, 2, &child)));
    assert_eq!(sum_field(&parent, 1, 0), Ok((3, 1, &Ty::U16)));
    let err = sum_variant(&parent, 1, vec![integer(&Ty::U16, 5)]);
    assert!(
        object(
            &main_return(bin(BinOp::Eq, err.clone(), err, Ty::Bool)),
            |_| false
        )
        .is_err()
    );
    // Each whole declaration is well-formed on its own and has the same
    // physical width. Even unused nested nominal definitions must agree.
    let conflict = sum_ty("MaybeByte", &[("None", vec![]), ("Some", vec![Ty::I8])]);
    let other = sum_ty("OtherReading", &[("Ok", vec![conflict])]);
    assert!(sum_words(&other).is_ok());
    let mut f = main_return(num(0));
    f.locals = vec![decl(parent), decl(other)];
    assert!(object(&f, |_| false).is_err());

    // Two tags and an array payload: hidden return pointer takes the last
    // ABI word at n=29. At n=30 storage still fits but copy's signature does not.
    let wide = |n| {
        sum_ty(
            "Outer",
            &[(
                "Child",
                vec![sum_ty(
                    "Inner",
                    &[("Bytes", vec![Ty::Array(Box::new(Ty::U8), n)])],
                )],
            )],
        )
    };
    for (n, width) in [(29, 31), (30, 32)] {
        let t = wide(n);
        assert_eq!(sum_words(&t), Ok(width));
        let mut copy = main_return(local(0, t.clone()));
        copy.locals = vec![Local {
            name: "x".into(),
            ty: t,
            mutable: false,
        }];
        copy.params = vec![0];
        if n == 29 {
            assert_eq!(signature_words(&copy), Ok(32));
        } else {
            assert!(signature_words(&copy).is_err());
        }
    }
    assert!(sum_words(&wide(31)).is_err());
}

#[test]
fn nested_sum_constructor_writes_every_hidden_return_word() {
    // Inspect the private caller slot without making its layout observable
    // through an unchecked payload read or a new external ABI.
    let (outer, inner) = nested_sum_types();
    let some = sum_variant(&inner, 1, vec![integer(&Ty::U8, 201)]);
    let none = sum_variant(&inner, 0, vec![]);
    for (value, expected) in [
        (sum_variant(&outer, 0, vec![some]), [0, 1, 201, 0]),
        (sum_variant(&outer, 0, vec![none]), [0, 0, 0, 0]),
        (
            sum_variant(&outer, 1, vec![integer(&Ty::U16, 507)]),
            [1, 0, 0, 507],
        ),
    ] {
        let f = main_return(value);
        let mut func = ir::Function::new();
        let word = ir::AbiParam::new(ir::types::I64);
        func.signature.params.push(word);
        func.signature.returns.push(word);
        lower::function(
            FunctionBuilder::new(&mut func, &mut FunctionBuilderContext::new()),
            &f,
            |_| false,
            &BTreeMap::new(),
        )
        .unwrap();
        let out = func.dfg.block_params(func.layout.entry_block().unwrap())[0];
        let mut cells = BTreeMap::new();
        for block in func.layout.blocks() {
            for inst in func.layout.block_insts(block) {
                if let ir::InstructionData::Store { offset, .. } = func.dfg.insts[inst] {
                    let args = func.dfg.inst_args(inst);
                    assert_eq!(args[1], out);
                    let ir::ValueDef::Result(def, _) = func.dfg.value_def(args[0]) else {
                        panic!("expected literal word");
                    };
                    let ir::InstructionData::UnaryImm {
                        opcode: ir::Opcode::Iconst,
                        imm,
                    } = func.dfg.insts[def]
                    else {
                        panic!("expected literal word");
                    };
                    assert_eq!(cells.insert(i32::from(offset), imm.bits()), None);
                }
            }
        }
        assert_eq!(
            cells,
            BTreeMap::from([
                (0, expected[0]),
                (8, expected[1]),
                (16, expected[2]),
                (24, expected[3])
            ])
        );
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn nested_sum_native_copy_returns_owned_words_and_guards_both_tags() {
    let (outer, inner) = nested_sum_types();
    let ok = |v| sum_variant(&outer, 0, vec![v]);
    let some = || sum_variant(&inner, 1, vec![integer(&Ty::U8, 201)]);
    let none = || sum_variant(&inner, 0, vec![]);
    let err = || sum_variant(&outer, 1, vec![integer(&Ty::U16, 507)]);
    let mut copy = main_return(local(0, outer.clone()));
    copy.name = "copy".into();
    copy.total = true;
    copy.locals = vec![Local {
        name: "x".into(),
        ty: outer.clone(),
        mutable: false,
    }];
    copy.params = vec![0];
    let child = || sum_payload(&inner, local(1, outer.clone()), 0, 0);
    let scalar = || sum_payload(&Ty::U8, child(), 1, 0);
    let dir = tempfile::tempdir().unwrap();
    // In particular, reading the nested tag while Err is active must trap:
    // zeroed child storage must not masquerade as an active None.
    for (value, result, want) in [
        (ok(some()), scalar(), Some(201u64)),
        (ok(none()), sum_tag(child()), Some(0)),
        (
            err(),
            sum_payload(&Ty::U16, local(1, outer.clone()), 1, 0),
            Some(507),
        ),
        (err(), sum_tag(child()), None),
        (ok(none()), scalar(), None),
    ] {
        let mut main = main_return(result);
        main.locals = vec![decl(outer.clone()), decl(outer.clone())];
        main.blocks[0].statements = vec![
            assign(0, value),
            Statement::Call {
                function: "copy".into(),
                args: vec![local(0, outer.clone())],
                dest: 1,
            },
            assign(0, err()),
        ];
        let program = Program {
            functions: vec![main, copy.clone()],
        };
        let file = dir.path().join("nested");
        link(&object_program(&program, |_, _| false).unwrap(), &file).unwrap();
        let status = Command::new(&file).status().unwrap();
        if let Some(word) = want {
            assert_eq!(status.code(), Some(word as u8 as i32));
            let machine =
                rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
            assert_eq!(machine.exit_arg, word);
        } else {
            assert!(
                status.code().is_none(),
                "inactive sum payload must trap: {status}"
            );
        }
    }
}

#[test]
fn rejects_malformed_sum_layouts_constructors_and_nominal_operations() {
    let ty = sum_ty("Maybe", &[("None", vec![]), ("Some", vec![Ty::I64])]);
    let other = sum_ty("Other", &[("None", vec![]), ("Some", vec![Ty::I64])]);
    let none = sum_variant(&ty, 0, vec![]);
    let some = sum_variant(&ty, 1, vec![num(1)]);
    for e in [
        sum_tag(sum_variant(&ty, 2, vec![])),
        sum_tag(sum_variant(&ty, 0, vec![num(1)])),
        sum_tag(sum_variant(&ty, 1, vec![])),
        sum_tag(sum_variant(&ty, 1, vec![pred(true)])),
        sum_payload(&Ty::I64, some.clone(), 1, 1),
        sum_payload(&Ty::Bool, some.clone(), 1, 0),
        sum_payload(&Ty::I64, none.clone(), 0, 0),
        sum_tag(expr(ty.clone(), ExprKind::Int(0))),
        sum_tag(expr(ty.clone(), ExprKind::EnumVariant(0))),
        bin(
            BinOp::Eq,
            none.clone(),
            sum_variant(&other, 0, vec![]),
            Ty::Bool,
        ),
        bin(BinOp::Lt, none.clone(), some.clone(), Ty::Bool),
        cast(&Ty::I64, some.clone()),
        sum_tag(cast(&ty, num(1))),
        expr(
            Ty::I64,
            ExprKind::Index(Box::new(some.clone()), Box::new(num(0))),
        ),
    ] {
        assert!(object(&main_return(e.clone()), |_| false).is_err(), "{e:?}");
    }
    assert!(
        object(&main_return(some), |_| false).is_err(),
        "sum main result forbidden"
    );
    for invalid in [
        sum_ty("Empty", &[]),
        sum_ty("UnitOnly", &[("A", vec![])]),
        sum_ty("Dup", &[("A", vec![Ty::I64]), ("A", vec![])]),
        sum_ty("TooWide", &[("A", vec![Ty::I64; 16])]),
        sum_ty(
            "TooWideArray",
            &[("A", vec![Ty::Array(Box::new(Ty::I64), 32)])],
        ),
        sum_ty(
            "NestedArray",
            &[("A", vec![Ty::Array(Box::new(ty.clone()), 1)])],
        ),
        sum_ty("Nested", &[("A", vec![enumeration("State", &["A", "B"])])]),
        Ty::Array(Box::new(ty.clone()), 1),
        record_ty("Holder", &[("s", ty.clone())]),
    ] {
        let mut f = main_return(num(0));
        f.locals = vec![decl(invalid)];
        assert!(object(&f, |_| false).is_err(), "{f:?}");
    }
    let mut f = main_return(sum_payload(&Ty::I64, local(0, ty.clone()), 1, 0));
    f.locals = vec![decl(ty)];
    assert!(object(&f, |_| false).is_err(), "uninitialized sum");
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_sum_helpers_return_and_match_active_payloads() {
    let sources=[
        "
        enum Reply { Empty, Fail(u8), Ok(i16,bool) }
        #[total] fn make(x:i16)->Reply
          ensures {is_variant(result,Reply::Ok) && payload(result,Reply::Ok,0)==x && payload(result,Reply::Ok,1)}
        {return Reply::Ok(x,true);}
        #[total] fn copy(r:Reply)->Reply ensures{result==old(r)} {return r;}
        fn main()->i16 ensures{result==-301} {
          let mut r:Reply=make(-301);
          let b:Reply=copy(r);
          r=Reply::Fail(7);
          match b {
            Reply::Empty => {return 0;},
            Reply::Fail(code) => {return 1;},
            Reply::Ok(value,ready) => {if ready {return value;} return 2;},
          }
        }
        ",
        "
        enum M { None, Some(u64), Other(i64) }
        fn main()->u64 ensures{result==18446744073709551615} {
          let x:M=M::Some(18446744073709551615);
          if is_variant(x,M::Some) {return payload(x,M::Some,0);}
          return 0;
        }
        ",
        "
        enum M { None, Some(u64), Other(i64) }
        fn main()->bool ensures{result} {
          let mut x:M=M::Some(91);
          x=M::None;
          return x==M::None;
        }
        ",
    ];
    for source in sources {
        let ast = rable_syntax::parse(source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let p = rable_mir::lower(&ast).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let report = rable_logic::verify(&p);
        let sealed = report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings));
        let tmp = tempfile::tempdir().unwrap();
        let file = tmp.path().join("main");
        emit_elf(&sealed, &file).unwrap();
        let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
        let expected = rable_semantics::execute(&p, "main", &[], 100000);
        rable_semantics::compare_model_return(&expected, &model)
            .unwrap_or_else(|e| panic!("{source}: {e}"));
        rable_semantics::compare_linux_exit(
            &expected,
            Command::new(&file).status().unwrap().code().unwrap(),
        )
        .unwrap();
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn sum_aggregate_return_and_exact_32_word_abi() {
    let payload_types = vec!["u64"; 15].join(",");
    let payload = (0..15)
        .map(|i| {
            if i == 14 {
                u64::MAX.to_string()
            } else {
                i.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let array = (0..15).map(|i| i.to_string()).collect::<Vec<_>>().join(",");
    let source = format!(
        "
        enum Wide {{ Empty, V({payload_types}) }}
        #[total] fn pass(a:Wide,b:[i64;15])->Wide ensures{{result==a}} {{return a;}}
        fn main()->u64 ensures{{result==18446744073709551615}} {{
            let a:Wide=Wide::V({payload});
            let b:[i64;15]=[{array}];
            let out:Wide=pass(a,b);
            return payload(out,Wide::V,14);
        }}
    "
    );
    let p = rable_mir::lower(&rable_syntax::parse(&source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&sealed, &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    assert_eq!(Command::new(&file).status().unwrap().code(), Some(255));
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn all_16_sum_variants_use_declared_tags_and_distinct_payload_slots() {
    let variants = (0..16)
        .map(|i| (format!("V{i}"), if i == 0 { vec![] } else { vec![Ty::U8] }))
        .collect();
    let ty = Ty::Sum {
        name: "Many".into(),
        variants,
    };
    assert_eq!(sum_words(&ty).unwrap(), 16);
    for tag in 0..16 {
        let v = sum_variant(
            &ty,
            tag,
            if tag == 0 {
                vec![]
            } else {
                vec![integer(&Ty::U8, tag as i128 + 100)]
            },
        );
        assert_eq!(
            run_main(&main_return(sum_tag(v.clone())), |_| false)
                .status
                .code(),
            Some(tag as i32)
        );
        if tag != 0 {
            let f = main_return(sum_payload(&Ty::U8, v, tag, 0));
            assert_eq!(
                run_main(&f, |_| false).status.code(),
                Some(tag as i32 + 100)
            );
        }
    }
}

#[test]
fn rejects_sum_abi_overflow_and_inconsistent_variant_layout_in_dead_branch() {
    let ty = sum_ty("Wide", &[("Empty", vec![]), ("V", vec![Ty::U64; 15])]);
    let mut helper = main_return(sum_variant(&ty, 0, vec![]));
    helper.name = "copy".into();
    helper.total = true;
    helper.params = vec![0, 1];
    helper.locals = vec![
        Local {
            name: "a".into(),
            ty: ty.clone(),
            mutable: false,
        },
        Local {
            name: "b".into(),
            ty: Ty::Array(Box::new(Ty::I64), 15),
            mutable: false,
        },
    ];
    assert_eq!(signature_words(&helper).unwrap(), 32);
    helper.locals[1].ty = Ty::Array(Box::new(Ty::I64), 16);
    assert!(
        signature_words(&helper).is_err(),
        "sum argument tag and hidden pointer both count"
    );

    let conflicting = sum_ty("Wide", &[("V", vec![Ty::U64; 15]), ("Empty", vec![])]);
    let mut f = main_return(sum_tag(sum_variant(&ty, 0, vec![])));
    f.blocks = vec![
        bb(
            vec![],
            Terminator::Branch {
                condition: pred(false),
                then_block: 1,
                else_block: 2,
            },
        ),
        bb(
            vec![],
            Terminator::Return(sum_tag(sum_variant(&conflicting, 1, vec![]))),
        ),
        bb(
            vec![],
            Terminator::Return(sum_tag(sum_variant(&ty, 0, vec![]))),
        ),
    ];
    assert!(
        object(&f, |_| false).is_err(),
        "nominal layout conflict in dead branch"
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn generic_record_monomorphs_use_existing_exact_native_value_abi() {
    let source = "
        struct Box<T> { value:T }
        struct Pair<A,B> { left:A, right:B }
        #[total] fn pair(a:Box<i8>,b:Box<u64>)->Pair<i8,u64>
          ensures {result.left==a.value && result.right==b.value}
        {return new Pair<i8,u64> { right:b.value, left:a.value };}
        #[total] fn copy(p:Pair<i8,u64>)->Pair<i8,u64>
          ensures {result.left==old(p).left && result.right==old(p).right}
        {return p;}
        fn main()->u64 ensures{result==18446744073709551615} {
          let mut a:Box<i8> = new Box<i8> {value:-128};
          let b:Box<u64> = new Box<u64> {value:18446744073709551615};
          let mut p:Pair<i8,u64> = pair(a,b);
          let q:Pair<i8,u64> = copy(p);
          a=new Box<i8> {value:1};
          p=new Pair<i8,u64> {left:a.value,right:0};
          if q.left==-128 && p.left==1 {return q.right;}
          return 0;
        }
    ";
    let ast = rable_syntax::parse(source).unwrap_or_else(|e| panic!("{e:?}"));
    let p = rable_mir::lower(&ast).unwrap_or_else(|e| panic!("{e:?}"));
    let names = p
        .functions
        .iter()
        .flat_map(|f| f.locals.iter())
        .filter_map(|l| match &l.ty {
            Ty::Record { name, .. } => Some(name.as_str()),
            _ => None,
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(names.len(), 3, "two Box instances and one Pair instance");
    assert!(names.iter().all(|n| n.starts_with("__rable_mono_")));
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&sealed, &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&file).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn generic_direct_constructor_and_return_projections_remain_signed() {
    for source in [
        "
        struct Box<T> { value:T }
        fn main()->i8 ensures{result==-128} {return new Box<i8> {value:-128}.value;}
        ",
        "
        struct Box<T> { value:T }
        #[total] fn make(x:i8)->Box<i8> ensures{result.value==x} {return new Box<i8> {value:x};}
        fn main()->i8 ensures{result==-128} {return make(-128).value;}
        ",
        "
        struct Box<T> {value:T}
        fn main()->bool ensures{result} {let o:Box<bool> = new Box<bool> {value:true}; return o.value;}
        ",
    ] {
        let p=rable_mir::lower(&rable_syntax::parse(source).unwrap_or_else(|e|panic!("{source}: {e:?}"))).unwrap_or_else(|e|panic!("{source}: {e:?}"));
        let report=rable_logic::verify(&p);
        let sealed=report.verified.unwrap_or_else(||panic!("{source}: {:?}",report.findings));
        let tmp=tempfile::tempdir().unwrap();
        let file=tmp.path().join("main");
        emit_elf(&sealed,&file).unwrap();
        let model=rable_semantics::model_linux_elf(&fs::read(&file).unwrap(),100000).unwrap();
        let expected=rable_semantics::execute(&p,"main",&[],100000);
        rable_semantics::compare_model_return(&expected,&model).unwrap();
        let want=if source.contains("->bool"){1}else{(-128i64) as u64};
        assert_eq!(model.exit_arg,want);
        rable_semantics::compare_linux_exit(&expected,Command::new(&file).status().unwrap().code().unwrap()).unwrap();
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn generic_records_cross_exact_hidden_result_32_word_boundary() {
    let fields = (0..16)
        .map(|i| format!("f{i}:T"))
        .collect::<Vec<_>>()
        .join(",");
    let wide = (0..16)
        .rev()
        .map(|i| format!("f{i}:-{}", i + 1))
        .collect::<Vec<_>>()
        .join(",");
    let array = (0..15)
        .map(|i| {
            if i == 14 {
                u64::MAX.to_string()
            } else {
                i.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let source = format!(
        "
        struct Wide<T>{{{fields}}}
        struct Box<T>{{value:T}}
        #[total] fn combine(a:Wide<i8>,b:[u64;15])->Box<u64>
          requires{{a.f15==-16}} ensures{{result.value==b[14]}}
        {{return new Box<u64>{{value:b[14]}};}}
        fn main()->u64 ensures{{result==18446744073709551615}} {{
          let a:Wide<i8> = new Wide<i8>{{{wide}}};
          let b:[u64;15]=[{array}];
          return combine(a,b).value;
        }}
    "
    );
    let p = rable_mir::lower(&rable_syntax::parse(&source).unwrap()).unwrap();
    let combine = p.functions.iter().find(|f| f.name == "combine").unwrap();
    assert_eq!(signature_words(combine).unwrap(), 32);
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&sealed, &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    assert_eq!(Command::new(&file).status().unwrap().code(), Some(255));
}

#[test]
fn nominal_generic_instances_with_identical_concrete_layout_do_not_coerce() {
    // A type parameter may be unused in a template; even equal physical
    // layouts represent distinct nominal instances. This direct malformed
    // MIR witness tests the independent backend boundary, not the parser.
    let a = record_ty("__rable_mono_7_Phantom_i8", &[("fixed", Ty::I64)]);
    let b = record_ty("__rable_mono_7_Phantom_u8", &[("fixed", Ty::I64)]);
    let mut f = main_return(num(0));
    f.locals = vec![decl(a.clone())];
    f.blocks[0].statements = vec![assign(0, record(&b, vec![num(8)]))];
    assert!(
        object(&f, |_| false).is_err(),
        "different nominal instance assignment"
    );

    let mut helper = main_return(num(42));
    helper.name = "read".into();
    helper.total = true;
    helper.params = vec![0];
    helper.locals = vec![Local {
        name: "a".into(),
        ty: a,
        mutable: false,
    }];
    let mut f = main_return(local(0, Ty::I64));
    f.locals = vec![decl(Ty::I64)];
    f.blocks[0].statements = vec![Statement::Call {
        dest: 0,
        function: "read".into(),
        args: vec![record(&b, vec![num(8)])],
    }];
    assert!(
        graph(&Program {
            functions: vec![f, helper]
        })
        .is_err(),
        "different nominal instance parameter"
    );
}

fn admitted_freestanding_fixture() -> rable_logic::VerifiedProgram {
    let source = "
        #[verified] #[total]
        fn selected()->i64 ensures{result==-301} {return helper(-300);}
        #[total]
        fn helper(x:i64)->i64 requires{x>=-1000 && x<=1000} ensures{result==x-1} {return x-1;}
        #[verified] #[total]
        fn unused()->i64 ensures{result==42} {return 42;}
    ";
    let ast = rable_syntax::parse(source).unwrap();
    let program = rable_mir::lower(&ast).unwrap();
    let report = rable_logic::verify(&program);
    report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings))
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn freestanding_object_symbol_table_and_hosted_harness_match_full_result() {
    const HARNESS: &str = r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    call rable_entry
    mov %rax,%rdi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#;
    let admitted = admitted_freestanding_fixture();
    let tmp = tempfile::tempdir().unwrap();
    let output = tmp.path().join("entry.o");
    emit_freestanding_object(&admitted, "selected", &output).unwrap();
    let bytes = fs::read(&output).unwrap();
    freestanding::validate(&bytes).unwrap();
    assert_eq!(&bytes[..7], b"\x7fELF\x02\x01\x01");
    assert_eq!(&bytes[16..20], &[1, 0, 62, 0]); // ET_REL + EM_X86_64

    // Inspect the actual artifact with independent binutils readers.
    let header = Command::new("readelf")
        .args(["-h", "-W"])
        .arg(&output)
        .output()
        .unwrap();
    assert!(header.status.success());
    let header = String::from_utf8_lossy(&header.stdout);
    assert!(
        header.contains("ELF64")
            && header.contains("REL (Relocatable file)")
            && header.contains("X86-64"),
        "{header}"
    );
    let exports = Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&output)
        .output()
        .unwrap();
    assert!(exports.status.success());
    let exports = String::from_utf8_lossy(&exports.stdout);
    assert_eq!(exports.lines().count(), 1, "{exports}");
    assert!(exports.ends_with(" T rable_entry\n"), "{exports}");
    let imports = Command::new("nm").arg("-u").arg(&output).output().unwrap();
    assert!(imports.status.success() && imports.stdout.is_empty());
    let all = Command::new("nm").arg(&output).output().unwrap();
    assert!(all.status.success());
    let all = String::from_utf8_lossy(&all.stdout);
    assert!(
        all.contains(" t rable_fn_1") && !all.contains("rable_fn_2") && !all.contains("_start"),
        "{all}"
    );

    // This Linux-only assembly harness is explicitly external to object
    // emission. It is not a bootable freestanding runtime.
    fs::write(tmp.path().join("host.s"), HARNESS).unwrap();
    run(Command::new("as")
        .current_dir(tmp.path())
        .args(["--64", "-o", "host.o", "host.s"]))
    .unwrap();
    run(Command::new("ld").current_dir(tmp.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "-e",
        "_start",
        "-o",
        "host",
        "host.o",
        "entry.o",
    ]))
    .unwrap();
    let host = tmp.path().join("host");
    let model = rable_semantics::model_linux_elf(&fs::read(&host).unwrap(), 100000).unwrap();
    let expected = rable_semantics::execute(admitted.program(), "selected", &[], 100000);
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-301i64) as u64);
    let status = Command::new(&host).status().unwrap();
    rable_semantics::compare_linux_exit(&expected, status.code().unwrap()).unwrap();
}

#[test]
fn freestanding_publication_is_no_clobber_and_linux_path_still_requires_main() {
    let admitted = admitted_freestanding_fixture();
    let tmp = tempfile::tempdir().unwrap();
    let output = tmp.path().join("already.o");
    fs::write(&output, b"keep me").unwrap();
    assert!(emit_freestanding_object(&admitted, "selected", &output).is_err());
    assert_eq!(fs::read(&output).unwrap(), b"keep me");

    let new = tmp.path().join("new.o");
    assert!(emit_freestanding_object(&admitted, "unknown", &new).is_err());
    assert!(!new.exists());
    assert!(emit_elf(&admitted, &new).is_err());
    assert!(!new.exists());
    emit_freestanding_object(&admitted, "unused", &new).unwrap();
    let before = fs::read(&new).unwrap();
    assert!(emit_freestanding_object(&admitted, "selected", &new).is_err());
    assert_eq!(fs::read(&new).unwrap(), before);
}

#[test]
fn freestanding_object_requires_the_explicit_closed_entry_contract() {
    let fixtures = [
        ("#[total] fn start()->i64{return 1;}", "explicit"),
        ("#[verified] fn start()->i64{return 1;}", "explicit"),
        (
            "#[verified] #[total] fn start(x:i64)->i64{return x;}",
            "parameterless",
        ),
        (
            "#[verified] #[total] fn start()->[i64;1]{return [1];}",
            "result type",
        ),
        (
            "#[verified] #[total] fn start()->i64 requires{1==1}{return 1;}",
            "literal-true",
        ),
    ];
    let tmp = tempfile::tempdir().unwrap();
    let output = tmp.path().join("entry.o");
    for (source, want) in fixtures {
        let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
        let report = rable_logic::verify(&p);
        let sealed = report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings));
        assert!(
            emit_freestanding_object(&sealed, "start", &output)
                .unwrap_err()
                .contains(want),
            "{source}"
        );
        assert!(!output.exists());
    }
}

#[test]
fn freestanding_metadata_validation_rejects_unexpected_exports_and_undefined_imports() {
    use cranelift_object::object::{
        Architecture, BinaryFormat, Endianness, SectionKind, SymbolFlags, SymbolKind, SymbolScope,
        write::{Object as Writer, Symbol, SymbolSection},
    };
    fn artifact(extra: Option<(&str, SymbolScope, bool, bool)>) -> Vec<u8> {
        let mut writer = Writer::new(BinaryFormat::Elf, Architecture::X86_64, Endianness::Little);
        let section = writer.add_section(vec![], b".text".to_vec(), SectionKind::Text);
        writer.append_section_data(section, &[0xc3], 1);
        writer.add_symbol(Symbol {
            name: b"rable_entry".to_vec(),
            value: 0,
            size: 1,
            kind: SymbolKind::Text,
            scope: SymbolScope::Dynamic,
            weak: false,
            section: SymbolSection::Section(section),
            flags: SymbolFlags::None,
        });
        if let Some((name, scope, undefined, weak)) = extra {
            writer.add_symbol(Symbol {
                name: name.as_bytes().to_vec(),
                value: 0,
                size: 1,
                kind: SymbolKind::Text,
                scope,
                weak,
                section: if undefined {
                    SymbolSection::Undefined
                } else {
                    SymbolSection::Section(section)
                },
                flags: SymbolFlags::None,
            });
        }
        writer.write().unwrap()
    }
    freestanding::validate(&artifact(None)).unwrap();
    for extra in [
        ("other", SymbolScope::Dynamic, false, false),
        ("external", SymbolScope::Dynamic, true, false),
        ("weak", SymbolScope::Dynamic, false, true),
    ] {
        assert!(
            freestanding::validate(&artifact(Some(extra))).is_err(),
            "{extra:?}"
        );
    }
    let mut wrong = artifact(None);
    wrong[16] = 2;
    assert!(freestanding::validate(&wrong).is_err());
    let mut wrong = artifact(None);
    wrong[18] = 3;
    assert!(freestanding::validate(&wrong).is_err());
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn generic_scalar_identity_instances_preserve_canonical_native_results() {
    // All three concrete instantiations are used in each module; the signed,
    // unsigned and Bool result types should never share an instance identity.
    let templates = "
        #[total] fn identity<T>(x:T)->T ensures{result==old(x)} {return x;}
        #[total] fn relay<T>(x:T)->T ensures{result==x} {return identity::<T>(x);}
    ";
    for (ret, contract, value, bits) in [
        ("i8", "result==-128", "a", (-128i64) as u64),
        ("u64", "result==18446744073709551615", "b", u64::MAX),
        ("bool", "result", "c", 1),
    ] {
        let source = format!(
            "
            {templates}
            fn main()->{ret} ensures{{{contract}}} {{
              let a:i8=relay::<i8>(-128);
              let b:u64=relay::<u64>(18446744073709551615);
              let c:bool=relay::<bool>(true);
              return {value};
            }}
        "
        );
        let p = rable_mir::lower(&rable_syntax::parse(&source).unwrap()).unwrap();
        let names = p
            .functions
            .iter()
            .filter(|f| f.name.starts_with("__rable_mono_fn_"))
            .map(|f| f.name.as_str())
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(
            names.len(),
            6,
            "identity and relay, each at three concrete types"
        );
        let report = rable_logic::verify(&p);
        let sealed = report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings));
        let tmp = tempfile::tempdir().unwrap();
        let file = tmp.path().join("main");
        emit_elf(&sealed, &file).unwrap();
        let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
        let expected = rable_semantics::execute(&p, "main", &[], 100000);
        rable_semantics::compare_model_return(&expected, &model).unwrap();
        assert_eq!(model.exit_arg, bits);
        rable_semantics::compare_linux_exit(
            &expected,
            Command::new(&file).status().unwrap().code().unwrap(),
        )
        .unwrap();
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn generic_swap_and_nested_calls_preserve_aggregate_copy() {
    let source = "
        struct Box<T> { value:T }
        struct Pair<A,B> { left:A, right:B }
        #[total] fn make<T>(x:T)->Box<T> ensures{result.value==x}
        {return new Box<T> {value:x};}
        #[total] fn swap<A,B>(p:Pair<A,B>)->Pair<B,A>
          ensures{result.left==old(p).right && result.right==old(p).left}
        {return new Pair<B,A> {right:p.left, left:p.right};}
        #[total] fn swap_again<A,B>(p:Pair<A,B>)->Pair<A,B>
          ensures{result.left==p.left && result.right==p.right}
        {return swap::<B,A>(swap::<A,B>(p));}
        fn main()->u64 ensures{result==18446744073709551615} {
          let a:Box<i8> = make::<i8>(-128);
          let b:Box<u64> = make::<u64>(18446744073709551615);
          let mut pair:Pair<i8,u64> = new Pair<i8,u64> { left:a.value, right:b.value };
          let flipped:Pair<u64,i8> = swap::<i8,u64>(pair);
          let original:Pair<i8,u64> = swap_again::<i8,u64>(pair);
          pair = new Pair<i8,u64> {left:1,right:0};
          if flipped.right==-128 && original.left==-128 && pair.right==0 {
            return flipped.left;
          }
          return 0;
        }
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&sealed, &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&file).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn generic_specialization_uses_exact_32_word_aggregate_result_abi() {
    let fields = (0..16)
        .map(|i| format!("f{i}:T"))
        .collect::<Vec<_>>()
        .join(",");
    let wide = (0..16)
        .map(|i| format!("f{i}:{i}"))
        .collect::<Vec<_>>()
        .join(",");
    let array = (0..15)
        .map(|i| {
            if i == 14 {
                u64::MAX.to_string()
            } else {
                i.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let source = format!(
        "
        struct Wide<T>{{{fields}}}
        struct Box<T>{{value:T}}
        #[total] fn last<T>(a:Wide<T>, b:[T;15])->Box<T>
          ensures{{result.value==b[14]}}
        {{return new Box<T>{{value:b[14]}};}}
        fn main()->u64 ensures{{result==18446744073709551615}} {{
            let a:Wide<u64> = new Wide<u64>{{{wide}}};
            let b:[u64;15]=[{array}];
            return last::<u64>(a,b).value;
        }}
    "
    );
    let p = rable_mir::lower(&rable_syntax::parse(&source).unwrap()).unwrap();
    let last = p
        .functions
        .iter()
        .find(|f| f.name.starts_with("__rable_mono_fn_"))
        .unwrap();
    assert_eq!(signature_words(last).unwrap(), 32);
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&sealed, &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    assert_eq!(Command::new(&file).status().unwrap().code(), Some(255));
}

#[test]
fn generic_wrong_instances_never_get_an_admitted_native_program() {
    for source in [
        "
        struct Phantom<T> { fixed:i64 }
        #[total] fn read<T>(a:Phantom<T>)->i64 {return a.fixed;}
        fn main()->i64 {let a:Phantom<i8> = new Phantom<i8>{fixed:1}; return read::<u8>(a);}
        ",
        "
        #[total] fn identity<T>(x:T)->T {return x;}
        fn main()->i64 {return identity::<i64>(true);}
        ",
        "
        #[total] fn plus<T>(x:T)->T {return x+1;}
        fn main()->i64 {let x:i64=plus::<i64>(1); let y:bool=plus::<bool>(true);return x;}
        ",
        "
        struct Box<T>{value:T}
        #[total] fn identity<T>(x:T)->T {return x;}
        fn main()->i64 {let x:Box<i64> = new Box<i64>{value:1}; return identity::<Box<u64>>(x).value;}
        ",
        "
        #[total] fn identity<T>(x:T)->T {return x;}
        fn main()->i64 {return identity::<i64,bool>(1);}
        ",
    ] {
        let ast=rable_syntax::parse(source).unwrap_or_else(|e|panic!("test expected to reach type admission: {source}: {e:?}"));
        assert!(rable_mir::lower(&ast).is_err(),"unexpected concrete instance admission: {source}");
    }

    // A concrete instance name is still part of the call signature. Forged
    // MIR with identical physical field layouts but different instantiation
    // identity cannot cross the independent native graph boundary.
    let a = record_ty("__rable_mono_7_Phantom_i8", &[("fixed", Ty::I64)]);
    let b = record_ty("__rable_mono_7_Phantom_u8", &[("fixed", Ty::I64)]);
    let mut helper = main_return(num(1));
    helper.name = "__rable_mono_fn_4_read_i8".into();
    helper.total = true;
    helper.params = vec![0];
    helper.locals = vec![Local {
        name: "a".into(),
        ty: a,
        mutable: false,
    }];
    let mut main = main_return(local(0, Ty::I64));
    main.locals = vec![decl(Ty::I64)];
    main.blocks[0].statements = vec![Statement::Call {
        dest: 0,
        function: helper.name.clone(),
        args: vec![record(&b, vec![num(8)])],
    }];
    assert!(
        graph(&Program {
            functions: vec![main, helper]
        })
        .is_err()
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn generic_private_instance_is_not_exported_by_freestanding_entry_selection() {
    let source = "
        #[verified] #[total] fn constant<T>()->T
          ensures{result==cast::<T>(-301)} {return cast::<T>(-301);}
        #[verified] #[total] fn selected()->i64 ensures{result==-301} {return constant::<i64>();}
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let private = p
        .functions
        .iter()
        .find(|f| f.name.starts_with("__rable_mono_fn_"))
        .unwrap()
        .name
        .clone();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let output = tmp.path().join("entry.o");
    assert!(
        emit_freestanding_object(&sealed, &private, &output).is_err(),
        "generated instance is not an external entry"
    );
    assert!(!output.exists());
    emit_freestanding_object(&sealed, "selected", &output).unwrap();
    freestanding::validate(&fs::read(&output).unwrap()).unwrap();
    let exports = Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&output)
        .output()
        .unwrap();
    assert!(exports.status.success());
    let exports = String::from_utf8_lossy(&exports.stdout);
    assert_eq!(exports.lines().count(), 1, "{exports}");
    assert!(exports.ends_with(" T rable_entry\n"));
    let imports = Command::new("nm").arg("-u").arg(&output).output().unwrap();
    assert!(imports.status.success() && imports.stdout.is_empty());

    // A separately assembled hosted harness compares the scalar returned
    // by the freestanding object; this is not part of object emission.
    const HOST: &str = r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    call rable_entry
    mov %rax,%rdi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#;
    fs::write(tmp.path().join("host.s"), HOST).unwrap();
    run(Command::new("as")
        .current_dir(tmp.path())
        .args(["--64", "-o", "host.o", "host.s"]))
    .unwrap();
    run(Command::new("ld").current_dir(tmp.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "-e",
        "_start",
        "-o",
        "host",
        "host.o",
        "entry.o",
    ]))
    .unwrap();
    let host = tmp.path().join("host");
    let model = rable_semantics::model_linux_elf(&fs::read(&host).unwrap(), 100000).unwrap();
    let expected = rable_semantics::execute(&p, "selected", &[], 100000);
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-301i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&host).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

fn slice_index(base: Expr, start: Expr, len: Expr, index: Expr, ty: Ty) -> Expr {
    expr(
        ty,
        ExprKind::SliceIndex {
            base: Box::new(base),
            start: Box::new(start),
            len: Box::new(len),
            index: Box::new(index),
        },
    )
}

#[test]
fn logical_slice_index_shape_checked_and_forged_runtime_execution_rejected() {
    let a = Ty::Array(Box::new(Ty::I64), 3);
    let at = slice_index(
        local(0, a.clone()),
        integer(&Ty::U64, 1),
        integer(&Ty::U64, 2),
        integer(&Ty::U64, 0),
        Ty::I64,
    );
    let mut f = main_return(at.clone());
    f.locals = vec![decl(a.clone())];
    f.blocks[0].statements = vec![
        assign(
            0,
            expr(a.clone(), ExprKind::Array(vec![num(8), num(9), num(10)])),
        ),
        chk(7, CheckKind::Assertion, pred(true)),
    ];
    // Even an admitted surrounding proof cannot authorize an executable
    // use of the logical-only partial accessor.
    assert!(
        object(&f, |_| true)
            .unwrap_err()
            .contains("specification-only")
    );
    let mut logical = f.clone();
    logical.blocks[0].terminator = Terminator::Return(num(9));
    logical.ensures.push(bin(BinOp::Eq, at, num(9), Ty::Bool));
    assert!(
        graph(&Program {
            functions: vec![logical]
        })
        .is_ok(),
        "well-shaped logical accessor"
    );

    for bad in [
        slice_index(
            num(0),
            integer(&Ty::U64, 1),
            integer(&Ty::U64, 2),
            integer(&Ty::U64, 0),
            Ty::I64,
        ),
        slice_index(
            local(0, a.clone()),
            num(1),
            integer(&Ty::U64, 2),
            integer(&Ty::U64, 0),
            Ty::I64,
        ),
        slice_index(
            local(0, a.clone()),
            integer(&Ty::U64, 1),
            num(2),
            integer(&Ty::U64, 0),
            Ty::I64,
        ),
        slice_index(
            local(0, a.clone()),
            integer(&Ty::U64, 1),
            integer(&Ty::U64, 2),
            integer(&Ty::U8, 0),
            Ty::I64,
        ),
        slice_index(
            local(0, a.clone()),
            integer(&Ty::U64, 1),
            integer(&Ty::U64, 2),
            integer(&Ty::U64, 0),
            Ty::Bool,
        ),
    ] {
        f.blocks[0].terminator = Terminator::Return(num(9));
        f.blocks[0].invariants = vec![bad];
        assert!(
            graph(&Program {
                functions: vec![f.clone()]
            })
            .err()
            .unwrap()
            .contains("slice index layout")
        );
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn slice_relative_proof_cannot_erase_an_unrelated_backing_bounds_guard() {
    let a = Ty::Array(Box::new(Ty::I64), 4);
    let i = local(1, Ty::U64);
    let physical = local(2, Ty::U64);
    let bound = |idx: Expr, n: i128| {
        bin(
            BinOp::And,
            bin(BinOp::Ge, idx.clone(), integer(&Ty::U64, 0), Ty::Bool),
            bin(BinOp::Lt, idx, integer(&Ty::U64, n), Ty::Bool),
            Ty::Bool,
        )
    };
    let mut f = main_return(expr(
        Ty::I64,
        ExprKind::Index(Box::new(local(0, a.clone())), Box::new(physical.clone())),
    ));
    f.locals = vec![decl(a.clone()), decl(Ty::U64), decl(Ty::U64)];
    f.blocks[0].statements = vec![
        assign(
            0,
            expr(a, ExprKind::Array(vec![num(11), num(22), num(33), num(44)])),
        ),
        assign(1, integer(&Ty::U64, 1)),
        assign(2, integer(&Ty::U64, 2)),
        chk(10, CheckKind::Bounds, bound(i, 2)),
    ];
    assert!(
        ir(&f, |id| id == 10).unwrap().contains("trapz"),
        "slice i<len is not backing start+i<n"
    );
    assert!(
        ir(&f, |_| false).is_err(),
        "an explicit but unadmitted relative bound still blocks compilation"
    );
    // A forged direct MIR without the physical check retains its fallback
    // machine guard and traps for a separately invalid physical index.
    f.blocks[0].statements[2] = assign(2, integer(&Ty::U64, 4));
    assert!(run_main(&f, |id| id == 10).status.code().is_none());
    f.blocks[0].statements[2] = assign(2, integer(&Ty::U64, 2));
    f.blocks[0]
        .statements
        .push(chk(11, CheckKind::Bounds, bound(physical, 4)));
    assert!(
        ir(&f, |id| id == 10).is_err(),
        "missing explicit backing proof"
    );
    assert!(!ir(&f, |id| id == 10 || id == 11).unwrap().contains("trapz"));
    assert_eq!(run_main(&f, |_| true).status.code(), Some(33));
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn lexical_slice_owner_snapshot_reads_writes_and_bounds_match_full_native_model() {
    for source in [
        "
        fn main()->i64 ensures{result==-301} {
          let data:[i64;4]=[11,-301,33,44];
          let mut start:u64=1;
          let view: &[i64]=&data[start..3];
          start=0;
          let other:&[i64]=&data[2..4];
          if view.len()==2 && other[0]==33 && data[0]==11 {return view[0];}
          return 0;
        }
        ",
        "
        fn main()->i64 ensures{result==-301} {
          let mut data:[i64;4]=[11,22,33,44];
          let snapshot:[i64;4]=data;
          if true {
            let view:&mut [i64]=&mut data[1..3];
            view[1]=-301;
            if view[0]!=22 {return 0;}
          }
          if snapshot[2]==33 && data[0]==11 && data[3]==44 {return data[2];}
          return 0;
        }
        ",
        "
        #[total]
        fn main()->i64 ensures{result==-301} {
          let data:[i64;4]=[11,-301,33,44];
          let view:&[i64]=&data[1..3];
          let mut i:u64=0;
          while i<view.len()
            invariant{i<=view.len()}
            invariant{view[0]==-301}
            decreases{view.len()-i}
          {let v:i64=view[i];i=i+1;}
          return view[0];
        }
        ",
        "
        fn main()->u64 ensures{result==0} {
          let data:[i64;3]=[1,2,3];
          let empty:&[i64]=&data[3..3];
          return empty.len();
        }
        ",
    ] {
        let p = rable_mir::lower(
            &rable_syntax::parse(source).unwrap_or_else(|e| panic!("{source}: {e:?}")),
        )
        .unwrap_or_else(|e| panic!("{source}: {e:?}"));
        assert!(
            p.functions
                .iter()
                .flat_map(|f| &f.locals)
                .all(|l| !matches!(l.ty, Ty::Ref { .. })),
            "lexical slice must not allocate runtime reference slots"
        );
        let report = rable_logic::verify(&p);
        let sealed = report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings));
        let tmp = tempfile::tempdir().unwrap();
        let file = tmp.path().join("main");
        emit_elf(&sealed, &file).unwrap();
        let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
        let expected = rable_semantics::execute(&p, "main", &[], 100000);
        rable_semantics::compare_model_return(&expected, &model)
            .unwrap_or_else(|e| panic!("{source}: {e}"));
        let want = if source.contains("->u64") {
            0
        } else {
            (-301i64) as u64
        };
        assert_eq!(model.exit_arg, want);
        rable_semantics::compare_linux_exit(
            &expected,
            Command::new(&file).status().unwrap().code().unwrap(),
        )
        .unwrap();
    }
}

#[test]
fn index_within_backing_array_but_outside_slice_never_admits_native_code() {
    let sources = [
        "
        #[total]
        fn bad(data:[i64;4], i:u64)->i64 requires{i==2} {
          let s:&[i64]=&data[1..3];
          return s[i];
        }
        ",
        "
        #[total]
        fn bad(i:u64)->i64 requires{i==2} {
          let mut data:[i64;4]=[1,2,3,4];
          if true {let s:&mut [i64]=&mut data[1..3];s[i]=42;}
          return data[3];
        }
        ",
    ];
    for source in sources {
        let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
        let report = rable_logic::verify(&p);
        assert!(
            report.verified.is_none(),
            "out-of-slice access must not admit a VerifiedProgram"
        );
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.verdict == rable_logic::Verdict::Refuted),
            "expected concrete out-of-slice witness: {:?}",
            report.findings
        );
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn lexical_slice_freestanding_entry_is_closed_computation_not_pointer_abi() {
    let source = "
        #[verified] #[total]
        fn selected()->i64 ensures{result==-301} {
          let mut data:[i64;4]=[11,22,33,44];
          if true { let s:&mut [i64]=&mut data[1..3];s[1]=-301; }
          return data[2];
        }
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let output = tmp.path().join("entry.o");
    emit_freestanding_object(&sealed, "selected", &output).unwrap();
    freestanding::validate(&fs::read(&output).unwrap()).unwrap();
    let exports = Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&output)
        .output()
        .unwrap();
    assert!(exports.status.success());
    assert_eq!(String::from_utf8_lossy(&exports.stdout).lines().count(), 1);
    let imports = Command::new("nm").arg("-u").arg(&output).output().unwrap();
    assert!(imports.status.success() && imports.stdout.is_empty());

    const HOST: &str = r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    call rable_entry
    mov %rax,%rdi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#;
    fs::write(tmp.path().join("host.s"), HOST).unwrap();
    run(Command::new("as")
        .current_dir(tmp.path())
        .args(["--64", "-o", "host.o", "host.s"]))
    .unwrap();
    run(Command::new("ld").current_dir(tmp.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "-e",
        "_start",
        "-o",
        "host",
        "host.o",
        "entry.o",
    ]))
    .unwrap();
    let host = tmp.path().join("host");
    let model = rable_semantics::model_linux_elf(&fs::read(&host).unwrap(), 100000).unwrap();
    let expected = rable_semantics::execute(&p, "selected", &[], 100000);
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-301i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&host).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

fn shared_array_ty(element: Ty, len: usize) -> Ty {
    Ty::Ref {
        mutable: false,
        inner: Box::new(Ty::Array(Box::new(element), len)),
    }
}
fn shared_borrow(ty: &Ty, owner: usize) -> Expr {
    expr(
        ty.clone(),
        ExprKind::Borrow {
            mutable: false,
            local: owner,
        },
    )
}
fn shared_deref(reference: Expr) -> Expr {
    let (element, len) = reference.ty.shared_array().unwrap();
    expr(
        Ty::Array(Box::new(element.clone()), len),
        ExprKind::Deref(Box::new(reference)),
    )
}

fn direct_shared_program(index: i128) -> Program {
    let reference = shared_array_ty(Ty::I16, 20);
    let array = Ty::Array(Box::new(Ty::I16), 20);
    let mut helper = main_return(expr(
        Ty::I16,
        ExprKind::Index(
            Box::new(shared_deref(local(0, reference.clone()))),
            Box::new(integer(&Ty::U64, index)),
        ),
    ));
    helper.name = "read".into();
    helper.total = true;
    helper.params = vec![0];
    helper.locals = vec![Local {
        name: "r".into(),
        ty: reference.clone(),
        mutable: false,
    }];
    let mut main = main_return(local(1, Ty::I16));
    main.locals = vec![decl(array.clone()), decl(Ty::I16)];
    main.blocks[0].statements = vec![
        assign(
            0,
            expr(
                array,
                ExprKind::Array(
                    (0..20)
                        .map(|i| integer(&Ty::I16, if i == 19 { -301 } else { i }))
                        .collect(),
                ),
            ),
        ),
        Statement::Call {
            dest: 1,
            function: "read".into(),
            args: vec![shared_borrow(&reference, 0)],
        },
    ];
    Program {
        functions: vec![main, helper],
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_shared_reference_native_load_is_one_word_and_preserves_full_bits() {
    let p = direct_shared_program(19);
    assert_eq!(
        signature_words(&p.functions[1]).unwrap(),
        1,
        "20 owned cells still cross shared ABI as one pointer"
    );
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    assert_eq!(model.exit_arg, (-301i64) as u64);
    assert_eq!(
        Command::new(&file).status().unwrap().code(),
        Some((-301i64) as u8 as i32)
    );

    let p = direct_shared_program(20);
    let file = tmp.path().join("bad");
    link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
    assert!(
        Command::new(&file).status().unwrap().code().is_none(),
        "unchecked malformed index still traps at runtime"
    );
}

#[test]
fn shared_reference_cell_load_retains_backing_guard_unless_exact_proof() {
    let mut f = direct_shared_program(19).functions.pop().unwrap();
    fn helper_ir(f: &Function, proved: impl Fn(u32) -> bool) -> String {
        let mut func = ir::Function::new();
        func.signature
            .params
            .push(ir::AbiParam::new(ir::types::I64));
        func.signature
            .returns
            .push(ir::AbiParam::new(ir::types::I64));
        let mut ctx = FunctionBuilderContext::new();
        lower::function(
            FunctionBuilder::new(&mut func, &mut ctx),
            f,
            proved,
            &std::collections::BTreeMap::new(),
        )
        .unwrap();
        func.display().to_string()
    }
    let text = helper_ir(&f, |_| false);
    assert_eq!(text.matches("load.i64").count(), 1, "{text}");
    assert!(text.contains("trapz"), "{text}");
    let i = integer(&Ty::U64, 19);
    let bound = |n| {
        bin(
            BinOp::And,
            bin(BinOp::Ge, i.clone(), integer(&Ty::U64, 0), Ty::Bool),
            bin(BinOp::Lt, i.clone(), integer(&Ty::U64, n), Ty::Bool),
            Ty::Bool,
        )
    };
    f.blocks[0].statements = vec![chk(7, CheckKind::Bounds, bound(20))];
    let text = helper_ir(&f, |id| id == 7);
    assert_eq!(text.matches("load.i64").count(), 1, "{text}");
    assert!(!text.contains("trapz"), "{text}");
    f.blocks[0].statements = vec![chk(7, CheckKind::Bounds, bound(21))];
    assert!(helper_ir(&f, |id| id == 7).contains("trapz"));
    let mut p = direct_shared_program(19);
    p.functions[1].blocks[0].statements = vec![chk(7, CheckKind::Bounds, bound(20))];
    assert!(
        object_program(&p, |_, _| false).is_err(),
        "an explicit but unadmitted backing check is never ignored"
    );
}

#[test]
fn direct_malformed_shared_reference_cannot_escape_or_cross_wrong_owner_shape() {
    let p = direct_shared_program(19);
    assert!(graph(&p).is_ok());
    let reference = p.functions[1].locals[0].ty.clone();
    for invalid in [
        shared_array_ty(Ty::I16, 257),
        Ty::Ref {
            mutable: true,
            inner: Box::new(Ty::I16),
        },
    ] {
        assert!(argument_words(&invalid).is_err());
    }
    assert!(aggregate_result_words(&reference).is_err());
    let reference = reference.clone();
    let mut bad = p.clone();
    bad.functions[0].locals.push(decl(reference.clone()));
    assert!(graph(&bad).is_err(), "ordinary ref local");
    let mut bad = p.clone();
    bad.functions[0]
        .locals
        .push(decl(Ty::Array(Box::new(reference.clone()), 1)));
    assert!(graph(&bad).is_err(), "nested reference array");

    let mut bad = p.clone();
    bad.functions[1].locals[0].mutable = true;
    assert!(graph(&bad).is_err(), "mutable ref parameter binding");
    let mut bad = p.clone();
    bad.functions[1].total = false;
    assert!(graph(&bad).is_err(), "nontotal reference callee");
    let mut bad = p.clone();
    if let Statement::Call { args, .. } = &mut bad.functions[0].blocks[0].statements[1] {
        args[0] = expr(
            reference.clone(),
            ExprKind::Borrow {
                mutable: true,
                local: 0,
            },
        );
    }
    assert!(
        graph(&bad).is_err(),
        "mutable borrow cannot cross shared ABI"
    );
    let mut bad = p.clone();
    if let Statement::Call { args, .. } = &mut bad.functions[0].blocks[0].statements[1] {
        args[0] = shared_borrow(&reference, 1);
    }
    assert!(graph(&bad).is_err(), "borrowed scalar not owned array");
    let mut bad = p.clone();
    bad.functions[0].blocks[0].statements.remove(0);
    assert!(
        object_program(&bad, |_, _| false).is_err(),
        "uninitialized owner"
    );
    let mut bad = p.clone();
    bad.functions[1].blocks[0]
        .statements
        .push(Statement::Assign {
            place: Place::Index {
                local: 0,
                index: integer(&Ty::U64, 0),
            },
            value: integer(&Ty::I16, 1),
        });
    assert!(
        graph(&bad).is_err(),
        "cannot store into reference parameter"
    );
    let mut bad = p.clone();
    bad.functions[1].ret = reference.clone();
    bad.functions[1].blocks[0].terminator = Terminator::Return(local(0, reference.clone()));
    assert!(graph(&bad).is_err(), "cannot return reference");
    let mut bad = p.clone();
    bad.functions[1].blocks[0].terminator =
        Terminator::Return(cast(&Ty::I16, local(0, reference.clone())));
    assert!(graph(&bad).is_err(), "cannot cast/expose reference address");
    let mut bad = p.clone();
    bad.functions[1].blocks[0].terminator = Terminator::Return(expr(
        Ty::I16,
        ExprKind::Index(
            Box::new(shared_deref(expr(reference, ExprKind::Old(0)))),
            Box::new(integer(&Ty::U64, 0)),
        ),
    ));
    assert!(
        graph(&bad).is_err(),
        "spec-only old reference cannot execute"
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_shared_array_calls_forward_alias_and_copy_without_pointer_escape() {
    let data = (0..20)
        .map(|i| {
            if i == 19 {
                "-301".into()
            } else {
                i.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let large = format!(
        "
        #[total] fn read(r:&[i16;20],i:u64)->i16 requires{{i<20}} ensures{{result==(*r)[i]}}
        {{return (*r)[i];}}
        #[total] fn relay(r:&[i16;20],i:u64)->i16 requires{{i<20}} ensures{{result==(*r)[i]}}
        {{return read(r,i);}}
        fn main()->i16 ensures{{result==-301}} {{
            let data:[i16;20]=[{data}]; let shared=&data;
            return relay(shared,19);
        }}
    "
    );
    let high = (0..20)
        .map(|i| {
            if i == 19 {
                u64::MAX.to_string()
            } else {
                i.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let alias = format!(
        "
        #[total] fn pair(a:&[u64;20], b:&[u64;20])->[u64;2]
          ensures{{result[0]==(*a)[19] && result[1]==(*b)[0]}}
        {{return [(*a)[19],(*b)[0]];}}
        fn main()->u64 ensures{{result==18446744073709551615}} {{
            let data:[u64;20]=[{high}]; let shared=&data;
            let out:[u64;2]=pair(shared,&data); return out[0];
        }}
    "
    );
    let copy = "
        #[total] fn copy(r:&[i16;3])->[i16;3]
          ensures{result[0]==old(*r)[0] && result[1]==old(*r)[1] && result[2]==old(*r)[2]}
        {let a:[i16;3]=*r; return a;}
        fn main()->i16 ensures{result==-301} {
            let data:[i16;3]=[-301,2,3];
            let out:[i16;3]=copy(&data);
            return out[0];
        }
    "
    .to_owned();
    let empty = "
        #[total] fn length(r:&[i64;0])->u64 ensures{result==0} {return (*r).len();}
        fn main()->u64 ensures{result==0} {let data:[i64;0]=[]; return length(&data);}
    "
    .to_owned();
    for (source, want) in [
        (large, (-301i64) as u64),
        (alias, u64::MAX),
        (copy, (-301i64) as u64),
        (empty, 0),
    ] {
        let ast = rable_syntax::parse(&source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let p = rable_mir::lower(&ast).unwrap_or_else(|e| panic!("{source}: {e:?}"));
        let report = rable_logic::verify(&p);
        let sealed = report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings));
        let tmp = tempfile::tempdir().unwrap();
        let file = tmp.path().join("main");
        emit_elf(&sealed, &file).unwrap();
        let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
        let expected = rable_semantics::execute(&p, "main", &[], 100000);
        rable_semantics::compare_model_return(&expected, &model)
            .unwrap_or_else(|e| panic!("{source}: {e}"));
        assert_eq!(model.exit_arg, want);
        rable_semantics::compare_linux_exit(
            &expected,
            Command::new(&file).status().unwrap().code().unwrap(),
        )
        .unwrap();
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn shared_reference_freestanding_entry_remains_closed_and_internal() {
    let source = "
        #[total] fn read(a:&[i64;3])->i64 ensures{result==(*a)[1]} {return (*a)[1];}
        #[verified] #[total] fn selected()->i64 ensures{result==-301}
        {let a:[i64;3]=[1,-301,3];return read(&a);}
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let output = tmp.path().join("entry.o");
    emit_freestanding_object(&sealed, "selected", &output).unwrap();
    freestanding::validate(&fs::read(&output).unwrap()).unwrap();
    let exports = Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&output)
        .output()
        .unwrap();
    assert!(exports.status.success());
    assert_eq!(String::from_utf8_lossy(&exports.stdout).lines().count(), 1);
    let imports = Command::new("nm").arg("-u").arg(&output).output().unwrap();
    assert!(imports.status.success() && imports.stdout.is_empty());

    const HOST: &str = r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    call rable_entry
    mov %rax,%rdi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#;
    fs::write(tmp.path().join("host.s"), HOST).unwrap();
    run(Command::new("as")
        .current_dir(tmp.path())
        .args(["--64", "-o", "host.o", "host.s"]))
    .unwrap();
    run(Command::new("ld").current_dir(tmp.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "-e",
        "_start",
        "-o",
        "host",
        "host.o",
        "entry.o",
    ]))
    .unwrap();
    let host = tmp.path().join("host");
    let model = rable_semantics::model_linux_elf(&fs::read(&host).unwrap(), 100000).unwrap();
    let expected = rable_semantics::execute(&p, "selected", &[], 100000);
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-301i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&host).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

#[test]
fn shared_reference_out_of_bounds_is_refuted_and_never_admitted() {
    let source = "
        #[total] fn bad(a:&[i64;3],i:u64)->i64 requires{i==3} {return (*a)[i];}
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    assert!(report.verified.is_none());
    assert!(
        report
            .findings
            .iter()
            .any(|f| f.verdict == rable_logic::Verdict::Refuted),
        "{:?}",
        report.findings
    );
}

fn exclusive_array_ty(element: Ty, len: usize) -> Ty {
    Ty::Ref {
        mutable: true,
        inner: Box::new(Ty::Array(Box::new(element), len)),
    }
}
fn exclusive_borrow(ty: &Ty, owner: usize) -> Expr {
    expr(
        ty.clone(),
        ExprKind::Borrow {
            mutable: true,
            local: owner,
        },
    )
}
fn direct_exclusive_program(index: i128) -> Program {
    let mut p = direct_shared_program(19);
    let reference = exclusive_array_ty(Ty::I16, 20);
    p.functions[1].locals[0].ty = reference.clone();
    p.functions[1].blocks[0].statements = vec![Statement::Assign {
        place: Place::DerefIndex {
            local: 0,
            index: integer(&Ty::U64, index),
        },
        value: integer(&Ty::I16, -1001),
    }];
    p.functions[1].blocks[0].terminator = Terminator::Return(integer(&Ty::I16, -7));
    if let Statement::Call { args, .. } = &mut p.functions[0].blocks[0].statements[1] {
        args[0] = exclusive_borrow(&reference, 0);
    }
    p.functions[0].blocks[0].terminator = Terminator::Return(expr(
        Ty::I16,
        ExprKind::Index(
            Box::new(local(0, Ty::Array(Box::new(Ty::I16), 20))),
            Box::new(integer(&Ty::U64, 19)),
        ),
    ));
    p
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_exclusive_store_updates_actual_owner_and_checks_physical_bounds() {
    let p = direct_exclusive_program(19);
    assert_eq!(signature_words(&p.functions[1]).unwrap(), 1);
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    assert_eq!(model.exit_arg, (-1001i64) as u64);
    assert_eq!(
        Command::new(&file).status().unwrap().code(),
        Some((-1001i64) as u8 as i32)
    );

    let p = direct_exclusive_program(20);
    let file = tmp.path().join("bad");
    link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
    assert!(Command::new(&file).status().unwrap().code().is_none());
}

#[test]
fn exclusive_store_requires_exact_bound_and_clears_check_after_write() {
    let mut f = direct_exclusive_program(19).functions.pop().unwrap();
    let index = integer(&Ty::U64, 19);
    let bound = |n| {
        bin(
            BinOp::And,
            bin(BinOp::Ge, index.clone(), integer(&Ty::U64, 0), Ty::Bool),
            bin(BinOp::Lt, index.clone(), integer(&Ty::U64, n), Ty::Bool),
            Ty::Bool,
        )
    };
    let store = f.blocks[0].statements[0].clone();
    let lower = |f: &Function, proved: bool| -> Result<String, String> {
        let mut func = ir::Function::new();
        func.signature
            .params
            .push(ir::AbiParam::new(ir::types::I64));
        func.signature
            .returns
            .push(ir::AbiParam::new(ir::types::I64));
        let mut ctx = FunctionBuilderContext::new();
        lower::function(
            FunctionBuilder::new(&mut func, &mut ctx),
            f,
            |id| proved && id == 7,
            &std::collections::BTreeMap::new(),
        )?;
        Ok(func.display().to_string())
    };
    assert!(lower(&f, false).unwrap().contains("trapz"));
    f.blocks[0].statements = vec![chk(7, CheckKind::Bounds, bound(20)), store.clone()];
    assert!(lower(&f, false).is_err());
    let text = lower(&f, true).unwrap();
    assert!(text.contains("store") && !text.contains("trapz"), "{text}");
    f.blocks[0].statements.push(store.clone());
    let text = lower(&f, true).unwrap();
    assert_eq!(text.matches("trapz").count(), 1, "{text}");
    f.blocks[0].statements = vec![chk(7, CheckKind::Bounds, bound(21)), store];
    assert!(lower(&f, true).unwrap().contains("trapz"));
}

#[test]
fn exclusive_native_graph_rejects_wrong_mode_owner_and_alias_in_dead_calls() {
    let p = direct_exclusive_program(19);
    assert!(graph(&p).is_ok());
    let reference = p.functions[1].locals[0].ty.clone();
    let shared = shared_array_ty(Ty::I16, 20);
    let mut bad = p.clone();
    bad.functions[0].locals[0].mutable = false;
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    bad.functions[1].locals[0].ty = shared.clone();
    if let Statement::Call { args, .. } = &mut bad.functions[0].blocks[0].statements[1] {
        args[0] = shared_borrow(&shared, 0);
    }
    assert!(graph(&bad).is_err(), "shared-reference store");
    let mut bad = p.clone();
    let mut extra = bad.functions[1].locals[0].clone();
    extra.name = "other".into();
    bad.functions[1].locals.push(extra);
    bad.functions[1].params.push(1);
    let mut dead = bad.functions[0].blocks[0].clone();
    if let Statement::Call { args, .. } = &mut dead.statements[1] {
        args.push(exclusive_borrow(&reference, 0));
    }
    // Both calls must have valid arity to isolate the alias error to dead MIR.
    bad.functions[0]
        .locals
        .push(decl(Ty::Array(Box::new(Ty::I16), 20)));
    if let Statement::Call { args, .. } = &mut bad.functions[0].blocks[0].statements[1] {
        args.push(exclusive_borrow(&reference, 2));
    }
    bad.functions[0].blocks.push(dead);
    let err = graph(&bad).err().unwrap();
    assert!(err.contains("aliased exclusive"), "{err}");
    // Same origin forwarded twice is rejected independently.
    let f = &p.functions[1];
    let forwarded = local(0, reference.clone());
    assert!(shared_ref::validate_aliases(f, &[forwarded.clone(), forwarded]).is_err());
    let f = &p.functions[0];
    assert!(
        shared_ref::validate_aliases(
            f,
            &[shared_borrow(&shared, 0), exclusive_borrow(&reference, 0)]
        )
        .is_err()
    );
    assert!(
        shared_ref::validate_aliases(f, &[shared_borrow(&shared, 0), shared_borrow(&shared, 0)])
            .is_ok()
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_exclusive_reference_calls_preserve_old_copies_and_update_disjoint_owners() {
    // The old values are copied before mutation, including the value result
    // of an internal call carried in the separate hidden result buffer.
    let source = "
        #[total] fn update(r:&mut [i16;2])->[i16;2]
          ensures{result[0]==old(*r)[0] && result[1]==old(*r)[1]
               && (*r)[0]==-1001 && (*r)[1]==old(*r)[1]}
        {let copy:[i16;2]=*r; (*r)[0]=-1001; return copy;}
        #[total] fn relay(a:&mut [i16;2], b:&mut [i16;2])->[i16;2]
          ensures{result[0]==old(*a)[0] && result[1]==old(*a)[1]
               && (*a)[0]==-1001 && (*a)[1]==old(*a)[1]
               && (*b)[0]==-302 && (*b)[1]==old(*b)[1]}
        {let copy:[i16;2]=update(a); (*b)[0]=-302; return copy;}
        fn main()->i64 ensures{result==-997} {
          let mut a:[i16;2]=[303,4]; let mut b:[i16;2]=[5,6];
          let original:[i16;2]=relay(&mut a,&mut b);
          return cast::<i64>(a[0])+cast::<i64>(b[0])+cast::<i64>(original[0])+cast::<i64>(original[1])-1;
        }
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&sealed, &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-997i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&file).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn exclusive_freestanding_entry_updates_private_stack_array() {
    let source = "
      #[total] fn set(r:&mut [i64;2])->i64
        ensures{(*r)[1]==-1001 && result==old(*r)[1]}
      {let before:i64=(*r)[1]; (*r)[1]=-1001; return before;}
      #[verified] #[total] fn selected()->i64 ensures{result==-1001} {
        let mut a:[i64;2]=[1,2]; let before:i64=set(&mut a);
        return a[1];
      }
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let output = tmp.path().join("entry.o");
    emit_freestanding_object(&sealed, "selected", &output).unwrap();
    freestanding::validate(&fs::read(&output).unwrap()).unwrap();
    let exports = Command::new("nm")
        .args(["-g", "--defined-only"])
        .arg(&output)
        .output()
        .unwrap();
    assert!(exports.status.success());
    assert_eq!(String::from_utf8_lossy(&exports.stdout).lines().count(), 1);
    let imports = Command::new("nm").arg("-u").arg(&output).output().unwrap();
    assert!(imports.status.success() && imports.stdout.is_empty());
    const HOST: &str = r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    call rable_entry
    mov %rax,%rdi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#;
    fs::write(tmp.path().join("host.s"), HOST).unwrap();
    run(Command::new("as")
        .current_dir(tmp.path())
        .args(["--64", "-o", "host.o", "host.s"]))
    .unwrap();
    run(Command::new("ld").current_dir(tmp.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "-e",
        "_start",
        "-o",
        "host",
        "host.o",
        "entry.o",
    ]))
    .unwrap();
    let host = tmp.path().join("host");
    let model = rable_semantics::model_linux_elf(&fs::read(&host).unwrap(), 100000).unwrap();
    let expected = rable_semantics::execute(&p, "selected", &[], 100000);
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-1001i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&host).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

#[test]
fn exclusive_source_refutes_wrong_effect_and_out_of_bound_store() {
    let sources = [
        "#[total] fn set(r:&mut [i64;1])->i64 ensures{(*r)[0]==old(*r)[0]} {(*r)[0]=42;return 0;}",
        "#[total] fn set(r:&mut [i64;1],i:u64)->i64 requires{i==1} {(*r)[i]=42;return 0;}",
    ];
    for source in sources {
        let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
        let report = rable_logic::verify(&p);
        assert!(report.verified.is_none());
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.verdict == rable_logic::Verdict::Refuted),
            "{:?}",
            report.findings
        );
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_unit_procedure_updates_owner_without_hidden_buffer() {
    let mut p = direct_exclusive_program(19);
    p.functions[1].ret = Ty::Unit;
    p.functions[1].blocks[0].terminator = Terminator::Return(expr(Ty::Unit, ExprKind::Unit));
    p.functions[0].locals[1].ty = Ty::Unit;
    assert_eq!(signature_words(&p.functions[1]).unwrap(), 1);
    assert_eq!(aggregate_result_words(&Ty::Unit).unwrap(), None);
    assert!(argument_words(&Ty::Unit).is_err());
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    assert_eq!(model.exit_arg, (-1001i64) as u64);
    assert_eq!(
        Command::new(&file).status().unwrap().code(),
        Some((-1001i64) as u8 as i32)
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_unit_procedures_execute_and_export_with_exclusive_effects() {
    let source = "
      #[total] fn set(r:&mut [i64;2]) ensures{(*r)[0]==-1001}
        {(*r)[0]=-1001;}
      #[total] fn relay(r:&mut [i64;2]) ensures{(*r)[0]==-1001}
        {set(r); return;}
      #[verified] #[total] fn selected()->i64 ensures{result==-1001} {
        let mut a:[i64;2]=[1,2]; relay(&mut a); return a[0];
      }
      fn main()->i64 ensures{result==-1001} {
        return selected();
      }
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&sealed, &file).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-1001i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&file).status().unwrap().code().unwrap(),
    )
    .unwrap();
    // Entry selection prohibits calls targeting the selected wrapper; omit the
    // unrelated Linux main from this separately verified freestanding module.
    let mut p = p.clone();
    p.functions.retain(|f| f.name != "main");
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let out = tmp.path().join("entry.o");
    emit_freestanding_object(&sealed, "selected", &out).unwrap();
    freestanding::validate(&fs::read(&out).unwrap()).unwrap();
    const HOST: &str = r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    call rable_entry
    mov %rax,%rdi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#;
    fs::write(tmp.path().join("host.s"), HOST).unwrap();
    run(Command::new("as")
        .current_dir(tmp.path())
        .args(["--64", "-o", "host.o", "host.s"]))
    .unwrap();
    run(Command::new("ld").current_dir(tmp.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "-e",
        "_start",
        "-o",
        "host",
        "host.o",
        "entry.o",
    ]))
    .unwrap();
    let host = tmp.path().join("host");
    let expected = rable_semantics::execute(&p, "selected", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(&host).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-1001i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&host).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

fn slice_ty(element: Ty) -> Ty {
    Ty::Ref {
        mutable: false,
        inner: Box::new(Ty::Slice(Box::new(element))),
    }
}
fn borrow_slice(ty: &Ty, owner: usize, start: i128, len: i128) -> Expr {
    expr(
        ty.clone(),
        ExprKind::BorrowSlice {
            local: owner,
            start: Box::new(integer(&Ty::U64, start)),
            len: Box::new(integer(&Ty::U64, len)),
        },
    )
}
fn deref_slice(reference: Expr) -> Expr {
    let element = reference.ty.borrowed_slice().unwrap().0.clone();
    expr(
        Ty::Slice(Box::new(element)),
        ExprKind::Deref(Box::new(reference)),
    )
}

fn direct_slice_program(start: i128, len: i128, index: Option<i128>) -> Program {
    let reference = slice_ty(Ty::I16);
    let array = Ty::Array(Box::new(Ty::I16), 80);
    let view = deref_slice(local(0, reference.clone()));
    let result = if let Some(i) = index {
        expr(
            Ty::I16,
            ExprKind::Index(Box::new(view), Box::new(integer(&Ty::U64, i))),
        )
    } else {
        expr(Ty::U64, ExprKind::Len(Box::new(view)))
    };
    let ret = result.ty.clone();
    let mut helper = main_return(result);
    helper.name = "read".into();
    helper.total = true;
    helper.params = vec![0];
    helper.locals = vec![Local {
        name: "s".into(),
        ty: reference.clone(),
        mutable: false,
    }];
    let mut relay = helper.clone();
    relay.name = "relay".into();
    relay.locals.push(decl(ret.clone()));
    relay.blocks[0].statements = vec![Statement::Call {
        dest: 1,
        function: "read".into(),
        args: vec![local(0, reference.clone())],
    }];
    relay.blocks[0].terminator = Terminator::Return(local(1, ret.clone()));
    let mut main = main_return(local(1, ret.clone()));
    main.locals = vec![decl(array.clone()), decl(ret)];
    main.blocks[0].statements = vec![
        assign(
            0,
            expr(
                array,
                ExprKind::Array(
                    (0..80)
                        .map(|i| integer(&Ty::I16, if i == 79 { -301 } else { i }))
                        .collect(),
                ),
            ),
        ),
        Statement::Call {
            dest: 1,
            function: "relay".into(),
            args: vec![borrow_slice(&reference, 0, start, len)],
        },
    ];
    Program {
        functions: vec![main, relay, helper],
    }
}

fn borrow_shared_subslice(ty: &Ty, parent: usize, start: i128, len: i128) -> Expr {
    expr(
        ty.clone(),
        ExprKind::BorrowSharedSubslice {
            parent,
            start: Box::new(integer(&Ty::U64, start)),
            len: Box::new(integer(&Ty::U64, len)),
        },
    )
}

fn direct_shared_subslice_program(
    parent_start: i128,
    parent_len: i128,
    start: i128,
    len: i128,
    index: Option<i128>,
) -> Program {
    let mut p = direct_slice_program(parent_start, parent_len, index);
    let reference = p.functions[1].locals[0].ty.clone();
    let Statement::Call { args, .. } = &mut p.functions[1].blocks[0].statements[0] else {
        unreachable!()
    };
    args[0] = borrow_shared_subslice(&reference, 0, start, len);
    p
}

fn nested_shared_subslice_program() -> Program {
    let mut p = direct_shared_subslice_program(5, 12, 3, 8, Some(3));
    let mut relay = p.functions[1].clone();
    relay.name = "nested".into();
    let reference = relay.locals[0].ty.clone();
    let Statement::Call { args, .. } = &mut relay.blocks[0].statements[0] else {
        unreachable!()
    };
    args[0] = borrow_shared_subslice(&reference, 0, 2, 4);
    let Statement::Call { function, .. } = &mut p.functions[1].blocks[0].statements[0] else {
        unreachable!()
    };
    *function = relay.name.clone();
    p.functions.push(relay);
    p
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn shared_subslice_native_checked_parent_relative_extent() {
    let tmp = tempfile::tempdir().unwrap();
    // Only private compiler-created stack views are involved. Full
    // decoded return words compare actual nested offsets, not just exit bytes.
    for (name, parent_start, parent_len, start, len, index, want) in [
        ("suffix", 16, 64, 61, 3, Some(2), (-301i64) as u64),
        ("whole", 16, 64, 0, 64, Some(63), (-301i64) as u64),
        ("end_empty", 16, 64, 64, 0, None, 0),
        ("empty_parent", 80, 0, 0, 0, None, 0),
        ("interior", 7, 3, 1, 2, Some(1), 9),
    ] {
        let p = direct_shared_subslice_program(parent_start, parent_len, start, len, index);
        assert_eq!(signature_words(&p.functions[1]).unwrap(), 2);
        let file = tmp.path().join(name);
        link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
        let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
        assert_eq!(model.exit_arg, want, "{name}");
        assert_eq!(
            Command::new(&file).status().unwrap().code(),
            Some(want as u8 as i32),
            "{name}"
        );
    }
    let file = tmp.path().join("nested");
    let p = nested_shared_subslice_program();
    link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    assert_eq!(model.exit_arg, 13);
    assert_eq!(Command::new(&file).status().unwrap().code(), Some(13));
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn shared_subslice_native_rejects_bad_relative_extent_before_use() {
    let tmp = tempfile::tempdir().unwrap();
    // The test-only raw typed MIR entry has no source proof evidence.
    // These are defensive guards on compiler-created views; no arbitrary
    // native address can be supplied by a source program.
    for (name, start, len, index) in [
        ("start_outside", 4, 0, None),
        ("extent_outside", 2, 2, None),
        ("huge_start", u64::MAX as i128, 1, None),
        ("huge_extent", 1, u64::MAX as i128, None),
        ("child_relative_oob", 1, 1, Some(1)),
        ("empty_read", 3, 0, Some(0)),
    ] {
        let p = direct_shared_subslice_program(7, 3, start, len, index);
        let file = tmp.path().join(name);
        link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
        assert!(
            Command::new(&file).status().unwrap().code().is_none(),
            "{name}"
        );
    }
}

#[test]
fn shared_subslice_native_admission_rejects_malformed_and_escaping_nodes() {
    let p = direct_shared_subslice_program(7, 3, 1, 2, Some(1));
    let reference = p.functions[1].locals[0].ty.clone();
    let with_child = |child: Expr| {
        let mut bad = p.clone();
        let Statement::Call { args, .. } = &mut bad.functions[1].blocks[0].statements[0] else {
            unreachable!()
        };
        args[0] = child;
        bad
    };
    assert!(graph(&p).is_ok());
    let child = borrow_shared_subslice(&reference, 0, 1, 2);
    let parent = local(0, reference.clone());
    assert!(shared_ref::validate_aliases(&p.functions[1], &[child.clone(), parent]).is_ok());
    assert!(shared_ref::validate_aliases(&p.functions[1], &[child.clone(), child.clone()]).is_ok());
    assert!(graph(&with_child(borrow_shared_subslice(&reference, 1, 1, 2))).is_err());
    assert!(
        graph(&with_child(borrow_shared_subslice(
            &reference,
            usize::MAX,
            1,
            2
        )))
        .is_err()
    );
    assert!(
        graph(&with_child(borrow_shared_subslice(
            &slice_ty(Ty::U16),
            0,
            1,
            2
        )))
        .is_err()
    );
    let exclusive = Ty::Ref {
        mutable: true,
        inner: Box::new(Ty::Slice(Box::new(Ty::I16))),
    };
    assert!(graph(&with_child(borrow_shared_subslice(&exclusive, 0, 1, 2))).is_err());
    assert!(graph(&with_child(borrow_shared_subslice(&Ty::U64, 0, 1, 2))).is_err());
    assert!(
        shared_ref::validate_aliases(
            &p.functions[1],
            &[child.clone(), local(0, exclusive.clone()),]
        )
        .is_err()
    );
    for bad_start in [
        integer(&Ty::I64, 1),
        integer(&Ty::U64, -1),
        integer(&Ty::U64, u64::MAX as i128 + 1),
        bin(
            BinOp::Add,
            integer(&Ty::U64, 0),
            integer(&Ty::U64, 1),
            Ty::U64,
        ),
    ] {
        let mut malformed = child.clone();
        let ExprKind::BorrowSharedSubslice { start, .. } = &mut malformed.kind else {
            unreachable!()
        };
        **start = bad_start;
        assert!(graph(&with_child(malformed)).is_err());
    }
    let mut bad = p.clone();
    bad.functions[1].locals[0].mutable = true;
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    bad.functions[1].locals[0].ty = exclusive;
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    bad.functions[1].requires.push(child.clone());
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    bad.functions[1].blocks[0].terminator = Terminator::Return(child.clone());
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    bad.functions[1].blocks.push(bb(
        vec![Statement::Call {
            dest: 1,
            function: "read".into(),
            args: vec![borrow_shared_subslice(&reference, usize::MAX, 0, 0)],
        }],
        Terminator::Return(local(1, Ty::I16)),
    ));
    assert!(graph(&bad).is_err(), "even an unreferenced malformed block");
    let mut uncaptured = child.clone();
    if let ExprKind::BorrowSharedSubslice { start, .. } = &mut uncaptured.kind {
        **start = local(2, Ty::U64);
    }
    let mut bad = with_child(uncaptured);
    bad.functions[1].locals.push(decl(Ty::U64));
    assert!(graph(&bad).is_err(), "mutable coordinate is not a capture");
    bad.functions[1].locals[2].mutable = false;
    assert!(
        object_program(&bad, |_, _| false).is_err(),
        "uninitialized capture"
    );
    bad.functions[1].blocks[0]
        .statements
        .insert(0, assign(2, integer(&Ty::U64, 1)));
    assert!(graph(&bad).is_ok());
    assert!(
        object_program(&bad, |_, _| false).is_ok(),
        "initialized immutable capture"
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn shared_subslice_native_same_origin_and_private_abi_word_limit() {
    let tmp = tempfile::tempdir().unwrap();
    let mut p = direct_shared_subslice_program(7, 3, 1, 2, None);
    let reference = p.functions[1].locals[0].ty.clone();
    p.functions[2].locals = (0..16)
        .map(|i| Local {
            name: format!("view{i}"),
            ty: reference.clone(),
            mutable: false,
        })
        .collect();
    p.functions[2].params = (0..16).collect();
    let view = deref_slice(local(15, reference.clone()));
    p.functions[2].blocks[0].terminator =
        Terminator::Return(expr(Ty::U64, ExprKind::Len(Box::new(view))));
    let Statement::Call { args, .. } = &mut p.functions[1].blocks[0].statements[0] else {
        unreachable!()
    };
    // Parent forwarding and repeated shared descendants all have the
    // same origin and require no writeback. Sixteen two-word actuals
    // occupy all 32 private argument words.
    *args = vec![local(0, reference.clone())];
    args.extend((0..15).map(|_| borrow_shared_subslice(&reference, 0, 1, 2)));
    assert_eq!(signature_words(&p.functions[2]).unwrap(), 32);
    let file = tmp.path().join("full_word_budget");
    link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    assert_eq!(model.exit_arg, 2);
    assert_eq!(Command::new(&file).status().unwrap().code(), Some(2));
    let new_param = Local {
        name: "extra".into(),
        ty: reference.clone(),
        mutable: false,
    };
    p.functions[2].locals.push(new_param);
    p.functions[2].params.push(16);
    let Statement::Call { args, .. } = &mut p.functions[1].blocks[0].statements[0] else {
        unreachable!()
    };
    args.push(borrow_shared_subslice(&reference, 0, 3, 0));
    assert!(
        graph(&p).is_err(),
        "even an empty extra child consumes two words"
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_dynamic_slice_native_extent_and_relative_index() {
    let tmp = tempfile::tempdir().unwrap();
    // Offset slice of a backing array larger than the proof-profile cap;
    // one-past start for zero-length view, and ordinary interior view.
    for (case, start, len, index, want) in [
        ("suffix", 16, 64, Some(63), (-301i64) as u64),
        ("empty", 80, 0, None, 0),
        ("interior", 7, 3, Some(2), 9),
    ] {
        let p = direct_slice_program(start, len, index);
        assert_eq!(signature_words(&p.functions[1]).unwrap(), 2);
        let file = tmp.path().join(case);
        link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
        let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
        assert_eq!(model.exit_arg, want);
        assert_eq!(
            Command::new(&file).status().unwrap().code(),
            Some(want as u8 as i32)
        );
    }
    for (case, start, len, index) in [
        ("bad_start", 81, 0, None),
        ("bad_extent", 79, 2, None),
        ("over_cap", 0, 65, None),
        ("relative_oob", 5, 2, Some(2)),
    ] {
        let p = direct_slice_program(start, len, index);
        let file = tmp.path().join(case);
        link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
        assert!(
            Command::new(&file).status().unwrap().code().is_none(),
            "{case}"
        );
    }
}

#[test]
fn dynamic_slice_relative_guard_uses_exact_admitted_proof_and_single_load() {
    let mut f = direct_slice_program(7, 3, Some(2)).functions.pop().unwrap();
    let reference = f.locals[0].ty.clone();
    let base = deref_slice(local(0, reference.clone()));
    let i = integer(&Ty::U64, 2);
    let length = expr(Ty::U64, ExprKind::Len(Box::new(base.clone())));
    let proof = bin(BinOp::Lt, i.clone(), length, Ty::Bool);
    let lower = |f: &Function, allow: bool| -> Result<String, String> {
        let mut func = ir::Function::new();
        func.signature.params.extend([
            ir::AbiParam::new(ir::types::I64),
            ir::AbiParam::new(ir::types::I64),
        ]);
        func.signature
            .returns
            .push(ir::AbiParam::new(ir::types::I64));
        let mut ctx = FunctionBuilderContext::new();
        lower::function(
            FunctionBuilder::new(&mut func, &mut ctx),
            f,
            |id| allow && id == 42,
            &std::collections::BTreeMap::new(),
        )?;
        Ok(func.display().to_string())
    };
    let text = lower(&f, false).unwrap();
    assert_eq!(text.matches("load.i64").count(), 1, "{text}");
    assert!(text.contains("trapz"));
    f.blocks[0]
        .statements
        .push(chk(42, CheckKind::Bounds, proof));
    assert!(lower(&f, false).is_err());
    let text = lower(&f, true).unwrap();
    assert_eq!(text.matches("load.i64").count(), 1, "{text}");
    assert!(!text.contains("trapz"), "{text}");
    // An admitted constant backing limit has no authority over this view.
    f.blocks[0].statements = vec![chk(
        42,
        CheckKind::Bounds,
        bin(BinOp::Lt, i, integer(&Ty::U64, 80), Ty::Bool),
    )];
    assert!(lower(&f, true).unwrap().contains("trapz"));
}

#[test]
fn dynamic_slice_native_shape_alias_and_word_limit_are_strict() {
    let p = direct_slice_program(7, 3, Some(2));
    assert!(graph(&p).is_ok());
    let reference = slice_ty(Ty::I16);
    let malformed = Ty::Ref {
        mutable: true,
        inner: Box::new(Ty::Slice(Box::new(Ty::Array(Box::new(Ty::I16), 1)))),
    };
    for bad in [
        malformed,
        Ty::Slice(Box::new(Ty::I16)),
        slice_ty(Ty::Array(Box::new(Ty::I16), 1)),
    ] {
        assert!(argument_words(&bad).is_err());
    }
    assert!(aggregate_result_words(&reference).is_err());
    let mut bad = p.clone();
    bad.functions[0].locals.push(decl(reference.clone()));
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    bad.functions[0]
        .locals
        .push(decl(Ty::Slice(Box::new(Ty::I16))));
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    bad.functions[2].blocks[0].terminator =
        Terminator::Return(deref_slice(local(0, reference.clone())));
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    if let Statement::Call { args, .. } = &mut bad.functions[0].blocks[0].statements[1] {
        args[0] = borrow_slice(&reference, 1, 7, 3);
    }
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    if let Statement::Call { args, .. } = &mut bad.functions[0].blocks[0].statements[1]
        && let ExprKind::BorrowSlice { len, .. } = &mut args[0].kind
    {
        **len = integer(&Ty::I64, 3);
    }
    assert!(graph(&bad).is_err());
    let owner = &p.functions[0];
    let s = borrow_slice(&reference, 0, 7, 3);
    let exclusive = exclusive_borrow(&exclusive_array_ty(Ty::I16, 80), 0);
    assert!(shared_ref::validate_aliases(owner, &[s.clone(), s.clone()]).is_ok());
    assert!(shared_ref::validate_aliases(owner, &[s, exclusive]).is_err());
    let mut f = p.functions[2].clone();
    f.locals = (0..16)
        .map(|i| Local {
            name: format!("r{i}"),
            ty: reference.clone(),
            mutable: false,
        })
        .collect();
    f.params = (0..16).collect();
    assert_eq!(signature_words(&f).unwrap(), 32);
    f.ret = Ty::Array(Box::new(Ty::I16), 1);
    assert!(
        signature_words(&f).is_err(),
        "hidden pointer consumes a word"
    );
    f.params.pop();
    assert_eq!(signature_words(&f).unwrap(), 31);
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_dynamic_slice_forwarding_alias_and_aggregate_result() {
    let values = (0..80)
        .map(|i| {
            if i == 79 {
                "-301".to_string()
            } else {
                i.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let source = format!(
        "
      #[total] fn inspect(a:&[i16],b:&[i16],i:u64)->[i16;2]
        requires{{i<(*a).len() && 0<(*b).len()}}
        ensures{{result[0]==old(*a)[i] && result[1]==(*b)[0]}}
      {{return [(*a)[i],(*b)[0]];}}
      #[total] fn relay(a:&[i16],b:&[i16],i:u64)->[i16;2]
        requires{{i<(*a).len() && 0<(*b).len()}}
        ensures{{result[0]==(*a)[i] && result[1]==(*b)[0]}}
      {{return inspect(a,b,i);}}
      fn main()->i16 ensures{{result==-301}} {{
        let data:[i16;80]=[{values}];
        let lo:u64=16; let hi:u64=80;
        let s=&data[lo..hi]; let t=&data[0..1];
        let result_pair:[i16;2]=relay(s,t,63); return result_pair[0];
      }}
    "
    );
    let p = rable_mir::lower(&rable_syntax::parse(&source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&sealed, &file).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-301i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&file).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn shared_dynamic_slice_zero_length_freestanding_entry() {
    let source = "
      #[total] fn length(s:&[i64])->u64 ensures{result==old(*s).len()} {return (*s).len();}
      #[verified] #[total] fn selected()->u64 ensures{result==0} {
        let data:[i64;3]=[1,2,3]; let empty=&data[3..3];
        return length(empty);
      }
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let out = tmp.path().join("entry.o");
    emit_freestanding_object(&sealed, "selected", &out).unwrap();
    freestanding::validate(&fs::read(&out).unwrap()).unwrap();
    const HOST: &str = r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    call rable_entry
    mov %rax,%rdi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#;
    fs::write(tmp.path().join("host.s"), HOST).unwrap();
    run(Command::new("as")
        .current_dir(tmp.path())
        .args(["--64", "-o", "host.o", "host.s"]))
    .unwrap();
    run(Command::new("ld").current_dir(tmp.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "-e",
        "_start",
        "-o",
        "host",
        "host.o",
        "entry.o",
    ]))
    .unwrap();
    let host = tmp.path().join("host");
    let expected = rable_semantics::execute(&p, "selected", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(&host).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, 0);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&host).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

fn exclusive_slice_ty(element: Ty) -> Ty {
    Ty::Ref {
        mutable: true,
        inner: Box::new(Ty::Slice(Box::new(element))),
    }
}

fn direct_exclusive_slice_program(
    initial: Vec<Expr>,
    start: i128,
    len: i128,
    write: Option<(i128, Expr)>,
    observe: usize,
) -> Program {
    let n = initial.len();
    let element = initial[0].ty.clone();
    let reference = exclusive_slice_ty(element.clone());
    let owner = Ty::Array(Box::new(element.clone()), n);
    let mut helper = main_return(expr(Ty::Unit, ExprKind::Unit));
    helper.name = "set".into();
    helper.total = true;
    helper.params = vec![0];
    helper.locals = vec![Local {
        name: "s".into(),
        ty: reference.clone(),
        mutable: false,
    }];
    if let Some((index, value)) = write {
        helper.blocks[0].statements.push(Statement::Assign {
            place: Place::DerefIndex {
                local: 0,
                index: integer(&Ty::U64, index),
            },
            value,
        });
    }
    let mut relay = helper.clone();
    relay.name = "relay".into();
    relay.locals.push(decl(Ty::Unit));
    relay.blocks[0].statements = vec![Statement::Call {
        dest: 1,
        function: "set".into(),
        args: vec![local(0, reference.clone())],
    }];
    let mut main = main_return(expr(
        element,
        ExprKind::Index(
            Box::new(local(0, owner.clone())),
            Box::new(integer(&Ty::U64, observe as i128)),
        ),
    ));
    main.locals = vec![decl(owner.clone()), decl(Ty::Unit)];
    main.blocks[0].statements = vec![
        assign(0, expr(owner, ExprKind::Array(initial))),
        Statement::Call {
            dest: 1,
            function: "relay".into(),
            args: vec![borrow_slice(&reference, 0, start, len)],
        },
    ];
    Program {
        functions: vec![main, relay, helper],
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_exclusive_dynamic_slice_stores_update_only_the_selected_range() {
    let tmp = tempfile::tempdir().unwrap();
    let signed = (0..80).map(|i| integer(&Ty::I16, i)).collect::<Vec<_>>();
    let unsigned = (0..80).map(|i| integer(&Ty::U64, i)).collect::<Vec<_>>();
    let flags = (0..80).map(|_| pred(false)).collect::<Vec<_>>();
    let cases = [
        (
            "signed",
            direct_exclusive_slice_program(
                signed.clone(),
                16,
                64,
                Some((63, integer(&Ty::I16, -1001))),
                79,
            ),
            (-1001i64) as u64,
        ),
        (
            "signed_frame",
            direct_exclusive_slice_program(
                signed.clone(),
                16,
                64,
                Some((63, integer(&Ty::I16, -1001))),
                15,
            ),
            15,
        ),
        (
            "unsigned",
            direct_exclusive_slice_program(
                unsigned.clone(),
                2,
                4,
                Some((1, integer(&Ty::U64, u64::MAX as i128))),
                3,
            ),
            u64::MAX,
        ),
        (
            "left_frame",
            direct_exclusive_slice_program(
                unsigned.clone(),
                2,
                4,
                Some((0, integer(&Ty::U64, u64::MAX as i128))),
                1,
            ),
            1,
        ),
        (
            "right_frame",
            direct_exclusive_slice_program(
                unsigned.clone(),
                2,
                4,
                Some((3, integer(&Ty::U64, u64::MAX as i128))),
                6,
            ),
            6,
        ),
        (
            "bool",
            direct_exclusive_slice_program(flags.clone(), 5, 1, Some((0, pred(true))), 5),
            1,
        ),
        (
            "bool_frame",
            direct_exclusive_slice_program(flags, 5, 1, Some((0, pred(true))), 6),
            0,
        ),
        (
            "empty",
            direct_exclusive_slice_program(unsigned.clone(), 80, 0, None, 79),
            79,
        ),
    ];
    for (name, p, want) in cases {
        assert_eq!(signature_words(&p.functions[1]).unwrap(), 2);
        let file = tmp.path().join(name);
        link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
        let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
        assert_eq!(model.exit_arg, want, "{name}");
        assert_eq!(
            Command::new(&file).status().unwrap().code(),
            Some(want as u8 as i32),
            "{name}"
        );
    }
    for (name, start, len, index) in [
        ("relative_oob", 5, 2, 2),
        ("empty_write", 7, 0, 0),
        ("bad_start", 81, 0, 0),
        ("over_extent", 79, 2, 0),
        ("over_cap", 0, 65, 0),
    ] {
        let p = direct_exclusive_slice_program(
            signed.clone(),
            start,
            len,
            Some((index, integer(&Ty::I16, 9))),
            0,
        );
        let file = tmp.path().join(name);
        link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
        assert!(
            Command::new(&file).status().unwrap().code().is_none(),
            "{name}"
        );
    }
}

#[test]
fn exclusive_slice_store_proof_gate_matches_relative_bound_and_invalidates_facts() {
    let mut f = direct_exclusive_slice_program(
        vec![integer(&Ty::I16, 0); 4],
        1,
        2,
        Some((0, integer(&Ty::I16, -17))),
        0,
    )
    .functions
    .pop()
    .unwrap();
    let base = deref_slice(local(0, f.locals[0].ty.clone()));
    let index = integer(&Ty::U64, 0);
    let length = expr(Ty::U64, ExprKind::Len(Box::new(base)));
    let proof = bin(BinOp::Lt, index.clone(), length, Ty::Bool);
    let store = f.blocks[0].statements[0].clone();
    let lower = |f: &Function, allow: bool| -> Result<String, String> {
        let mut func = ir::Function::new();
        func.signature.params.extend([
            ir::AbiParam::new(ir::types::I64),
            ir::AbiParam::new(ir::types::I64),
        ]);
        func.signature
            .returns
            .push(ir::AbiParam::new(ir::types::I64));
        let mut ctx = FunctionBuilderContext::new();
        lower::function(
            FunctionBuilder::new(&mut func, &mut ctx),
            f,
            |id| allow && id == 5,
            &std::collections::BTreeMap::new(),
        )?;
        Ok(func.display().to_string())
    };
    assert!(lower(&f, false).unwrap().contains("trapz"));
    f.blocks[0].statements = vec![chk(5, CheckKind::Bounds, proof), store.clone()];
    assert!(lower(&f, false).is_err());
    let text = lower(&f, true).unwrap();
    assert!(text.contains("store") && !text.contains("trapz"), "{text}");
    f.blocks[0].statements.push(store.clone());
    assert_eq!(lower(&f, true).unwrap().matches("trapz").count(), 1);
    f.blocks[0].statements = vec![
        chk(
            5,
            CheckKind::Bounds,
            bin(BinOp::Lt, index, integer(&Ty::U64, 4), Ty::Bool),
        ),
        store,
    ];
    assert!(lower(&f, true).unwrap().contains("trapz"));
}

#[test]
fn exclusive_slice_native_rejects_malformed_mode_alias_and_escape_shapes() {
    let p = direct_exclusive_slice_program(
        vec![integer(&Ty::I16, 1); 4],
        1,
        2,
        Some((0, integer(&Ty::I16, 9))),
        0,
    );
    assert!(graph(&p).is_ok());
    let exclusive = exclusive_slice_ty(Ty::I16);
    let shared = slice_ty(Ty::I16);
    assert_eq!(argument_words(&exclusive).unwrap(), 2);
    assert!(aggregate_result_words(&exclusive).is_err());
    let owner = &p.functions[0];
    let a = borrow_slice(&exclusive, 0, 0, 1);
    let b = borrow_slice(&shared, 0, 3, 1);
    assert!(
        shared_ref::validate_aliases(owner, &[a.clone(), b]).is_err(),
        "whole-origin exclusivity even for disjoint ranges"
    );
    assert!(
        shared_ref::validate_aliases(owner, &[a.clone(), borrow_slice(&exclusive, 0, 3, 1)])
            .is_err()
    );
    assert!(
        shared_ref::validate_aliases(owner, &[a, shared_borrow(&shared_array_ty(Ty::I16, 4), 0)])
            .is_err()
    );
    let r = local(0, exclusive.clone());
    assert!(shared_ref::validate_aliases(&p.functions[1], &[r.clone(), r]).is_err());
    let mut bad = p.clone();
    bad.functions[0].locals[0].mutable = false;
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    bad.functions[2].locals[0].ty = shared.clone();
    // Independently validate a shared relative write even in dead MIR.
    assert!(shared_ref::validate(&bad).is_err());
    let mut bad = p.clone();
    bad.functions[1].locals[0].mutable = true;
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    bad.functions[0].locals.push(decl(exclusive.clone()));
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    if let Statement::Assign {
        place: Place::DerefIndex { index, .. },
        ..
    } = &mut bad.functions[2].blocks[0].statements[0]
    {
        *index = integer(&Ty::I64, 0);
    }
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    bad.functions[2].ret = exclusive.clone();
    bad.functions[2].blocks[0].terminator = Terminator::Return(local(0, exclusive));
    assert!(graph(&bad).is_err());
    let mut bad = p.clone();
    if let Statement::Call { args, .. } = &mut bad.functions[1].blocks[0].statements[0] {
        args[0] = local(0, shared);
    }
    assert!(
        graph(&bad).is_err(),
        "exclusive-to-shared forwarding not admitted"
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_exclusive_dynamic_slice_forwarding_preserves_logical_and_owner_frame() {
    let source="
      #[total] fn set(r:&mut [i64])
        requires{(*r).len()==2}
        ensures{(*r).len()==old(*r).len() && (*r)[0]==-1001 && (*r)[1]==old(*r)[1]}
      {(*r)[0]=-1001;}
      #[total] fn relay(r:&mut [i64], s:&[i64])->i64
        requires{(*r).len()==2 && (*s).len()==1}
        ensures{(*r).len()==old(*r).len() && (*r)[0]==-1001 && (*r)[1]==old(*r)[1] && result==old(*s)[0]}
      {set(r); return (*s)[0];}
      fn main()->i64 ensures{result==-1001} {
        let mut a:[i64;4]=[1,2,3,4]; let b:[i64;1]=[7];
        if true {
          let r=&mut a[1..3]; let s=&b[0..1];
          let value:i64=relay(r,s);
          assert(value==7);
        }
        assert(a[0]==1 && a[2]==3 && a[3]==4);
        return a[1];
      }
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&sealed, &file).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-1001i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&file).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

#[test]
fn exclusive_dynamic_slice_verifier_rejects_bad_effects_and_relative_write() {
    let sources = [
        "#[total] fn set(r:&mut [i64]) requires{(*r).len()==1} {(*r)[1]=42;}",
        "#[total] fn set(r:&mut [i64]) requires{(*r).len()==1} ensures{(*r)[0]==old(*r)[0]} {(*r)[0]=42;}",
    ];
    for source in sources {
        let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
        let report = rable_logic::verify(&p);
        assert!(report.verified.is_none());
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.verdict == rable_logic::Verdict::Refuted),
            "{:?}",
            report.findings
        );
    }
}

fn nested_fixture() -> (Ty, Ty, Ty, Expr) {
    let pair = record_ty("NestedPair", &[("small", Ty::I16), ("high", Ty::U64)]);
    let outer = record_ty(
        "Outer",
        &[
            ("ready", Ty::Bool),
            ("pair", pair.clone()),
            ("tail", Ty::I64),
        ],
    );
    let top = record_ty(
        "Top",
        &[
            ("pad", Ty::U8),
            ("outer", outer.clone()),
            ("done", Ty::Bool),
        ],
    );
    let value = record(
        &top,
        vec![
            integer(&Ty::U8, 17),
            record(
                &outer,
                vec![
                    pred(true),
                    record(
                        &pair,
                        vec![integer(&Ty::I16, -301), integer(&Ty::U64, u64::MAX as i128)],
                    ),
                    num(-9),
                ],
            ),
            pred(false),
        ],
    );
    (pair, outer, top, value)
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_nested_record_abi_and_deep_value_projection_preserve_full_bits() {
    let (pair, outer, top, value) = nested_fixture();
    assert_eq!(record_words(&top).unwrap(), 6);
    let mut helper = main_return(local(0, top.clone()));
    helper.name = "copy".into();
    helper.total = true;
    helper.params = vec![0];
    helper.locals = vec![Local {
        name: "v".into(),
        ty: top.clone(),
        mutable: false,
    }];
    assert_eq!(
        signature_words(&helper).unwrap(),
        7,
        "hidden pointer + six owned words"
    );
    let mut main = main_return(field(
        &Ty::U64,
        field(&pair, field(&outer, local(1, top.clone()), 1), 1),
        1,
    ));
    main.locals = vec![decl(top.clone()), decl(top.clone()), decl(pair.clone())];
    main.blocks[0].statements = vec![
        assign(0, value.clone()),
        Statement::Call {
            dest: 1,
            function: "copy".into(),
            args: vec![local(0, top.clone())],
        },
        assign(2, field(&pair, field(&outer, local(1, top.clone()), 1), 1)),
        // Replace the caller-owned values after copying out their nested field.
        assign(
            0,
            record(
                &top,
                vec![
                    integer(&Ty::U8, 8),
                    record(
                        &outer,
                        vec![
                            pred(false),
                            record(&pair, vec![integer(&Ty::I16, 9), integer(&Ty::U64, 10)]),
                            num(11),
                        ],
                    ),
                    pred(true),
                ],
            ),
        ),
    ];
    let tmp = tempfile::tempdir().unwrap();
    let p = Program {
        functions: vec![main.clone(), helper.clone()],
    };
    let native = tmp.path().join("high");
    link(&object_program(&p, |_, _| false).unwrap(), &native).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&native).unwrap(), 100000).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    assert_eq!(Command::new(&native).status().unwrap().code(), Some(255));
    main.ret = Ty::I16;
    main.blocks[0].terminator = Terminator::Return(field(&Ty::I16, local(2, pair.clone()), 0));
    // Replace the returned top as well: child value is an owned snapshot.
    main.blocks[0]
        .statements
        .push(assign(1, local(0, top.clone())));
    let p = Program {
        functions: vec![main, helper],
    };
    let native = tmp.path().join("small");
    link(&object_program(&p, |_, _| false).unwrap(), &native).unwrap();
    let model = rable_semantics::model_linux_elf(&fs::read(&native).unwrap(), 100000).unwrap();
    assert_eq!(model.exit_arg, (-301i64) as u64);
    assert_eq!(
        Command::new(&native).status().unwrap().code(),
        Some((-301i64) as u8 as i32)
    );

    // Direct leaf projection on a value literal checks the same declaration
    // path as a stack-local projection, without inventing a native pointer.
    let f = main_return(field(&Ty::U64, field(&pair, field(&outer, value, 1), 1), 1));
    let native = tmp.path().join("literal");
    link(&object(&f, |_| false).unwrap(), &native).unwrap();
    assert_eq!(
        rable_semantics::model_linux_elf(&fs::read(&native).unwrap(), 100000)
            .unwrap()
            .exit_arg,
        u64::MAX
    );
}

#[test]
fn nested_record_leaf_projection_loads_only_selected_stack_cell() {
    let (pair, outer, top, value) = nested_fixture();
    let mut f = main_return(field(
        &Ty::U64,
        field(&pair, field(&outer, local(0, top.clone()), 1), 1),
        1,
    ));
    f.locals = vec![decl(top)];
    f.blocks[0].statements = vec![assign(0, value)];
    let text = ir(&f, |_| false).unwrap();
    assert_eq!(text.matches("stack_load.i64").count(), 1, "{text}");
    assert!(text.contains("+24"), "{text}");
}

#[test]
fn native_nested_record_layout_rejects_conflicting_children_and_bad_dead_projections() {
    let (pair, outer, top, value) = nested_fixture();
    let mut f = main_return(num(0));
    f.locals = vec![decl(top.clone())];
    f.blocks[0].statements = vec![assign(0, value)];
    assert!(
        graph(&Program {
            functions: vec![f.clone()]
        })
        .is_ok()
    );
    // Each outer tree is individually valid, but the child nominal must
    // retain exactly one identity across the complete program.
    let other_pair = record_ty("NestedPair", &[("small", Ty::U16), ("high", Ty::U64)]);
    let other_outer = record_ty("OtherOuter", &[("child", other_pair.clone())]);
    assert!(other_outer.record_layout().is_some());
    let mut bad = f.clone();
    bad.locals.push(decl(other_outer));
    assert!(
        graph(&Program {
            functions: vec![bad]
        })
        .is_err()
    );
    let unrelated = record_ty("OtherPair", &[("small", Ty::I16), ("high", Ty::U64)]);
    let mut bad = f.clone();
    bad.blocks.push(bb(
        vec![],
        Terminator::Return(field(
            &Ty::I64,
            field(&unrelated, field(&outer, local(0, top.clone()), 1), 1),
            0,
        )),
    ));
    assert!(
        graph(&Program {
            functions: vec![bad]
        })
        .is_err(),
        "dead nested nominal projection"
    );
    let mut bad = f.clone();
    bad.blocks.push(bb(
        vec![assign(
            0,
            record(
                &top,
                vec![
                    integer(&Ty::U8, 17),
                    record(
                        &outer,
                        vec![
                            pred(true),
                            record(
                                &unrelated,
                                vec![integer(&Ty::I16, -301), integer(&Ty::U64, 1)],
                            ),
                            num(-9),
                        ],
                    ),
                    pred(false),
                ],
            ),
        )],
        Terminator::Return(num(0)),
    ));
    assert!(
        graph(&Program {
            functions: vec![bad]
        })
        .is_err(),
        "dead nested constructor nominal mismatch"
    );
    let mut bad = f.clone();
    bad.blocks.push(bb(
        vec![],
        Terminator::Branch {
            condition: bin(BinOp::Eq, local(0, top.clone()), local(0, top), Ty::Bool),
            then_block: 0,
            else_block: 0,
        },
    ));
    assert!(
        graph(&Program {
            functions: vec![bad]
        })
        .is_err(),
        "whole-record equality remains unsupported"
    );
    let mut bad = f;
    bad.locals.push(decl(record_ty(
        "Recursive",
        &[("child", record_ty("Recursive", &[("leaf", Ty::I64)]))],
    )));
    assert!(
        graph(&Program {
            functions: vec![bad]
        })
        .is_err()
    );
    assert_eq!(record_words(&pair).unwrap(), 2);
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn native_nested_record_private_hidden_result_exact_32_words() {
    let left = Ty::Record {
        name: "Left15".into(),
        fields: (0..15).map(|i| (format!("x{i}"), Ty::U64)).collect(),
    };
    let right = Ty::Record {
        name: "Right16".into(),
        fields: (0..16).map(|i| (format!("x{i}"), Ty::U64)).collect(),
    };
    let total = record_ty(
        "Total31",
        &[("left", left.clone()), ("right", right.clone())],
    );
    assert_eq!(record_words(&total).unwrap(), 31);
    let value = record(
        &total,
        vec![
            record(&left, (0..15).map(|i| integer(&Ty::U64, i)).collect()),
            record(
                &right,
                (0..16)
                    .map(|i| integer(&Ty::U64, if i == 15 { u64::MAX as i128 } else { i }))
                    .collect(),
            ),
        ],
    );
    let mut helper = main_return(local(0, total.clone()));
    helper.name = "copy".into();
    helper.total = true;
    helper.params = vec![0];
    helper.locals = vec![Local {
        name: "v".into(),
        ty: total.clone(),
        mutable: false,
    }];
    assert_eq!(signature_words(&helper).unwrap(), 32);
    let mut main = main_return(field(
        &Ty::U64,
        field(&right, local(0, total.clone()), 1),
        15,
    ));
    main.locals = vec![decl(total.clone())];
    main.blocks[0].statements = vec![Statement::Call {
        dest: 0,
        function: "copy".into(),
        args: vec![value],
    }];
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    link(
        &object_program(
            &Program {
                functions: vec![main, helper.clone()],
            },
            |_, _| false,
        )
        .unwrap(),
        &target,
    )
    .unwrap();
    assert_eq!(
        rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 100000)
            .unwrap()
            .exit_arg,
        u64::MAX
    );
    assert_eq!(Command::new(&target).status().unwrap().code(), Some(255));
    let full = record_ty("Full32", &[("left", right.clone()), ("right", right)]);
    assert_eq!(record_words(&full).unwrap(), 32);
    helper.locals[0].ty = full.clone();
    helper.ret = full;
    assert!(
        signature_words(&helper).is_err(),
        "32 owned words plus hidden pointer exceeds ABI"
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_nested_records_across_modules_and_generic_children_reach_native_and_freestanding() {
    let types = "
      pub struct Pair{x:i64,ready:bool}
      pub struct Box<T>{value:T}
      pub struct Outer{head:Pair,tail:Box<u64>}
    ";
    let ops="
      use crate::types::Pair;
      use crate::types::Box;
      use crate::types::Outer;
      #[total] pub fn make(x:i64)->Outer
        ensures{result.head.x==x && result.head.ready && result.tail.value==18446744073709551615}
      {return new Outer{tail:new Box<u64>{value:18446744073709551615},head:new Pair{x:x,ready:true}};}
      #[total] pub fn copy(v:Outer)->Outer
        ensures{result.head.x==old(v).head.x && result.head.ready==old(v).head.ready && result.tail.value==old(v).tail.value}
      {return v;}
    ";
    let root="
      mod types;mod ops;
      use crate::types::Pair as Inner;
      use crate::types::Outer as State;
      use crate::ops::make;
      use crate::ops::copy;
      #[total] fn workflow()->u64 ensures{result==18446744073709551615} {
        let mut a:State=make(-301);
        let b:State=copy(a);
        let snapshot:Inner=b.head;
        a=make(7);
        if snapshot.x==-301 && b.head.ready && a.head.x==7 {return b.tail.value;}
        return 0;
      }
      fn main()->u64 ensures{result==18446744073709551615}{return workflow();}
      #[verified] #[total] fn selected()->u64 ensures{result==18446744073709551615}{return workflow();}
    ";
    let mut offset = 0;
    let mut units = Vec::new();
    for (name, source) in [("", root), ("types", types), ("ops", ops)] {
        units.push(rable_mir::ModuleUnit {
            path: if name.is_empty() {
                vec![]
            } else {
                vec![name.to_owned()]
            },
            file: rable_syntax::parse_module(source).unwrap(),
            offset,
        });
        offset += source.len() + 1;
    }
    let p = rable_mir::lower(&rable_mir::resolve_modules(&units).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("main");
    emit_elf(&sealed, &file).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&file).status().unwrap().code().unwrap(),
    )
    .unwrap();
    let out = tmp.path().join("entry.o");
    emit_freestanding_object(&sealed, "selected", &out).unwrap();
    freestanding::validate(&fs::read(&out).unwrap()).unwrap();
    const HOST: &str = r#"
.section .text.start,"ax",@progbits
.globl _start
.type _start,@function
_start:
    call rable_entry
    mov %rax,%rdi
    mov $60,%eax
    syscall
    ud2
.size _start,.-_start
.section .note.GNU-stack,"",@progbits
"#;
    fs::write(tmp.path().join("host.s"), HOST).unwrap();
    run(Command::new("as")
        .current_dir(tmp.path())
        .args(["--64", "-o", "host.o", "host.s"]))
    .unwrap();
    run(Command::new("ld").current_dir(tmp.path()).args([
        "-m",
        "elf_x86_64",
        "-static",
        "-z",
        "noexecstack",
        "-e",
        "_start",
        "-o",
        "host",
        "host.o",
        "entry.o",
    ]))
    .unwrap();
    let host = tmp.path().join("host");
    let expected = rable_semantics::execute(&p, "selected", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(&host).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&host).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_nested_constructor_captures_earlier_value_before_mutating_argument() {
    let source = "
      struct Inner{x:i64}
      struct Outer{before:Inner,after:i64}
      #[total] fn snapshot(a:&[i64;2])->Inner ensures{result.x==old(*a)[0]}
      {return new Inner{x:(*a)[0]};}
      #[total] fn change(a:&mut [i64;2])->i64 ensures{(*a)[0]==7 && result==7}
      {(*a)[0]=7;return 7;}
      fn main()->i64 ensures{result==-301} {
        let mut a:[i64;2]=[-301,8];
        let value:Outer=new Outer{before:snapshot(&a),after:change(&mut a)};
        assert(a[0]==7 && value.after==7);
        return value.before.x;
      }
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    emit_elf(&sealed, &target).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-301i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&target).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

fn field_assign(local: usize, path: Vec<usize>, value: Expr) -> Statement {
    Statement::Assign {
        place: Place::Field { local, path },
        value,
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_owned_record_field_updates_preserve_other_slots_and_prior_copies() {
    let pair = record_ty("FieldPair", &[("small", Ty::I16), ("high", Ty::U64)]);
    let root = record_ty(
        "FieldRoot",
        &[
            ("first", pair.clone()),
            ("ready", Ty::Bool),
            ("second", pair.clone()),
        ],
    );
    let initial = record(
        &root,
        vec![
            record(&pair, vec![integer(&Ty::I16, -301), integer(&Ty::U64, 11)]),
            pred(true),
            record(
                &pair,
                vec![
                    integer(&Ty::I16, -1001),
                    integer(&Ty::U64, u64::MAX as i128),
                ],
            ),
        ],
    );
    let mut f = main_return(num(0));
    f.locals = vec![decl(root.clone()), decl(root.clone())];
    f.blocks[0].statements = vec![
        assign(0, initial),
        assign(1, local(0, root.clone())),
        field_assign(0, vec![0], field(&pair, local(0, root.clone()), 2)),
        field_assign(0, vec![2, 1], integer(&Ty::U64, 9)),
        field_assign(0, vec![0, 0], integer(&Ty::I16, -1701)),
    ];
    let root_local = || local(0, root.clone());
    let saved = || local(1, root.clone());
    let tmp = tempfile::tempdir().unwrap();
    for (name, e, want) in [
        (
            "updated_subrecord",
            field(&Ty::U64, field(&pair, root_local(), 0), 1),
            u64::MAX,
        ),
        (
            "updated_leaf",
            field(&Ty::I16, field(&pair, root_local(), 0), 0),
            (-1701i64) as u64,
        ),
        (
            "other_leaf",
            field(&Ty::I16, field(&pair, root_local(), 2), 0),
            (-1001i64) as u64,
        ),
        (
            "updated_other",
            field(&Ty::U64, field(&pair, root_local(), 2), 1),
            9,
        ),
        ("frame", field(&Ty::Bool, root_local(), 1), 1),
        (
            "old_small",
            field(&Ty::I16, field(&pair, saved(), 0), 0),
            (-301i64) as u64,
        ),
        ("old_high", field(&Ty::U64, field(&pair, saved(), 0), 1), 11),
        (
            "old_other",
            field(&Ty::U64, field(&pair, saved(), 2), 1),
            u64::MAX,
        ),
    ] {
        f.ret = e.ty.clone();
        f.blocks[0].terminator = Terminator::Return(e);
        let file = tmp.path().join(name);
        link(&object(&f, |_| false).unwrap(), &file).unwrap();
        assert_eq!(
            rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000)
                .unwrap()
                .exit_arg,
            want,
            "{name}"
        );
        assert_eq!(
            Command::new(&file).status().unwrap().code(),
            Some(want as u8 as i32),
            "{name}"
        );
    }
}

#[test]
fn owned_record_subrecord_rhs_loads_all_words_before_any_store() {
    let pair = record_ty("Pair", &[("x", Ty::I64), ("y", Ty::I64)]);
    let twin = record_ty("Twin", &[("left", pair.clone()), ("right", pair.clone())]);
    let mut f = main_return(num(0));
    f.locals = vec![decl(twin.clone())];
    f.blocks[0].statements = vec![
        assign(
            0,
            record(
                &twin,
                vec![
                    record(&pair, vec![num(1), num(2)]),
                    record(&pair, vec![num(3), num(4)]),
                ],
            ),
        ),
        field_assign(0, vec![0], field(&pair, local(0, twin), 1)),
    ];
    let text = ir(&f, |_| false).unwrap();
    let first = text.find("stack_load.i64").unwrap();
    let tail = &text[first..];
    let last_load = tail.rfind("stack_load.i64").unwrap();
    let first_store = tail.find("stack_store").unwrap();
    assert_eq!(tail.matches("stack_load.i64").count(), 2, "{text}");
    assert_eq!(tail.matches("stack_store").count(), 2, "{text}");
    assert!(last_load < first_store, "{text}");
}

#[test]
fn native_owned_record_place_rejects_malformed_dead_paths_and_uninitialized_owner() {
    let pair = record_ty("Pair", &[("x", Ty::I64), ("y", Ty::I64)]);
    let twin = record_ty("Twin", &[("left", pair.clone()), ("right", pair.clone())]);
    let other = record_ty("OtherPair", &[("x", Ty::I64), ("y", Ty::I64)]);
    let mut f = main_return(num(0));
    f.locals = vec![decl(twin.clone())];
    f.blocks[0].statements = vec![assign(
        0,
        record(
            &twin,
            vec![
                record(&pair, vec![num(1), num(2)]),
                record(&pair, vec![num(3), num(4)]),
            ],
        ),
    )];
    for stmt in [
        field_assign(0, vec![], num(1)),
        field_assign(0, vec![2], num(1)),
        field_assign(0, vec![0, 0, 0], num(1)),
        field_assign(0, vec![0, 0], integer(&Ty::U64, 1)),
        field_assign(0, vec![0], record(&other, vec![num(3), num(4)])),
        field_assign(1, vec![0], num(1)),
    ] {
        let mut bad = f.clone();
        bad.blocks.push(bb(vec![stmt], Terminator::Return(num(0))));
        assert!(
            graph(&Program {
                functions: vec![bad]
            })
            .is_err(),
            "dead malformed field place"
        );
    }
    let mut bad = f.clone();
    bad.locals[0].mutable = false;
    bad.blocks.push(bb(
        vec![field_assign(0, vec![0, 0], num(9))],
        Terminator::Return(num(0)),
    ));
    assert!(
        graph(&Program {
            functions: vec![bad]
        })
        .is_err(),
        "immutable owner"
    );
    let mut bad = f.clone();
    bad.name = "helper".into();
    bad.total = true;
    bad.params = vec![0];
    bad.blocks[0].statements = vec![field_assign(0, vec![0, 0], num(9))];
    assert!(
        record_field_place(&bad, 0, &[0, 0], &Ty::I64).is_err(),
        "parameter owner"
    );
    let mut bad = f;
    bad.blocks[0].statements = vec![field_assign(0, vec![0, 0], num(9))];
    assert!(
        object(&bad, |_| false)
            .unwrap_err()
            .contains("initialization")
    );
}

#[test]
fn native_owned_record_place_write_invalidates_prior_index_bound_fact() {
    let index = record_ty("Idx", &[("i", Ty::U64)]);
    let mut f = main_return(num(0));
    let arr = Ty::Array(Box::new(Ty::I64), 2);
    f.locals = vec![decl(index.clone()), decl(arr.clone())];
    let expr_index = field(&Ty::U64, local(0, index.clone()), 0);
    let bounds = bin(
        BinOp::And,
        bin(
            BinOp::Ge,
            expr_index.clone(),
            integer(&Ty::U64, 0),
            Ty::Bool,
        ),
        bin(
            BinOp::Lt,
            expr_index.clone(),
            integer(&Ty::U64, 2),
            Ty::Bool,
        ),
        Ty::Bool,
    );
    f.blocks[0].statements = vec![
        assign(0, record(&index, vec![integer(&Ty::U64, 0)])),
        assign(1, expr(arr.clone(), ExprKind::Array(vec![num(1), num(2)]))),
        chk(1, CheckKind::Bounds, bounds),
        field_assign(0, vec![0], integer(&Ty::U64, 2)),
    ];
    f.blocks[0].terminator = Terminator::Return(expr(
        Ty::I64,
        ExprKind::Index(Box::new(local(1, arr)), Box::new(expr_index)),
    ));
    let text = ir(&f, |id| id == 1).unwrap();
    assert!(
        text.contains("trapz"),
        "old bound cannot authorize newly changed field: {text}"
    );
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_owned_record_field_effectful_rhs_and_nested_snapshot_native_full_result() {
    let source = "
      struct Inner{x:i64,high:u64}
      struct State{head:Inner,ready:bool,tail:i64}
      #[total] fn update(a:&mut [i64;1])->Inner
        ensures{(*a)[0]==7 && result.x==old(*a)[0] && result.high==18446744073709551615}
      {let before:i64=(*a)[0];(*a)[0]=7;return new Inner{x:before,high:18446744073709551615};}
      fn main()->u64 ensures{result==18446744073709551615} {
        let mut a:[i64;1]=[-301];
        let mut state:State=new State{head:new Inner{x:-1001,high:11},ready:true,tail:8};
        let saved:State=state;
        state.head=update(&mut a);
        state.head.x=state.head.x+1;
        assert(a[0]==7 && state.head.x==-300 && state.ready && state.tail==8);
        assert(saved.head.x==-1001 && saved.head.high==11);
        return state.head.high;
      }
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    emit_elf(&sealed, &target).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, u64::MAX);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&target).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

fn field_index_assign(local: usize, path: Vec<usize>, index: Expr, value: Expr) -> Statement {
    Statement::Assign {
        place: Place::FieldIndex { local, path, index },
        value,
    }
}

fn array_field_fixture() -> (Ty, Ty, Ty, Expr) {
    let array = Ty::Array(Box::new(Ty::U64), 3);
    let empty = Ty::Array(Box::new(Ty::U64), 0);
    let inner = record_ty(
        "ArrayInner",
        &[
            ("prefix", Ty::I16),
            ("buf", array.clone()),
            ("tail", Ty::I64),
            ("empty", empty.clone()),
        ],
    );
    let root = record_ty(
        "ArrayRoot",
        &[
            ("flag", Ty::Bool),
            ("inner", inner.clone()),
            ("last", Ty::U8),
        ],
    );
    let value = record(
        &root,
        vec![
            pred(true),
            record(
                &inner,
                vec![
                    integer(&Ty::I16, -301),
                    expr(
                        array.clone(),
                        ExprKind::Array(vec![
                            integer(&Ty::U64, 1),
                            integer(&Ty::U64, 2),
                            integer(&Ty::U64, 3),
                        ]),
                    ),
                    num(-1001),
                    expr(empty, ExprKind::Array(vec![])),
                ],
            ),
            integer(&Ty::U8, 99),
        ],
    );
    (root, inner, array, value)
}
fn array_field_read(root: &Ty, inner: &Ty, array: &Ty, local_id: usize, index: Expr) -> Expr {
    let Ty::Array(element, _) = array else {
        unreachable!()
    };
    expr(
        (**element).clone(),
        ExprKind::Index(
            Box::new(field(
                array,
                field(inner, local(local_id, root.clone()), 1),
                1,
            )),
            Box::new(index),
        ),
    )
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_owned_record_array_index_mutation_and_whole_field_snapshot_full_bits() {
    let (root, inner, array, value) = array_field_fixture();
    let mut f = main_return(num(0));
    f.locals = vec![decl(root.clone()), decl(array.clone())];
    let array_value = |a, b, c| {
        expr(
            array.clone(),
            ExprKind::Array(vec![
                integer(&Ty::U64, a),
                integer(&Ty::U64, b),
                integer(&Ty::U64, c),
            ]),
        )
    };
    let before = field(&array, field(&inner, local(0, root.clone()), 1), 1);
    f.blocks[0].statements = vec![
        assign(0, value),
        field_index_assign(
            0,
            vec![1, 1],
            integer(&Ty::U64, 1),
            integer(&Ty::U64, u64::MAX as i128),
        ),
        assign(1, before),
        field_assign(0, vec![1, 1], array_value(9, 8, 7)),
        field_index_assign(0, vec![1, 1], integer(&Ty::I64, 2), integer(&Ty::U64, 123)),
        field_assign(
            0,
            vec![1, 3],
            expr(Ty::Array(Box::new(Ty::U64), 0), ExprKind::Array(vec![])),
        ),
    ];
    let root_local = || local(0, root.clone());
    let saved = |i| {
        expr(
            Ty::U64,
            ExprKind::Index(
                Box::new(local(1, array.clone())),
                Box::new(integer(&Ty::U64, i)),
            ),
        )
    };
    let cases = [
        (
            "now0",
            array_field_read(&root, &inner, &array, 0, integer(&Ty::U64, 0)),
            9,
        ),
        (
            "now2",
            array_field_read(&root, &inner, &array, 0, integer(&Ty::U64, 2)),
            123,
        ),
        ("saved1", saved(1), u64::MAX),
        ("saved0", saved(0), 1),
        ("saved2", saved(2), 3),
        (
            "prefix",
            field(&Ty::I16, field(&inner, root_local(), 1), 0),
            (-301i64) as u64,
        ),
        (
            "tail",
            field(&Ty::I64, field(&inner, root_local(), 1), 2),
            (-1001i64) as u64,
        ),
        ("flag", field(&Ty::Bool, root_local(), 0), 1),
        ("last", field(&Ty::U8, root_local(), 2), 99),
        (
            "empty_len",
            expr(
                Ty::U64,
                ExprKind::Len(Box::new(field(
                    &Ty::Array(Box::new(Ty::U64), 0),
                    field(&inner, root_local(), 1),
                    3,
                ))),
            ),
            0,
        ),
    ];
    let tmp = tempfile::tempdir().unwrap();
    for (name, result, want) in cases {
        f.ret = result.ty.clone();
        f.blocks[0].terminator = Terminator::Return(result);
        let file = tmp.path().join(name);
        link(&object(&f, |_| false).unwrap(), &file).unwrap();
        assert_eq!(
            rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000)
                .unwrap()
                .exit_arg,
            want,
            "{name}"
        );
        assert_eq!(
            Command::new(&file).status().unwrap().code(),
            Some(want as u8 as i32),
            "{name}"
        );
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_array_field_relative_bounds_guard_and_zero_width_are_exact() {
    let (root, inner, array, value) = array_field_fixture();
    let mut f = main_return(array_field_read(
        &root,
        &inner,
        &array,
        0,
        integer(&Ty::U64, 1),
    ));
    f.locals = vec![decl(root.clone())];
    f.blocks[0].statements = vec![assign(0, value.clone())];
    let text = ir(&f, |_| false).unwrap();
    assert_eq!(text.matches("load.i64").count(), 1, "{text}");
    assert!(
        !text.contains("stack_load"),
        "direct index should not copy the array: {text}"
    );
    assert!(text.contains("trapz"));
    let idx = integer(&Ty::U64, 1);
    let bound = |n| {
        bin(
            BinOp::And,
            bin(BinOp::Ge, idx.clone(), integer(&Ty::U64, 0), Ty::Bool),
            bin(BinOp::Lt, idx.clone(), integer(&Ty::U64, n), Ty::Bool),
            Ty::Bool,
        )
    };
    f.blocks[0]
        .statements
        .push(chk(9, CheckKind::Bounds, bound(3)));
    assert!(ir(&f, |_| false).is_err());
    let text = ir(&f, |id| id == 9).unwrap();
    assert!(!text.contains("trapz"), "{text}");
    f.blocks[0].statements[1] = chk(9, CheckKind::Bounds, bound(7));
    assert!(ir(&f, |id| id == 9).unwrap().contains("trapz"));
    f.ret = Ty::I64;
    f.blocks[0].terminator = Terminator::Return(num(0));
    f.blocks[0].statements[1] = chk(9, CheckKind::Bounds, bound(3));
    f.blocks[0].statements.push(field_index_assign(
        0,
        vec![1, 1],
        idx.clone(),
        integer(&Ty::U64, 99),
    ));
    assert!(!ir(&f, |id| id == 9).unwrap().contains("trapz"));
    f.blocks[0].statements.push(field_index_assign(
        0,
        vec![1, 1],
        idx,
        integer(&Ty::U64, 100),
    ));
    assert_eq!(
        ir(&f, |id| id == 9).unwrap().matches("trapz").count(),
        1,
        "write clears facts"
    );
    // OOB lies inside the parent layout, but outside this actual field.
    let tmp = tempfile::tempdir().unwrap();
    let file = tmp.path().join("oob");
    f.blocks[0].statements = vec![
        assign(0, value),
        field_index_assign(0, vec![1, 1], integer(&Ty::U64, 3), integer(&Ty::U64, 99)),
    ];
    link(&object(&f, |_| false).unwrap(), &file).unwrap();
    assert!(Command::new(&file).status().unwrap().code().is_none());

    let empty = Ty::Array(Box::new(Ty::U64), 0);
    let terminal = record_ty("TerminalEmpty", &[("v", Ty::I64), ("empty", empty.clone())]);
    let mut f = main_return(num(0));
    f.locals = vec![decl(terminal.clone())];
    let init = record(
        &terminal,
        vec![num(8), expr(empty.clone(), ExprKind::Array(vec![]))],
    );
    f.blocks[0].statements = vec![
        assign(0, init.clone()),
        field_assign(0, vec![1], expr(empty.clone(), ExprKind::Array(vec![]))),
    ];
    let text = ir(&f, |_| false).unwrap();
    assert_eq!(
        text.matches("stack_store").count(),
        1,
        "zero-width replacement stores no cells"
    );
    f.ret = Ty::U64;
    f.blocks[0].terminator = Terminator::Return(expr(
        Ty::U64,
        ExprKind::Index(
            Box::new(field(&empty, local(0, terminal.clone()), 1)),
            Box::new(integer(&Ty::U64, 0)),
        ),
    ));
    let file = tmp.path().join("empty_read");
    link(&object(&f, |_| false).unwrap(), &file).unwrap();
    assert!(Command::new(&file).status().unwrap().code().is_none());
    f.ret = Ty::I64;
    f.blocks[0].terminator = Terminator::Return(num(0));
    f.blocks[0].statements = vec![
        assign(0, init),
        field_index_assign(0, vec![1], integer(&Ty::U64, 0), integer(&Ty::U64, 1)),
    ];
    let file = tmp.path().join("empty_store");
    link(&object(&f, |_| false).unwrap(), &file).unwrap();
    assert!(Command::new(&file).status().unwrap().code().is_none());
}

#[test]
fn native_array_field_rejects_malformed_dead_places_indices_and_layouts() {
    let (root, inner, array, value) = array_field_fixture();
    let mut f = main_return(num(0));
    f.locals = vec![decl(root.clone())];
    f.blocks[0].statements = vec![assign(0, value)];
    assert!(
        graph(&Program {
            functions: vec![f.clone()]
        })
        .is_ok()
    );
    for statement in [
        field_index_assign(0, vec![], integer(&Ty::U64, 0), integer(&Ty::U64, 1)),
        field_index_assign(0, vec![1, 2], integer(&Ty::U64, 0), num(1)),
        field_index_assign(0, vec![1, 1], integer(&Ty::U32, 0), integer(&Ty::U64, 1)),
        field_index_assign(0, vec![1, 1], integer(&Ty::U64, 0), num(1)),
        field_index_assign(0, vec![1, 1, 0], integer(&Ty::U64, 0), integer(&Ty::U64, 1)),
    ] {
        let mut bad = f.clone();
        bad.blocks
            .push(bb(vec![statement], Terminator::Return(num(0))));
        assert!(
            graph(&Program {
                functions: vec![bad]
            })
            .is_err()
        );
    }
    let mut bad = f.clone();
    bad.locals[0].mutable = false;
    bad.blocks.push(bb(
        vec![field_index_assign(
            0,
            vec![1, 1],
            integer(&Ty::U64, 0),
            integer(&Ty::U64, 1),
        )],
        Terminator::Return(num(0)),
    ));
    assert!(
        graph(&Program {
            functions: vec![bad]
        })
        .is_err()
    );
    let mut bad = f.clone();
    bad.blocks.push(bb(
        vec![],
        Terminator::Return(expr(
            Ty::U32,
            ExprKind::Index(
                Box::new(field(&array, field(&inner, local(0, root.clone()), 1), 1)),
                Box::new(integer(&Ty::U64, 0)),
            ),
        )),
    ));
    assert!(
        graph(&Program {
            functions: vec![bad]
        })
        .is_err(),
        "dead malformed direct field read"
    );
    let mut bad = f;
    bad.blocks[0].statements = vec![field_index_assign(
        0,
        vec![1, 1],
        integer(&Ty::U64, 0),
        integer(&Ty::U64, 1),
    )];
    assert!(
        object(&bad, |_| false)
            .unwrap_err()
            .contains("initialization")
    );
    for ty in [
        record_ty("AllEmpty", &[("v", Ty::Array(Box::new(Ty::I64), 0))]),
        record_ty("Big", &[("v", Ty::Array(Box::new(Ty::I64), 33))]),
        record_ty(
            "NestedArray",
            &[("v", Ty::Array(Box::new(Ty::Array(Box::new(Ty::I64), 1)), 1))],
        ),
        record_ty(
            "OversizedArrayOfRecord",
            &[("v", Ty::Array(Box::new(root.clone()), 33))],
        ),
    ] {
        assert!(record_words(&ty).is_err(), "{ty:?}");
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn native_record_array_field_hidden_result_counts_exact_private_abi_words() {
    let array = Ty::Array(Box::new(Ty::U64), 30);
    let root = record_ty("Packed", &[("flag", Ty::Bool), ("data", array.clone())]);
    let value = record(
        &root,
        vec![
            pred(true),
            expr(
                array.clone(),
                ExprKind::Array(
                    (0..30)
                        .map(|i| integer(&Ty::U64, if i == 29 { u64::MAX as i128 } else { i }))
                        .collect(),
                ),
            ),
        ],
    );
    let mut helper = main_return(local(0, root.clone()));
    helper.name = "copy".into();
    helper.total = true;
    helper.params = vec![0];
    helper.locals = vec![Local {
        name: "v".into(),
        ty: root.clone(),
        mutable: false,
    }];
    assert_eq!(signature_words(&helper).unwrap(), 32);
    let mut main = main_return(expr(
        Ty::U64,
        ExprKind::Index(
            Box::new(field(&array, local(0, root.clone()), 1)),
            Box::new(integer(&Ty::U64, 29)),
        ),
    ));
    main.locals = vec![decl(root.clone())];
    main.blocks[0].statements = vec![Statement::Call {
        dest: 0,
        function: "copy".into(),
        args: vec![value],
    }];
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    link(
        &object_program(
            &Program {
                functions: vec![main, helper.clone()],
            },
            |_, _| false,
        )
        .unwrap(),
        &target,
    )
    .unwrap();
    assert_eq!(
        rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 100000)
            .unwrap()
            .exit_arg,
        u64::MAX
    );
    assert_eq!(Command::new(&target).status().unwrap().code(), Some(255));
    let full = record_ty("Full", &[("data", Ty::Array(Box::new(Ty::U64), 32))]);
    helper.ret = full.clone();
    helper.locals[0].ty = full;
    assert!(signature_words(&helper).is_err());
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_array_field_rhs_snapshot_before_effectful_index_and_relative_store() {
    let source = "
      struct Buffer{ data:[i64;3],tail:i64 }
      struct State{ ready:bool,buffer:Buffer }
      #[total] fn index(a:&mut [i64;1])->u64 ensures{(*a)[0]==7 && result==1}
      {(*a)[0]=7;return 1;}
      fn main()->i64 ensures{result==-301} {
        let mut a:[i64;1]=[-301];
        let mut state:State=new State{ready:true,buffer:new Buffer{data:[1,2,3],tail:9}};
        let saved:[i64;3]=state.buffer.data;
        state.buffer.data[index(&mut a)]=a[0];
        let after:[i64;3]=state.buffer.data;
        state.buffer.data=[5,6,7];
        assert(a[0]==7 && saved[1]==2 && state.ready && state.buffer.tail==9);
        assert(after[0]==1 && after[2]==3 && state.buffer.data[1]==6);
        return after[1];
      }
    ";
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let report = rable_logic::verify(&p);
    let sealed = report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings));
    let tmp = tempfile::tempdir().unwrap();
    let target = tmp.path().join("main");
    emit_elf(&sealed, &target).unwrap();
    let expected = rable_semantics::execute(&p, "main", &[], 100000);
    let model = rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 100000).unwrap();
    rable_semantics::compare_model_return(&expected, &model).unwrap();
    assert_eq!(model.exit_arg, (-301i64) as u64);
    rable_semantics::compare_linux_exit(
        &expected,
        Command::new(&target).status().unwrap().code().unwrap(),
    )
    .unwrap();
}

fn bit_value(ty: &Ty, word: u128) -> i128 {
    let width = ty.integer_width().unwrap();
    let modulus = 1u128 << width;
    let low = word & (modulus - 1);
    if ty.is_signed_integer() && low & (modulus >> 1) != 0 {
        low as i128 - modulus as i128
    } else {
        low as i128
    }
}
fn direct_bit_program(ty: &Ty, op: Option<BinOp>, left: i128, right: i128) -> Program {
    let right_ty = if matches!(op, Some(BinOp::Shl | BinOp::Shr)) {
        Ty::U64
    } else {
        ty.clone()
    };
    let result = if let Some(op) = op {
        bin(
            op,
            local(0, ty.clone()),
            local(1, right_ty.clone()),
            ty.clone(),
        )
    } else {
        expr(
            ty.clone(),
            ExprKind::Unary(UnOp::BitNot, Box::new(local(0, ty.clone()))),
        )
    };
    let mut helper = main_return(result);
    helper.name = "bits".into();
    helper.total = true;
    helper.params = vec![0];
    helper.locals = vec![Local {
        name: "a".into(),
        ty: ty.clone(),
        mutable: false,
    }];
    let mut args = vec![integer(ty, left)];
    if op.is_some() {
        helper.params.push(1);
        helper.locals.push(Local {
            name: "b".into(),
            ty: right_ty.clone(),
            mutable: false,
        });
        args.push(integer(&right_ty, right));
    }
    let mut main = main_return(local(0, ty.clone()));
    main.locals = vec![decl(ty.clone())];
    main.blocks[0].statements = vec![Statement::Call {
        dest: 0,
        function: "bits".into(),
        args,
    }];
    Program {
        functions: vec![main, helper],
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_bitwise_all_widths_and_signs_preserve_exact_finite_word_results() {
    let tmp = tempfile::tempdir().unwrap();
    let mut n = 0usize;
    for ty in [
        Ty::I8,
        Ty::I16,
        Ty::I32,
        Ty::I64,
        Ty::U8,
        Ty::U16,
        Ty::U32,
        Ty::U64,
    ] {
        let width = ty.integer_width().unwrap();
        let mask = (1u128 << width) - 1;
        let high = 1u128 << (width - 1);
        let a = 0xaaaaaaaaaaaaaaaau128 & mask;
        let b = 0x5555555555555555u128 & mask;
        // Independent expected finite-word arithmetic, not host signed
        // narrow shifts. The helper is compiled with real parameter words,
        // preventing constant-folding of the operations under test.
        let cases = [
            (Some(BinOp::BitAnd), a, high | 1, a & (high | 1)),
            (Some(BinOp::BitOr), a, b, a | b),
            (Some(BinOp::BitXor), mask, a, mask ^ a),
            (None, 0, 0, mask),
            (None, high, 0, mask ^ high),
            (Some(BinOp::Shl), high, 0, high),
            (Some(BinOp::Shl), mask, 1, (mask << 1) & mask),
            (Some(BinOp::Shl), 1, (width - 1) as u128, high),
            (Some(BinOp::Shl), high, (width - 1) as u128, 0),
            (Some(BinOp::Shr), high, 0, high),
            (
                Some(BinOp::Shr),
                high,
                (width - 1) as u128,
                if ty.is_signed_integer() { mask } else { 1 },
            ),
            (
                Some(BinOp::Shr),
                mask,
                1,
                if ty.is_signed_integer() {
                    mask
                } else {
                    mask >> 1
                },
            ),
        ];
        for (op, left, right, want) in cases {
            n += 1;
            let right = if matches!(op, Some(BinOp::Shl | BinOp::Shr)) {
                right as i128
            } else {
                bit_value(&ty, right)
            };
            let p = direct_bit_program(&ty, op, bit_value(&ty, left), right);
            let want = bit_value(&ty, want) as u64;
            let file = tmp.path().join(format!("case{n}"));
            link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
            let model = rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000)
                .unwrap_or_else(|e| panic!("{ty:?} {op:?} {left:x}/{right}: {e}"));
            assert_eq!(model.exit_arg, want, "{ty:?} {op:?} {left:x}/{right}");
            assert_eq!(
                Command::new(&file).status().unwrap().code(),
                Some(want as u8 as i32),
                "{ty:?} {op:?}"
            );
        }
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn direct_shift_count_guard_rejects_width_and_large_words_before_hardware_masking() {
    let tmp = tempfile::tempdir().unwrap();
    let mut n = 0;
    for ty in [
        Ty::I8,
        Ty::I16,
        Ty::I32,
        Ty::I64,
        Ty::U8,
        Ty::U16,
        Ty::U32,
        Ty::U64,
    ] {
        let width = ty.integer_width().unwrap();
        for op in [BinOp::Shl, BinOp::Shr] {
            for count in [i128::from(width), i128::from(width) + 1, u64::MAX as i128] {
                n += 1;
                let p = direct_bit_program(&ty, Some(op), 1, count);
                let file = tmp.path().join(format!("bad{n}"));
                link(&object_program(&p, |_, _| false).unwrap(), &file).unwrap();
                assert!(
                    Command::new(&file).status().unwrap().code().is_none(),
                    "{ty:?} {op:?} count {count}"
                );
            }
        }
    }
}

#[test]
fn shift_proof_and_fallback_are_separate_and_typed_malformed_dead_nodes_rejected() {
    let mut f = main_return(bin(
        BinOp::Shl,
        integer(&Ty::I8, 1),
        integer(&Ty::U64, 7),
        Ty::I8,
    ));
    let exact = bin(
        BinOp::Lt,
        integer(&Ty::U64, 7),
        integer(&Ty::U64, 8),
        Ty::Bool,
    );
    f.blocks[0].statements = vec![chk(3, CheckKind::Shift, exact)];
    assert!(ir(&f, |_| false).is_err());
    let text = ir(&f, |id| id == 3).unwrap();
    assert!(
        text.contains("trapz"),
        "independent native shift guard remains even with valid proof: {text}"
    );
    let mut bad = f.clone();
    bad.blocks[0].statements[0] = chk(3, CheckKind::Shift, pred(true));
    assert!(
        graph(&Program {
            functions: vec![bad]
        })
        .is_err()
    );
    for result in [
        bin(BinOp::BitAnd, pred(true), pred(false), Ty::Bool),
        bin(
            BinOp::BitOr,
            integer(&Ty::I8, 1),
            integer(&Ty::U8, 2),
            Ty::I8,
        ),
        bin(
            BinOp::BitXor,
            integer(&Ty::I8, 1),
            integer(&Ty::I8, 2),
            Ty::I64,
        ),
        bin(
            BinOp::Shl,
            integer(&Ty::I8, 1),
            integer(&Ty::I64, 7),
            Ty::I8,
        ),
        bin(
            BinOp::Shr,
            integer(&Ty::I16, 1),
            integer(&Ty::U64, 7),
            Ty::U16,
        ),
        expr(
            Ty::Bool,
            ExprKind::Unary(UnOp::BitNot, Box::new(pred(true))),
        ),
        expr(
            Ty::U16,
            ExprKind::Unary(UnOp::BitNot, Box::new(integer(&Ty::I16, 1))),
        ),
    ] {
        let mut bad = main_return(num(0));
        bad.locals.push(decl(result.ty.clone()));
        bad.blocks
            .push(bb(vec![assign(0, result)], Terminator::Return(num(0))));
        assert!(
            graph(&Program {
                functions: vec![bad]
            })
            .is_err(),
            "malformed unreachable bit operation"
        );
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_source_fixed_width_bits_and_shifts_native_reference_full_result() {
    let sources = [
        (
            "
          #[total] fn mask(a:i8,c:u64)->i8 requires{c<8} ensures{result==(a << c)}
          {return a << c;}
          fn main()->i8 ensures{result==-128} {return mask(1,7);}
        ",
            (-128i64) as u64,
        ),
        (
            "
          #[total] fn sign(a:i16,c:u64)->i16 requires{c<16} ensures{result==(a >> c)}
          {return a >> c;}
          fn main()->i16 ensures{result==-1} {return sign(-32768,15);}
        ",
            u64::MAX,
        ),
        (
            "
          #[total] fn rebuild(a:u64)->u64
            ensures{result==((a ^ (a >> 1)) | (a >> 1))}
          {return (a ^ (a >> 1)) | (a >> 1);}
          fn main()->u64 ensures{result==18446744073709551615} {
            let all:u64=~0;return rebuild(all);
          }
        ",
            u64::MAX,
        ),
        (
            "
          fn main()->u8 ensures{result==128} {
            let bits:u8=240;let low:u8=127;
            return (bits & ~low);
          }
        ",
            128,
        ),
    ];
    for (source, want) in sources {
        let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
        let report = rable_logic::verify(&p);
        let sealed = report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings));
        let tmp = tempfile::tempdir().unwrap();
        let target = tmp.path().join("main");
        emit_elf(&sealed, &target).unwrap();
        let expected = rable_semantics::execute(&p, "main", &[], 100000);
        let model = rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 100000).unwrap();
        rable_semantics::compare_model_return(&expected, &model).unwrap();
        assert_eq!(model.exit_arg, want);
        rable_semantics::compare_linux_exit(
            &expected,
            Command::new(&target).status().unwrap().code().unwrap(),
        )
        .unwrap();
    }
}

#[test]
fn source_bitwise_still_rejects_bad_counts_mixed_widths_and_ordinary_overflow() {
    for source in [
        "#[total] fn bad(a:u8,c:u64)->u8 requires{c==8}{return a << c;}",
        "#[total] fn bad(a:i64,c:u64)->i64 requires{c==64}{return a >> c;}",
        "fn main()->i8 {let x:i8=127;return x+1;}",
    ] {
        let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
        let report = rable_logic::verify(&p);
        assert!(report.verified.is_none());
        assert!(
            report
                .findings
                .iter()
                .any(|f| f.verdict == rable_logic::Verdict::Refuted),
            "{source}: {:?}",
            report.findings
        );
    }
    for source in [
        "fn main()->i8 {let a:i8=1;let b:u8=2;return a|b;}",
        "fn main()->i8 {let a:i8=1;let c:i64=2;return a << c;}",
        "fn main()->bool {return ~true;}",
    ] {
        assert!(
            rable_mir::lower(&rable_syntax::parse(source).unwrap()).is_err(),
            "{source}"
        );
    }
}

fn owned_record_cell_types() -> (Ty, Ty, Ty) {
    let cell = record_ty(
        "Cell",
        &[("count", Ty::I16), ("mark", Ty::U64), ("ready", Ty::Bool)],
    );
    let array = Ty::Array(Box::new(cell.clone()), 3);
    let table = record_ty(
        "Table",
        &[
            ("prefix", Ty::I64),
            ("cells", array.clone()),
            ("suffix", Ty::U64),
            ("empty", Ty::Array(Box::new(cell.clone()), 0)),
        ],
    );
    (cell, array, table)
}
fn owned_record_cell(cell: &Ty, n: i128, mark: i128, ready: bool) -> Expr {
    record(
        cell,
        vec![integer(&Ty::I16, n), integer(&Ty::U64, mark), pred(ready)],
    )
}
fn cell_index(cell: &Ty, array: Expr, index: Expr) -> Expr {
    expr(
        cell.clone(),
        ExprKind::Index(Box::new(array), Box::new(index)),
    )
}
fn array_cell_assignment(local: usize, index: Expr, value: Expr) -> Statement {
    Statement::Assign {
        place: Place::Index { local, index },
        value,
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn owned_record_array_cells_preserve_cell_stride_frame_and_deep_snapshot() {
    let (cell, array, table) = owned_record_cell_types();
    let a = expr(
        array.clone(),
        ExprKind::Array(vec![
            owned_record_cell(&cell, -301, 1, false),
            owned_record_cell(&cell, 2, 2, true),
            owned_record_cell(&cell, 3, 3, false),
        ]),
    );
    let table_value = record(
        &table,
        vec![
            num(-9),
            a.clone(),
            integer(&Ty::U64, 42),
            expr(
                Ty::Array(Box::new(cell.clone()), 0),
                ExprKind::Array(vec![]),
            ),
        ],
    );
    let read_table = |n| cell_index(&cell, field(&array, local(0, table.clone()), 1), num(n));
    let read_owned = |n| cell_index(&cell, local(2, array.clone()), num(n));
    let mut f = main_return(num(0));
    f.locals = vec![decl(table.clone()), decl(cell.clone()), decl(array.clone())];
    f.blocks[0].statements = vec![
        assign(0, table_value),
        assign(1, read_table(1)),
        assign(2, a),
        field_index_assign(
            0,
            vec![1],
            num(1),
            owned_record_cell(&cell, -32768, u64::MAX as i128, true),
        ),
        array_cell_assignment(2, num(0), read_owned(2)),
        field_index_assign(0, vec![1], num(2), read_table(0)),
    ];
    let cases = [
        (
            "updated signed",
            field(&Ty::I16, read_table(1), 0),
            (-32768i64) as u64,
        ),
        ("updated mark", field(&Ty::U64, read_table(1), 1), u64::MAX),
        ("updated flag", field(&Ty::Bool, read_table(1), 2), 1),
        ("saved cell", field(&Ty::U64, local(1, cell.clone()), 1), 2),
        (
            "left unchanged",
            field(&Ty::I16, read_table(0), 0),
            (-301i64) as u64,
        ),
        (
            "copied cell",
            field(&Ty::I16, read_table(2), 0),
            (-301i64) as u64,
        ),
        ("standalone copy", field(&Ty::U64, read_owned(0), 1), 3),
        ("standalone frame", field(&Ty::U64, read_owned(1), 1), 2),
        (
            "prefix",
            field(&Ty::I64, local(0, table.clone()), 0),
            (-9i64) as u64,
        ),
        ("suffix", field(&Ty::U64, local(0, table.clone()), 2), 42),
    ];
    let tmp = tempfile::tempdir().unwrap();
    for (name, result, want) in cases {
        f.ret = result.ty.clone();
        f.blocks[0].terminator = Terminator::Return(result);
        let file = tmp.path().join(name);
        link(&object(&f, |_| false).unwrap(), &file).unwrap();
        assert_eq!(
            rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000)
                .unwrap()
                .exit_arg,
            want,
            "{name}"
        );
        assert_eq!(
            Command::new(&file).status().unwrap().code(),
            Some(want as u8 as i32),
            "{name}"
        );
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn owned_record_array_empty_and_relative_bounds_trap_before_native_cell_access() {
    let (cell, array, table) = owned_record_cell_types();
    let empty = Ty::Array(Box::new(cell.clone()), 0);
    let cells = (0..3)
        .map(|i| owned_record_cell(&cell, i, i, false))
        .collect();
    let value = record(
        &table,
        vec![
            num(8),
            expr(array.clone(), ExprKind::Array(cells)),
            integer(&Ty::U64, 99),
            expr(empty.clone(), ExprKind::Array(vec![])),
        ],
    );
    for (field_no, ty, index) in [
        (1, array.clone(), num(-1)),
        (1, array.clone(), num(3)),
        (1, array.clone(), integer(&Ty::U64, u64::MAX as i128)),
        (3, empty.clone(), num(0)),
    ] {
        let mut f = main_return(field(
            &Ty::I16,
            cell_index(
                &cell,
                field(&ty, local(0, table.clone()), field_no),
                index.clone(),
            ),
            0,
        ));
        f.locals = vec![decl(table.clone())];
        f.blocks[0].statements = vec![assign(0, value.clone())];
        assert!(ir(&f, |_| false).unwrap().contains("trapz"));
        assert!(!run_main(&f, |_| false).status.success());
        f.ret = Ty::I64;
        f.blocks[0].terminator = Terminator::Return(num(1));
        f.blocks[0].statements.push(field_index_assign(
            0,
            vec![field_no],
            index,
            owned_record_cell(&cell, 2, 2, true),
        ));
        assert!(!run_main(&f, |_| false).status.success());
    }
    let mut f = main_return(expr(
        Ty::U64,
        ExprKind::Len(Box::new(field(&empty, local(0, table.clone()), 3))),
    ));
    f.locals = vec![decl(table)];
    f.blocks[0].statements = vec![assign(0, value)];
    assert_eq!(run_main(&f, |_| false).status.code(), Some(0));
}

#[test]
fn owned_record_array_native_layout_nominal_and_word_cap_are_exact() {
    let (cell, array, table) = owned_record_cell_types();
    assert_eq!(argument_words(&array), Ok(9));
    assert_eq!(record_words(&table), Ok(11));
    let empty = Ty::Array(Box::new(cell.clone()), 0);
    assert_eq!(argument_words(&empty), Ok(0));
    assert_eq!(aggregate_result_words(&empty), Ok(Some(0)));
    for n in [11, 33] {
        assert!(argument_words(&Ty::Array(Box::new(cell.clone()), n)).is_err());
    }
    let ten = Ty::Array(Box::new(cell.clone()), 10);
    let mut helper = main_return(local(0, ten.clone()));
    helper.name = "copy".into();
    helper.total = true;
    helper.locals = vec![
        Local {
            name: "cells".into(),
            ty: ten.clone(),
            mutable: false,
        },
        Local {
            name: "tag".into(),
            ty: Ty::U64,
            mutable: false,
        },
    ];
    helper.params = vec![0, 1];
    assert_eq!(signature_words(&helper), Ok(32));
    helper.locals.push(Local {
        name: "extra".into(),
        ty: Ty::Bool,
        mutable: false,
    });
    helper.params.push(2);
    assert!(signature_words(&helper).is_err());
    // Wrong nominal identity, immutable owner, and malformed typed literal
    // must not be hidden by literal-dead control flow.
    let other = record_ty(
        "OtherCell",
        &[("count", Ty::I16), ("mark", Ty::U64), ("ready", Ty::Bool)],
    );
    let mut f = main_return(num(0));
    f.locals = vec![decl(array.clone())];
    for value in [
        owned_record_cell(&other, 0, 0, false),
        owned_record_cell(&cell, 0, 0, false),
    ] {
        f.locals[0].mutable = false;
        f.blocks = vec![
            bb(
                vec![],
                Terminator::Branch {
                    condition: pred(false),
                    then_block: 1,
                    else_block: 2,
                },
            ),
            bb(
                vec![array_cell_assignment(0, num(0), value)],
                Terminator::Return(num(1)),
            ),
            bb(vec![], Terminator::Return(num(0))),
        ];
        assert!(object(&f, |_| false).is_err());
    }
    f.locals[0].mutable = true;
    f.blocks[1].statements = vec![assign(0, expr(array.clone(), ExprKind::Array(vec![])))];
    assert!(object(&f, |_| false).is_err());
    let conflicting = record_ty("Cell", &[("count", Ty::I64)]);
    f = main_return(num(0));
    f.locals = vec![decl(array), decl(Ty::Array(Box::new(conflicting), 0))];
    assert!(object(&f, |_| false).is_err());
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn owned_aggregate_sum_payload_snapshots_and_guards_preserve_full_words() {
    let cell = record_ty(
        "SumCell",
        &[("signed", Ty::I16), ("mark", Ty::U64), ("ready", Ty::Bool)],
    );
    let cells = Ty::Array(Box::new(cell.clone()), 2);
    let empty = Ty::Array(Box::new(cell.clone()), 0);
    let bytes = Ty::Array(Box::new(Ty::U16), 2);
    let ty = sum_ty(
        "AggregateReply",
        &[
            ("Empty", vec![]),
            ("Data", vec![cells.clone(), bytes.clone(), empty.clone()]),
            ("Error", vec![cell.clone()]),
        ],
    );
    let data = sum_variant(
        &ty,
        1,
        vec![
            expr(
                cells.clone(),
                ExprKind::Array(vec![
                    owned_record_cell(&cell, -301, u64::MAX as i128, true),
                    owned_record_cell(&cell, 99, 42, false),
                ]),
            ),
            expr(
                bytes.clone(),
                ExprKind::Array(vec![integer(&Ty::U16, 65535), integer(&Ty::U16, 7)]),
            ),
            expr(empty.clone(), ExprKind::Array(vec![])),
        ],
    );
    let err = sum_variant(&ty, 2, vec![owned_record_cell(&cell, -32768, 123, true)]);
    assert_eq!(sum_words(&ty), Ok(12));
    assert_eq!(sum_field(&ty, 1, 0).unwrap().0, 1);
    assert_eq!(sum_field(&ty, 1, 1).unwrap().0, 7);
    assert_eq!(sum_field(&ty, 1, 2).unwrap().1, 0);
    assert_eq!(sum_field(&ty, 2, 0).unwrap().0, 9);
    let mut f = main_return(num(0));
    f.locals = vec![
        decl(ty.clone()),
        decl(cells.clone()),
        decl(bytes.clone()),
        decl(empty.clone()),
    ];
    f.blocks[0].statements = vec![
        assign(0, data.clone()),
        assign(1, sum_payload(&cells, local(0, ty.clone()), 1, 0)),
        assign(2, sum_payload(&bytes, local(0, ty.clone()), 1, 1)),
        assign(3, sum_payload(&empty, local(0, ty.clone()), 1, 2)),
        assign(0, err),
    ];
    let cases = [
        (
            "saved signed",
            field(
                &Ty::I16,
                cell_index(&cell, local(1, cells.clone()), num(0)),
                0,
            ),
            (-301i64) as u64,
        ),
        (
            "saved mark",
            field(
                &Ty::U64,
                cell_index(&cell, local(1, cells.clone()), num(0)),
                1,
            ),
            u64::MAX,
        ),
        (
            "saved flag",
            field(
                &Ty::Bool,
                cell_index(&cell, local(1, cells.clone()), num(0)),
                2,
            ),
            1,
        ),
        (
            "saved later",
            field(
                &Ty::U64,
                cell_index(&cell, local(1, cells.clone()), num(1)),
                1,
            ),
            42,
        ),
        (
            "array payload",
            expr(
                Ty::U16,
                ExprKind::Index(Box::new(local(2, bytes)), Box::new(num(0))),
            ),
            65535,
        ),
        (
            "empty payload",
            expr(Ty::U64, ExprKind::Len(Box::new(local(3, empty.clone())))),
            0,
        ),
        (
            "active signed",
            field(&Ty::I16, sum_payload(&cell, local(0, ty.clone()), 2, 0), 0),
            (-32768i64) as u64,
        ),
        ("active tag", sum_tag(local(0, ty.clone())), 2),
        (
            "literal projection",
            field(
                &Ty::U64,
                cell_index(&cell, sum_payload(&cells, data, 1, 0), num(0)),
                1,
            ),
            u64::MAX,
        ),
    ];
    let dir = tempfile::tempdir().unwrap();
    for (name, result, want) in cases {
        f.ret = result.ty.clone();
        f.blocks[0].terminator = Terminator::Return(result);
        let file = dir.path().join(name);
        link(&object(&f, |_| false).unwrap(), &file).unwrap();
        assert_eq!(
            rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000)
                .unwrap()
                .exit_arg,
            want,
            "{name}"
        );
        assert_eq!(
            Command::new(&file).status().unwrap().code(),
            Some(want as u8 as i32)
        );
    }
    // The inactive empty aggregate has no words, but evaluation still traps,
    // rather than treating its known static length as authority to skip tag.
    f.ret = Ty::U64;
    f.blocks[0].terminator = Terminator::Return(expr(
        Ty::U64,
        ExprKind::Len(Box::new(sum_payload(&empty, local(0, ty.clone()), 1, 2))),
    ));
    assert!(ir(&f, |_| false).unwrap().contains("trapz"));
    assert!(!run_main(&f, |_| false).status.success());
}

#[test]
fn aggregate_sum_layout_cap_and_nominal_checks_do_not_widen_equality() {
    let record = record_ty("Payload", &[("x", Ty::I64)]);
    let array = Ty::Array(Box::new(record.clone()), 30);
    let sum = sum_ty(
        "Reply",
        &[("Ready", vec![array.clone()]), ("Empty", vec![])],
    );
    assert_eq!(sum_words(&sum), Ok(31));
    let mut helper = main_return(local(0, sum.clone()));
    helper.name = "pass".into();
    helper.total = true;
    helper.locals = vec![Local {
        name: "value".into(),
        ty: sum.clone(),
        mutable: false,
    }];
    helper.params = vec![0];
    assert_eq!(signature_words(&helper), Ok(32));
    helper.locals.push(Local {
        name: "extra".into(),
        ty: Ty::U8,
        mutable: false,
    });
    helper.params.push(1);
    assert!(signature_words(&helper).is_err());
    let value = sum_variant(&sum, 1, vec![]);
    assert!(
        object(
            &main_return(bin(BinOp::Eq, value.clone(), value, Ty::Bool)),
            |_| false
        )
        .is_err()
    );
    let conflict = record_ty("Payload", &[("x", Ty::U64)]);
    let mut f = main_return(num(0));
    f.locals = vec![decl(sum), decl(Ty::Array(Box::new(conflict), 0))];
    assert!(object(&f, |_| false).is_err());
    for ty in [
        sum_ty(
            "TooLarge",
            &[("Data", vec![Ty::Array(Box::new(record.clone()), 32)])],
        ),
        sum_ty(
            "Nested",
            &[(
                "Data",
                vec![Ty::Ref {
                    mutable: false,
                    inner: Box::new(Ty::Array(Box::new(Ty::I64), 1)),
                }],
            )],
        ),
    ] {
        assert!(sum_words(&ty).is_err());
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn verified_infeasible_scalar_and_aggregate_branches_keep_missing_check_ids_unproved() {
    for source in [
        "#[verified] #[total] fn main()->u64 ensures{result==42} {let a:[u64;1]=[42];let flag:bool=false;if flag{return a[0];}else{return 42;}}",
        "enum R{A(u64),B([u64;1])} #[verified] #[total] fn main()->u64 ensures{result==42}{let r=R::A(42);match r{R::A(v)=>{return v;},R::B(a)=>{return a[0];}}}",
        // Missing proof can also follow a modular call postcondition, not
        // merely a constant value visible to frontend branch pruning.
        "enum R{A(u64),B([u64;1])} #[total] fn source()->R ensures{is_variant(result,R::A)&&payload(result,R::A,0)==42}{return R::A(42);} #[verified] #[total] fn main()->u64 ensures{result==42}{let r=source();match r{R::A(v)=>{return v;},R::B(a)=>{return a[0];}}}",
    ] {
        let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
        let report = rable_logic::verify(&p);
        let token = report
            .verified
            .unwrap_or_else(|| panic!("{:?}", report.findings));
        let main = p.functions.iter().find(|f| f.name == "main").unwrap();
        let missing: Vec<_> = main
            .blocks
            .iter()
            .enumerate()
            .flat_map(|(block, b)| {
                b.statements.iter().filter_map(move |s| {
                    if let Statement::Check { id, .. } = s {
                        Some((block, *id))
                    } else {
                        None
                    }
                })
            })
            .filter(|(_, id)| !token.check_proved("main", *id))
            .collect();
        assert!(
            !missing.is_empty(),
            "fixture must require separately certified infeasible block"
        );
        assert!(
            missing
                .iter()
                .all(|(block, id)| token.block_unreachable("main", *block)
                    && !token.check_proved("main", *id))
        );
        assert!(!token.block_unreachable("main", main.entry));
        assert!(
            object_program(&p, |name, id| token.check_proved(name, id)).is_err(),
            "raw callback without block evidence remains strict"
        );
        let dir = tempfile::tempdir().unwrap();
        let target = dir.path().join("main");
        emit_elf(&token, &target).unwrap();
        let expected = rable_semantics::execute(&p, "main", &[], 100000);
        let observed =
            rable_semantics::model_linux_elf(&fs::read(&target).unwrap(), 100000).unwrap();
        rable_semantics::compare_model_return(&expected, &observed).unwrap();
        assert_eq!(observed.exit_arg, 42);
        assert_eq!(Command::new(&target).status().unwrap().code(), Some(42));
        // Each separate public ET_REL entry path uses the same exact token.
        emit_freestanding_object(&token, "main", &dir.path().join("closed.o")).unwrap();
        build_scalar_object(&token, "main", &dir.path().join("scalar.o")).unwrap();
    }
}

#[test]
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn certified_block_trap_dominates_effects_and_never_grants_a_check_fact() {
    // Test only the internal lowering mechanism with a hypothetical, incorrect
    // block certificate. The user-facing token cannot be constructed here.
    // Even if upstream proof evidence were wrong, this code must fail closed
    // before a write or subsequent read/return rather than treating an
    // omitted check as proof. Raw object_program still refuses this check.
    let mut f = main_return(num(0));
    let array = Ty::Array(Box::new(Ty::I64), 1);
    f.locals = vec![decl(array.clone())];
    f.blocks[0].statements = vec![
        assign(0, expr(array.clone(), ExprKind::Array(vec![num(42)]))),
        chk(9, CheckKind::Bounds, bounded(num(0), 1)),
    ];
    f.blocks[0].terminator = Terminator::Return(expr(
        Ty::I64,
        ExprKind::Index(Box::new(local(0, array)), Box::new(num(0))),
    ));
    assert!(object(&f, |_| false).is_err());
    let mut func = ir::Function::new();
    func.signature
        .returns
        .push(ir::AbiParam::new(ir::types::I64));
    let mut ctx = FunctionBuilderContext::new();
    lower::function_with_admission(
        FunctionBuilder::new(&mut func, &mut ctx),
        &f,
        |_| false,
        |block| block == 0,
        &BTreeMap::new(),
    )
    .unwrap();
    let text = func.display().to_string();
    let trap = text.find("trapz").unwrap();
    let store = text.find("stack_store").unwrap();
    assert!(trap < store, "first block effect must follow trap: {text}");
    assert_eq!(
        text.matches("trapz").count(),
        2,
        "absent proof must not erase the index guard: {text}"
    );
    let p = Program {
        functions: vec![f.clone()],
    };
    let bytes = object_for_graph(
        &p,
        graph(&p).unwrap(),
        NativeTarget::Linux,
        |_, _| false,
        |_, block| block == 0,
    )
    .unwrap();
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("traps");
    link(&bytes, &file).unwrap();
    assert!(!Command::new(&file).status().unwrap().success());
    assert!(rable_semantics::model_linux_elf(&fs::read(&file).unwrap(), 100000).is_err());
    f.blocks[0].statements[1] = chk(9, CheckKind::Bounds, num(1));
    let malformed = Program { functions: vec![f] };
    assert!(
        graph(&malformed).is_err(),
        "typed predicate validation is global"
    );
}

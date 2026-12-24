use rable_mir::*;
use rable_syntax as ast;

fn parse(s: &str) -> ast::Program {
    ast::parse(s).expect("fixture parses")
}
fn expr(s: &str) -> ast::Expr {
    let p = parse(&format!("fn expr()->i64{{return {s};}}"));
    let ast::StmtKind::Return(Some(e)) = &p.functions[0].body[0].kind else {
        panic!()
    };
    e.clone()
}
fn decl(name: &str, ty: ast::Type, value: &str) -> ast::ConstDecl {
    ast::ConstDecl {
        name: name.into(),
        ty,
        value: expr(value),
        span: Span::default(),
    }
}
fn with_constants(source: &str, constants: Vec<ast::ConstDecl>) -> ast::Program {
    let mut p = parse(source);
    p.constants = constants;
    p
}
fn fail(p: &ast::Program, needle: &str) {
    let d = lower(p).unwrap_err();
    assert!(
        d.iter().any(|d| d.message.contains(needle)),
        "expected {needle:?}, got {d:?}"
    );
}
fn literal_result(p: &ast::Program, ty: Ty, kind: ExprKind) {
    let m = lower(p).unwrap();
    let f = &m.functions[0];
    assert!(
        f.locals.is_empty() && f.blocks[0].statements.is_empty(),
        "constant should not allocate or execute"
    );
    assert_eq!(
        f.blocks[0].terminator,
        Terminator::Return(Expr { ty, kind })
    );
    assert_eq!(decode_program(&encode_program(&m).unwrap()).unwrap(), m);
}

#[test]
fn exact_all_scalar_widths_and_bool_fold_to_existing_literal_mir() {
    for (spelling, ty, expected, value, result) in [
        ("i8", ast::Type::I8, Ty::I8, "-128", -128i128),
        ("i16", ast::Type::I16, Ty::I16, "-32768", -32768),
        ("i32", ast::Type::I32, Ty::I32, "-2147483648", -2147483648),
        (
            "i64",
            ast::Type::I64,
            Ty::I64,
            "-9223372036854775808",
            i64::MIN as i128,
        ),
        ("u8", ast::Type::U8, Ty::U8, "255", 255),
        ("u16", ast::Type::U16, Ty::U16, "65535", 65535),
        ("u32", ast::Type::U32, Ty::U32, "4294967295", 4294967295),
        (
            "u64",
            ast::Type::U64,
            Ty::U64,
            "18446744073709551615",
            u64::MAX as i128,
        ),
    ] {
        let p = with_constants(
            &format!("fn f()->{spelling}{{return VALUE;}}"),
            vec![decl("VALUE", ty, value)],
        );
        literal_result(&p, expected, ExprKind::Int(result));
    }
    let p = with_constants(
        "fn f()->bool{return VALUE;}",
        vec![decl("VALUE", ast::Type::Bool, "!(1<0)")],
    );
    literal_result(&p, Ty::Bool, ExprKind::Bool(true));
}
#[test]
fn forward_dependencies_and_finite_bitwise_cast_semantics() {
    let p = with_constants(
        "fn f()->u8{return OUT;}",
        vec![
            decl("OUT", ast::Type::U8, "(MASK | 3) & ~4"),
            decl("MASK", ast::Type::U8, "1 << COUNT"),
            decl("COUNT", ast::Type::U64, "3+1"),
        ],
    );
    literal_result(&p, Ty::U8, ExprKind::Int(19));
    for (ty, spelling, expected, source, n) in [
        (ast::Type::I8, "i8", Ty::I8, "127 << 1", -2),
        (ast::Type::I8, "i8", Ty::I8, "-128 >> 7", -1),
        (ast::Type::I8, "i8", Ty::I8, "~0", -1),
        (ast::Type::U8, "u8", Ty::U8, "~0", 255),
        (ast::Type::U8, "u8", Ty::U8, "128 >> 7", 1),
        (ast::Type::I16, "i16", Ty::I16, "cast::<i16>(-7)", -7),
        (ast::Type::U64, "u64", Ty::U64, "1<<63", 1i128 << 63),
        (ast::Type::I64, "i64", Ty::I64, "1<<63", i64::MIN as i128),
        (ast::Type::I8, "i8", Ty::I8, "-7%3", -1),
    ] {
        literal_result(
            &with_constants(
                &format!("fn f()->{spelling}{{return C;}}"),
                vec![decl("C", ty, source)],
            ),
            expected,
            ExprKind::Int(n),
        );
    }
}

#[test]
fn failures_are_checked_even_unused_and_lazy_bool_only_skips_evaluation() {
    for (ty, source, needle) in [
        (ast::Type::U8, "255+1", "overflow"),
        (ast::Type::U8, "0-1", "overflow"),
        (ast::Type::I8, "-128/-1", "overflow"),
        (ast::Type::I8, "-128%-1", "overflow"),
        (ast::Type::I8, "1/0", "zero"),
        (
            ast::Type::U64,
            "18446744073709551615*18446744073709551615",
            "overflow",
        ),
        (ast::Type::U8, "cast::<u8>(256)", "overflow"),
        (ast::Type::U8, "1<<8", "declared width 8"),
        (ast::Type::U8, "1>>18446744073709551615", "declared width 8"),
        (ast::Type::U8, "1<<-1", "negation"),
        (ast::Type::U8, "true", "expected U8"),
        (ast::Type::U8, "unknown()", "unsupported expression"),
        (ast::Type::Bool, "false&&7", "cannot be represented as Bool"),
        (ast::Type::Bool, "false&&MISSING", "unknown constant"),
        (
            ast::Type::Bool,
            "false&&(1+true==0)",
            "exact integer operands",
        ),
    ] {
        fail(
            &with_constants("fn f(){}", vec![decl("C", ty, source)]),
            needle,
        );
    }
    for (value, b) in [
        ("false&&(1/0==0)", false),
        ("true||(1%0==0)", true),
        ("false&&(cast::<u8>(256)==0)", false),
    ] {
        let p = with_constants(
            "fn f()->bool{return C;}",
            vec![decl("C", ast::Type::Bool, value)],
        );
        literal_result(&p, Ty::Bool, ExprKind::Bool(b));
    }
    let p = with_constants(
        "fn f(){}",
        vec![
            decl("A", ast::Type::Bool, "false&&B"),
            decl("B", ast::Type::Bool, "A"),
        ],
    );
    fail(&p, "dependency cycle");
    let p = with_constants("fn f(){}", vec![decl("A", ast::Type::U8, "A")]);
    fail(&p, "dependency cycle");
    let p = with_constants(
        "fn f(){}",
        vec![decl("A", ast::Type::U8, "1"), decl("A", ast::Type::U8, "2")],
    );
    fail(&p, "conflicting constant name");
    let p = with_constants("fn A(){}", vec![decl("A", ast::Type::U8, "1")]);
    fail(&p, "conflicting constant name");
    let p = with_constants(
        "fn f()->u16{return C;}",
        vec![decl("C", ast::Type::U8, "1")],
    );
    fail(&p, "expected U16, found U8");
}
#[test]
fn named_capacities_exact_u64_and_independent_of_value_shadowing() {
    let mut p = with_constants(
        "fn f(CAP:u8)->u8{let a:[u8;2]=[1,2];return a[1]+CAP;}",
        vec![decl("CAP", ast::Type::U64, "2")],
    );
    let ast::StmtKind::Let { ty, .. } = &mut p.functions[0].body[0].kind else {
        panic!()
    };
    *ty = Some(ast::Type::ArrayConst(Box::new(ast::Type::U8), "CAP".into()));
    let m = lower(&p).unwrap();
    let a = m.functions[0]
        .locals
        .iter()
        .find(|l| l.name == "a")
        .unwrap();
    assert_eq!(a.ty, Ty::Array(Box::new(Ty::U8), 2));
    p.constants[0].ty = ast::Type::U8;
    fail(&p, "exact u64");
    p.constants.clear();
    fail(&p, "unknown array capacity constant");
    let mut p = with_constants(
        "struct S{data:[u16;2],flag:bool} fn f(a:S)->u64{return a.data.len();}",
        vec![decl("CAP", ast::Type::U64, "2")],
    );
    p.structs[0].fields[0].ty = ast::Type::ArrayConst(Box::new(ast::Type::U16), "CAP".into());
    let m = lower(&p).unwrap();
    assert_eq!(
        m.functions[0].locals[0].ty.record_layout().unwrap().words,
        3
    );
    p.constants[0].value = expr("0");
    let m = lower(&p).unwrap();
    assert_eq!(
        m.functions[0].locals[0].ty.record_layout().unwrap().words,
        1
    );
    p.constants[0].value = expr("33");
    fail(&p, "length exceeds 32");
}
#[test]
fn lexical_parameter_let_block_quantifier_and_match_shadowing() {
    let constants = vec![decl("C", ast::Type::U8, "7")];
    let p = with_constants("fn f(C:u8)->u8{return C;}", constants.clone());
    let m = lower(&p).unwrap();
    assert!(
        matches!(&m.functions[0].blocks[0].terminator,Terminator::Return(e) if e.kind==ExprKind::Local(0))
    );
    let p = with_constants(
        "fn f()->u8{let C:u8=C;if true{let C:u8=1;assert(C==1);}return C;}",
        constants.clone(),
    );
    let m = lower(&p).unwrap();
    assert!(
        matches!(&m.functions[0].blocks[0].statements[0],Statement::Assign{value,..} if value.kind==ExprKind::Int(7)&&value.ty==Ty::U8)
    );
    let p = with_constants(
        "fn f()->u8{if true{let C:u8=1;assert(C==1);}return C;}",
        constants.clone(),
    );
    let m = lower(&p).unwrap();
    assert!(
        m.functions[0]
            .blocks
            .iter()
            .any(|b| matches!(&b.terminator,Terminator::Return(e) if e.kind==ExprKind::Int(7)))
    );
    let p = with_constants(
        "fn f()->u8 ensures{forall C:u8 in 0..C {C<8}} {return C;}",
        constants.clone(),
    );
    let m = lower(&p).unwrap();
    let ExprKind::Quantifier {
        local, upper, body, ..
    } = &m.functions[0].ensures[0].kind
    else {
        panic!()
    };
    assert_eq!(upper.kind, ExprKind::Int(7));
    assert!(
        matches!(&body.kind,ExprKind::Binary(BinOp::Lt,left,_) if left.kind==ExprKind::Local(*local))
    );
    let p = with_constants(
        "enum E{A(u8)} fn f(x:E)->u8{match x{E::A(C)=>{return C;}}}",
        constants,
    );
    let m = lower(&p).unwrap();
    assert!(m.functions[0].blocks.iter().any(
        |b| matches!(&b.terminator,Terminator::Return(e) if matches!(e.kind,ExprKind::Local(_)))
    ));
}
#[test]
fn constants_are_not_mutable_or_borrowable_and_typed_nodes_are_checked() {
    for (source, needle) in [
        ("fn f(){C=1;}", "assignment target"),
        ("fn f(){let r=&C;}", "whole owned local"),
        (
            "fn f()->u8 ensures{old(C)==result}{return C;}",
            "old expects",
        ),
    ] {
        fail(
            &with_constants(source, vec![decl("C", ast::Type::U8, "7")]),
            needle,
        );
    }
    let mut p = parse("fn f()->u8{return 0;}");
    let ast::StmtKind::Return(Some(e)) = &mut p.functions[0].body[0].kind else {
        panic!()
    };
    e.kind = ast::ExprKind::ConstValue {
        ty: ast::Type::U8,
        value: ast::ConstScalar::Int(255),
    };
    literal_result(&p, Ty::U8, ExprKind::Int(255));
    let ast::StmtKind::Return(Some(e)) = &mut p.functions[0].body[0].kind else {
        panic!()
    };
    e.kind = ast::ExprKind::ConstValue {
        ty: ast::Type::U8,
        value: ast::ConstScalar::Int(256),
    };
    fail(&p, "cannot be represented as U8");
    let ast::StmtKind::Return(Some(e)) = &mut p.functions[0].body[0].kind else {
        panic!()
    };
    e.kind = ast::ExprKind::ConstValue {
        ty: ast::Type::Unit,
        value: ast::ConstScalar::Bool(true),
    };
    fail(&p, "scalar integer or bool");
}
#[test]
fn module_const_aliases_are_hygienic_and_private_imports_fail() {
    let root = || {
        let mut file = ast::parse_module("mod child;").unwrap();
        file.public.insert("CAP".into());
        file.program
            .constants
            .push(decl("CAP", ast::Type::U64, "8"));
        ModuleUnit {
            path: vec![],
            file,
            offset: 0,
        }
    };
    let child = || {
        let mut file=ast::parse_module("use crate::CAP as SIZE; fn f(CAP:u8)->u64{let SIZE:u64=SIZE;let a:[u8;8]=[0,0,0,0,0,0,0,0];return SIZE+a.len();}").unwrap();
        let ast::StmtKind::Let { ty, .. } = &mut file.program.functions[0].body[1].kind else {
            panic!()
        };
        *ty = Some(ast::Type::ArrayConst(
            Box::new(ast::Type::U8),
            "SIZE".into(),
        ));
        ModuleUnit {
            path: vec!["child".into()],
            file,
            offset: 300,
        }
    };
    let flat = resolve_modules(&[root(), child()]).unwrap();
    assert!(flat.constants[0].name.starts_with("__rable_module_const_"));
    let m = lower(&flat).unwrap();
    let f = &m.functions[0];
    assert!(
        matches!(&f.blocks[0].statements[0],Statement::Assign{value,..} if value.ty==Ty::U64&&value.kind==ExprKind::Int(8))
    );
    assert_eq!(
        f.locals.iter().find(|x| x.name == "a").unwrap().ty,
        Ty::Array(Box::new(Ty::U8), 8)
    );
    let mut r = root();
    r.file.public.clear();
    let errs = resolve_modules(&[r, child()]).unwrap_err();
    assert!(errs[0].message.contains("private") && errs[0].span.start >= 300);
    let mut r = root();
    r.file.program.constants[0].value = expr("0-1");
    let errs = lower(&resolve_modules(&[r, child()]).unwrap()).unwrap_err();
    assert!(errs[0].message.contains("overflow"));
}
#[test]
fn generic_helper_uses_named_capacity_and_const_dependency_budget() {
    let mut p = with_constants(
        "#[total] fn first<T>(a:[T;2])->T{return a[INDEX];} fn main()->u8{return first::<u8>([10,20]);}",
        vec![
            decl("N", ast::Type::U64, "2"),
            decl("INDEX", ast::Type::U64, "1"),
        ],
    );
    p.functions[0].params[0].ty =
        ast::Type::ArrayConst(Box::new(ast::Type::Named("T".into(), vec![])), "N".into());
    let m = lower(&p).unwrap();
    let f = m
        .functions
        .iter()
        .find(|f| f.name.starts_with("__rable_mono_fn_"))
        .unwrap();
    assert_eq!(f.locals[0].ty, Ty::Array(Box::new(Ty::U8), 2));
    let cs = (0..135)
        .map(|i| {
            decl(
                &format!("C{i:03}"),
                ast::Type::U8,
                if i == 134 {
                    "0".into()
                } else {
                    format!("C{:03}", i + 1)
                }
                .as_str(),
            )
        })
        .collect();
    fail(&with_constants("fn f(){}", cs), "depth limit");
}

#[test]
fn parsed_constant_source_named_capacity_and_bitwise_contract_crosscheck() {
    let source = "const CAP:u64=3; const MASK:u8=1<<SHIFT; const SHIFT:u64=7; const INDEX:u64=1; struct Buf{data:[u8;CAP],count:u64} #[total] fn set(x:Buf)->Buf ensures{result.data[INDEX]==MASK&&result.count==old(x).count}{let mut s=x;s.data[INDEX]=MASK;return s;} fn main()->u8{let CAP:u8=1;let a:[u8;CAP]=[0,0,0];let b=new Buf{data:a,count:0};return set(b).data[INDEX]+CAP;}";
    let ast = ast::parse(source).unwrap();
    let m = lower(&ast).unwrap();
    let f = &m.functions[0];
    assert_eq!(f.ret.record_layout().unwrap().words, 4);
    assert!(f.blocks[0].statements.iter().any(|s|matches!(s,Statement::Assign{place:Place::FieldIndex{path,index,..},..} if path==&[0]&&index.kind==ExprKind::Int(1)&&index.ty==Ty::U64)));
    let ExprKind::Binary(BinOp::And, left, _) = &f.ensures[0].kind else {
        panic!()
    };
    assert!(
        matches!(&left.kind,ExprKind::Binary(BinOp::Eq,_,mask) if mask.ty==Ty::U8&&mask.kind==ExprKind::Int(128))
    );
    let main = &m.functions[1];
    assert_eq!(
        main.locals.iter().find(|l| l.name == "a").unwrap().ty,
        Ty::Array(Box::new(Ty::U8), 3)
    );
    assert_eq!(decode_program(&encode_program(&m).unwrap()).unwrap(), m);
}
#[test]
fn parsed_modules_import_constant_capacity_and_visibility_with_exact_hygiene() {
    let root = "mod child; pub const CAP:u64=2; const PRIVATE:u64=4;";
    let child = "use crate::CAP as SIZE; const NEXT:u64=SIZE+1; pub fn run(CAP:u8)->u64{let SIZE:u64=SIZE;let a:[u8;SIZE]=[1,2];return SIZE+a.len()+NEXT;}";
    let flat = resolve_modules(&[
        ModuleUnit {
            path: vec![],
            offset: 0,
            file: ast::parse_module(root).unwrap(),
        },
        ModuleUnit {
            path: vec!["child".into()],
            offset: 100,
            file: ast::parse_module(child).unwrap(),
        },
    ])
    .unwrap();
    let m = lower(&flat).unwrap();
    let f = &m.functions[0];
    assert!(
        matches!(&f.blocks[0].statements[0],Statement::Assign{value,..} if value.ty==Ty::U64&&value.kind==ExprKind::Int(2))
    );
    assert_eq!(
        f.locals.iter().find(|l| l.name == "a").unwrap().ty,
        Ty::Array(Box::new(Ty::U8), 2)
    );
    let err = resolve_modules(&[
        ModuleUnit {
            path: vec![],
            offset: 0,
            file: ast::parse_module(root).unwrap(),
        },
        ModuleUnit {
            path: vec!["child".into()],
            offset: 100,
            file: ast::parse_module("use crate::PRIVATE;").unwrap(),
        },
    ])
    .unwrap_err();
    assert!(err[0].message.contains("private") && err[0].span.start == 100);
}
#[test]
fn parsed_cross_module_cycle_and_precise_initializer_error() {
    let flat = resolve_modules(&[
        ModuleUnit {
            path: vec![],
            offset: 0,
            file: ast::parse_module("mod a; mod b;").unwrap(),
        },
        ModuleUnit {
            path: vec!["a".into()],
            offset: 100,
            file: ast::parse_module("use crate::b::B; pub const A:bool=false&&B;").unwrap(),
        },
        ModuleUnit {
            path: vec!["b".into()],
            offset: 200,
            file: ast::parse_module("use crate::a::A; pub const B:bool=A;").unwrap(),
        },
    ])
    .unwrap();
    let error = lower(&flat).unwrap_err();
    assert!(error[0].message.contains("dependency cycle"));
    let child = "const BAD:u8=255+1;";
    let flat = resolve_modules(&[
        ModuleUnit {
            path: vec![],
            offset: 0,
            file: ast::parse_module("mod a;").unwrap(),
        },
        ModuleUnit {
            path: vec!["a".into()],
            offset: 200,
            file: ast::parse_module(child).unwrap(),
        },
    ])
    .unwrap();
    let d = lower(&flat).unwrap_err();
    assert!(d[0].message.contains("overflow"));
    assert_eq!(&child[d[0].span.start - 200..d[0].span.end - 200], "255+1");
}

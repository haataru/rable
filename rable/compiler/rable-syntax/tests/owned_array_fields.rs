use rable_syntax::{BinOp, ExprKind, StmtKind, Type, parse_module};

#[test]
fn nested_record_array_types_projection_index_and_length_preserve_spans() {
    let source = r#"
struct Inner {data:[u16;4]}
struct State {inner:Inner,stamp:i64}
fn read(s:State,i:u64)->u16
    requires {i<s.inner.data.len()}
    ensures {result==old(s).inner.data[i]}
{return s.inner.data[i];}
"#;
    let file = parse_module(source).unwrap();
    let data = &file.program.structs[0].fields[0];
    assert_eq!(data.ty, Type::Array(Box::new(Type::U16), 4));
    assert_eq!(&source[data.span.start..data.span.end], "data:[u16;4]");
    let f = &file.program.functions[0];
    let ExprKind::Binary(BinOp::Lt, _, len) = &f.requires[0].kind else {
        panic!()
    };
    assert!(
        matches!(&len.kind,ExprKind::Len(base) if matches!(&base.kind,ExprKind::Field(inner,name) if name=="data" && matches!(inner.kind,ExprKind::Field(_,_))))
    );
    assert_eq!(&source[len.span.start..len.span.end], "s.inner.data.len()");
    let ExprKind::Binary(BinOp::Eq, _, indexed) = &f.ensures[0].kind else {
        panic!()
    };
    assert!(
        matches!(&indexed.kind,ExprKind::Index(base,index) if index.kind==ExprKind::Var("i".into()) && matches!(&base.kind,ExprKind::Field(inner,name) if name=="data" && matches!(&inner.kind,ExprKind::Field(root,name) if name=="inner" && matches!(root.kind,ExprKind::Old(_)))))
    );
    assert_eq!(
        &source[indexed.span.start..indexed.span.end],
        "old(s).inner.data[i]"
    );
}

#[test]
fn owned_array_assignment_keeps_relative_index_and_rhs_expression_separate() {
    let source = "fn f(mut state:State,mut aux:[i64;1]) {state.inner.data[index(&mut aux)]=rhs(&mut aux);state.inner.data=[1,2];}";
    let f = parse_module(source).unwrap().program.functions.remove(0);
    let StmtKind::Assign { target, value } = &f.body[0].kind else {
        panic!()
    };
    let ExprKind::Index(base, index) = &target.kind else {
        panic!()
    };
    assert!(
        matches!(&base.kind,ExprKind::Field(inner,name) if name=="data" && matches!(&inner.kind,ExprKind::Field(root,name) if name=="inner" && root.kind==ExprKind::Var("state".into())))
    );
    assert!(
        matches!(&index.kind,ExprKind::Call(name,args) if name=="index" && matches!(args[0].kind,ExprKind::Borrow{mutable:true,..}))
    );
    assert!(
        matches!(&value.kind,ExprKind::Call(name,args) if name=="rhs" && matches!(args[0].kind,ExprKind::Borrow{mutable:true,..}))
    );
    assert_eq!(
        &source[target.span.start..target.span.end],
        "state.inner.data[index(&mut aux)]"
    );
    assert_eq!(&source[value.span.start..value.span.end], "rhs(&mut aux)");
    assert!(
        matches!(&f.body[1].kind,StmtKind::Assign{target,value} if matches!(target.kind,ExprKind::Field(_,_)) && matches!(value.kind,ExprKind::Array(_)))
    );
}

#[test]
fn zero_extent_is_a_type_not_an_implicit_one_cell_array() {
    let file=parse_module("struct Empty { cells:[i8;0], flag:bool } fn f()->Empty {return new Empty{cells:[],flag:true};}").unwrap();
    assert_eq!(
        file.program.structs[0].fields[0].ty,
        Type::Array(Box::new(Type::I8), 0)
    );
    let StmtKind::Return(Some(e)) = &file.program.functions[0].body[0].kind else {
        panic!()
    };
    assert!(
        matches!(&e.kind,ExprKind::Record{fields,..} if matches!(&fields[0].1.kind,ExprKind::Array(values) if values.is_empty()))
    );
}

#[test]
fn paired_owned_array_field_sources_parse_before_verification() {
    fn check(path: &std::path::Path) -> usize {
        if path.is_dir() {
            return std::fs::read_dir(path)
                .unwrap()
                .map(|e| check(&e.unwrap().path()))
                .sum();
        }
        if path.extension().is_none_or(|ext| ext != "rb") {
            return 0;
        }
        let source = std::fs::read_to_string(path).unwrap();
        parse_module(&source).unwrap_or_else(|e| panic!("{}: {e:?}", path.display()));
        1
    }
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../src/formal/lean/fixtures/owned-record-arrays");
    assert_eq!(check(&root), 19);
}

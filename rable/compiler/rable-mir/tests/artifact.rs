use rable_mir::*;

fn expr(ty: Ty, kind: ExprKind) -> Expr {
    Expr { ty, kind }
}
fn num(n: i128) -> Expr {
    expr(Ty::I64, ExprKind::Int(n))
}
fn flag(b: bool) -> Expr {
    expr(Ty::Bool, ExprKind::Bool(b))
}
fn boxed(n: i128) -> Box<Expr> {
    Box::new(num(n))
}
fn empty_function(name: &str) -> Function {
    Function {
        name: name.into(),
        locals: vec![],
        params: vec![],
        ret: Ty::Unit,
        entry: 0,
        blocks: vec![],
        requires: vec![],
        ensures: vec![],
        total: false,
        verified: false,
    }
}
fn minimal() -> Program {
    Program {
        functions: vec![empty_function("f")],
    }
}
fn roundtrip(p: &Program) -> Vec<u8> {
    let encoded = encode_program(p).unwrap();
    assert_eq!(encoded, encode_program(p).unwrap());
    let decoded = decode_program(&encoded).unwrap();
    assert_eq!(&decoded, p);
    assert_eq!(encode_program(&decoded).unwrap(), encoded);
    encoded
}

fn all_variants() -> Program {
    // Deliberately structural, not an admitted executable program. Test
    // exact representation of all variants independently of type checking.
    let types = vec![
        Ty::I8,
        Ty::I16,
        Ty::I32,
        Ty::I64,
        Ty::U8,
        Ty::U16,
        Ty::U32,
        Ty::U64,
        Ty::Bool,
        Ty::Unit,
        Ty::Array(Box::new(Ty::U16), 0),
        Ty::Array(Box::new(Ty::Bool), usize::MAX),
        Ty::Slice(Box::new(Ty::U8)),
        Ty::Record {
            name: "R".into(),
            fields: vec![
                ("field".into(), Ty::Array(Box::new(Ty::I8), 3)),
                ("other".into(), Ty::Bool),
            ],
        },
        Ty::Enum {
            name: "E".into(),
            variants: vec!["A".into(), "B".into()],
        },
        Ty::Sum {
            name: "S".into(),
            variants: vec![
                ("None".into(), vec![]),
                ("Some".into(), vec![Ty::U8, Ty::I32]),
            ],
        },
        Ty::Ref {
            mutable: true,
            inner: Box::new(Ty::Slice(Box::new(Ty::I64))),
        },
        Ty::Ref {
            mutable: false,
            inner: Box::new(Ty::Array(Box::new(Ty::I64), 9)),
        },
    ];
    let mut xs = vec![
        num(i128::MIN),
        num(i128::MAX),
        flag(true),
        flag(false),
        expr(Ty::Unit, ExprKind::Unit),
        expr(Ty::I64, ExprKind::Local(usize::MAX)),
        expr(Ty::I64, ExprKind::Result),
        expr(Ty::I64, ExprKind::Old(7)),
        expr(Ty::U16, ExprKind::Cast(boxed(42))),
        expr(
            types[13].clone(),
            ExprKind::Record(vec![num(1), flag(false)]),
        ),
        expr(Ty::U8, ExprKind::Field(boxed(1), 17)),
        expr(types[14].clone(), ExprKind::EnumVariant(2)),
        expr(
            types[15].clone(),
            ExprKind::SumVariant {
                variant: 1,
                fields: vec![num(3), num(4)],
            },
        ),
        expr(Ty::U64, ExprKind::SumTag(boxed(5))),
        expr(
            Ty::I64,
            ExprKind::SumField {
                base: boxed(6),
                variant: 1,
                field: 2,
            },
        ),
        expr(Ty::I64, ExprKind::Index(boxed(7), boxed(8))),
        expr(
            Ty::I64,
            ExprKind::SliceIndex {
                base: boxed(9),
                start: boxed(10),
                len: boxed(11),
                index: boxed(12),
            },
        ),
        expr(Ty::U64, ExprKind::Len(boxed(13))),
        expr(types[10].clone(), ExprKind::Array(vec![])),
        expr(
            types[11].clone(),
            ExprKind::Array(vec![flag(true), flag(false)]),
        ),
        expr(
            types[17].clone(),
            ExprKind::Borrow {
                mutable: false,
                local: 31,
            },
        ),
        expr(
            types[16].clone(),
            ExprKind::Borrow {
                mutable: true,
                local: 32,
            },
        ),
        expr(
            types[16].clone(),
            ExprKind::BorrowSlice {
                local: 33,
                start: boxed(14),
                len: boxed(15),
            },
        ),
        expr(
            types[16].clone(),
            ExprKind::BorrowSharedSubslice {
                parent: 36,
                start: boxed(14),
                len: boxed(15),
            },
        ),
        expr(
            types[16].clone(),
            ExprKind::BorrowExclusiveSubslice {
                parent: 37,
                start: boxed(14),
                len: boxed(15),
            },
        ),
        expr(Ty::Bool, ExprKind::ValueEq(boxed(14), boxed(15))),
        expr(Ty::I64, ExprKind::Deref(boxed(16))),
        expr(
            Ty::Bool,
            ExprKind::Quantifier {
                universal: true,
                local: 34,
                lower: boxed(17),
                upper: boxed(18),
                body: Box::new(flag(true)),
            },
        ),
        expr(
            Ty::Bool,
            ExprKind::Quantifier {
                universal: false,
                local: 35,
                lower: boxed(19),
                upper: boxed(20),
                body: Box::new(flag(false)),
            },
        ),
        expr(
            Ty::Bool,
            ExprKind::Fits {
                ty: Ty::U64,
                value: boxed(21),
            },
        ),
    ];
    for op in [
        BinOp::Add,
        BinOp::Sub,
        BinOp::Mul,
        BinOp::Div,
        BinOp::Rem,
        BinOp::Eq,
        BinOp::Ne,
        BinOp::Lt,
        BinOp::Le,
        BinOp::Gt,
        BinOp::Ge,
        BinOp::And,
        BinOp::Or,
        BinOp::BitAnd,
        BinOp::BitOr,
        BinOp::BitXor,
        BinOp::Shl,
        BinOp::Shr,
    ] {
        xs.push(expr(Ty::I64, ExprKind::Binary(op, boxed(22), boxed(23))));
    }
    for op in [UnOp::Not, UnOp::Neg, UnOp::BitNot] {
        xs.push(expr(Ty::I64, ExprKind::Unary(op, boxed(24))));
    }
    let places = vec![
        Place::Local(2),
        Place::Index {
            local: 3,
            index: num(1),
        },
        Place::DerefIndex {
            local: 4,
            index: num(2),
        },
        Place::Field {
            local: 5,
            path: vec![1, 2, 3],
        },
        Place::FieldIndex {
            local: 6,
            path: vec![7, 8],
            index: num(9),
        },
    ];
    let mut statements = places
        .into_iter()
        .map(|place| Statement::Assign {
            place,
            value: num(25),
        })
        .collect::<Vec<_>>();
    statements.push(Statement::Call {
        dest: 7,
        function: "helper\0?".into(),
        args: xs.clone(),
    });
    for (i, kind) in [
        CheckKind::Bounds,
        CheckKind::Overflow,
        CheckKind::Division,
        CheckKind::Assertion,
        CheckKind::Shift,
    ]
    .into_iter()
    .enumerate()
    {
        statements.push(Statement::Check {
            id: u32::MAX - i as u32,
            kind,
            predicate: flag(i % 2 == 0),
            span: Span {
                start: i * 10 + 1,
                end: i * 10 + 9,
            },
        });
    }
    let block = BasicBlock {
        statements,
        terminator: Terminator::Branch {
            condition: flag(true),
            then_block: 1,
            else_block: 2,
        },
        invariants: xs.clone(),
        decreases: Some(num(4)),
    };
    let blocks = vec![
        block,
        BasicBlock {
            statements: vec![],
            terminator: Terminator::Goto(usize::MAX),
            invariants: vec![],
            decreases: None,
        },
        BasicBlock {
            statements: vec![],
            terminator: Terminator::Return(num(-1)),
            invariants: vec![],
            decreases: None,
        },
        BasicBlock {
            statements: vec![],
            terminator: Terminator::Unreachable,
            invariants: vec![],
            decreases: None,
        },
    ];
    Program {
        functions: vec![
            Function {
                name: "fixture??".into(),
                locals: types
                    .into_iter()
                    .enumerate()
                    .map(|(i, ty)| Local {
                        name: format!("local_{i}"),
                        ty,
                        mutable: i % 2 == 1,
                    })
                    .collect(),
                params: vec![3, 0, usize::MAX],
                ret: Ty::I64,
                entry: usize::MAX,
                blocks,
                requires: xs.clone(),
                ensures: xs,
                total: true,
                verified: true,
            },
            empty_function(""),
            empty_function("second"),
        ],
    }
}
#[test]
fn golden_header_and_minimal_program_byte_order() {
    let empty = roundtrip(&Program::default());
    let mut expected = b"RABLEMIR".to_vec();
    expected.extend_from_slice(&4u16.to_le_bytes());
    expected.extend_from_slice(&0u64.to_le_bytes());
    assert_eq!(empty, expected);
    let bytes = roundtrip(&minimal());
    assert_eq!(&bytes[..10], b"RABLEMIR\x04\x00");
    assert_eq!(&bytes[10..18], &1u64.to_le_bytes());
    assert_eq!(&bytes[18..26], &1u64.to_le_bytes());
    assert_eq!(bytes[26], b'f');
    assert_eq!(bytes[43], 9); // Unit type tag
    assert_eq!(&bytes[76..78], &[0, 0]); // total and verified flags
    assert_eq!(bytes.len(), 78);
}
#[test]
fn complete_structural_variant_roundtrip_and_semantically_relevant_changes() {
    let p = all_variants();
    let bytes = roundtrip(&p);
    // Stored flags and malformed ids are bytes, not proof authority.
    assert_eq!(
        decode_program(&bytes).unwrap().functions[0].entry,
        usize::MAX
    );
    let mut changed = p.clone();
    changed.functions[0].verified = false;
    assert_ne!(bytes, roundtrip(&changed));
    let mut changed = p.clone();
    changed.functions[0].params.swap(0, 1);
    assert_ne!(bytes, roundtrip(&changed));
    let mut changed = p.clone();
    changed.functions.swap(1, 2);
    assert_ne!(bytes, roundtrip(&changed));
    let mut changed = p.clone();
    changed.functions[0].locals[0].ty = Ty::U8;
    assert_ne!(bytes, roundtrip(&changed));
    let mut changed = p.clone();
    changed.functions[0].blocks[0].decreases = None;
    assert_ne!(bytes, roundtrip(&changed));
    let mut changed = p.clone();
    let check = changed.functions[0].blocks[0]
        .statements
        .iter_mut()
        .find(|s| matches!(s, Statement::Check { .. }))
        .unwrap();
    let Statement::Check { span, .. } = check else {
        panic!()
    };
    span.end += 1;
    assert_ne!(bytes, roundtrip(&changed));
    let mut changed = p.clone();
    let Statement::Assign {
        place: Place::FieldIndex { path, .. },
        ..
    } = &mut changed.functions[0].blocks[0].statements[4]
    else {
        panic!()
    };
    path.reverse();
    assert_ne!(bytes, roundtrip(&changed));
}
#[test]
fn parse_lower_ordinary_programs_and_roundtrip_all_mir_fields() {
    for source in [
        "fn main()->u8{return (1<<7)|(~0&1);}",
        "struct V{data:[u16;2],tag:u8} #[total] fn set(x:V,i:u64)->V requires{i<x.data.len()} ensures{result.data[i]==42&&result.tag==old(x).tag}{let mut y=x;y.data[i]=42;return y;} fn main()->u16{let v=new V{data:[1,2],tag:0};return set(v,0).data[0];}",
        "#[total] fn read(r:&[i64],i:u64)->i64 requires{i<(*r).len()}{return (*r)[i];} fn main()->i64{let a:[i64;2]=[1,2];return read(&a[0..2],1);}",
        "#[total] fn set(r:&mut [i64;2]) ensures{(*r)[0]==7}{(*r)[0]=7;} fn main()->i64{let mut a:[i64;2]=[1,2];set(&mut a);return a[0];}",
        "#[total] fn f(n:u64)->u64{let mut i:u64=0;while i<n invariant{i<=n} decreases{n-i}{i=i+1;}return i;} fn main()->u64{return f(3);}",
        "enum State{Idle,Value(i64)} #[total] fn f(x:State)->i64{match x{State::Idle=>{return 0;},State::Value(y)=>{return y;}}} fn main()->i64{return f(State::Value(42));}",
    ] {
        let p = lower(&rable_syntax::parse(source).unwrap()).unwrap();
        roundtrip(&p);
    }
}
#[test]
fn malformed_header_tags_utf8_truncation_and_trailing_bytes_are_structured() {
    let orig = roundtrip(&minimal());
    for end in 0..orig.len() {
        let e = decode_program(&orig[..end]).unwrap_err();
        assert_eq!(e.kind, EncodingErrorKind::UnexpectedEof);
        assert!(e.offset <= end);
    }
    let mut bytes = orig.clone();
    bytes[3] ^= 1;
    assert_eq!(
        decode_program(&bytes).unwrap_err(),
        EncodingError {
            offset: 3,
            kind: EncodingErrorKind::InvalidHeader
        }
    );
    let mut bytes = orig.clone();
    bytes[8] = 1;
    assert_eq!(
        decode_program(&bytes).unwrap_err(),
        EncodingError {
            offset: 8,
            kind: EncodingErrorKind::UnsupportedVersion(1)
        }
    );
    for version in [2, 3, 5] {
        let mut bytes = orig.clone();
        bytes[8] = version;
        assert_eq!(
            decode_program(&bytes).unwrap_err(),
            EncodingError {
                offset: 8,
                kind: EncodingErrorKind::UnsupportedVersion(u16::from(version))
            }
        );
    }
    let mut bytes = orig.clone();
    bytes[26] = 0xff;
    assert_eq!(
        decode_program(&bytes).unwrap_err(),
        EncodingError {
            offset: 26,
            kind: EncodingErrorKind::InvalidUtf8
        }
    );
    let mut bytes = orig.clone();
    bytes[43] = 255;
    assert_eq!(
        decode_program(&bytes).unwrap_err(),
        EncodingError {
            offset: 43,
            kind: EncodingErrorKind::InvalidTag {
                domain: "type",
                tag: 255
            }
        }
    );
    let mut bytes = orig.clone();
    bytes[76] = 2;
    assert_eq!(
        decode_program(&bytes).unwrap_err(),
        EncodingError {
            offset: 76,
            kind: EncodingErrorKind::InvalidTag {
                domain: "boolean",
                tag: 2
            }
        }
    );
    let mut bytes = orig.clone();
    bytes.push(0);
    assert_eq!(
        decode_program(&bytes).unwrap_err(),
        EncodingError {
            offset: orig.len(),
            kind: EncodingErrorKind::TrailingBytes
        }
    );
}
#[test]
fn symmetric_limits_for_bytes_strings_collections_depth_and_node_budget() {
    let mut p = minimal();
    p.functions[0].name = "x".repeat(MAX_ARTIFACT_STRING_BYTES);
    roundtrip(&p);
    p.functions[0].name.push('x');
    assert!(matches!(
        encode_program(&p).unwrap_err().kind,
        EncodingErrorKind::LimitExceeded("string byte")
    ));
    let mut p = minimal();
    p.functions[0].params = vec![0; MAX_ARTIFACT_NODES];
    assert!(matches!(
        encode_program(&p).unwrap_err().kind,
        EncodingErrorKind::LimitExceeded("node and collection item")
    ));
    let p = Program {
        functions: vec![empty_function(""); MAX_ARTIFACT_FUNCTIONS + 1],
    };
    assert!(matches!(
        encode_program(&p).unwrap_err().kind,
        EncodingErrorKind::LimitExceeded("collection length")
    ));
    let mut p = minimal();
    let mut ty = Ty::U8;
    for _ in 1..MAX_ARTIFACT_DEPTH {
        ty = Ty::Slice(Box::new(ty));
    }
    p.functions[0].ret = ty;
    roundtrip(&p);
    p.functions[0].ret = Ty::Slice(Box::new(p.functions[0].ret.clone()));
    assert!(matches!(
        encode_program(&p).unwrap_err().kind,
        EncodingErrorKind::LimitExceeded("nesting depth")
    ));
    let mut bytes = roundtrip(&minimal());
    bytes[10..18].copy_from_slice(&u64::MAX.to_le_bytes());
    assert!(matches!(
        decode_program(&bytes).unwrap_err().kind,
        EncodingErrorKind::LimitExceeded("collection length") | EncodingErrorKind::IntegerOverflow
    ));
    let mut bytes = roundtrip(&minimal());
    bytes[18..26].copy_from_slice(&((MAX_ARTIFACT_STRING_BYTES + 1) as u64).to_le_bytes());
    assert!(matches!(
        decode_program(&bytes).unwrap_err().kind,
        EncodingErrorKind::LimitExceeded("string byte")
    ));
    let original = roundtrip(&minimal());
    let mut bytes = original[..43].to_vec();
    bytes.extend(std::iter::repeat_n(11, MAX_ARTIFACT_DEPTH));
    bytes.extend_from_slice(&original[43..]);
    assert!(matches!(
        decode_program(&bytes).unwrap_err().kind,
        EncodingErrorKind::LimitExceeded("nesting depth")
    ));
    let mut bytes = original.clone();
    bytes[35..43].copy_from_slice(&(MAX_ARTIFACT_NODES as u64).to_le_bytes());
    assert!(matches!(
        decode_program(&bytes).unwrap_err().kind,
        EncodingErrorKind::LimitExceeded("node and collection item")
    ));
    assert!(matches!(
        decode_program(&vec![0; MAX_ARTIFACT_BYTES + 1])
            .unwrap_err()
            .kind,
        EncodingErrorKind::LimitExceeded("artifact byte")
    ));
    let p = Program {
        functions: vec![
            empty_function(&"x".repeat(MAX_ARTIFACT_STRING_BYTES));
            MAX_ARTIFACT_BYTES / MAX_ARTIFACT_STRING_BYTES + 1
        ],
    };
    assert!(matches!(
        encode_program(&p).unwrap_err().kind,
        EncodingErrorKind::LimitExceeded("artifact byte")
    ));
}
#[test]
fn deterministic_seeded_small_mutations_have_canonical_successes_or_bounded_errors() {
    let fixture = roundtrip(&all_variants());
    let mut state = 0x9e3779b97f4a7c15u64;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..1024 {
        let mut bytes = fixture.clone();
        let at = (next() as usize) % bytes.len();
        bytes[at] ^= (next() as u8) | 1;
        match decode_program(&bytes) {
            Ok(p) => assert_eq!(encode_program(&p).unwrap(), bytes),
            Err(error) => assert!(error.offset <= bytes.len(), "{error}"),
        }
    }
}

#[test]
fn expression_depth_budget_roundtrips_at_exact_limit() {
    let mut value = flag(true);
    // A requires expression starts at depth 1 and its type occupies the
    // next depth, so the final scalar expression is legal at depth 127.
    for _ in 0..MAX_ARTIFACT_DEPTH - 2 {
        value = expr(Ty::Bool, ExprKind::Unary(UnOp::Not, Box::new(value)));
    }
    let mut p = minimal();
    p.functions[0].requires = vec![value];
    roundtrip(&p);
    let value = p.functions[0].requires.pop().unwrap();
    p.functions[0]
        .requires
        .push(expr(Ty::Bool, ExprKind::Unary(UnOp::Not, Box::new(value))));
    assert!(matches!(
        encode_program(&p).unwrap_err().kind,
        EncodingErrorKind::LimitExceeded("nesting depth")
    ));
}

#[test]
fn selected_field_index_shift_check_and_span_bytes_match_specification() {
    let mut p = minimal();
    p.functions[0].blocks.push(BasicBlock {
        statements: vec![
            Statement::Assign {
                place: Place::FieldIndex {
                    local: 3,
                    path: vec![4, 5],
                    index: expr(Ty::U64, ExprKind::Int(7)),
                },
                value: num(-2),
            },
            Statement::Check {
                id: 0x0102_0304,
                kind: CheckKind::Shift,
                predicate: flag(true),
                span: Span {
                    start: 0x0102,
                    end: 0x0304,
                },
            },
        ],
        terminator: Terminator::Unreachable,
        invariants: vec![],
        decreases: None,
    });
    let bytes = roundtrip(&p);
    let mut expected = Vec::new();
    expected.extend_from_slice(&2u64.to_le_bytes()); // statement count
    expected.extend_from_slice(&[1, 4]); // Assign, FieldIndex
    expected.extend_from_slice(&3u64.to_le_bytes()); // owner
    expected.extend_from_slice(&2u64.to_le_bytes()); // path count
    expected.extend_from_slice(&4u64.to_le_bytes());
    expected.extend_from_slice(&5u64.to_le_bytes());
    expected.extend_from_slice(&[7, 0]); // U64, Int
    expected.extend_from_slice(&7i128.to_le_bytes());
    expected.extend_from_slice(&[3, 0]); // I64, Int
    expected.extend_from_slice(&(-2i128).to_le_bytes());
    expected.push(2); // Check
    expected.extend_from_slice(&0x0102_0304u32.to_le_bytes());
    expected.push(4); // Shift
    expected.extend_from_slice(&[8, 1, 1]); // Bool, Bool, true
    expected.extend_from_slice(&0x0102u64.to_le_bytes());
    expected.extend_from_slice(&0x0304u64.to_le_bytes());
    expected.push(3); // Unreachable
    expected.extend_from_slice(&0u64.to_le_bytes()); // invariants
    expected.push(0); // decreases absent
    assert_eq!(&bytes[60..60 + expected.len()], expected);
}

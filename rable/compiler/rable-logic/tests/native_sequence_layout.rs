use rable_logic::{
    NativeSequenceLayoutError as Error, VerifiedSequenceModule, prepare_native_sequence_layout,
    verify_sequence_module,
};
use rable_mir::Ty;
use rable_mir::owned_sequence::{self as ir, SequenceModule, Value};
use rable_semantics::owned_sequence_reference::{ModuleCompletion, run_module};
use rable_semantics::resource_reference::ReserveResponse as R;

const SAMPLE: &str = include_str!("fixtures/native_sequence_sample.rb");

fn lower(source: &str) -> SequenceModule {
    ir::lower_module(&rable_syntax::parse(source).unwrap()).unwrap()
}

fn prove(source: &str) -> VerifiedSequenceModule {
    verify_sequence_module(&lower(source)).unwrap()
}

#[test]
fn canonical_dense_layout_uses_exact_nominal_shape_and_scalar_bytes() {
    let proof = prove(SAMPLE);
    let plan = prepare_native_sequence_layout(&proof).unwrap();
    assert!(std::ptr::eq(plan.verified_module(), &proof));
    let shape = proof
        .module()
        .shapes
        .iter()
        .position(|ty| matches!(ty, Ty::Record { name, .. } if name == "Sample"))
        .unwrap();
    let record = plan.layout(shape).unwrap();
    assert!(std::ptr::eq(record.ty(), &proof.module().shapes[shape]));
    assert_eq!(record.stride(), 12);
    assert_eq!(record.alignment(), 1);
    assert_eq!(record.element_capacity(), 16);
    assert_eq!(record.byte_capacity(), 192);
    assert_eq!(
        record
            .leaves()
            .iter()
            .map(|leaf| (leaf.field(), leaf.ty().clone(), leaf.offset(), leaf.width()))
            .collect::<Vec<_>>(),
        [
            (Some(0), Ty::U64, 0, 8),
            (Some(1), Ty::I16, 8, 2),
            (Some(2), Ty::Bool, 10, 1),
            (Some(3), Ty::U8, 11, 1),
        ]
    );
    let first = Value::Record {
        name: "Sample".into(),
        fields: vec![
            Value::U64(u64::MAX),
            Value::I16(i16::MIN),
            Value::Bool(true),
            Value::U8(42),
        ],
    };
    assert_eq!(
        record.encode_copy_bytes(&first).unwrap(),
        [255, 255, 255, 255, 255, 255, 255, 255, 0, 128, 1, 42]
    );
    let bytes = [255, 255, 255, 255, 255, 255, 255, 255, 0, 128, 1, 42];
    assert_eq!(record.decode_copy_bytes(&bytes), Some(first.clone()));
    assert!(record.decode_copy_bytes(&bytes[..11]).is_none());
    assert!(
        record
            .decode_copy_bytes(&[bytes.as_slice(), &[0]].concat())
            .is_none()
    );
    let mut invalid_bool = bytes;
    invalid_bool[10] = 2;
    assert!(record.decode_copy_bytes(&invalid_bool).is_none());
    let Value::Record { fields, .. } = first else {
        unreachable!()
    };
    assert!(
        record
            .encode_copy_bytes(&Value::Record {
                name: "Other".into(),
                fields: fields.clone()
            })
            .is_none()
    );
    let mut wrong_width = fields;
    wrong_width[1] = Value::U16(32768);
    assert!(
        record
            .encode_copy_bytes(&Value::Record {
                name: "Sample".into(),
                fields: wrong_width
            })
            .is_none()
    );
    assert_eq!(record.byte_count(0), Some(0));
    assert_eq!(record.byte_count(16), Some(192));
    assert_eq!(record.byte_count(17), None);
    assert_eq!(record.byte_count(u64::MAX), None);
    assert_eq!(record.initialized_element_range(1, 2), Some(12..24));
    assert_eq!(record.initialized_element_range(2, 2), None);
    assert_eq!(record.initialized_element_range(0, 17), None);
    assert!(plan.layout(proof.module().shapes.len()).is_none());
}

#[test]
fn all_supplied_growth_schedules_agree_with_independent_sample_reference() {
    let proof = prove(SAMPLE);
    let plan = prepare_native_sequence_layout(&proof).unwrap();
    for first in [R::Denied, R::Available] {
        for peer in [R::Denied, R::Available] {
            for grow in [R::Denied, R::Available] {
                let expected = if first == R::Denied {
                    20
                } else if grow == R::Denied {
                    21
                } else {
                    42
                };
                let report = run_module(
                    plan.verified_module().module(),
                    &[first, peer, grow],
                    ir::MAX_WORK as u64,
                )
                .unwrap();
                assert_eq!(
                    report.completion,
                    ModuleCompletion::Returned(Some(Value::U8(expected)))
                );
                assert_eq!(
                    report.reserves_consumed,
                    if first == R::Denied { 1 } else { 3 }
                );
                assert!(report.live.is_empty());
            }
        }
    }
    // Both original type checking and finite proof remain authoritative.
    let wrong_nominal = SAMPLE
        .replace(
            "struct Sample {",
            "struct Other { tick:u64, reading:i16, active:bool, code:u8 } struct Sample {",
        )
        .replace("let first:Sample=new Sample", "let first:Other=new Other");
    assert!(ir::lower_module(&rable_syntax::parse(&wrong_nominal).unwrap()).is_err());
    let outside = lower(&SAMPLE.replace(
        "vec_try_reserve(&mut samples,2)",
        "vec_try_reserve(&mut samples,17)",
    ));
    assert!(verify_sequence_module(&outside).is_err());
    let wrong_index = lower(&SAMPLE.replace("vec_at(&samples,1)", "vec_at(&samples,2)"));
    assert!(verify_sequence_module(&wrong_index).is_err());
    let false_return =
        lower(&SAMPLE.replace("result==20 || result==21 || result==42", "result==42"));
    assert!(verify_sequence_module(&false_return).is_err());
}

#[test]
fn scalar_layouts_keep_natural_width_and_maximum_byte_capacity() {
    // Additional canonical (even unused) shapes must still be checked in the
    // sealed module. No source effect or unchecked data enters their layout.
    let mut module = lower(SAMPLE);
    for ty in [
        Ty::I8,
        Ty::I16,
        Ty::I32,
        Ty::I64,
        Ty::U8,
        Ty::U16,
        Ty::U32,
        Ty::U64,
        Ty::Bool,
    ] {
        if !module.shapes.contains(&ty) {
            module.shapes.push(ty);
        }
    }
    let proof = verify_sequence_module(&module).unwrap();
    let plan = prepare_native_sequence_layout(&proof).unwrap();
    for (ty, value, bytes) in [
        (Ty::I8, Value::I8(-128), vec![128]),
        (Ty::I16, Value::I16(-2), vec![254, 255]),
        (Ty::I32, Value::I32(i32::MIN), vec![0, 0, 0, 128]),
        (
            Ty::I64,
            Value::I64(i64::MIN),
            vec![0, 0, 0, 0, 0, 0, 0, 128],
        ),
        (Ty::U8, Value::U8(255), vec![255]),
        (Ty::U16, Value::U16(0xabcd), vec![205, 171]),
        (Ty::U32, Value::U32(0x10203040), vec![64, 48, 32, 16]),
        (Ty::U64, Value::U64(u64::MAX), vec![255; 8]),
        (Ty::Bool, Value::Bool(false), vec![0]),
        (Ty::Bool, Value::Bool(true), vec![1]),
    ] {
        let id = module.shapes.iter().position(|shape| shape == &ty).unwrap();
        let layout = plan.layout(id).unwrap();
        let width = bytes.len() as u64;
        assert_eq!(layout.stride(), width);
        assert_eq!(layout.leaves().len(), 1);
        assert_eq!(layout.leaves()[0].field(), None);
        assert_eq!(layout.leaves()[0].offset(), 0);
        assert_eq!(layout.leaves()[0].width(), width);
        assert_eq!(layout.element_capacity(), 64);
        assert_eq!(layout.byte_capacity(), 64 * width);
        assert!(layout.byte_capacity() <= 512);
        assert_eq!(layout.encode_copy_bytes(&value).unwrap(), bytes);
        assert_eq!(layout.decode_copy_bytes(&bytes), Some(value));
        assert!(layout.decode_copy_bytes(&[]).is_none());
        if ty == Ty::Bool {
            for byte in 2..=255 {
                assert!(layout.decode_copy_bytes(&[byte]).is_none());
            }
        }
    }
}

#[test]
fn proof_only_shapes_remain_verified_but_not_compatible_with_native_preparation() {
    // These shapes are deliberately accepted by the mathematical sequence
    // model. Their occurrence anywhere in the exact graph is outside this
    // first physical layout profile, even without an actual value operand.
    let mut module = lower(SAMPLE);
    for unsupported in [
        Ty::Array(Box::new(Ty::U8), 0),
        Ty::Array(Box::new(Ty::Bool), 2),
        Ty::Record {
            name: "Nested".into(),
            fields: vec![(
                "leaf".into(),
                Ty::Record {
                    name: "Leaf".into(),
                    fields: vec![("x".into(), Ty::U8)],
                },
            )],
        },
    ] {
        let id = module.shapes.len();
        module.shapes.push(unsupported);
        let proof = verify_sequence_module(&module).unwrap();
        assert_eq!(
            prepare_native_sequence_layout(&proof).unwrap_err(),
            Error::UnsupportedShape(id)
        );
        module.shapes.pop();
    }

    // A genuinely malformed same-name nominal or unsupported reference
    // element cannot even get the ordinary proof token.
    let mut bad = module.clone();
    bad.shapes.push(Ty::Record {
        name: "Sample".into(),
        fields: vec![("x".into(), Ty::U8)],
    });
    assert!(verify_sequence_module(&bad).is_err());
    for unsupported in [
        Ty::Ref {
            mutable: false,
            inner: Box::new(Ty::U8),
        },
        Ty::Sum {
            name: "Maybe".into(),
            variants: vec![("None".into(), vec![]), ("Some".into(), vec![Ty::U8])],
        },
        Ty::Unit,
        Ty::Record {
            name: "Empty".into(),
            fields: vec![],
        },
    ] {
        let mut bad = module.clone();
        bad.shapes.push(unsupported);
        assert!(verify_sequence_module(&bad).is_err());
    }
}

#[test]
fn proof_only_operations_and_entries_are_not_prepared() {
    for expression in ["vec_try_pop(&mut v)", "vec_try_replace(&mut v,0,9)"] {
        let source = format!(
            r#"
        #[verified] fn main()->u8 effects [Alloc] ensures{{result==0}}
        {{
            let mut v:Vec<u8>=vec_empty::<u8>();
            match {expression} {{
                Option::<u8>::Some(value)=>{{vec_drop(v);return 0;}},
                Option::<u8>::None=>{{vec_drop(v);return 0;}},
            }}
        }}"#
        );
        let proof = prove(&source);
        assert!(matches!(
            prepare_native_sequence_layout(&proof),
            Err(Error::UnsupportedOperation(_))
        ));
    }

    let multiple = prove(
        r#"
        #[verified] fn identity(value:u8)->u8 effects [] ensures{result==value} {return value;}
        #[verified] fn main()->u8 effects [Alloc] ensures{result==42}
        {let v:Vec<u8>=vec_empty::<u8>();let value:u8=identity(42);vec_drop(v);return value;}
    "#,
    );
    assert_eq!(
        prepare_native_sequence_layout(&multiple).unwrap_err(),
        Error::UnsupportedModule
    );
    let record_result = prove(
        r#"
        struct Item { code:u8 }
        #[verified] fn main()->Item effects [Alloc] ensures{result==new Item{code:42}}
        {let v:Vec<u8>=vec_empty::<u8>();vec_drop(v);return new Item{code:42};}
    "#,
    );
    assert_eq!(
        prepare_native_sequence_layout(&record_result).unwrap_err(),
        Error::UnsupportedEntry
    );
}

#[test]
fn verified_utf8_text_and_dead_text_roles_remain_outside_raw_vector_layout() {
    let source = r#"
#[verified] fn main()->u8 effects [Alloc] ensures{result==20 || result==65}
{
 let mut bytes:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut bytes,1);
 if ready {} else {vec_drop(bytes);return 20;}
 let added:bool=vec_try_push(&mut bytes,65);
 if added {} else {vec_drop(bytes);return 99;}
 match string_try_from_utf8(bytes) {
   Result::<String, Vec<u8>>::Ok(text)=>{
     let n:u64=string_byte_len(&text);
     let b:u8=string_byte_at(&text,0);
     let restored:Vec<u8>=string_into_bytes(text);
     vec_drop(restored);return b;
   },
   Result::<String, Vec<u8>>::Err(raw)=>{vec_drop(raw);return 99;},
 }
}
"#;
    let proof = prove(source);
    assert_eq!(
        prepare_native_sequence_layout(&proof).unwrap_err(),
        Error::UnsupportedModule
    );
    assert_eq!(
        rable_logic::prepare_byte_pop_graph(&proof).unwrap_err(),
        rable_logic::ByteMutationPreparationError::Layout(Error::UnsupportedModule)
    );
    assert_eq!(
        rable_logic::prepare_byte_replace_graph(&proof).unwrap_err(),
        rable_logic::ByteMutationPreparationError::Layout(Error::UnsupportedModule)
    );

    let mut module = lower(SAMPLE);
    let byte = module.shapes.iter().position(|ty| *ty == Ty::U8).unwrap();
    let size = module.shapes.iter().position(|ty| *ty == Ty::U64).unwrap();
    let main = &mut module.functions[0];
    let dormant = main.locals.len();
    main.locals.push(ir::LocalDecl {
        kind: ir::LocalKind::Owner(ir::OwnerType::text(byte)),
        mutable: false,
    });
    // Even a never-initialized, otherwise unused text role is excluded.
    let proof = verify_sequence_module(&module).unwrap();
    assert_eq!(
        prepare_native_sequence_layout(&proof).unwrap_err(),
        Error::UnsupportedModule
    );
    assert_eq!(
        rable_logic::prepare_byte_pop_graph(&proof).unwrap_err(),
        rable_logic::ByteMutationPreparationError::Layout(Error::UnsupportedModule)
    );
    assert_eq!(
        rable_logic::prepare_byte_replace_graph(&proof).unwrap_err(),
        rable_logic::ByteMutationPreparationError::Layout(Error::UnsupportedModule)
    );
    let main = &mut module.functions[0];
    let dest = main.locals.len();
    main.locals.push(ir::LocalDecl {
        kind: ir::LocalKind::Value(size),
        mutable: false,
    });
    main.blocks.push(ir::Block {
        ops: vec![ir::Op::TextLen {
            owner: dormant,
            dest,
        }],
        exit: ir::Exit::Return(Some(ir::Operand::Literal {
            shape: byte,
            value: Value::U8(42),
        })),
    });
    let proof = verify_sequence_module(&module).unwrap();
    assert_eq!(
        prepare_native_sequence_layout(&proof).unwrap_err(),
        Error::UnsupportedModule
    );
    assert_eq!(
        rable_logic::prepare_byte_pop_graph(&proof).unwrap_err(),
        rable_logic::ByteMutationPreparationError::Layout(Error::UnsupportedModule)
    );
    assert_eq!(
        rable_logic::prepare_byte_replace_graph(&proof).unwrap_err(),
        rable_logic::ByteMutationPreparationError::Layout(Error::UnsupportedModule)
    );
}

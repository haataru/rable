//! Independent source nominal words, shared by closed Copy and original
//! aggregate-call observers. Input is interpreted source values, never emitter
//! metadata or decoded machine words. This operation does not admit a type or
//! graph: each caller retains its original layout, proof and bound checks.
use rable_mir::Ty;
use rable_semantics::Value;
pub(super) fn flatten(v: &Value, t: &Ty, out: &mut Vec<u64>) -> Result<(), String> {
    let bits = match (v, t) {
        (
            Value::Record { name, fields },
            Ty::Record {
                name: n,
                fields: ts,
            },
        ) if name == n && fields.len() == ts.len() => {
            for (v, (_, t)) in fields.iter().zip(ts) {
                flatten(v, t, out)?;
            }
            return Ok(());
        }
        (Value::Array(v), Ty::Array(t, n)) if v.len() == *n => {
            for v in v {
                flatten(v, t, out)?;
            }
            return Ok(());
        }
        (Value::I8(v), Ty::I8) => *v as u64,
        (Value::I16(v), Ty::I16) => *v as u64,
        (Value::I32(v), Ty::I32) => *v as u64,
        (Value::I64(v), Ty::I64) => *v as u64,
        (Value::U8(v), Ty::U8) => u64::from(*v),
        (Value::U16(v), Ty::U16) => u64::from(*v),
        (Value::U32(v), Ty::U32) => u64::from(*v),
        (Value::U64(v), Ty::U64) => *v,
        (Value::Bool(v), Ty::Bool) => u64::from(*v),
        _ => return Err("Copy original value nominal type differs".into()),
    };
    out.push(bits);
    Ok(())
}

#[cfg(all(test, feature = "own-o0-experimental"))]
mod tests {
    use super::*;
    use crate::o0::copy_source_facts::flat;

    #[test]
    fn exact_normal_copy_nominal_source_words_and_malformed_order_no_launch() {
        let ty = Ty::Record {
            name: "Nominal".into(),
            fields: vec![
                ("a".into(), Ty::I8),
                ("b".into(), Ty::I16),
                ("c".into(), Ty::I32),
                ("d".into(), Ty::I64),
                ("e".into(), Ty::U8),
                ("f".into(), Ty::U16),
                ("g".into(), Ty::U32),
                ("h".into(), Ty::U64),
                ("i".into(), Ty::Bool),
                ("empty".into(), Ty::Array(Box::new(Ty::I16), 0)),
                ("array".into(), Ty::Array(Box::new(Ty::I16), 2)),
            ],
        };
        let fields = vec![
            Value::I8(i8::MIN),
            Value::I16(i16::MIN),
            Value::I32(i32::MIN),
            Value::I64(i64::MIN),
            Value::U8(u8::MAX),
            Value::U16(u16::MAX),
            Value::U32(u32::MAX),
            Value::U64(u64::MAX),
            Value::Bool(true),
            Value::Array(vec![]),
            Value::Array(vec![Value::I16(-1), Value::I16(42)]),
        ];
        let exact = [
            0xffff_ffff_ffff_ff80,
            0xffff_ffff_ffff_8000,
            0xffff_ffff_8000_0000,
            0x8000_0000_0000_0000,
            255,
            65535,
            4294967295,
            u64::MAX,
            1,
            u64::MAX,
            42,
        ];
        let good = Value::Record {
            name: "Nominal".into(),
            fields: fields.clone(),
        };
        let mut closed = vec![73];
        flatten(&good, &ty, &mut closed).unwrap();
        assert_eq!(&closed[..1], &[73]);
        assert_eq!(&closed[1..], &exact);
        assert_eq!(flat(&ty, &good).unwrap(), exact);
        let array_ty = Ty::Array(Box::new(ty.clone()), 2);
        let array = Value::Array(vec![good.clone(), good]);
        let mut twice = vec![];
        flatten(&array, &array_ty, &mut twice).unwrap();
        assert_eq!(twice, exact.repeat(2));
        assert_eq!(flat(&array_ty, &array).unwrap(), twice);

        let mut wrong_scalar = fields.clone();
        wrong_scalar[1] = Value::U16(32768);
        let mut wrong_array_width = fields.clone();
        wrong_array_width[10] = Value::Array(vec![Value::I16(-1)]);
        let mut wrong_array_element = fields.clone();
        wrong_array_element[10] = Value::Array(vec![Value::I16(-1), Value::U16(42)]);
        let mut wrong_fields = fields.clone();
        wrong_fields.pop();
        for (name, values, appended) in [
            ("OtherNominal", fields, 0),
            ("Nominal", wrong_fields, 0),
            ("Nominal", wrong_scalar, 1),
            ("Nominal", wrong_array_width, 9),
            ("Nominal", wrong_array_element, 10),
        ] {
            let bad = Value::Record {
                name: name.into(),
                fields: values,
            };
            let mut closed = vec![73];
            assert_eq!(
                flatten(&bad, &ty, &mut closed).unwrap_err(),
                "Copy original value nominal type differs"
            );
            // Legacy closed observer appends only the exact prefix up to the
            // first rejected leaf. Selected observer never exposes that prefix.
            assert_eq!(closed[0], 73);
            assert_eq!(&closed[1..], &exact[..appended]);
            assert_eq!(
                flat(&ty, &bad).unwrap_err(),
                "private selected Copy callback: source value not exact nominal Copy type"
            );
        }
    }
}

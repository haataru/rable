use rable_mir::{
    heap_map_graph::{
        Field, HeapMapTier, Operation, ProjectionError, ReturnValue, TypedResultKind, lower_source,
        lower_source_minimum_tier, lower_typed_source,
    },
    typed_map_scalar::{CollectionType, ScalarKind},
};

const KINDS: [(&str, ScalarKind, &str, u64); 4] = [
    ("bool", ScalarKind::Bool, "true", 1),
    ("u8", ScalarKind::U8, "cast::<u8>(255)", 255),
    ("i16", ScalarKind::I16, "cast::<i16>(-32768)", 32768),
    (
        "u64",
        ScalarKind::U64,
        "cast::<u64>(18446744073709551615)",
        u64::MAX,
    ),
];

fn zero(kind: ScalarKind) -> &'static str {
    match kind {
        ScalarKind::Bool => "false",
        ScalarKind::U8 => "cast::<u8>(0)",
        ScalarKind::I16 => "cast::<i16>(0)",
        ScalarKind::U64 => "cast::<u64>(0)",
    }
}

fn program(k: &str, v: &str, key: &str, value: &str, zero: &str) -> String {
    format!("#[verified] fn main() -> {v} effects [Alloc] ensures {{ result == {value} || {zero} == result }} {{
        let mut m: HashMap<{k}, {v}> = map_empty();
        let r: MapReserveResult = map_try_reserve(&mut m, 2);
        let p: MapPutResult<{v}> = map_put(&mut m, {key}, {value});
        let mut n: HashMap<{k}, {v}> = m;
        let g: MapLookupResult<{v}> = map_get(&n, {key});
        let d: MapLookupResult<{v}> = map_remove(&mut n, {key});
        map_drop(n);
        return d.value;
    }}")
}

#[test]
fn all_sixteen_shapes_keep_canonical_payload_and_move_witness() {
    for (k, kt, key, key_bits) in KINDS {
        for (v, vt, value, value_bits) in KINDS {
            let source = program(k, v, key, value, zero(vt));
            let graph = lower_typed_source(&source).unwrap_or_else(|e| panic!("{source}: {e:?}"));
            let shape = CollectionType::Map { key: kt, value: vt };
            assert_eq!(graph.source(), source);
            assert_eq!(graph.tier(), HeapMapTier::Slots8);
            assert_eq!(graph.owner_types(), &[shape, shape]);
            assert_eq!(
                graph.result_types(),
                &[
                    TypedResultKind::Reserve,
                    TypedResultKind::Put(vt),
                    TypedResultKind::Lookup(vt),
                    TypedResultKind::Lookup(vt)
                ]
            );
            assert_eq!(
                graph
                    .sites()
                    .iter()
                    .map(|s| s.operation)
                    .collect::<Vec<_>>(),
                vec![
                    Operation::Empty { owner: 0 },
                    Operation::Reserve {
                        owner: 0,
                        target: 2,
                        dest: 0
                    },
                    Operation::Put {
                        owner: 0,
                        key: key_bits,
                        value: value_bits,
                        dest: 1
                    },
                    Operation::Move { source: 0, dest: 1 },
                    Operation::Get {
                        owner: 1,
                        key: key_bits,
                        dest: 2
                    },
                    Operation::Remove {
                        owner: 1,
                        key: key_bits,
                        dest: 3
                    },
                    Operation::Drop { owner: 1 },
                ]
            );
            assert!(
                graph
                    .sites()
                    .iter()
                    .all(|s| s.span.end > s.span.start && s.span.end <= source.len())
            );
            assert_eq!(graph.return_kind(), vt);
            assert_eq!(
                graph.return_value(),
                ReturnValue::Field {
                    result: 3,
                    field: Field::Value
                }
            );
            assert_eq!(graph.allowed_returns(), &[0, value_bits]);
            assert_eq!(graph.positive_reserve_sites(), 1);
            // Even typed u64/u64 must not turn into the old source graph
            // because its intrinsically typed result syntax differs.
            assert!(lower_source(&source).is_err());
            assert!(lower_source_minimum_tier(&source).is_err());
        }
    }
}

#[test]
fn status_is_distinct_and_peer_shapes_cannot_be_erased() {
    let source = "#[verified] fn main() -> u64 effects [Alloc] ensures { result == cast::<u64>(0) || result == cast::<u64>(1) } {
        let mut a: HashMap<u8, bool> = map_empty();
        let mut b: HashMap<i16, u64> = map_empty();
        let z: MapReserveResult = map_try_reserve(&mut a, 0);
        let p: MapPutResult<bool> = map_put(&mut a, cast::<u8>(1), true);
        let g: MapLookupResult<u64> = map_get(&b, cast::<i16>(1));
        map_drop(a); map_drop(b);
        return g.status;
    }";
    let g = lower_typed_source(source).unwrap();
    assert_eq!(
        g.owner_types(),
        &[
            CollectionType::Map {
                key: ScalarKind::U8,
                value: ScalarKind::Bool
            },
            CollectionType::Map {
                key: ScalarKind::I16,
                value: ScalarKind::U64
            },
        ]
    );
    assert_eq!(
        g.result_types(),
        &[
            TypedResultKind::Reserve,
            TypedResultKind::Put(ScalarKind::Bool),
            TypedResultKind::Lookup(ScalarKind::U64)
        ]
    );
    assert_eq!(
        g.return_value(),
        ReturnValue::Field {
            result: 2,
            field: Field::Status
        }
    );
    assert_eq!(g.positive_reserve_sites(), 0);
    assert_eq!(TypedResultKind::Reserve.field_kind(Field::Value), None);
    assert_eq!(
        TypedResultKind::Put(ScalarKind::Bool).field_kind(Field::Value),
        Some(ScalarKind::Bool)
    );
    assert_eq!(
        TypedResultKind::Put(ScalarKind::Bool).field_kind(Field::Status),
        Some(ScalarKind::U64)
    );

    // No implicit integer conversion in result projection.
    let bad = source.replace("return g.status;", "return p.value;");
    assert!(lower_typed_source(&bad).is_err());
}

#[test]
fn rejects_cross_type_noncanonical_and_dynamic_operands_without_widening() {
    let source = program(
        "u8",
        "i16",
        "cast::<u8>(1)",
        "cast::<i16>(-1)",
        "cast::<i16>(0)",
    );
    assert!(lower_typed_source(&source).is_ok());
    let bad = [
        ("HashMap<u8, i16> = m", "HashMap<bool, i16> = m"),
        ("HashMap<u8, i16> = m", "HashMap<u8, u64> = m"),
        ("cast::<u8>(1)", "cast::<i16>(1)"),
        ("cast::<u8>(1)", "true"),
        ("cast::<u8>(1)", "cast::<u8>(256)"),
        ("cast::<u8>(1)", "cast::<u8>(-1)"),
        ("cast::<u8>(1)", "1"),
        ("cast::<u8>(1)", "cast::<u8>(1 + 0)"),
        ("cast::<u8>(1)", "cast::<u8>(cast::<u64>(1))"),
        ("cast::<i16>(-1)", "cast::<i16>(65535)"),
        ("cast::<i16>(-1)", "cast::<i16>(-32769)"),
        ("cast::<i16>(-1)", "cast::<i16>(32768)"),
        ("cast::<i16>(-1)", "cast::<i16>(18446744073709551615)"),
        ("cast::<i16>(-1)", "cast::<i16>(cast::<u8>(1))"),
        ("MapLookupResult<i16>", "MapLookupResult<u64>"),
        ("MapPutResult<i16>", "MapPutResult<u64>"),
        ("MapLookupResult<i16>", "MapLookupResult"),
        ("MapReserveResult =", "MapReserveResult<i16> ="),
        ("return d.value", "return d.status"),
        ("return d.value", "return r.value"),
        ("return d.value", "return cast::<i16>(d.value)"),
        ("return d.value", "return n.value"),
        ("return d.value", "return cast::<u64>(1)"),
        ("map_try_reserve(&mut m, 2)", "map_try_reserve(&mut m, 16)"),
        ("map_get(&n,", "map_get(&mut n,"),
        ("map_remove(&mut n,", "map_remove(&n,"),
        ("map_drop(n);", "map_drop(m);"),
        ("map_drop(n);", ""),
        ("let g:", "let mut g:"),
    ];
    for (from, to) in bad {
        let next = source.replace(from, to);
        assert_ne!(next, source);
        assert!(lower_typed_source(&next).is_err(), "{from} -> {to}: {next}");
    }
    let bool_map = program("bool", "bool", "true", "false", "true");
    assert!(lower_typed_source(&bool_map).is_ok());
    assert!(
        lower_typed_source(&bool_map.replace(
            "map_put(&mut m, true, false)",
            "map_put(&mut m, cast::<bool>(1), false)"
        ))
        .is_err()
    );
}

#[test]
fn rejects_unadmitted_shapes_and_source_envelopes() {
    let source = program(
        "u8",
        "i16",
        "cast::<u8>(1)",
        "cast::<i16>(-1)",
        "cast::<i16>(0)",
    );
    for ty in [
        "u16", "i32", "i64", "u32", "&u8", "[u8;1]", "Vec<u8>", "String", "Nominal",
    ] {
        let candidate = source.replace("HashMap<u8, i16>", &format!("HashMap<{ty}, i16>"));
        assert!(lower_typed_source(&candidate).is_err(), "{ty}");
    }
    let bad = [
        source.replace("HashMap<u8, i16>", "HashSet<u8>"),
        source.replace("#[verified] ", ""),
        source.replace("effects [Alloc]", "effects []"),
        source.replace("let mut m:", "let m:"),
        source.replace("return d.value;", "return d.value; return d.value;"),
        source.replace("map_drop(n);", "if true { map_drop(n); }"),
        format!("struct Nominal {{ x: u8 }} {source}"),
        format!("fn other() -> u64 {{return 1;}} {source}"),
    ];
    for candidate in bad {
        assert!(lower_typed_source(&candidate).is_err(), "{candidate}");
    }
    let big = " ".repeat(16385) + &source;
    assert_eq!(lower_typed_source(&big), Err(ProjectionError::Bounds));
}

#[test]
fn legacy_graph_and_typed_exact_literals_remain_independent() {
    let legacy = "#[verified] fn main() -> u64 effects [Alloc] ensures { result == 42 } {
        let mut m: HashMap<u64,u64> = map_empty();
        let r: MapReserveResult = map_try_reserve(&mut m, 2);
        let p: MapPutResult = map_put(&mut m, 0, 42);
        map_drop(m);
        return 42;
    }";
    assert!(lower_source(legacy).is_ok());
    assert!(lower_typed_source(legacy).is_err());
    let typed =
        "#[verified] fn main() -> i16 effects [Alloc] ensures { result == cast::<i16>(-1) } {
        let mut m: HashMap<bool,bool> = map_empty();
        map_drop(m);
        return cast::<i16>(-1);
    }";
    let g = lower_typed_source(typed).unwrap();
    assert_eq!(g.return_value(), ReturnValue::Literal(65535));
    assert_eq!(g.allowed_returns(), &[65535]);
    assert!(lower_source(typed).is_err());
}

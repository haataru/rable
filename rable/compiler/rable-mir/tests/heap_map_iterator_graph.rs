use rable_mir::{
    heap_map_graph::{
        HeapMapTier, MapCursorWitness, MapIteratorField as F, MapIteratorOperation as I,
        MapIteratorResultKind as R, MapIteratorReturnValue, Operation as M, ProjectionError,
        TypedResultKind, lower_map_iterator_source, lower_source, lower_typed_source,
    },
    typed_map_scalar::{CollectionType, Scalar, ScalarKind},
};

const SOURCE: &str = r#"
#[verified] fn main()->i16 effects [Alloc] ensures { result==cast::<i16>(0) || result==cast::<i16>(-1) || result==cast::<i16>(-32768) } {
    let mut m:HashMap<u8,i16> = map_empty();
    let mut p:HashMap<bool,u64> = map_empty();
    let grow:MapReserveResult = map_try_reserve(&mut m,4);
    let rg:MapReserveResult = map_try_reserve(&mut p,2);
    let a:MapPutResult<i16> = map_put(&mut m,cast::<u8>(3),cast::<i16>(-1));
    let b:MapPutResult<i16> = map_put(&mut m,cast::<u8>(7),cast::<i16>(-32768));
    let mut c:MapCursor<u8,i16> = map_iter_begin(&m);
    let n:MapIterResult<u8,i16> = map_iter_next(&mut c);
    let peer:MapLookupResult<u64> = map_get(&p,true);
    map_iter_end(c);
    let removed:MapLookupResult<i16> = map_remove(&mut m,cast::<u8>(3));
    let mut d:MapCursor<u8,i16> = map_iter_begin(&m);
    let n2:MapIterResult<u8,i16> = map_iter_next(&mut d);
    map_iter_end(d);
    map_drop(m);
    map_drop(p);
    return n2.value;
}
"#;

#[test]
fn exact_cursor_activations_and_unified_result_ids_are_source_sealed() {
    use ScalarKind::*;
    let g = lower_map_iterator_source(SOURCE).unwrap();
    assert_eq!(g.source(), SOURCE);
    assert_eq!(g.tier(), HeapMapTier::Slots8);
    assert_eq!(
        g.owner_types(),
        [
            CollectionType::Map {
                key: U8,
                value: I16
            },
            CollectionType::Map {
                key: Bool,
                value: U64
            },
        ]
    );
    assert_eq!(
        g.cursors(),
        [MapCursorWitness {
            owner: 0,
            key: U8,
            value: I16
        }; 2]
    );
    assert_eq!(
        g.result_types(),
        [
            R::Map(TypedResultKind::Reserve),
            R::Map(TypedResultKind::Reserve),
            R::Map(TypedResultKind::Put(I16)),
            R::Map(TypedResultKind::Put(I16)),
            R::Next {
                key: U8,
                value: I16
            },
            R::Map(TypedResultKind::Lookup(U64)),
            R::Map(TypedResultKind::Lookup(I16)),
            R::Next {
                key: U8,
                value: I16
            },
        ]
    );
    assert_eq!(
        g.sites().iter().map(|s| s.operation).collect::<Vec<_>>(),
        [
            I::Map(M::Empty { owner: 0 }),
            I::Map(M::Empty { owner: 1 }),
            I::Map(M::Reserve {
                owner: 0,
                target: 4,
                dest: 0
            }),
            I::Map(M::Reserve {
                owner: 1,
                target: 2,
                dest: 1
            }),
            I::Map(M::Put {
                owner: 0,
                key: 3,
                value: 65535,
                dest: 2
            }),
            I::Map(M::Put {
                owner: 0,
                key: 7,
                value: 32768,
                dest: 3
            }),
            I::Begin {
                owner: 0,
                cursor: 0
            },
            I::Next { cursor: 0, dest: 4 },
            I::Map(M::Get {
                owner: 1,
                key: 1,
                dest: 5
            }),
            I::End { cursor: 0 },
            I::Map(M::Remove {
                owner: 0,
                key: 3,
                dest: 6
            }),
            I::Begin {
                owner: 0,
                cursor: 1
            },
            I::Next { cursor: 1, dest: 7 },
            I::End { cursor: 1 },
            I::Map(M::Drop { owner: 0 }),
            I::Map(M::Drop { owner: 1 }),
        ]
    );
    assert_eq!(g.return_kind(), I16);
    assert_eq!(
        g.return_value(),
        MapIteratorReturnValue::Field {
            result: 7,
            field: F::Value
        }
    );
    assert_eq!(g.allowed_returns(), [0, 32768, 65535]);
    assert_eq!(g.positive_reserve_sites(), 2);
    for s in g.sites() {
        assert!(s.span.start < s.span.end && SOURCE.get(s.span.start..s.span.end).is_some());
    }
    assert!(lower_source(SOURCE).is_err());
    assert!(lower_typed_source(SOURCE).is_err());
    let changed = format!("\n{SOURCE}");
    assert_ne!(lower_map_iterator_source(&changed).unwrap(), g);
}

#[test]
fn exact_all_copy_kind_cursor_shapes_and_distinct_result_fields() {
    for (name, literal, kind) in [
        ("bool", "true", ScalarKind::Bool),
        ("u8", "cast::<u8>(255)", ScalarKind::U8),
        ("i16", "cast::<i16>(-32768)", ScalarKind::I16),
        ("u64", "cast::<u64>(18446744073709551615)", ScalarKind::U64),
    ] {
        let source = format!(
            r#"#[verified] fn main()->{name} effects [Alloc] ensures {{ result=={literal} }} {{
            let mut m:HashMap<{name},{name}> = map_empty();
            let r:MapReserveResult=map_try_reserve(&mut m,2);
            let p:MapPutResult<{name}> = map_put(&mut m,{literal},{literal});
            let mut c:MapCursor<{name},{name}> = map_iter_begin(&m);
            let n:MapIterResult<{name},{name}> = map_iter_next(&mut c);
            map_iter_end(c); map_drop(m); return n.key;
        }}"#
        );
        let g = lower_map_iterator_source(&source).unwrap();
        assert_eq!(
            g.cursors(),
            [MapCursorWitness {
                owner: 0,
                key: kind,
                value: kind
            }]
        );
        assert_eq!(g.return_kind(), kind);
        assert_eq!(
            g.return_value(),
            MapIteratorReturnValue::Field {
                result: 2,
                field: F::Key
            }
        );
        let next = R::Next {
            key: kind,
            value: kind,
        };
        assert_eq!(next.field_kind(F::Key), Some(kind));
        assert_eq!(next.field_kind(F::Value), Some(kind));
        assert_eq!(next.field_kind(F::Present), Some(ScalarKind::Bool));
        assert_eq!(next.field_kind(F::Status), None);
    }
    assert_eq!(R::Map(TypedResultKind::Reserve).field_kind(F::Value), None);
    assert_eq!(
        R::Map(TypedResultKind::Put(ScalarKind::I16)).field_kind(F::Status),
        Some(ScalarKind::U64)
    );
    assert_eq!(
        R::Map(TypedResultKind::Lookup(ScalarKind::I16)).field_kind(F::Present),
        None
    );
    let bool_source = SOURCE
        .replace("main()->i16", "main()->bool")
        .replace(
            "result==cast::<i16>(0) || result==cast::<i16>(-1) || result==cast::<i16>(-32768)",
            "result==false || result==true",
        )
        .replace("return n2.value;", "return n2.present;");
    assert_eq!(
        lower_map_iterator_source(&bool_source)
            .unwrap()
            .return_value(),
        MapIteratorReturnValue::Field {
            result: 7,
            field: F::Present
        }
    );
}

#[test]
fn rejects_stale_foreign_reborrow_copy_escape_and_every_frozen_lender_access() {
    for (old, new) in [
        ("map_iter_begin(&m)", "map_iter_begin(&mut m)"),
        (
            "MapCursor<u8,i16> = map_iter_begin(&m)",
            "MapCursor<u64,i16> = map_iter_begin(&m)",
        ),
        (
            "MapCursor<u8,i16> = map_iter_begin(&m)",
            "MapCursor<u8,u8> = map_iter_begin(&m)",
        ),
        (
            "MapCursor<u8,i16> = map_iter_begin(&m)",
            "MapCursor<u8,i16> = map_iter_begin(&c)",
        ),
        ("map_iter_next(&mut c)", "map_iter_next(&c)"),
        ("map_iter_next(&mut c)", "map_iter_next(&mut m)"),
        (
            "MapIterResult<u8,i16> = map_iter_next(&mut c)",
            "MapIterResult<u8,u64> = map_iter_next(&mut c)",
        ),
        (
            "MapIterResult<u8,i16> = map_iter_next(&mut c)",
            "MapLookupResult<i16> = map_iter_next(&mut c)",
        ),
        ("map_iter_next(&mut d)", "map_iter_next(&mut c)"), // stale cursor from ended activation
        ("map_iter_end(d)", "map_iter_end(c)"),             // same numeric shape, stale identity
        ("map_iter_end(c)", "map_iter_end(&mut c)"),
        ("map_iter_end(c)", "map_iter_end(m)"),
        ("map_iter_end(c);", ""),
        ("map_iter_end(c);", "map_iter_end(c); map_iter_end(c);"),
        (
            "map_iter_end(c);",
            "map_iter_end(c); let stale:MapIterResult<u8,i16> = map_iter_next(&mut c);",
        ),
        ("let n:MapIterResult", "let mut n:MapIterResult"),
        ("let mut c:MapCursor", "let c:MapCursor"),
        (
            "let n:MapIterResult<u8,i16> = map_iter_next(&mut c);",
            "let mut copy:MapCursor<u8,i16> = c;",
        ),
        (
            "let n:MapIterResult<u8,i16> = map_iter_next(&mut c);",
            "let mut extra:MapCursor<bool,u64> = map_iter_begin(&p);",
        ),
        (
            "let n:MapIterResult<u8,i16> = map_iter_next(&mut c);",
            "let mut reborrow:MapCursor<u8,i16> = map_iter_begin(&m);",
        ),
        (
            "let peer:MapLookupResult<u64> = map_get(&p,true);",
            "let forbidden:MapLookupResult<i16> = map_get(&m,cast::<u8>(3));",
        ),
        (
            "let peer:MapLookupResult<u64> = map_get(&p,true);",
            "let forbidden:MapReserveResult = map_try_reserve(&mut m,0);",
        ),
        (
            "let peer:MapLookupResult<u64> = map_get(&p,true);",
            "let forbidden:MapPutResult<i16> = map_put(&mut m,cast::<u8>(3),cast::<i16>(-1));",
        ),
        (
            "let peer:MapLookupResult<u64> = map_get(&p,true);",
            "let forbidden:MapLookupResult<i16> = map_remove(&mut m,cast::<u8>(3));",
        ),
        (
            "let peer:MapLookupResult<u64> = map_get(&p,true);",
            "let mut forbidden:HashMap<u8,i16> = m;",
        ),
        (
            "let peer:MapLookupResult<u64> = map_get(&p,true);",
            "map_drop(m);",
        ),
        (
            "let peer:MapLookupResult<u64> = map_get(&p,true);",
            "map_drop(c);",
        ),
        ("return n2.value;", "return d;"),
        ("return n2.value;", "return n2.present;"),
        ("return n2.value;", "return n2.status;"),
        ("return n2.value;", "return n2.key;"),
        ("return n2.value;", "return a.key;"),
        ("map_try_reserve(&mut m,4)", "map_try_reserve(&mut m,16)"),
        (
            "map_put(&mut m,cast::<u8>(3),",
            "map_put(&mut m,cast::<u8>(256),",
        ),
        ("effects [Alloc]", "effects [Alloc, Io]"),
        ("let mut m:HashMap<u8,i16>", "let mut m:HashSet<u8>"),
    ] {
        assert!(SOURCE.contains(old));
        assert!(
            lower_map_iterator_source(&SOURCE.replace(old, new)).is_err(),
            "{old} -> {new}"
        );
    }
    // A peer may mutate independently or even be dropped while the lender
    // remains reserved; frozen owner identity stays exact by construction.
    let peer = SOURCE.replace(
        "let peer:MapLookupResult<u64> = map_get(&p,true);",
        "let peer:MapPutResult<u64> = map_put(&mut p,true,cast::<u64>(99));",
    );
    assert!(lower_map_iterator_source(&peer).is_ok());
    let peer = SOURCE
        .replace(
            "let peer:MapLookupResult<u64> = map_get(&p,true);",
            "map_drop(p);",
        )
        .replace("map_drop(m);\n    map_drop(p);", "map_drop(m);");
    assert!(lower_map_iterator_source(&peer).is_ok());
}

fn source(body: &str) -> String {
    format!(
        "#[verified] fn main()->u64 effects [Alloc] ensures {{ result==cast::<u64>(0) }} {{ {body} return cast::<u64>(0); }}"
    )
}
#[test]
fn exact_cursor_and_overall_source_budgets() {
    let empty = "let mut m:HashMap<bool,bool> = map_empty();";
    let begin = "let mut c:MapCursor<bool,bool> = map_iter_begin(&m);";
    let close = "map_iter_end(c); map_drop(m);";
    let mut body = format!("{empty}{begin}");
    for i in 0..10 {
        body.push_str(&format!(
            "let n{i}:MapIterResult<bool,bool> = map_iter_next(&mut c);"
        ));
    }
    assert!(lower_map_iterator_source(&source(&format!("{body}{close}"))).is_ok());
    assert!(matches!(
        lower_map_iterator_source(&source(&format!(
            "{body}let n10:MapIterResult<bool,bool> = map_iter_next(&mut c);{close}"
        ))),
        Err(ProjectionError::Bounds)
    ));
    let twice = format!(
        "{empty}{begin}map_iter_end(c);let mut d:MapCursor<bool,bool> = map_iter_begin(&m); map_iter_end(d);"
    );
    assert_eq!(
        lower_map_iterator_source(&source(&format!("{twice} map_drop(m);")))
            .unwrap()
            .cursors()
            .len(),
        2
    );
    assert!(matches!(
        lower_map_iterator_source(&source(&format!(
            "{twice}let mut e:MapCursor<bool,bool> = map_iter_begin(&m); map_iter_end(e);map_drop(m);"
        ))),
        Err(ProjectionError::Bounds)
    ));
    let mut sites = empty.to_owned();
    for i in 0..60 {
        sites.push_str(&format!(
            "let r{i}:MapReserveResult=map_try_reserve(&mut m,0);"
        ));
    }
    assert_eq!(
        lower_map_iterator_source(&source(&format!("{sites}{begin}{close}")))
            .unwrap()
            .sites()
            .len(),
        64
    );
    assert!(matches!(
        lower_map_iterator_source(&source(&format!(
            "{sites}let excess:MapReserveResult=map_try_reserve(&mut m,0);{begin}{close}"
        ))),
        Err(ProjectionError::Bounds)
    ));
    let mut positive = empty.to_owned();
    for i in 0..3 {
        positive.push_str(&format!(
            "let r{i}:MapReserveResult=map_try_reserve(&mut m,2);"
        ));
    }
    assert_eq!(
        lower_map_iterator_source(&source(&format!("{positive}{begin}{close}")))
            .unwrap()
            .positive_reserve_sites(),
        3
    );
    assert!(matches!(
        lower_map_iterator_source(&source(&format!(
            "{positive}let excess:MapReserveResult=map_try_reserve(&mut m,2);{begin}{close}"
        ))),
        Err(ProjectionError::Bounds)
    ));
    assert!(lower_map_iterator_source(&source(&format!("{empty}map_drop(m);"))).is_err());
    let literal = lower_map_iterator_source(&source(&format!("{empty}{begin}{close}"))).unwrap();
    assert_eq!(
        literal.return_value(),
        MapIteratorReturnValue::Literal(Scalar::U64(0))
    );
}

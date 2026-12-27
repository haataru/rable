use rable_mir::{
    heap_map_graph::{
        HeapMapTier, ProjectionError, SetField, SetOperation as O, SetResultKind as R,
        SetReturnValue, lower_set_source, lower_source, lower_typed_source,
    },
    typed_map_scalar::{CollectionType, Scalar, ScalarKind},
};

const SOURCE: &str = r#"
#[verified] fn main()->bool effects [Alloc] ensures { result==false || result==true } {
    let mut s:HashSet<i16> = set_empty();
    let grow:SetReserveResult = set_try_reserve(&mut s,2);
    let insert:SetInsertResult = set_insert(&mut s,cast::<i16>(-32768));
    let duplicate:SetInsertResult = set_insert(&mut s,cast::<i16>(-32768));
    let present:SetContains = set_contains(&s,cast::<i16>(-32768));
    let mut moved:HashSet<i16> = s;
    let removed:SetRemove = set_remove(&mut moved,cast::<i16>(-32768));
    set_drop(moved);
    return removed.removed;
}
"#;

#[test]
fn exact_set_operations_and_distinct_status_presence_roles_are_source_sealed() {
    let graph = lower_set_source(SOURCE).unwrap();
    assert_eq!(graph.source(), SOURCE);
    assert_eq!(graph.tier(), HeapMapTier::Slots8);
    assert_eq!(
        graph.owner_types(),
        &[CollectionType::Set {
            key: ScalarKind::I16
        }; 2]
    );
    assert_eq!(
        graph.result_types(),
        &[R::Reserve, R::Insert, R::Insert, R::Contains, R::Remove]
    );
    assert_eq!(graph.positive_reserve_sites(), 1);
    assert_eq!(graph.return_kind(), ScalarKind::Bool);
    assert_eq!(graph.allowed_returns(), [0, 1]);
    assert_eq!(
        graph.return_value(),
        SetReturnValue::Field {
            result: 4,
            field: SetField::Removed
        }
    );
    let key = Scalar::I16(i16::MIN);
    assert_eq!(
        graph
            .sites()
            .iter()
            .map(|s| s.operation)
            .collect::<Vec<_>>(),
        [
            O::Empty { owner: 0 },
            O::Reserve {
                owner: 0,
                target: 2,
                dest: 0
            },
            O::Insert {
                owner: 0,
                key,
                dest: 1
            },
            O::Insert {
                owner: 0,
                key,
                dest: 2
            },
            O::Contains {
                owner: 0,
                key,
                dest: 3
            },
            O::Move { source: 0, dest: 1 },
            O::Remove {
                owner: 1,
                key,
                dest: 4
            },
            O::Drop { owner: 1 },
        ]
    );
    for site in graph.sites() {
        let span = site.span;
        assert!(span.start < span.end);
        assert!(SOURCE.get(span.start..span.end).is_some());
    }
    assert!(lower_source(SOURCE).is_err());
    assert!(lower_typed_source(SOURCE).is_err());
    let changed = format!("\n{SOURCE}");
    assert_ne!(lower_set_source(&changed).unwrap(), graph);
}

#[test]
fn four_canonical_key_kinds_and_result_fields_without_neutral_payload() {
    for (name, literal, key) in [
        ("bool", "true", Scalar::Bool(true)),
        ("u8", "cast::<u8>(255)", Scalar::U8(255)),
        ("i16", "cast::<i16>(-1)", Scalar::I16(-1)),
        (
            "u64",
            "cast::<u64>(18446744073709551615)",
            Scalar::U64(u64::MAX),
        ),
    ] {
        let source = format!(
            r#"#[verified] fn main()->u64 effects [Alloc] ensures {{ result==cast::<u64>(0) || result==cast::<u64>(1) || result==cast::<u64>(2) }} {{
            let mut s:HashSet<{name}> = set_empty();
            let r:SetReserveResult = set_try_reserve(&mut s,8);
            let p:SetInsertResult = set_insert(&mut s,{literal});
            let c:SetContains = set_contains(&s,{literal});
            let d:SetRemove = set_remove(&mut s,{literal});
            set_drop(s);
            return p.status;
        }}"#
        );
        let g = lower_set_source(&source).unwrap();
        assert_eq!(g.owner_types(), [CollectionType::Set { key: key.kind() }]);
        assert_eq!(
            g.sites()[2].operation,
            O::Insert {
                owner: 0,
                key,
                dest: 1
            }
        );
        assert_eq!(
            g.sites()[3].operation,
            O::Contains {
                owner: 0,
                key,
                dest: 2
            }
        );
        assert_eq!(
            g.sites()[4].operation,
            O::Remove {
                owner: 0,
                key,
                dest: 3
            }
        );
        assert_eq!(
            g.return_value(),
            SetReturnValue::Field {
                result: 1,
                field: SetField::Status
            }
        );
        assert_eq!(g.return_kind(), ScalarKind::U64);
        assert_eq!(g.allowed_returns(), [0, 1, 2]);
        let contains = source
            .replace("main()->u64", "main()->bool")
            .replace(
                "result==cast::<u64>(0) || result==cast::<u64>(1) || result==cast::<u64>(2)",
                "result==false || result==true",
            )
            .replace("return p.status;", "return c.present;");
        assert_eq!(
            lower_set_source(&contains).unwrap().return_value(),
            SetReturnValue::Field {
                result: 2,
                field: SetField::Present
            }
        );
    }
    assert_eq!(
        R::Reserve.field_kind(SetField::Status),
        Some(ScalarKind::U64)
    );
    assert_eq!(
        R::Insert.field_kind(SetField::Status),
        Some(ScalarKind::U64)
    );
    assert_eq!(
        R::Contains.field_kind(SetField::Present),
        Some(ScalarKind::Bool)
    );
    assert_eq!(
        R::Remove.field_kind(SetField::Removed),
        Some(ScalarKind::Bool)
    );
    for (role, field) in [
        (R::Contains, SetField::Status),
        (R::Remove, SetField::Present),
        (R::Reserve, SetField::Removed),
        (R::Insert, SetField::Present),
        (R::Contains, SetField::Removed),
    ] {
        assert_eq!(role.field_kind(field), None);
    }
}

#[test]
fn rejects_alias_retype_mixed_map_wrong_keys_borrows_fields_and_capacity() {
    for (old, new) in [
        ("HashSet<i16> = s", "HashSet<u64> = s"),
        ("HashSet<i16> = s", "HashMap<i16,u64> = s"),
        (
            "HashSet<i16> = set_empty()",
            "HashMap<i16,u64> = map_empty()",
        ),
        ("HashSet<i16> = set_empty()", "HashSet<i8> = set_empty()"),
        (
            "HashSet<i16> = set_empty()",
            "HashSet<i16,i16> = set_empty()",
        ),
        ("HashSet<i16> = set_empty()", "HashSet<i16> = map_empty()"),
        (
            "let mut moved:HashSet<i16> = s;",
            "let mut moved:HashSet<i16> = &mut s;",
        ),
        ("set_remove(&mut moved,", "set_remove(&mut s,"),
        ("set_insert(&mut s,", "set_insert(&s,"),
        ("set_contains(&s,", "set_contains(&mut s,"),
        ("set_remove(&mut moved,", "set_remove(&moved,"),
        ("set_try_reserve(&mut s,", "set_try_reserve(&s,"),
        ("cast::<i16>(-32768)", "cast::<i16>(32768)"),
        ("cast::<i16>(-32768)", "cast::<u64>(32768)"),
        ("cast::<i16>(-32768)", "-32768"),
        ("cast::<i16>(-32768)", "cast::<i16>(cast::<u64>(32768))"),
        ("set_insert(&mut s,", "map_put(&mut s,"),
        ("SetContains =", "SetContainsResult ="),
        ("SetContains =", "SetRemove ="),
        ("SetInsertResult =", "MapPutResult<i16> ="),
        ("SetInsertResult =", "SetInsertResult<i16> ="),
        ("removed.removed", "removed.value"),
        ("removed.removed", "removed.present"),
        ("removed.removed", "removed.status"),
        ("removed.removed", "present.removed"),
        ("removed.removed", "insert.present"),
        ("removed.removed", "grow.removed"),
        ("set_drop(moved);", "map_drop(moved);"),
        ("set_drop(moved);", ""),
        ("set_drop(moved);", "set_drop(moved); set_drop(moved);"),
        ("set_try_reserve(&mut s,2)", "set_try_reserve(&mut s,1)"),
        ("set_try_reserve(&mut s,2)", "set_try_reserve(&mut s,16)"),
        ("set_try_reserve(&mut s,2)", "set_try_reserve(&mut s,2+2)"),
        (
            "set_try_reserve(&mut s,2)",
            "set_try_reserve(&mut s,cast::<u64>(2))",
        ),
        ("result==false || result==true", "result==cast::<u64>(0)"),
        ("main()->bool", "main()->u8"),
        ("effects [Alloc]", "effects [Alloc, Io]"),
        ("let present:SetContains", "let mut present:SetContains"),
        ("let mut s:HashSet<i16>", "let s:HashSet<i16>"),
        (
            "let duplicate:SetInsertResult",
            "let insert:SetInsertResult",
        ),
    ] {
        assert!(SOURCE.contains(old));
        assert!(
            lower_set_source(&SOURCE.replace(old, new)).is_err(),
            "{old} -> {new}"
        );
    }
    let status_wrong_kind = SOURCE
        .replace("main()->bool", "main()->u64")
        .replace("result==false || result==true", "result==cast::<u64>(0)");
    assert!(lower_set_source(&status_wrong_kind).is_err());
}

fn source(body: &str) -> String {
    format!(
        "#[verified] fn main()->u64 effects [Alloc] ensures {{ result==cast::<u64>(0) }} {{ {body} return cast::<u64>(0); }}"
    )
}
#[test]
fn exact_lexical_and_operation_budgets_even_for_noop_reserves() {
    let mut body = "let mut s:HashSet<bool> = set_empty();".to_owned();
    for i in 0..62 {
        body.push_str(&format!(
            "let r{i}:SetReserveResult = set_try_reserve(&mut s,0);"
        ));
    }
    let drop = "set_drop(s);";
    assert_eq!(
        lower_set_source(&source(&format!("{body}{drop}")))
            .unwrap()
            .sites()
            .len(),
        64
    );
    assert!(matches!(
        lower_set_source(&source(&format!(
            "{body}let excess:SetReserveResult=set_try_reserve(&mut s,0);{drop}"
        ))),
        Err(ProjectionError::Bounds)
    ));
    let mut positive = "let mut s:HashSet<bool> = set_empty();".to_owned();
    for i in 0..3 {
        positive.push_str(&format!(
            "let r{i}:SetReserveResult=set_try_reserve(&mut s,2);"
        ));
    }
    assert_eq!(
        lower_set_source(&source(&format!("{positive}{drop}")))
            .unwrap()
            .positive_reserve_sites(),
        3
    );
    assert!(matches!(
        lower_set_source(&source(&format!(
            "{positive}let excess:SetReserveResult=set_try_reserve(&mut s,2);{drop}"
        ))),
        Err(ProjectionError::Bounds)
    ));
    let both = "let mut a:HashSet<bool> = set_empty(); let mut b:HashSet<u8> = set_empty();";
    assert!(lower_set_source(&source(&format!("{both}set_drop(a);set_drop(b);"))).is_ok());
    assert!(matches!(
        lower_set_source(&source(&format!(
            "{both}let mut c:HashSet<i16> = set_empty();set_drop(a);set_drop(b);set_drop(c);"
        ))),
        Err(ProjectionError::Bounds)
    ));
    let mut chain = "let mut a0:HashSet<bool> = set_empty();".to_owned();
    for i in 1..8 {
        chain.push_str(&format!("let mut a{i}:HashSet<bool> = a{};", i - 1));
    }
    assert_eq!(
        lower_set_source(&source(&format!("{chain}set_drop(a7);")))
            .unwrap()
            .owner_types()
            .len(),
        8
    );
    assert!(matches!(
        lower_set_source(&source(&format!(
            "{chain}let mut a8:HashSet<bool> = a7;set_drop(a8);"
        ))),
        Err(ProjectionError::Bounds)
    ));
}

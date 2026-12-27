use rable_mir::heap_map_graph::{
    HeapMapTier, classify_heap_map_source, lower_source_minimum_tier, lower_typed_source,
};

const LEGACY: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures {result==0 || result==17} {
    // HashMap<i16,bool>, MapLookupResult<bool>, 256: not declarations.
    let mut m:HashMap<u64,u64> = map_empty();
    let r:MapReserveResult=map_try_reserve(&mut m,CAP);
    let p:MapPutResult=map_put(&mut m,1,17);
    let g:MapLookupResult=map_get(&m,1);
    map_drop(m);
    return g.value;
}
"#;
const TYPED: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(0) || result==cast::<u64>(1)} {
    let mut m:HashMap<i16,bool> = map_empty();
    let r:MapReserveResult=map_try_reserve(&mut m,2);
    let p:MapPutResult<bool> =map_put(&mut m,cast::<i16>(-1),true);
    let g:MapLookupResult<bool> =map_get(&m,cast::<i16>(-1));
    map_drop(m);
    return g.status;
}
"#;
const TYPED_U64: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(0) || result==cast::<u64>(1)} {
    let mut m:HashMap<u64,u64> = map_empty();
    let r:MapReserveResult=map_try_reserve(&mut m,2);
    let p:MapPutResult<u64> =map_put(&mut m,cast::<u64>(1),cast::<u64>(17));
    let g:MapLookupResult<u64> =map_get(&m,cast::<u64>(1));
    map_drop(m);
    return g.status;
}
"#;
const TYPED_RESERVE_ONLY: &str = r#"
#[verified] fn main()->u64 effects [Alloc] ensures {result==cast::<u64>(0) || result==cast::<u64>(1) || result==cast::<u64>(2)} {
    let mut m:HashMap<u8,u64> = map_empty();
    let r:MapReserveResult=map_try_reserve(&mut m,2);
    map_drop(m);
    return r.status;
}
"#;

#[test]
fn exact_declared_dialect_selection_matches_original_projection() {
    for (cap, tier) in [
        (0, HeapMapTier::Slots8),
        (2, HeapMapTier::Slots8),
        (16, HeapMapTier::Slots16),
        (64, HeapMapTier::Slots64),
        (128, HeapMapTier::Slots256),
        (256, HeapMapTier::Slots256),
        (512, HeapMapTier::Slots4096),
        (1024, HeapMapTier::Slots4096),
        (2048, HeapMapTier::Slots4096),
        (4096, HeapMapTier::Slots4096),
    ] {
        let source = LEGACY.replace("CAP", &cap.to_string());
        let classified = classify_heap_map_source(&source).unwrap();
        assert_eq!(classified.legacy().unwrap().tier(), tier);
        assert_eq!(
            classified.legacy().unwrap(),
            &lower_source_minimum_tier(&source).unwrap()
        );
        assert!(classified.typed().is_none());
    }
    let hetero = TYPED.replace("map_drop(m);", "let mut peer:HashMap<u64,u64> = map_empty(); let pp:MapPutResult<u64> = map_put(&mut peer,cast::<u64>(3),cast::<u64>(4)); map_drop(peer); map_drop(m);");
    for source in [TYPED, TYPED_U64, TYPED_RESERVE_ONLY, &hetero] {
        let classified = classify_heap_map_source(source).unwrap();
        assert_eq!(
            classified.typed().unwrap(),
            &lower_typed_source(source).unwrap()
        );
        assert_eq!(classified.typed().unwrap().source(), source);
        assert_eq!(classified.typed().unwrap().tier(), HeapMapTier::Slots8);
        assert!(classified.legacy().is_none());
    }
}

#[test]
fn mixed_unsupported_or_malformed_dialect_never_retries_other_projection() {
    for source in [
        TYPED.replace("MapPutResult<bool>", "MapPutResult"),
        TYPED_U64.replace("MapLookupResult<u64>", "MapLookupResult"),
        TYPED.replace("MapLookupResult<bool>", "MapLookupResult<u64>"),
        TYPED.replace("HashMap<i16,bool>", "HashMap<i16,i32>"),
        TYPED.replace("&mut m,2", "&mut m,16"),
        TYPED.replace("&mut m,2", "&mut m,512"),
        TYPED_U64.replace("&mut m,2", "&mut m,4096"),
        TYPED.replace("cast::<i16>(-1)", "1"),
        TYPED.replace("cast::<i16>(-1)", "cast::<u64>(1)"),
        TYPED.replace("HashMap<i16,bool>", "HashMap<u64,u64>"),
        TYPED.replace("MapReserveResult", "MapReserveResult<u64>"),
        TYPED_U64.replace("MapPutResult<u64>", "MapPutResult<u64,u64>"),
        LEGACY
            .replace("CAP", "2")
            .replace("return g.value;", "return cast::<u64>(17);"),
        LEGACY
            .replace("CAP", "2")
            .replace("MapPutResult", "MapPutResult<u64>"),
        LEGACY
            .replace("CAP", "2")
            .replace("map_drop(m);", "if true {map_drop(m);}"),
        TYPED.replace("map_drop(m);", ""),
        format!("mod hidden;\n{TYPED}"),
    ] {
        assert!(classify_heap_map_source(&source).is_err(), "{source}");
    }
    // A non-u64 owner with otherwise legacy result spelling is rejected;
    // neither old profile nor typed profile may silently erase the type.
    let mixed = LEGACY
        .replace("CAP", "2")
        .replace("HashMap<u64,u64>", "HashMap<u8,u64>");
    assert!(classify_heap_map_source(&mixed).is_err());
}

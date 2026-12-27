use rable_logic::heap_map_proof::{self, ProofError};
use rable_mir::heap_map_graph::{self as graph, HeapMapTier, Operation};

const SOURCE: &str = r#"
#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==1 || result==2}{
    let mut m:HashMap<u64,u64> = map_empty();
    let r:MapReserveResult=map_try_reserve(&mut m,CAP);
    // Capacity-like text and a very large key or payload are not capacities:
    // map_try_reserve(&mut m,64)
    let p:MapPutResult=map_put(&mut m,64,18446744073709551615);
    map_drop(m);
    return r.status;
}
"#;

fn source(cap: u64) -> String {
    SOURCE.replace("CAP", &cap.to_string())
}

#[test]
fn minimum_tier_classifies_exact_literals_before_shared_proof() {
    use HeapMapTier::*;
    for (cap, expected) in [
        (0, Slots8),
        (2, Slots8),
        (4, Slots8),
        (8, Slots8),
        (16, Slots16),
        (32, Slots64),
        (64, Slots64),
        (128, Slots256),
        (256, Slots256),
        (512, Slots4096),
        (1024, Slots4096),
        (2048, Slots4096),
        (4096, Slots4096),
    ] {
        let input = source(cap);
        let g = graph::lower_source_minimum_tier(&input).unwrap();
        assert_eq!(g.source(), input);
        assert_eq!(g.tier(), expected);
        assert_eq!(g, graph::lower_source_with_tier(&input, expected).unwrap());
        assert!(matches!(g.sites()[1].operation,Operation::Reserve { target,.. } if target==cap));
        let inferred = heap_map_proof::verify_minimum_tier(&input).unwrap();
        let explicit = heap_map_proof::verify_with_tier(&input, expected).unwrap();
        assert_eq!(inferred.graph(), explicit.graph());
        assert_eq!(inferred.histories(), explicit.histories());
        assert_eq!(inferred.histories().len(), if cap == 0 { 1 } else { 3 });
        if expected == Slots8 {
            assert_eq!(g, graph::lower_source(&input).unwrap());
            assert_eq!(
                inferred.histories(),
                heap_map_proof::verify(&input).unwrap().histories()
            );
        } else {
            assert!(graph::lower_source(&input).is_err());
            assert!(heap_map_proof::verify(&input).is_err());
        }
    }

    // No reserve site also means the narrow tier; large key/value
    // constants cannot influence it.
    let no_reserve = SOURCE
        .replace("let r:MapReserveResult=map_try_reserve(&mut m,CAP);", "")
        .replace("return r.status;", "return 0;");
    let proof = heap_map_proof::verify_minimum_tier(&no_reserve).unwrap();
    assert_eq!(proof.graph().tier(), Slots8);
    assert_eq!(proof.graph().positive_reserve_sites(), 0);
    assert_eq!(proof.histories().len(), 1);

    // Highest stored capacity can precede a lower/no-op reserve, or be
    // last. Complete and missing-response paths do not select runtime tier.
    for capacities in [
        [64, 16, 2],
        [2, 16, 64],
        [16, 8, 2],
        [256, 64, 128],
        [2, 16, 128],
    ] {
        let input=source(capacities[0]).replace("map_drop(m);",&format!(
            "let a:MapReserveResult=map_try_reserve(&mut m,{}); let b:MapReserveResult=map_try_reserve(&mut m,{}); map_drop(m);",
            capacities[1], capacities[2]
        ));
        let expected = if capacities.iter().any(|&cap| cap >= 128) {
            Slots256
        } else if capacities.contains(&64) {
            Slots64
        } else {
            Slots16
        };
        let verified = heap_map_proof::verify_minimum_tier(&input).unwrap();
        assert_eq!(verified.graph().tier(), expected);
        assert_eq!(verified.histories().len(), 15);
        assert_eq!(verified.graph().positive_reserve_sites(), 3);
        assert_eq!(
            verified.graph(),
            heap_map_proof::verify_with_tier(&input, expected)
                .unwrap()
                .graph()
        );
        assert!(graph::lower_source_with_tier(&input, Slots8).is_err());
        if expected == Slots64 {
            assert!(graph::lower_source_with_tier(&input, Slots16).is_err());
        }
    }
}

#[test]
fn minimum_tier_rejects_bad_source_without_widening_or_retry() {
    use HeapMapTier::*;
    for target in [1, 3, 17, 65, 129, 255, 257, 513, 4097, u64::MAX] {
        let input = source(target);
        assert!(graph::lower_source_minimum_tier(&input).is_err());
        assert!(heap_map_proof::verify_minimum_tier(&input).is_err());
    }
    let input = source(16);
    for changed in [
        input.replace("&mut m,16", "&mut m,8+8"),
        input.replace("&mut m,16", "&mut m,18446744073709551616"),
        input.replace("&mut m,16", "&mut m,p.value"),
        input.replace("HashMap<u64,u64>", "HashMap<u64,u8>"),
        input.replace("map_drop(m);", "if true {map_drop(m);}"),
        input.replace("map_drop(m);", ""),
        input.replace("effects [Alloc]", "effects [Alloc, Io]"),
        format!("mod hidden;\n{input}"),
    ] {
        assert!(graph::lower_source_minimum_tier(&changed).is_err());
        assert!(heap_map_proof::verify_minimum_tier(&changed).is_err());
    }
    let refuted = input.replace("result==0 || result==1 || result==2", "result==0");
    assert_eq!(
        graph::lower_source_minimum_tier(&refuted).unwrap().tier(),
        Slots16
    );
    assert!(matches!(
        heap_map_proof::verify_minimum_tier(&refuted),
        Err(ProofError::Refuted { .. })
    ));
    // Identical operation graph or source is not enough to coerce tier.
    let minimum = graph::lower_source_minimum_tier(&source(8)).unwrap();
    let wider = graph::lower_source_with_tier(&source(8), Slots64).unwrap();
    assert_eq!(minimum.sites(), wider.sites());
    assert_eq!(minimum.source(), wider.source());
    assert_ne!(minimum, wider);
}

use rable_mir::heap_map_graph::{self as graph, HeapMapTier, Operation, ProjectionError};
use std::fmt::Write;

fn source(capacities: &[u64], sites: usize) -> String {
    let mut source = String::from(
        "#[verified] fn main()->u64 effects [Alloc] ensures{result==0}{\n\
         let mut m:HashMap<u64,u64> = map_empty();\n",
    );
    // Neither large key/payload nor commented capacity-like text may select
    // the tier. Every actual stored reserve, including zero, is a site.
    source.push_str("// map_try_reserve(&mut m,4096);\n");
    for (i, cap) in capacities.iter().enumerate() {
        writeln!(
            source,
            "let r{i}:MapReserveResult=map_try_reserve(&mut m,{cap});"
        )
        .unwrap();
    }
    for i in 0..sites.checked_sub(capacities.len() + 2).unwrap() {
        writeln!(
            source,
            "let p{i}:MapPutResult=map_put(&mut m,4096,18446744073709551615);"
        )
        .unwrap();
    }
    source.push_str("map_drop(m); return 0;\n}");
    source
}

#[test]
fn sparse_minimum_draft_seals_exact_corresponding_tier() {
    use HeapMapTier::*;
    for (cap, tier) in [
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
        let input = source(&[cap], 5);
        let selected = graph::lower_source_minimum_tier(&input).unwrap();
        assert_eq!(selected.tier(), tier);
        assert_eq!(selected.source(), input);
        assert_eq!(
            selected,
            graph::lower_source_with_tier(&input, tier).unwrap()
        );
        assert!(
            matches!(selected.sites()[1].operation, Operation::Reserve { target, .. } if target == cap)
        );
    }
    let no_reserve = source(&[], 3);
    let selected = graph::lower_source_minimum_tier(&no_reserve).unwrap();
    assert_eq!(selected, graph::lower_source(&no_reserve).unwrap());
    assert_eq!(selected.tier(), Slots8);
}

#[test]
fn sparse_minimum_checks_selected_site_and_positive_reserve_horizons_after_draft() {
    use HeapMapTier::*;
    // These are intentionally too large to lower under the Slots4096 exact
    // envelope; minimum selection must retain their old 64/3 horizon.
    for targets in [[8, 2, 2], [16, 8, 2], [64, 32, 16], [256, 128, 64]] {
        let input = source(&targets, 64);
        let selected = graph::lower_source_minimum_tier(&input).unwrap();
        let tier = match targets[0] {
            8 => Slots8,
            16 => Slots16,
            64 => Slots64,
            256 => Slots256,
            _ => unreachable!(),
        };
        assert_eq!(
            selected,
            graph::lower_source_with_tier(&input, tier).unwrap()
        );
        let classified = graph::classify_heap_map_source(&input).unwrap();
        assert_eq!(classified.legacy(), Some(&selected));
        assert!(classified.typed().is_none());
        assert_eq!(selected.sites().len(), 64);
        assert_eq!(selected.positive_reserve_sites(), 3);
        assert!(graph::lower_source_with_tier(&input, Slots4096).is_err());
        assert!(matches!(
            graph::lower_source_minimum_tier(&source(&targets, 65)),
            Err(ProjectionError::Bounds)
        ));
    }
    // The highest literal may be first, last or before positive no-op sites;
    // no actual allocation history can change the selected tier.
    for targets in [[512, 2], [2, 4096], [4096, 4096], [4096, 0]] {
        let input = source(&targets, 16);
        let selected = graph::lower_source_minimum_tier(&input).unwrap();
        assert_eq!(selected.tier(), Slots4096);
        let classified = graph::classify_heap_map_source(&input).unwrap();
        assert_eq!(classified.legacy(), Some(&selected));
        assert!(classified.typed().is_none());
        assert_eq!(selected.sites().len(), 16);
        assert_eq!(
            selected.positive_reserve_sites(),
            targets.iter().filter(|&&n| n > 0).count()
        );
        assert_eq!(
            selected,
            graph::lower_source_with_tier(&input, Slots4096).unwrap()
        );
        assert!(matches!(
            graph::lower_source_minimum_tier(&source(&targets, 17)),
            Err(ProjectionError::Bounds)
        ));
        assert!(matches!(
            graph::classify_heap_map_source(&source(&targets, 17)),
            Err(ProjectionError::Bounds)
        ));
    }
    for targets in [[512, 2, 2], [2, 512, 2], [2, 2, 4096], [4096, 4096, 4096]] {
        assert!(matches!(
            graph::lower_source_minimum_tier(&source(&targets, 16)),
            Err(ProjectionError::Bounds)
        ));
        assert!(matches!(
            graph::classify_heap_map_source(&source(&targets, 16)),
            Err(ProjectionError::Bounds)
        ));
        assert!(matches!(
            graph::lower_source_minimum_tier(&source(&targets, 64)),
            Err(ProjectionError::Bounds)
        ));
    }
    let zero = source(&[4096, 0, 0, 0, 0], 16);
    let selected = graph::lower_source_minimum_tier(&zero).unwrap();
    assert_eq!(selected.tier(), Slots4096);
    assert_eq!(selected.positive_reserve_sites(), 1);
}

#[test]
fn sparse_minimum_rejects_malformed_structure_before_sealing() {
    for target in [1, 3, 257, 513, 4095, 4097, 8192, u64::MAX] {
        assert!(graph::lower_source_minimum_tier(&source(&[target], 5)).is_err());
    }
    let input = source(&[4096], 5);
    for invalid in [
        input.replace("&mut m,4096", "&mut m,2048+2048"),
        input.replace("&mut m,4096", "&mut m,18446744073709551616"),
        input.replace("&mut m,4096", "&mut m,r0.status"),
        input.replace("&mut m,4096", "&m,4096"),
        input.replace("HashMap<u64,u64>", "HashMap<u64,u8>"),
        input.replace("MapPutResult", "MapPutResult<u64>"),
        input.replace("map_drop(m);", "if true {map_drop(m);}"),
        input.replace("map_drop(m);", ""),
        input.replace("effects [Alloc]", "effects [Alloc, Io]"),
        format!("mod hidden;\n{input}"),
    ] {
        assert!(
            graph::lower_source_minimum_tier(&invalid).is_err(),
            "{invalid}"
        );
    }
}

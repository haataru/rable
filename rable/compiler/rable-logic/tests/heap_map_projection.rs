use rable_logic::heap_map_proof::{self, Completion, OperationResult, ProofError};
use rable_mir::heap_map_graph::{self, Field, Operation, ReturnValue};
use rable_semantics::resource_reference::ReserveResponse::{Available, Denied};

const SOURCE: &str = r#"
#[verified]
fn main()->u64 effects [Alloc] ensures{result==0 || result==93}{
    let mut m:HashMap<u64,u64> = map_empty();
    let z:MapReserveResult=map_try_reserve(&mut m,0);
    let r:MapReserveResult=map_try_reserve(&mut m,2);
    let x:MapPutResult=map_put(&mut m,1,7);
    let y:MapPutResult=map_put(&mut m,3,93);
    let repl:MapPutResult=map_put(&mut m,1,42);
    let rm:MapLookupResult=map_remove(&mut m,1);
    let mut moved:HashMap<u64,u64> = m;
    let r4:MapReserveResult=map_try_reserve(&mut moved,4);
    let r4again:MapReserveResult=map_try_reserve(&mut moved,4);
    let captured:MapLookupResult=map_get(&moved,3);
    map_drop(moved);
    return captured.value;
}
"#;

#[test]
fn heap_map_projection_and_all_finite_contract_histories() {
    let proof = heap_map_proof::verify(SOURCE).unwrap();
    let graph = proof.graph();
    assert_eq!(graph.source(), SOURCE);
    assert_eq!(graph.owner_count(), 2);
    assert_eq!(graph.result_count(), 9);
    assert_eq!(graph.positive_reserve_sites(), 3);
    assert_eq!(graph.allowed_returns(), &[0, 93]);
    assert_eq!(
        graph.return_value(),
        ReturnValue::Field {
            result: 8,
            field: Field::Value
        }
    );
    assert!(matches!(
        graph.sites()[7].operation,
        Operation::Move { source: 0, dest: 1 }
    ));
    assert!(
        graph
            .sites()
            .iter()
            .all(|s| !SOURCE[s.span.start..s.span.end].is_empty())
    );
    assert_eq!(proof.histories().len(), 15);
    let full = proof
        .histories()
        .iter()
        .filter(|h| h.responses.len() == 3)
        .count();
    assert_eq!(full, 8);
    let missing = &proof.histories()[0];
    assert_eq!(missing.completion, Completion::MissingResponse { site: 2 });
    assert_eq!(missing.consumed, 0);
    assert_eq!(missing.steps.len(), 2);
    assert_eq!(
        missing.steps[1].result,
        Some(OperationResult {
            status: 0,
            value: 0
        })
    );
    // Normal path: collision, old value replacement/remove, move preserving
    // exact owner identity, fresh rehash, no-op skipping third reply.
    let all = proof
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Available, Available])
        .unwrap();
    assert_eq!(all.completion, Completion::Returned(93));
    assert_eq!(all.consumed, 2);
    assert_eq!(
        all.steps[5].result,
        Some(OperationResult {
            status: 1,
            value: 7
        })
    );
    assert_eq!(
        all.steps[6].result,
        Some(OperationResult {
            status: 1,
            value: 42
        })
    );
    let old = &all.steps[6].after.owners[0];
    let moved = &all.steps[7].after.owners[0];
    assert_eq!(
        (old.identity, old.backing, old.revision),
        (moved.identity, moved.backing, moved.revision)
    );
    assert_eq!(old.slots, moved.slots);
    assert_eq!(moved.place, 1);
    assert_eq!(all.steps[8].after.owners[0].slots[3].value, 93);
    assert_eq!(all.steps[9].after, all.steps[8].after);
    assert_eq!(all.steps[11].after.retired_backings, vec![0, 1]);
    assert_eq!(all.steps[11].after.retired_owners, vec![0]);
    assert!(all.steps[11].after.owners.is_empty());
    let denied = proof
        .histories()
        .iter()
        .find(|h| h.responses == [Available, Denied, Denied])
        .unwrap();
    assert_eq!(denied.completion, Completion::Returned(93));
    assert_eq!(denied.consumed, 3);
    assert_eq!(denied.steps[8].after, denied.steps[7].after);
    assert_eq!(denied.steps[9].after, denied.steps[7].after);
    assert_eq!(
        denied.steps[8].result,
        Some(OperationResult {
            status: 2,
            value: 0
        })
    );
}

#[test]
fn heap_map_projection_rejects_graph_widening_and_false_contract() {
    for source in [
        SOURCE.replace("HashMap<u64,u64>", "HashMap<u64,u8>"),
        SOURCE.replace("map_get(&moved,3)", "map_get(&mut moved,3)"),
        SOURCE.replace("map_get(&moved,3)", "map_get(&m,3)"),
        SOURCE.replace("map_get(&moved,3)", "other(&moved,3)"),
        SOURCE.replace("map_get(&moved,3)", "map_get(&moved,3+1)"),
        SOURCE.replace("map_drop(moved);", ""),
        SOURCE.replace("map_drop(moved);", "map_drop(moved); map_drop(moved);"),
        SOURCE.replace("return captured.value;", "return r.value;"),
        SOURCE.replace("map_try_reserve(&mut m,2)", "map_try_reserve(&mut m,3)"),
        SOURCE.replace(
            "map_drop(moved);",
            "let again:MapReserveResult=map_try_reserve(&mut moved,8); map_drop(moved);",
        ),
        SOURCE.replace(
            "map_drop(moved);",
            "let alias:&HashMap<u64,u64>=&moved; map_drop(moved);",
        ),
        SOURCE.replace("map_drop(moved);", "if true {map_drop(moved);}"),
        SOURCE.replace("effects [Alloc]", "effects [Alloc, Io]"),
        SOURCE.replace("result==0 || result==93", "true"),
        SOURCE.replace("result==0 || result==93", "result==256"),
        format!("{}\nfn other()->u64{{return 0;}}", SOURCE),
    ] {
        assert!(heap_map_graph::lower_source(&source).is_err(), "{source}");
    }
    let false_contract = SOURCE.replace("result==0 || result==93", "result==0");
    assert!(matches!(
        heap_map_proof::verify(&false_contract),
        Err(ProofError::Refuted { returned: 93, .. })
    ));
}

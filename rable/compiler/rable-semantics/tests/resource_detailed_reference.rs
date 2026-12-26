//! Independent source observation tests. No compiler, machine trace, or
//! symbol names participate in recording actual typed Len/At operations.
use rable_mir::resource_program::{ResourceOp, ResourceProgram, lower_source};
use rable_semantics::byte_vec::Value;
use rable_semantics::resource_reference::{
    Completion, DetailedReport, Event, Fault, ReserveResponse, StorageRead, StorageReadRole, run,
    run_detailed,
};

const SOURCE: &str = r#"
#[verified]
fn pair_values(a: &Vec<u8>, b: &Vec<u8>) -> u8 effects [Alloc]
requires { proof_len(a) == 1 && proof_len(b) == 1 }
ensures { true }
{
    let al: u64 = vec_len(a);
    let bl: u64 = vec_len(b);
    let x: u8 = vec_at(a, 0);
    let y: u8 = vec_at(b, 0);
    if al == bl && x == y { return x; }
    return 99;
}

#[verified]
fn add_sample(v: &mut Vec<u8>) -> u8 effects [Alloc]
requires { proof_cap(v) == 2 && proof_len(v) == 1 }
ensures { true }
{
    let before: u64 = vec_len(v);
    let first: u8 = vec_at(v, 0);
    let pushed: bool = vec_try_push(v, 99);
    if pushed {
        let after: u64 = vec_len(v);
        let second: u8 = vec_at(v, 1);
        if before == 1 && after == 2 && first == 42 { return second; }
    }
    return 98;
}

#[verified]
fn main() -> u8 effects [Alloc]
ensures { true }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 2);
    if reserved { } else {
        let n: u64 = vec_len(&v);
        vec_drop(v);
        if n == 0 { return 20; }
        return 99;
    }
    let pushed: bool = vec_try_push(&mut v, 42);
    if pushed { } else { vec_drop(v); return 99; }
    let direct_len: u64 = vec_len(&v);
    let direct_value: u8 = vec_at(&v, 0);
    let alias_value: u8 = pair_values(&v, &v);
    let mutable_value: u8 = add_sample(&mut v);
    let final_len: u64 = vec_len(&v);
    let final_value: u8 = vec_at(&v, 1);
    vec_drop(v);
    if direct_len == 1 && direct_value == 42 && alias_value == 42 &&
       mutable_value == 99 && final_len == 2 && final_value == 99 { return 42; }
    return 99;
}
"#;

fn source(text: &str) -> ResourceProgram {
    lower_source(&rable_syntax::parse(text).unwrap()).unwrap()
}

fn require_exact_sites(program: &ResourceProgram, detailed: &DetailedReport) {
    for read in &detailed.reads {
        let site = read.site;
        let function = &program.functions[site.function];
        match (
            &function.blocks[site.block].ops[site.instruction],
            read.operation,
        ) {
            (ResourceOp::Len { owner, dest }, StorageRead::Len { result }) => {
                assert_eq!((*owner, *dest), (site.owner, site.dest));
                assert_eq!(result, read.owner.bytes.len() as u64);
            }
            (ResourceOp::At { owner, dest, .. }, StorageRead::At { index, result }) => {
                assert_eq!((*owner, *dest), (site.owner, site.dest));
                assert_eq!(Some(&result), read.owner.bytes.get(index as usize));
            }
            (op, observation) => panic!("read site {site:?} has {op:?}, not {observation:?}"),
        }
        let prior = &detailed.report.events[..read.legacy_events_before];
        let later = &detailed.report.events[read.legacy_events_before..];
        assert!(
            prior
                .iter()
                .any(|e| matches!(e, Event::Enter { activation, function, .. }
            if *activation == site.activation && *function == site.function))
        );
        assert!(
            !prior
                .iter()
                .any(|e| matches!(e, Event::Return { activation, .. }
            if *activation == site.activation))
        );
        if matches!(detailed.report.completion, Completion::Returned(_)) {
            assert!(
                later
                    .iter()
                    .any(|e| matches!(e, Event::Return { activation, function, .. }
                if *activation == site.activation && *function == site.function))
            );
        }
    }
    assert!(
        detailed
            .reads
            .windows(2)
            .all(|p| p[0].legacy_events_before <= p[1].legacy_events_before)
    );
}

#[test]
fn actual_reads_of_owned_shared_alias_and_exclusive_roles_have_exact_order_and_prefix() {
    use StorageRead::{At, Len};
    use StorageReadRole::{Exclusive, Owned, Shared};
    let program = source(SOURCE);
    let responses = [ReserveResponse::Available];
    let detail = run_detailed(&program, &responses, 65_536).unwrap();
    // Detailed read storage has an independent budget, not changed legacy
    // events or execution fuel. The existing report is still exact.
    assert_eq!(detail.report, run(&program, &responses, 65_536).unwrap());
    assert_eq!(
        detail.report.completion,
        Completion::Returned(Value::U8(42))
    );
    assert!(detail.report.live.is_empty());
    assert_eq!(detail.report.reserves_consumed, 1);
    require_exact_sites(&program, &detail);
    let one = &[42][..];
    let two = &[42, 99][..];
    let expected = [
        ("main", Owned, Len { result: 1 }, one),
        (
            "main",
            Owned,
            At {
                index: 0,
                result: 42,
            },
            one,
        ),
        ("pair_values", Shared, Len { result: 1 }, one),
        ("pair_values", Shared, Len { result: 1 }, one),
        (
            "pair_values",
            Shared,
            At {
                index: 0,
                result: 42,
            },
            one,
        ),
        (
            "pair_values",
            Shared,
            At {
                index: 0,
                result: 42,
            },
            one,
        ),
        ("add_sample", Exclusive, Len { result: 1 }, one),
        (
            "add_sample",
            Exclusive,
            At {
                index: 0,
                result: 42,
            },
            one,
        ),
        ("add_sample", Exclusive, Len { result: 2 }, two),
        (
            "add_sample",
            Exclusive,
            At {
                index: 1,
                result: 99,
            },
            two,
        ),
        ("main", Owned, Len { result: 2 }, two),
        (
            "main",
            Owned,
            At {
                index: 1,
                result: 99,
            },
            two,
        ),
    ];
    let owner = detail
        .report
        .events
        .iter()
        .find_map(|e| match e {
            Event::Empty(buf) => Some(buf.id),
            _ => None,
        })
        .unwrap();
    assert_eq!(detail.reads.len(), expected.len());
    for (got, (name, role, operation, bytes)) in detail.reads.iter().zip(expected) {
        assert_eq!(program.functions[got.site.function].name, name);
        assert_eq!(got.role, role);
        assert_eq!(got.operation, operation);
        assert_eq!(got.owner.id, owner);
        assert_eq!(got.owner.capacity, 2);
        assert_eq!(got.owner.bytes, bytes);
    }
    // Two distinct formal roles referring to one original owner, not two
    // identities. Repeated reads at one event insertion point retain order.
    assert_ne!(detail.reads[2].site.owner, detail.reads[3].site.owner);
    assert_eq!(
        detail.reads[2].site.activation,
        detail.reads[5].site.activation
    );
    assert_eq!(
        detail.reads[2].legacy_events_before,
        detail.reads[5].legacy_events_before
    );
    assert!(detail.reads[7].legacy_events_before < detail.reads[8].legacy_events_before);
    assert_eq!(
        detail.reads[0].site.activation,
        detail.reads[11].site.activation
    );
}

#[test]
fn denied_schedule_reads_only_the_actual_empty_owned_prefix_and_preserves_legacy_fuel() {
    let program = source(SOURCE);
    let responses = [ReserveResponse::Denied];
    for fuel in [0, 1, 16, 128, 65_536] {
        let detail = run_detailed(&program, &responses, fuel).unwrap();
        assert_eq!(detail.report, run(&program, &responses, fuel).unwrap());
        require_exact_sites(&program, &detail);
    }
    let detail = run_detailed(&program, &responses, 65_536).unwrap();
    assert_eq!(
        detail.report.completion,
        Completion::Returned(Value::U8(20))
    );
    assert!(detail.report.live.is_empty());
    assert_eq!(detail.reads.len(), 1);
    let read = &detail.reads[0];
    assert_eq!(read.role, StorageReadRole::Owned);
    assert_eq!(read.operation, StorageRead::Len { result: 0 });
    assert_eq!(read.owner.capacity, 0);
    assert!(read.owner.bytes.is_empty());
}

#[test]
fn unsuccessful_read_does_not_invent_a_completed_storage_event() {
    let program = source(
        r#"
        #[verified] fn main() -> u8 effects [Alloc] ensures {true} {
            let v: Vec<u8> = vec_empty::<u8>();
            let n: u64 = vec_len(&v);
            let invalid: u8 = vec_at(&v, 0);
            vec_drop(v);
            return invalid;
        }
    "#,
    );
    let detail = run_detailed(&program, &[], 65_536).unwrap();
    assert_eq!(detail.report, run(&program, &[], 65_536).unwrap());
    assert_eq!(
        detail.report.completion,
        Completion::Fault(Fault::IndexOutsidePrefix)
    );
    require_exact_sites(&program, &detail);
    assert_eq!(detail.reads.len(), 1);
    assert_eq!(detail.reads[0].operation, StorageRead::Len { result: 0 });
}

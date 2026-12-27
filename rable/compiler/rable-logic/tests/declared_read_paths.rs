use rable_logic::declared_read_paths::{BindError, VerifiedDeclaredReadPaths};
use rable_mir::declared_read_paths::{DeclaredReadPaths, PathError, PathInput};
use rable_mir::file_validator::Effect;
use rable_semantics::declared_read_path_reference::{
    NamedSchedule, ReferenceError, ReferenceObservation,
};
use rable_semantics::file_validator_reference::{
    self as file, CloseResponse, CloseStatus, LiveResources, OpenResponse, ReadResponse,
    ReleaseOutcome, ReserveOutcome,
};

const A: &[u8] = b"sample-a.txt";
const B: &[u8] = b"sample-b.txt";
fn input(name: &[u8], used: u64) -> PathInput {
    let mut bytes = [0xff; 32];
    bytes[..name.len()].copy_from_slice(name);
    PathInput { bytes, used }
}
fn schedule<'a>(reads: &'a [ReadResponse<'a>]) -> file::Schedule<'a> {
    file::Schedule {
        path_reserve: ReserveOutcome::Available,
        open: OpenResponse::Opened,
        main_reserve: ReserveOutcome::Available,
        probe_reserve: ReserveOutcome::Available,
        reads,
        close: CloseResponse::Closed,
        release: ReleaseOutcome::Released,
    }
}
fn catalog(limit: u64) -> VerifiedDeclaredReadPaths {
    VerifiedDeclaredReadPaths::verify(&DeclaredReadPaths::new(&[A, B], limit).unwrap()).unwrap()
}
fn closed(report: &file::Report) {
    assert_eq!(
        report.live_resources,
        LiveResources {
            path: false,
            main: false,
            probe: false,
            files: 0
        }
    );
}
#[test]
fn rejects_before_resource_acquisition_and_does_not_consult_schedule() {
    let proof = catalog(17);
    for name in [
        b"".as_slice(),
        b".",
        b"..",
        b"x/y",
        b"x\\y",
        b"x:y",
        b"x\0y",
        b"\x80",
    ] {
        assert_eq!(
            proof.observe(&input(name, name.len() as u64), &[], 0),
            Ok(ReferenceObservation::Rejected(PathError::Invalid))
        );
    }
    for used in [0, 33, u64::MAX] {
        assert_eq!(
            proof.observe(&input(A, used), &[], 0),
            Ok(ReferenceObservation::Rejected(PathError::Invalid))
        );
    }
    for name in [
        b"sample-c.txt".as_slice(),
        b"sample-a",
        b"sample-a.txt.bak",
        b"SAMPLE-A.TXT",
    ] {
        assert_eq!(
            proof.observe(&input(name, name.len() as u64), &[], 0),
            Ok(ReferenceObservation::Rejected(PathError::Undeclared))
        );
    }
}
#[test]
fn exact_name_selects_only_its_own_literal_graph_and_synthetic_responses() {
    let proof = catalog(17);
    let same = catalog(17);
    let a = proof.select(&input(A, A.len() as u64)).unwrap();
    let b = proof.select(&input(B, B.len() as u64)).unwrap();
    assert!(matches!(same.branch(a), Err(BindError::Identity)));
    for (id, name) in [(a, A), (b, B)] {
        let branch = proof.branch(id).unwrap();
        assert_eq!(branch.plan().path, name);
        assert_eq!(branch.plan().effects, [Effect::Alloc, Effect::Io]);
        assert_eq!(branch.max_read_requests(), 18);
    }
    let ar = [ReadResponse::Data(b"abc"), ReadResponse::Eof];
    let br = [ReadResponse::Data(&[255, 0, 9]), ReadResponse::Eof];
    let named = [
        NamedSchedule {
            name: A,
            responses: schedule(&ar),
        },
        NamedSchedule {
            name: B,
            responses: schedule(&br),
        },
    ];
    for (index, (name, payload, code)) in [(A, b"abc".as_slice(), 0), (B, &[255, 0, 9], 1)]
        .into_iter()
        .enumerate()
    {
        let mut caller = input(name, name.len() as u64);
        caller.bytes[name.len()] = b'.'; // inactive bytes are intentionally ignored
        let ReferenceObservation::Selected {
            index: actual,
            name: active,
            acquisition,
        } = proof.observe(&caller, &named, 100_000).unwrap()
        else {
            panic!("missing selected branch")
        };
        assert_eq!(actual, index);
        assert_eq!(active, name);
        assert_eq!(acquisition.open.as_ref().unwrap().path, name);
        assert_eq!(acquisition.main_prefix.as_ref().unwrap().bytes, payload);
        assert_eq!(acquisition.returned(), Some(code));
        closed(&acquisition);
    }
    let reversed = [named[1], named[0]];
    assert_eq!(
        proof.observe(&input(A, A.len() as u64), &reversed, 100_000),
        Err(BindError::Reference(ReferenceError::ScheduleBinding))
    );
    let duplicate = [named[0], named[0]];
    assert_eq!(
        proof.observe(&input(A, A.len() as u64), &duplicate, 100_000),
        Err(BindError::Reference(ReferenceError::ScheduleBinding))
    );
    assert_eq!(
        proof.observe(&input(A, A.len() as u64), &named[..1], 100_000),
        Err(BindError::Reference(ReferenceError::ScheduleBinding))
    );
}
#[test]
fn each_selected_branch_retains_read_bounds_and_cleanup_precedence() {
    let proof = catalog(1);
    let full = [ReadResponse::Data(b"x"), ReadResponse::Data(b"y")];
    let error = [ReadResponse::Data(b"x"), ReadResponse::Error];
    let cases = [
        (
            file::Schedule {
                path_reserve: ReserveOutcome::Denied,
                ..schedule(&[])
            },
            5,
            false,
            false,
        ),
        (
            file::Schedule {
                open: OpenResponse::Denied,
                ..schedule(&[])
            },
            3,
            true,
            false,
        ),
        (
            file::Schedule {
                main_reserve: ReserveOutcome::Denied,
                ..schedule(&[])
            },
            5,
            true,
            true,
        ),
        (
            file::Schedule {
                probe_reserve: ReserveOutcome::Denied,
                ..schedule(&[])
            },
            5,
            true,
            true,
        ),
        (schedule(&full), 4, true, true),
        (schedule(&error), 2, true, true),
        (
            file::Schedule {
                close: CloseResponse::Error,
                ..schedule(&full)
            },
            7,
            true,
            true,
        ),
        (
            file::Schedule {
                close: CloseResponse::Error,
                ..schedule(&error)
            },
            7,
            true,
            true,
        ),
    ];
    for (selected, name) in [A, B].into_iter().enumerate() {
        for (s, code, open, close) in cases {
            let untouched = schedule(&[]); // incomplete if used: peer has no replies
            let named = [
                NamedSchedule {
                    name: A,
                    responses: if selected == 0 { s } else { untouched },
                },
                NamedSchedule {
                    name: B,
                    responses: if selected == 1 { s } else { untouched },
                },
            ];
            let ReferenceObservation::Selected {
                index, acquisition, ..
            } = proof
                .observe(&input(name, name.len() as u64), &named, 100_000)
                .unwrap()
            else {
                panic!("missing selected branch")
            };
            assert_eq!(index, selected);
            assert_eq!(acquisition.returned(), Some(code));
            assert_eq!(acquisition.open.is_some(), open);
            assert_eq!(acquisition.close.is_some(), close);
            if code == 7 {
                assert_eq!(acquisition.close, Some(CloseStatus::Error));
            }
            assert!(acquisition.reads.len() <= 2);
            closed(&acquisition);
        }
    }
}

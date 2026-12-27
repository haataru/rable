//! Independent model-only acceptance for actual whole FilePrefixComposite
//! source. Expected lanes, outcomes and descriptor lifecycle come from
//! literal byte arithmetic and the sealed independent source observation.
use super::{PreparedFixture, prepare_fixture};
use rable_logic::{
    file_prefix_composite::{VerifiedFilePrefixComposite, verify_file_prefix_composite},
    file_prefix_composite_reference::{
        CompositeCompletion, CompositeReport, interpret_verified_file_prefix_composite,
    },
};
use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
use rable_semantics::{
    DescriptorEvent, DescriptorRole, ElfFilePrefixCompositeObservation, FileClosePolicy,
    FileOpenOutcome, FileOpenPolicy, FilePrefixAllocationRole, FilePrefixCompositePolicy,
    FileValidatorRead, FileValidatorReadRole, FileValidatorResponseKind, OpenFailure,
    ResourceFixtureAllocation as A,
    file_prefix_reference::{
        CloseResponse, CloseStatus, Completion, CopyPrefix, LiveResources, OpenOutcome,
        OpenResponse, ReadResponse, Region, ReleaseOutcome, ReserveOutcome, Schedule,
    },
};

const DRIVER: &str =
    include_str!("../../../rable-mir/tests/fixtures/file-prefix/acquire-prefix-draft.rb.txt");
const ENTRY: &str =
    include_str!("../../../rable-mir/tests/fixtures/file-prefix/composite-entry-draft.rb.txt");

#[derive(Clone, Copy)]
enum Analyzer {
    Digits,
    Lf,
}
impl Analyzer {
    fn helper(self) -> &'static str {
        match self {
            Self::Digits => {
                r#"
#[verified] #[total]
fn analyze(lo:u64, hi:u64, used:u64) -> u8
requires { used <= BOUND }
ensures { result <= 3 }
{
 if used == 0 {return 0;}
 let first:u64=lo % 256;
 if first >= 48 && first <= 57 {
   if used >= 9 {
     let ninth:u64=hi % 256;
     if ninth >= 48 && ninth <= 57 {return 3;}
   }
   return 2;
 }
 return 1;
}
"#
            }
            Self::Lf => {
                r#"
#[verified] #[total]
fn analyze(lo:u64, hi:u64, used:u64) -> u8
requires { used <= BOUND }
ensures { result <= 7 }
{
 let last:u64=hi / 72057594037927936;
 let ninth:u64=hi % 256;
 let first:u64=lo % 256;
 if used == 16 && last == 10 {return 7;}
 if used >= 9 && ninth == 10 {return 6;}
 if used >= 1 && first == 10 {return 5;}
 return 4;
}
"#
            }
        }
    }
    // Independent literal byte classifier, not the Rable implementation or
    // its source proof/reference evaluator.
    fn expected(self, bytes: &[u8]) -> u8 {
        match self {
            Self::Digits => match bytes.first() {
                None => 0,
                Some(b) if b.is_ascii_digit() => {
                    if bytes.get(8).is_some_and(u8::is_ascii_digit) {
                        3
                    } else {
                        2
                    }
                }
                Some(_) => 1,
            },
            Self::Lf => {
                if bytes.get(15) == Some(&10) {
                    7
                } else if bytes.get(8) == Some(&10) {
                    6
                } else if bytes.first() == Some(&10) {
                    5
                } else {
                    4
                }
            }
        }
    }
}

fn source(n: u64, analyzer: Analyzer) -> String {
    assert!(n <= 16);
    let driver = DRIVER
        .replace("\r\n", "\n")
        .replace(
            "vec_try_reserve(&mut main_bytes, 16)",
            &format!("vec_try_reserve(&mut main_bytes, {n})"),
        )
        .replace("total < 16", &format!("total < {n}"))
        .replace("total <= 16", &format!("total <= {n}"))
        .replace(
            "proof_cap(&main_bytes) == 16",
            &format!("proof_cap(&main_bytes) == {n}"),
        )
        .replace("16 - total", &format!("{n} - total"))
        .replace("total == 16", &format!("total == {n}"));
    let normalized = ENTRY.replace("\r\n", "\n");
    let (_, main) = normalized.split_once("\n#[verified]\nfn main()").unwrap();
    let helper = analyzer.helper().replace("BOUND", &n.to_string());
    format!("{driver}\n{helper}\n#[verified]\nfn main(){main}")
}
fn proof(text: &str) -> VerifiedFilePrefixComposite {
    let ast = rable_syntax::parse(text).unwrap();
    let checked = check_file_prefix_composite_source(&ast).unwrap();
    verify_file_prefix_composite(&checked).unwrap()
}

fn policy<'a>(n: u64, reads: &'a [FileValidatorRead<'a>]) -> FilePrefixCompositePolicy<'a> {
    FilePrefixCompositePolicy {
        max_bytes: n,
        open: FileOpenPolicy::Opened,
        reads,
        close: FileClosePolicy::Closed,
        allocations: if n == 0 {
            &[A::Available; 2]
        } else {
            &[A::Available; 3]
        },
    }
}
fn reserve(allocations: &[A], index: usize) -> ReserveOutcome {
    match allocations.get(index) {
        Some(A::Available) => ReserveOutcome::Available,
        Some(A::Denied) => ReserveOutcome::Denied,
        None => ReserveOutcome::Unknown,
    }
}
fn reference_reads<'a>(reads: &[FileValidatorRead<'a>]) -> Vec<ReadResponse<'a>> {
    reads
        .iter()
        .map(|r| match r {
            FileValidatorRead::Data(bytes) => ReadResponse::Data(bytes),
            FileValidatorRead::Eof => ReadResponse::Eof,
            FileValidatorRead::Error => ReadResponse::Error,
        })
        .collect()
}
fn reference_schedule<'a>(
    p: FilePrefixCompositePolicy<'_>,
    reads: &'a [ReadResponse<'a>],
) -> Schedule<'a> {
    Schedule {
        path_reserve: reserve(p.allocations, 0),
        open: match p.open {
            FileOpenPolicy::Opened => OpenResponse::Opened,
            FileOpenPolicy::Deny(_) => OpenResponse::Denied,
        },
        // The zero-capacity main reserve cannot consume a positive mapping
        // response. Probe still reserves one distinct byte before any read.
        main_reserve: if p.max_bytes == 0 {
            ReserveOutcome::Available
        } else {
            reserve(p.allocations, 1)
        },
        probe_reserve: reserve(p.allocations, if p.max_bytes == 0 { 1 } else { 2 }),
        reads,
        close: match p.close {
            FileClosePolicy::Closed => CloseResponse::Closed,
            FileClosePolicy::Error => CloseResponse::Error,
        },
        release: ReleaseOutcome::Released,
    }
}
fn reference(
    proof: &VerifiedFilePrefixComposite,
    p: FilePrefixCompositePolicy<'_>,
) -> CompositeReport {
    let reads = reference_reads(p.reads);
    interpret_verified_file_prefix_composite(proof, reference_schedule(p, &reads), 100_000).unwrap()
}
fn packed(bytes: &[u8]) -> CopyPrefix {
    let mut lanes = [0u8; 16];
    lanes[..bytes.len()].copy_from_slice(bytes);
    CopyPrefix {
        lo: u64::from_le_bytes(lanes[..8].try_into().unwrap()),
        hi: u64::from_le_bytes(lanes[8..].try_into().unwrap()),
        used: bytes.len() as u64,
    }
}

// Expected acquired roles depend only on the chosen abstract open stage.
// Track exact releases, success/failure, no duplicate acquisition or leak.
fn descriptors(p: FilePrefixCompositePolicy<'_>, actual: &ElfFilePrefixCompositeObservation) {
    use DescriptorRole::{Directory, Probe, Readable};
    use OpenFailure::*;
    let expected: &[DescriptorRole] = if p.allocations.first() != Some(&A::Available) {
        &[]
    } else {
        match p.open {
            FileOpenPolicy::Deny(ProbeOpen) => &[],
            FileOpenPolicy::Deny(
                ProbeStat
                | ProbeMissingMask
                | ProbeNotRegular
                | ProbeFilesystem
                | ProbeUnsupportedFilesystem
                | DirectoryOpen,
            ) => &[Probe],
            FileOpenPolicy::Deny(DirectoryFilesystem | DirectoryWrongFilesystem | ReadableOpen) => {
                &[Probe, Directory]
            }
            _ => &[Probe, Directory, Readable],
        }
    };
    let mut acquired = Vec::new();
    let mut live = Vec::new();
    for event in &actual.file.descriptors {
        match *event {
            DescriptorEvent::Acquired(role) => {
                assert!(!acquired.contains(&role));
                acquired.push(role);
                live.push(role);
            }
            DescriptorEvent::Released { role, success } => {
                let slot = live
                    .iter()
                    .position(|&id| id == role)
                    .expect("release without acquired descriptor");
                live.remove(slot);
                let expected_failure = matches!(
                    (p.open, role),
                    (FileOpenPolicy::Deny(DirectoryClose), Directory)
                        | (FileOpenPolicy::Deny(ProbeClose), Probe)
                ) || (p.open == FileOpenPolicy::Opened
                    && role == Readable
                    && p.close == FileClosePolicy::Error);
                assert_eq!(success, !expected_failure);
            }
        }
    }
    assert_eq!(acquired, expected);
    assert!(live.is_empty());
    if p.allocations.first() == Some(&A::Available) && p.open == FileOpenPolicy::Opened {
        assert_eq!(
            actual.file.descriptors,
            [
                DescriptorEvent::Acquired(Probe),
                DescriptorEvent::Acquired(Directory),
                DescriptorEvent::Acquired(Readable),
                DescriptorEvent::Released {
                    role: Directory,
                    success: true
                },
                DescriptorEvent::Released {
                    role: Probe,
                    success: true
                },
                DescriptorEvent::Released {
                    role: Readable,
                    success: p.close == FileClosePolicy::Closed
                }
            ]
        );
    }
}

// Both test-only image types must independently check their held bytes
// before and after each model observation. The executable's private marker
// invokes these same cases, without converting the model-only fixture.
trait ModelObservation {
    fn observe(
        &self,
        policy: FilePrefixCompositePolicy<'_>,
    ) -> Result<ElfFilePrefixCompositeObservation, String>;
    fn check_bytes(&self) -> Result<(), String>;
}
impl ModelObservation for PreparedFixture<'_> {
    fn observe(
        &self,
        policy: FilePrefixCompositePolicy<'_>,
    ) -> Result<ElfFilePrefixCompositeObservation, String> {
        PreparedFixture::observe(self, policy)
    }
    fn check_bytes(&self) -> Result<(), String> {
        PreparedFixture::check_bytes(self)
    }
}

#[path = "file_prefix_composite_fixture_native.rs"]
mod native;
#[derive(Clone, Copy)]
enum Expected<'a> {
    Application(&'a [u8]),
    Transport(u8),
}
fn compare(
    proof: &VerifiedFilePrefixComposite,
    fixture: &impl ModelObservation,
    p: FilePrefixCompositePolicy<'_>,
    analyzer: Analyzer,
    expected: Expected<'_>,
) -> ElfFilePrefixCompositeObservation {
    let want = reference(proof, p);
    let actual = fixture.observe(p).unwrap();
    let exit = match expected {
        Expected::Application(bytes) => {
            let lanes = packed(bytes);
            let value = analyzer.expected(bytes);
            assert_eq!(want.acquisition.completion, Completion::Ready(lanes));
            assert_eq!(want.helper_calls, 1);
            assert_eq!(want.helper_input, Some(lanes));
            assert!(want.acquisition.copied_before_cleanup);
            let CompositeCompletion::Application(status) = want.completion else {
                panic!("expected literal application")
            };
            assert_eq!(status.value(), value);
            let call = actual.helper.as_ref().expect("actual helper missing");
            assert_eq!(
                (call.lo, call.hi, call.used),
                (lanes.lo, lanes.hi, lanes.used)
            );
            assert_eq!((call.status, call.value), (0, u64::from(value)));
            value
        }
        Expected::Transport(code) => {
            assert_eq!(want.acquisition.completion, Completion::Failed(code - 128));
            let CompositeCompletion::Transport(status) = want.completion else {
                panic!("expected literal transport error")
            };
            assert_eq!(status.tagged_code(), code);
            assert_eq!(want.helper_calls, 0);
            assert!(want.helper_input.is_none());
            assert!(actual.helper.is_none());
            code
        }
    };
    let report = &want.acquisition;
    assert_eq!(
        report.live_resources,
        LiveResources {
            path: false,
            main: false,
            probe: false,
            files: 0
        }
    );
    assert_eq!(
        (actual.file.elf.exit_arg, actual.file.elf.exit),
        (u64::from(exit), exit)
    );
    match (&report.open, &actual.file.open) {
        (None, None) => (),
        (Some(w), Some(g)) => {
            assert_eq!(g.path, w.path);
            assert_eq!(g.path, b"input.txt");
            assert_eq!(
                g.outcome,
                match (w.outcome, p.open) {
                    (OpenOutcome::Opened, FileOpenPolicy::Opened) => FileOpenOutcome::Opened,
                    (OpenOutcome::Denied, FileOpenPolicy::Deny(stage)) =>
                        FileOpenOutcome::Denied(stage),
                    _ => panic!("reference open result diverges from supplied policy"),
                }
            );
        }
        _ => panic!("open event presence differs from independent reference"),
    }
    assert_eq!(
        actual.file.close,
        report.close.map(|c| match c {
            CloseStatus::Closed => FileClosePolicy::Closed,
            CloseStatus::Error => FileClosePolicy::Error,
        })
    );
    assert_eq!(actual.file.reads.len(), report.reads.len());
    assert_eq!(actual.file.reads_consumed, report.reads_consumed);
    assert_eq!(actual.file.unused_reads, report.unused_reads);
    let (mut main, mut probe) = (Vec::new(), Vec::new());
    for (got, want) in actual.file.reads.iter().zip(&report.reads) {
        let prefix = match want.region {
            Region::Main => {
                assert_eq!(got.role, FileValidatorReadRole::Main);
                &mut main
            }
            Region::Probe => {
                assert_eq!(got.role, FileValidatorReadRole::Probe);
                &mut probe
            }
        };
        assert_eq!(got.offset, prefix.len() as u64);
        assert_eq!((got.requested, got.actual), (want.requested, want.actual));
        assert_eq!(
            got.response,
            match want.status {
                0 => FileValidatorResponseKind::Data,
                1 => FileValidatorResponseKind::Eof,
                2 => FileValidatorResponseKind::Error,
                _ => panic!("unexpected source response"),
            }
        );
        prefix.extend_from_slice(&want.bytes);
        assert_eq!(got.prefix_after.as_slice(), prefix.as_slice());
    }
    assert_eq!(
        main,
        report
            .main_prefix
            .as_ref()
            .map(|s| s.bytes.clone())
            .unwrap_or_default()
    );
    assert_eq!(
        probe,
        report
            .probe_prefix
            .as_ref()
            .map(|s| s.bytes.clone())
            .unwrap_or_default()
    );
    descriptors(p, &actual);
    let mut allocation_rows = Vec::new();
    for (role, size, reserved) in [
        (FilePrefixAllocationRole::Path, 9, report.path_reserved),
        (
            FilePrefixAllocationRole::Main,
            p.max_bytes,
            report.main_reserved,
        ),
        (FilePrefixAllocationRole::Probe, 1, report.probe_reserved),
    ] {
        if size != 0
            && let Some(ok) = reserved
        {
            allocation_rows.push((role, size, if ok { A::Available } else { A::Denied }));
        }
    }
    assert_eq!(
        actual
            .allocations
            .iter()
            .map(|r| (r.role, r.size, r.response))
            .collect::<Vec<_>>(),
        allocation_rows
    );
    assert_eq!(actual.allocations_consumed, allocation_rows.len());
    assert_eq!(
        actual.unused_allocations,
        p.allocations.len() - allocation_rows.len()
    );
    assert_eq!(
        actual
            .allocations
            .iter()
            .map(|r| r.response)
            .collect::<Vec<_>>(),
        p.allocations[..allocation_rows.len()]
    );
    actual
}

fn check_success_corpus(
    proof: &VerifiedFilePrefixComposite,
    fixture: &impl ModelObservation,
    analyzer: Analyzer,
) -> u64 {
    use FileValidatorRead::{Data, Eof};
    let full = [
        b'1', 0, 0x80, 0xff, b'X', b'Y', b'Z', 0, b'9', 0xff, 0x80, 0, b'A', b'B', b'C', 10,
    ];
    let literal = CopyPrefix {
        lo: 0x005a5958ff800031,
        hi: 0x0a4342410080ff39,
        used: 16,
    };
    assert_eq!(packed(&full), literal);
    let lf_ninth = b"1ABCDEFG\nxyz";
    let lf_first = b"\nabcdefghi";
    for (reads, bytes) in [
        (&[Eof, Data(b"x")][..], &[][..]),
        (&[Data(b"7"), Eof, Data(b"x")][..], &b"7"[..]),
        (&[Data(lf_first), Eof][..], &lf_first[..]),
        (
            &[Data(&lf_ninth[..8]), Data(&lf_ninth[8..]), Eof][..],
            &lf_ninth[..],
        ),
        (&[Data(&full), Eof][..], &full[..]),
        (&[Data(&full[..8]), Data(&full[8..]), Eof][..], &full[..]),
    ] {
        compare(
            proof,
            fixture,
            policy(16, reads),
            analyzer,
            Expected::Application(bytes),
        );
    }
    let mut reads: Vec<_> = full.chunks(1).map(Data).collect();
    reads.push(Eof);
    let maximum = compare(
        proof,
        fixture,
        policy(16, &reads),
        analyzer,
        Expected::Application(&full),
    );
    assert_eq!(maximum.file.reads_consumed, 17);
    fixture.check_bytes().unwrap();
    maximum.helper.unwrap().value
}

#[test]
fn private_file_prefix_composite_two_real_analyzers_exact_high_lane() {
    let mut results = Vec::new();
    for analyzer in [Analyzer::Digits, Analyzer::Lf] {
        let proof = proof(&source(16, analyzer));
        let fixture = prepare_fixture(&proof).unwrap();
        results.push(check_success_corpus(&proof, &fixture, analyzer));
    }
    assert_eq!(results, [3, 7]);
}
fn check_transport_corpus(
    proof: &VerifiedFilePrefixComposite,
    fixture: &impl ModelObservation,
    analyzer: Analyzer,
) {
    use FileValidatorRead::{Data, Eof, Error};
    let full = b"0123456789abcdef";
    // Every concrete open-denial stage; reference exposes the same logical
    // denial, and the decoded descriptor observation distinguishes stages.
    for stage in OpenFailure::ALL {
        compare(
            proof,
            fixture,
            FilePrefixCompositePolicy {
                open: FileOpenPolicy::Deny(stage),
                ..policy(16, &[Eof])
            },
            analyzer,
            Expected::Transport(131),
        );
    }
    compare(
        proof,
        fixture,
        FilePrefixCompositePolicy {
            allocations: &[A::Denied],
            ..policy(16, &[Eof])
        },
        analyzer,
        Expected::Transport(133),
    );
    for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
        for (reads, allocation, exit) in [
            (
                &[Eof][..],
                &[A::Available, A::Denied, A::Available][..],
                133,
            ),
            (
                &[Eof][..],
                &[A::Available, A::Available, A::Denied][..],
                133,
            ),
            (&[Error][..], &[A::Available; 3][..], 130),
            (&[Data(b"5"), Error][..], &[A::Available; 3][..], 130),
            (&[Data(full), Data(b"x")][..], &[A::Available; 3][..], 132),
            (&[Data(full), Error][..], &[A::Available; 3][..], 130),
        ] {
            compare(
                proof,
                fixture,
                FilePrefixCompositePolicy {
                    allocations: allocation,
                    close,
                    ..policy(16, reads)
                },
                analyzer,
                Expected::Transport(if close == FileClosePolicy::Error {
                    135
                } else {
                    exit
                }),
            );
        }
    }
    for reads in [&[Eof][..], &[Data(b"5"), Eof][..], &[Data(full), Eof][..]] {
        compare(
            proof,
            fixture,
            FilePrefixCompositePolicy {
                close: FileClosePolicy::Error,
                ..policy(16, reads)
            },
            analyzer,
            Expected::Transport(135),
        );
    }
    fixture.check_bytes().unwrap();
}

#[test]
fn private_file_prefix_composite_transport_and_close_precedence_no_helper() {
    let analyzer = Analyzer::Digits;
    let proof = proof(&source(16, analyzer));
    let fixture = prepare_fixture(&proof).unwrap();
    check_transport_corpus(&proof, &fixture, analyzer);
}
#[test]
fn private_file_prefix_composite_zero_bound_positive_probe() {
    use FileValidatorRead::{Data, Eof, Error};
    let analyzer = Analyzer::Lf;
    let proof = proof(&source(0, analyzer));
    let fixture = prepare_fixture(&proof).unwrap();
    let success = compare(
        &proof,
        &fixture,
        policy(0, &[Eof]),
        analyzer,
        Expected::Application(b""),
    );
    assert_eq!(success.file.reads[0].role, FileValidatorReadRole::Probe);
    assert_eq!(success.file.reads[0].requested, 1);
    assert_eq!(success.allocations_consumed, 2);
    assert_eq!(
        success
            .allocations
            .iter()
            .map(|r| r.role)
            .collect::<Vec<_>>(),
        [
            FilePrefixAllocationRole::Path,
            FilePrefixAllocationRole::Probe
        ]
    );
    for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
        for (reads, allocations, exit) in [
            (&[Data(b"x")][..], &[A::Available; 2][..], 132),
            (&[Error][..], &[A::Available; 2][..], 130),
            (&[Eof][..], &[A::Available, A::Denied][..], 133),
        ] {
            compare(
                &proof,
                &fixture,
                FilePrefixCompositePolicy {
                    allocations,
                    close,
                    ..policy(0, reads)
                },
                analyzer,
                Expected::Transport(if close == FileClosePolicy::Error {
                    135
                } else {
                    exit
                }),
            );
        }
    }
    compare(
        &proof,
        &fixture,
        FilePrefixCompositePolicy {
            close: FileClosePolicy::Error,
            ..policy(0, &[Eof])
        },
        analyzer,
        Expected::Transport(135),
    );
    compare(
        &proof,
        &fixture,
        FilePrefixCompositePolicy {
            allocations: &[A::Denied],
            ..policy(0, &[Eof])
        },
        analyzer,
        Expected::Transport(133),
    );
}

fn check_negative_schedules(proof: &VerifiedFilePrefixComposite, fixture: &impl ModelObservation) {
    use FileValidatorRead::{Data, Eof};
    let full = b"0123456789abcdef";
    for reads in [
        &[][..],
        &[Data(b"x")][..],
        &[Data(full)][..],
        &[Data(b"")][..],
        &[Data(b"0123456789abcdefg")][..],
        &[Data(full), Data(b"xy")][..],
    ] {
        let p = policy(16, reads);
        let want = reference(proof, p);
        assert!(!matches!(
            want.completion,
            CompositeCompletion::Application(_) | CompositeCompletion::Transport(_)
        ));
        assert_eq!(want.helper_calls, 0);
        assert!(fixture.observe(p).is_err());
    }
    for allocations in [&[][..], &[A::Available][..], &[A::Available; 2][..]] {
        let p = FilePrefixCompositePolicy {
            allocations,
            ..policy(16, &[Eof])
        };
        let want = reference(proof, p);
        assert!(matches!(
            want.completion,
            CompositeCompletion::AcquisitionIncomplete(_)
        ));
        assert_eq!(want.helper_calls, 0);
        assert!(fixture.observe(p).is_err());
    }
    assert!(
        fixture
            .observe(FilePrefixCompositePolicy {
                allocations: &[A::Available; 4],
                ..policy(16, &[Eof])
            })
            .is_err()
    );
    assert!(fixture.observe(policy(0, &[Eof])).is_err());
}

fn check_source_rejections(text: &str, analyzer: Analyzer) {
    // A changed pure body must be proved anew. A deliberately violated
    // helper clause cannot bind the same retained source or get a fixture.
    let clause = match analyzer {
        Analyzer::Digits => "ensures { result <= 3 }",
        Analyzer::Lf => "ensures { result <= 7 }",
    };
    let false_helper = text.replace(clause, "ensures { result == 0 }");
    assert_ne!(false_helper, text);
    let false_checked =
        check_file_prefix_composite_source(&rable_syntax::parse(&false_helper).unwrap()).unwrap();
    assert!(verify_file_prefix_composite(&false_checked).is_err());
    let swapped = text.replace(
        "analyze(prefix.lo, prefix.hi, prefix.used)",
        "analyze(prefix.hi, prefix.lo, prefix.used)",
    );
    assert_ne!(swapped, text);
    assert!(check_file_prefix_composite_source(&rable_syntax::parse(&swapped).unwrap()).is_err());
}

#[test]
fn private_file_prefix_composite_incomplete_malformed_and_changed_source_reject() {
    let analyzer = Analyzer::Digits;
    let text = source(16, analyzer);
    let proof = proof(&text);
    let mut fixture = prepare_fixture(&proof).unwrap();
    check_negative_schedules(&proof, &fixture);
    check_source_rejections(&text, analyzer);
    fixture.check_bytes().unwrap();
    fixture.bytes.push(0); // test-owned in-memory image differs from retained original
    assert!(
        fixture
            .observe(policy(16, &[FileValidatorRead::Eof]))
            .is_err()
    );
}

//! Independent model-only acceptance for actual whole FilePrefixComposite
//! source. Expected lanes, outcomes and descriptor lifecycle come from
//! literal byte arithmetic and the sealed independent source observation.
use super::{PreparedFixture, prepare_fixture};
use crate::file_prefix_compare::{self as compare, CompareFailure, compare_complete};
use rable_logic::{
    file_prefix_composite::{VerifiedFilePrefixComposite, verify_file_prefix_composite},
    file_prefix_composite_reference::{CompositeCompletion, CompositeReport},
};
use rable_mir::file_prefix_composite::check_file_prefix_composite_source;
use rable_semantics::{
    ElfFilePrefixCompositeObservation, FileClosePolicy, FileOpenPolicy, FilePrefixAllocationRole,
    FilePrefixCompositePolicy, FileValidatorRead, FileValidatorReadRole, OpenFailure,
    ResourceFixtureAllocation as A,
    file_prefix_reference::{Completion, CopyPrefix, Fault, Incomplete},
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
fn reference(
    proof: &VerifiedFilePrefixComposite,
    p: FilePrefixCompositePolicy<'_>,
) -> CompositeReport {
    compare::reference(proof, p).unwrap()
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

// Both test-only image types must independently check their held bytes
// before and after each model observation. The executable's private marker
// invokes these same cases, without converting the model-only fixture.
trait ModelObservation {
    fn proof(&self) -> &VerifiedFilePrefixComposite;
    fn observe(
        &self,
        policy: FilePrefixCompositePolicy<'_>,
    ) -> Result<ElfFilePrefixCompositeObservation, String>;
    fn check_bytes(&self) -> Result<(), String>;
}
impl ModelObservation for PreparedFixture<'_> {
    fn proof(&self) -> &VerifiedFilePrefixComposite {
        self.proof
    }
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
    assert!(std::ptr::eq(proof, fixture.proof()));
    let matched = compare_complete(fixture.proof(), p, |policy| fixture.observe(policy)).unwrap();
    let want = &matched.reference;
    // Keep an independent literal oracle outside the reusable comparator.
    // The full reference/decoded comparison alone is not the literal test.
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
            let call = matched
                .actual
                .helper
                .as_ref()
                .expect("actual helper missing");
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
            assert!(matched.actual.helper.is_none());
            code
        }
    };
    assert_eq!(matched.exit, exit);
    matched.actual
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

#[test]
fn private_file_prefix_fallible_comparator_rejects_nonordinary_before_decoder() {
    use FileValidatorRead::{Data, Eof};
    let checked = proof(&source(16, Analyzer::Digits));
    fn never(
        _: FilePrefixCompositePolicy<'_>,
    ) -> Result<ElfFilePrefixCompositeObservation, String> {
        panic!("nonordinary source reached decoder");
    }
    for reads in [&[][..], &[Data(b"x")][..], &[Data(b"0123456789abcdef")][..]] {
        assert_eq!(
            compare_complete(&checked, policy(16, reads), never).unwrap_err(),
            CompareFailure::Incomplete(Incomplete::MissingReadResponse)
        );
    }
    for reads in [
        &[Data(b"")][..],
        &[Data(b"0123456789abcdef"), Data(b"xy")][..],
    ] {
        assert!(matches!(
            compare_complete(&checked, policy(16, reads), never),
            Err(CompareFailure::Policy(_))
        ));
    }
    assert_eq!(
        compare_complete(&checked, policy(16, &[Data(b"0123456789abcdefg")]), never).unwrap_err(),
        CompareFailure::Fault(Fault::MalformedData {
            requested: 16,
            actual: 17
        })
    );
    for allocations in [&[][..], &[A::Available][..], &[A::Available; 2][..]] {
        let p = FilePrefixCompositePolicy {
            allocations,
            ..policy(16, &[Eof])
        };
        assert!(matches!(
            compare_complete(&checked, p, never),
            Err(CompareFailure::Incomplete(_))
        ));
    }
    for p in [
        policy(0, &[Eof]),
        FilePrefixCompositePolicy {
            allocations: &[A::Available; 4],
            ..policy(16, &[Eof])
        },
    ] {
        assert!(matches!(
            compare_complete(&checked, p, never),
            Err(CompareFailure::Policy(_))
        ));
    }
    assert_eq!(
        compare_complete(&checked, policy(16, &[Eof]), |_| Err(
            "decoder refused".into()
        ))
        .unwrap_err(),
        CompareFailure::Decoder("decoder refused".into())
    );
}

#[test]
fn private_file_prefix_fallible_comparator_rejects_changed_decoded_observation() {
    use FileValidatorRead::{Data, Eof};
    let checked = proof(&source(16, Analyzer::Digits));
    let fixture = prepare_fixture(&checked).unwrap();
    let reads = [Data(b"7"), Eof];
    let p = policy(16, &reads);
    let actual = fixture.observe(p).unwrap();
    let mut wrong_call = actual.clone();
    wrong_call.helper.as_mut().unwrap().lo ^= 1;
    assert_eq!(
        compare_complete(&checked, p, |_| Ok(wrong_call)).unwrap_err(),
        CompareFailure::Mismatch("actual helper arguments")
    );
    let mut wrong_read = actual.clone();
    wrong_read.file.reads[0].prefix_after[0] ^= 1;
    assert_eq!(
        compare_complete(&checked, p, |_| Ok(wrong_read)).unwrap_err(),
        CompareFailure::Mismatch("actual initialized bytes after read")
    );
    let mut wrong_allocation = actual.clone();
    wrong_allocation.allocations[0].size += 1;
    assert_eq!(
        compare_complete(&checked, p, |_| Ok(wrong_allocation)).unwrap_err(),
        CompareFailure::Mismatch("actual allocation role/size/result")
    );
    let mut wrong_descriptors = actual.clone();
    wrong_descriptors.file.descriptors.swap(3, 4);
    assert_eq!(
        compare_complete(&checked, p, |_| Ok(wrong_descriptors)).unwrap_err(),
        CompareFailure::Mismatch("actual descriptor acquisition/release order or result")
    );
    assert_eq!(
        compare_complete(&checked, p, |_| Ok(actual)).unwrap().exit,
        2
    );
}

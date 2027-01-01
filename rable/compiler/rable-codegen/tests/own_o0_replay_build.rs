#![cfg(all(
    feature = "own-o0-experimental",
    target_os = "linux",
    target_arch = "x86_64"
))]
// Normal library integration; no native generated executable is launched.
use rable_codegen::{
    OwnO0BuildEvidence, OwnO0Error, OwnO0PublishError, OwnO0ReplayBuildError,
    OwnO0ReplayBuildReport, OwnO0Route, build_experimental_own_o0_linear,
    build_experimental_own_o0_portable, compile_experimental_own_o0,
};
use rable_logic::{
    certify_linear, check_portable, generate_portable,
    portable::{PortableProof, QueryEvidence},
};
use rable_mir::Program;
use std::{fs, path::Path};

fn mir(source: &str) -> Program {
    rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap()
}
const CLOSED: &str =
    "#[verified] #[total] fn main()->u64 ensures{result==298}{let x:u64=149;return x+x;}";
const DIRECT: &str = "#[verified] #[total] fn id(x:u64)->u64 ensures{result==x}{if x==0{return 0;}return x;} #[verified] #[total] fn main()->u64 ensures{result==298}{return id(298);}";
const WIDTH: &str =
    "#[verified] #[total] fn main()->i16 ensures{result==-16384}{let x:i16=-8192;return x+x;}";

// These are public normal-library signatures; no loose VerifiedProgram,
// borrowed report, raw image or route-erased certificate is accepted.
#[test]
fn exact_replay_build_signatures() {
    type BuildResult = Result<OwnO0ReplayBuildReport, OwnO0ReplayBuildError>;
    let _: fn(&Program, &PortableProof, OwnO0Route, &Path) -> BuildResult =
        build_experimental_own_o0_portable;
    let _: fn(&Program, OwnO0Route, &Path) -> BuildResult = build_experimental_own_o0_linear;
}
#[test]
fn portable_and_linear_each_publish_exact_modeled_bytes() {
    let dir = tempfile::tempdir().unwrap();
    for (i, (source, route, expected_word)) in [
        (CLOSED, OwnO0Route::ClosedScalar, 298),
        (DIRECT, OwnO0Route::ClosedScalarDirect, 298),
    ]
    .into_iter()
    .enumerate()
    {
        let p = mir(source);
        let b = generate_portable(&p).unwrap();
        let token = check_portable(&p, &b).unwrap();
        let own = compile_experimental_own_o0(&token, route).unwrap();
        let sat = b
            .queries
            .iter()
            .filter(|q| matches!(q.evidence, QueryEvidence::Sat(_)))
            .count();
        // A syntactically discharged obligation need not have an SMT query.
        if route == OwnO0Route::ClosedScalarDirect {
            assert!(b.queries.len() > sat);
        }
        let output = dir.path().join(format!("{i}-portable"));
        let report = build_experimental_own_o0_portable(&p, &b, route, &output).unwrap();
        assert_eq!(
            report.evidence,
            OwnO0BuildEvidence::Portable {
                sat,
                unsat: b.queries.len() - sat
            }
        );
        assert_eq!(report.route, route);
        assert_eq!(report.full_return_word, expected_word);
        assert_eq!(report.modeled_exit_status, 42);
        assert_eq!(fs::read(&output).unwrap(), own.bytes());
        assert!(matches!(
            build_experimental_own_o0_portable(&p, &b, route, &output),
            Err(OwnO0ReplayBuildError::PublishRejected(
                OwnO0PublishError::OutputRejected(_)
            ))
        ));
        assert_eq!(fs::read(&output).unwrap(), own.bytes());
        let cert = certify_linear(&p).unwrap();
        let output = dir.path().join(format!("{i}-linear"));
        let report = build_experimental_own_o0_linear(&p, route, &output).unwrap();
        assert_eq!(
            report.evidence,
            OwnO0BuildEvidence::Linear {
                total_queries: cert.total_queries(),
                unsat_certificates: cert.certificates().len()
            }
        );
        assert_eq!(report.route, route);
        assert_eq!(report.full_return_word, expected_word);
        assert_eq!(report.modeled_exit_status, 42);
        assert_eq!(fs::read(&output).unwrap(), own.bytes());
        assert!(matches!(
            build_experimental_own_o0_linear(&p, route, &output),
            Err(OwnO0ReplayBuildError::PublishRejected(
                OwnO0PublishError::OutputRejected(_)
            ))
        ));
    }
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 4);
}

#[test]
fn both_proof_routes_keep_full_signed_result_through_width_build() {
    let p = mir(WIDTH);
    let b = generate_portable(&p).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("width");
    let report =
        build_experimental_own_o0_portable(&p, &b, OwnO0Route::ClosedWidth, &output).unwrap();
    assert_eq!(report.full_return_word, (-16384i64) as u64);
    assert_eq!(report.modeled_exit_status, 0);
    let proof = check_portable(&p, &b).unwrap();
    let own = compile_experimental_own_o0(&proof, OwnO0Route::ClosedWidth).unwrap();
    assert_eq!(fs::read(&output).unwrap(), own.bytes());
    let linear = dir.path().join("linear");
    let summary = build_experimental_own_o0_linear(&p, OwnO0Route::ClosedWidth, &linear).unwrap();
    assert_eq!(summary.full_return_word, (-16384i64) as u64);
    assert_eq!(summary.modeled_exit_status, 0);
    assert_eq!(fs::read(&linear).unwrap(), own.bytes());
}

#[test]
fn portable_wrong_source_and_bad_query_history_never_write_or_fallback() {
    let p = mir(DIRECT);
    let proof = generate_portable(&p).unwrap();
    let mut missing = proof.clone();
    missing.queries.pop().unwrap();
    let mut extra = proof.clone();
    extra.queries.push(proof.queries.last().unwrap().clone());
    let mut wrong_query = proof.clone();
    wrong_query.queries[0].query.push_str("\n; altered script");
    let mut bad_cert = proof.clone();
    let cert = bad_cert
        .queries
        .iter_mut()
        .find_map(|q| match &mut q.evidence {
            QueryEvidence::Unsat(cert) => Some(cert),
            _ => None,
        })
        .unwrap();
    // The independent checker must reject a surplus branch even if the
    // original contradiction normalized to zero branches.
    cert.branches.push(rable_logic::linear::BranchCertificate {
        multipliers: vec![],
    });
    let other = mir("#[verified] #[total] fn main()->u64 ensures{result==298}{return 298;}");
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("absent");
    let existing = dir.path().join("existing");
    fs::write(&existing, b"sentinel").unwrap();
    for (program, evidence) in [
        (&other, &proof),
        (&p, &missing),
        (&p, &extra),
        (&p, &wrong_query),
        (&p, &bad_cert),
    ] {
        for destination in [&output, &existing] {
            assert!(matches!(
                build_experimental_own_o0_portable(
                    program,
                    evidence,
                    OwnO0Route::ClosedScalarDirect,
                    destination
                ),
                Err(OwnO0ReplayBuildError::PortableReplayRejected(_))
            ));
        }
    }
    assert!(!output.exists());
    assert_eq!(fs::read(&existing).unwrap(), b"sentinel");
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
}

#[test]
fn certified_program_different_or_unsupported_route_never_falls_back() {
    let p = mir(DIRECT);
    let proof = generate_portable(&p).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("absent");
    // All these routes are wrong even though the direct route would succeed.
    for route in [
        OwnO0Route::ClosedScalar,
        OwnO0Route::ClosedWidth,
        OwnO0Route::WideDirect,
    ] {
        assert!(matches!(
            build_experimental_own_o0_portable(&p, &proof, route, &output),
            Err(OwnO0ReplayBuildError::CompileRejected(
                OwnO0Error::RouteRejected(_)
            ))
        ));
        assert!(matches!(
            build_experimental_own_o0_linear(&p, route, &output),
            Err(OwnO0ReplayBuildError::CompileRejected(
                OwnO0Error::RouteRejected(_)
            ))
        ));
    }
    // Ordinary own width lowering would admit the finite-word case, but
    // independent linear certification cannot silently become ordinary verify.
    let finite =
        mir("#[verified] #[total] fn main()->i8 ensures{result==-1}{let x:i8=0;return ~x;}");
    let ordinary = rable_logic::verify(&finite).verified.unwrap();
    assert!(compile_experimental_own_o0(&ordinary, OwnO0Route::ClosedWidth).is_ok());
    assert!(matches!(
        build_experimental_own_o0_linear(&finite, OwnO0Route::ClosedWidth, &output),
        Err(OwnO0ReplayBuildError::LinearCertificationRejected(_))
    ));
    assert!(matches!(
        build_experimental_own_o0_linear(
            &mir("#[verified] #[total] fn main()->u64 ensures{result==1}{return 2;}"),
            OwnO0Route::ClosedScalar,
            &output
        ),
        Err(OwnO0ReplayBuildError::LinearCertificationRejected(_))
    ));
    assert!(!output.exists());
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
}

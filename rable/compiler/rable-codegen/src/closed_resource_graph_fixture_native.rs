//! Exact two-source ordinary physical regression. The generic resource
//! diagnostic remains model-only; no caller-selected program or native
//! admission. Both markers require all complete independent histories
//! before either retained original image is launched.
use super::super::{PreparedGraphFixture, RetainedGraphImage, check, link_graph_candidate};
use super::{
    A, MachineEvent, P, SINGLE_OWNER_SOURCE, SOURCE, assert_single_owner_histories, compare, lower,
    prepare_bounded_resource_graph, prepare_closed_resource_plan, verify_resource_program,
};
use std::{
    fs,
    io::Seek,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

const PER_CHILD: Duration = Duration::from_secs(5);
const TOTAL: Duration = Duration::from_secs(15);
const INPUT: &[u8] = b"unused exact resource graph input";

#[derive(Clone, Copy)]
enum Case {
    TwoOwnerTransfer,
    SingleOwnerRepeatedReader,
}

impl Case {
    fn source(self) -> &'static str {
        match self {
            Self::TwoOwnerTransfer => SOURCE,
            Self::SingleOwnerRepeatedReader => SINGLE_OWNER_SOURCE,
        }
    }

    fn width(self) -> usize {
        match self {
            Self::TwoOwnerTransfer => 3,
            Self::SingleOwnerRepeatedReader => 1,
        }
    }

    fn expected(self) -> u8 {
        match self {
            Self::TwoOwnerTransfer => 42,
            Self::SingleOwnerRepeatedReader => 255,
        }
    }
}

struct NativeReady<'a, 'g, 'p, 'proof> {
    case: Case,
    fixture: &'a PreparedGraphFixture<'g, 'p, 'proof>,
    image: &'a RetainedGraphImage,
}

impl<'a, 'g, 'p, 'proof> NativeReady<'a, 'g, 'p, 'proof> {
    fn new(
        case: Case,
        fixture: &'a PreparedGraphFixture<'g, 'p, 'proof>,
        image: &'a RetainedGraphImage,
    ) -> Result<Self, String> {
        image.check(&fixture.bytes)?;
        let program = fixture
            .graph
            .prepared_plan()
            .verified_plan()
            .plan()
            .source();
        if program != &lower(case.source())
            || fixture.graph.entry_bound().positive_reserve_sites != case.width()
        {
            return Err("not an exact private ordinary resource fixture".into());
        }

        // Re-run the reusable, fallible full source/role/decoded comparison
        // on this original image. Never derive an expected native status
        // from the decoded machine's reported code alone.
        let histories = check::all_histories(fixture)?;
        image.check(&fixture.bytes)?;
        match case {
            Case::TwoOwnerTransfer => {
                if histories.len() != 8 {
                    return Err("literal two-owner history coverage differs".into());
                }
                let mut results = Vec::new();
                for (mask, history) in histories.iter().enumerate() {
                    let schedule = [4, 2, 1].map(|bit| {
                        if mask & bit == 0 {
                            A::Denied
                        } else {
                            A::Available
                        }
                    });
                    results.push(compare(history, &schedule));
                }
                if results != [30, 30, 30, 30, 31, 31, 32, 42] {
                    return Err("literal two-owner result coverage differs".into());
                }
                let short = check::check_history(fixture, &[A::Denied])?;
                if compare(&short, &[A::Denied]) != 30 {
                    return Err("short two-owner history differs".into());
                }
            }
            Case::SingleOwnerRepeatedReader => {
                assert_single_owner_histories(&histories);
                // The independent literal also fixes the complete retired
                // byte prefix, not merely the terminal 255 or two reads.
                for (history, expected) in histories.iter().zip([&[][..], &[255][..]]) {
                    let released: Vec<_> = history
                        .events
                        .iter()
                        .filter_map(|event| {
                            if let MachineEvent::Primitive {
                                operation: P::Release,
                                owner,
                                before,
                                ..
                            } = event
                            {
                                before.iter().find(|snapshot| snapshot.id == *owner)
                            } else {
                                None
                            }
                        })
                        .collect();
                    if released.len() != 1
                        || released[0].id != 1
                        || released[0].bytes != expected
                        || released[0].capacity != expected.len() as u64
                    {
                        return Err("literal single-owner retired extent differs".into());
                    }
                }
            }
        }
        // Every all-available incomplete prefix and the excessive schedule
        // are rejected by both the checked history and the actual decoder.
        for n in 0..case.width() {
            let schedule = vec![A::Available; n];
            if check::check_history(fixture, &schedule).is_ok()
                || fixture.observe(&schedule).is_ok()
            {
                return Err("incomplete exact resource history accepted".into());
            }
        }
        let excess = vec![A::Available; case.width() + 1];
        if check::check_history(fixture, &excess).is_ok() || fixture.observe(&excess).is_ok() {
            return Err("excessive exact resource history accepted".into());
        }
        if histories.last().map(|h| h.result) != Some(case.expected()) {
            return Err("ordinary expected source result differs".into());
        }
        image.check(&fixture.bytes)?;
        Ok(Self {
            case,
            fixture,
            image,
        })
    }

    fn check_bytes(&self) -> Result<(), String> {
        self.image.check(&self.fixture.bytes)
    }

    fn run_checked(&self, total_deadline: Instant) -> Result<u8, String> {
        self.check_bytes()?;
        self.image.change_mode(&self.fixture.bytes, 0o400, 0o500)?;
        let observed = run_original(self, total_deadline);
        self.image.change_mode(&self.fixture.bytes, 0o500, 0o400)?;
        let observed = observed?;
        if observed != self.case.expected() {
            return Err(format!(
                "ordinary resource fixture returned {observed}, expected {}",
                self.case.expected()
            ));
        }
        Ok(observed)
    }
}

fn file_length(path: &Path) -> Option<u64> {
    let info = fs::symlink_metadata(path).ok()?;
    info.is_file().then_some(info.len())
}

// Sole process launch in this test child. Exact original image path,
// fixed test-owned descriptors, child-only core size and time guard.
// These are ordinary regression observations, not an adversarial sandbox
// or a claim that physical heap or allocation traces were observed.
fn run_original(gate: &NativeReady<'_, '_, '_, '_>, total_deadline: Instant) -> Result<u8, String> {
    let directory = tempfile::tempdir_in(gate.image.directory.path()).map_err(|e| e.to_string())?;
    let input_path = directory.path().join("stdin");
    let stdout_path = directory.path().join("stdout");
    let stderr_path = directory.path().join("stderr");
    fs::write(&input_path, INPUT).map_err(|e| e.to_string())?;
    fs::write(&stdout_path, []).map_err(|e| e.to_string())?;
    fs::write(&stderr_path, []).map_err(|e| e.to_string())?;
    let mut input = fs::File::open(&input_path).map_err(|e| e.to_string())?;
    let stdout = fs::OpenOptions::new()
        .write(true)
        .open(&stdout_path)
        .map_err(|e| e.to_string())?;
    let stderr = fs::OpenOptions::new()
        .write(true)
        .open(&stderr_path)
        .map_err(|e| e.to_string())?;

    let mut command = Command::new("/usr/bin/prlimit");
    command
        .args(["--core=0:0", "--"])
        .arg(&gate.image.path)
        .env_clear()
        .env("PATH", "")
        .current_dir(directory.path())
        .stdin(input.try_clone().map_err(|e| e.to_string())?)
        .stdout(stdout)
        .stderr(stderr);
    let deadline = (Instant::now() + PER_CHILD).min(total_deadline);
    if Instant::now() >= deadline {
        return Err("ordinary resource deadline exhausted before child".into());
    }
    let mut child = command.spawn().map_err(|e| e.to_string())?;
    let status = loop {
        let bounded = file_length(&stdout_path) == Some(0)
            && file_length(&stderr_path) == Some(0)
            && file_length(&input_path) == Some(INPUT.len() as u64);
        match child.try_wait() {
            Ok(Some(status)) if bounded && Instant::now() < deadline => break status,
            Ok(None) if bounded && Instant::now() < deadline => {
                std::thread::sleep(Duration::from_millis(1))
            }
            _ => {
                let _ = child.kill();
                let _ = child.wait();
                return Err("ordinary resource child failed or exceeded time/output bounds".into());
            }
        }
    };
    if file_length(&stdout_path) != Some(0)
        || file_length(&stderr_path) != Some(0)
        || file_length(&input_path) != Some(INPUT.len() as u64)
        || input.stream_position().map_err(|e| e.to_string())? != 0
        || fs::read(&input_path).map_err(|e| e.to_string())? != INPUT
        || Instant::now() >= deadline
    {
        return Err(
            "ordinary resource descriptor observation mismatch or deadline exceeded".into(),
        );
    }
    status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .ok_or_else(|| format!("ordinary resource child did not return normally: {status:?}"))
}

#[test]
fn private_resource_graphs_run_only_after_both_complete_model_gates() {
    let transfer = lower(Case::TwoOwnerTransfer.source());
    let transfer_proof = verify_resource_program(&transfer).unwrap();
    let transfer_plan =
        prepare_closed_resource_plan(transfer_proof.execution_plan().unwrap()).unwrap();
    let transfer_graph = prepare_bounded_resource_graph(&transfer_plan).unwrap();
    let (transfer_fixture, transfer_image) = link_graph_candidate(&transfer_graph).unwrap();

    let single = lower(Case::SingleOwnerRepeatedReader.source());
    let single_proof = verify_resource_program(&single).unwrap();
    let single_plan = prepare_closed_resource_plan(single_proof.execution_plan().unwrap()).unwrap();
    let single_graph = prepare_bounded_resource_graph(&single_plan).unwrap();
    let (single_fixture, single_image) = link_graph_candidate(&single_graph).unwrap();

    let transfer_ready =
        NativeReady::new(Case::TwoOwnerTransfer, &transfer_fixture, &transfer_image).unwrap();
    let single_ready = NativeReady::new(
        Case::SingleOwnerRepeatedReader,
        &single_fixture,
        &single_image,
    )
    .unwrap();
    // Both complete gates and exact original rechecks precede either child.
    transfer_ready.check_bytes().unwrap();
    single_ready.check_bytes().unwrap();
    let deadline = Instant::now() + TOTAL;
    let transfer_code = transfer_ready.run_checked(deadline).unwrap();
    let single_code = single_ready.run_checked(deadline).unwrap();
    assert_eq!((transfer_code, single_code), (42, 255));
    transfer_ready.check_bytes().unwrap();
    single_ready.check_bytes().unwrap();
    eprintln!(
        "private ordinary resource graphs: physical status {transfer_code} and {single_code}, unchanged empty output/unused stdin; 10 full modeled histories (no physical heap trace)"
    );
}

#[test]
fn private_resource_graph_native_marker_rejects_wrong_case_or_changed_image() {
    use std::{io::Write, os::unix::fs::PermissionsExt};
    let source = lower(Case::SingleOwnerRepeatedReader.source());
    let proof = verify_resource_program(&source).unwrap();
    let plan = prepare_closed_resource_plan(proof.execution_plan().unwrap()).unwrap();
    let graph = prepare_bounded_resource_graph(&plan).unwrap();
    let (fixture, image) = link_graph_candidate(&graph).unwrap();
    assert!(NativeReady::new(Case::TwoOwnerTransfer, &fixture, &image).is_err());
    // Tamper only with this test-owned file. Neither case can obtain a
    // marker for a changed image; this test never launches a process.
    image
        .file
        .set_permissions(fs::Permissions::from_mode(0o600))
        .unwrap();
    fs::OpenOptions::new()
        .append(true)
        .open(&image.path)
        .unwrap()
        .write_all(&[0])
        .unwrap();
    image
        .file
        .set_permissions(fs::Permissions::from_mode(0o400))
        .unwrap();
    assert!(NativeReady::new(Case::SingleOwnerRepeatedReader, &fixture, &image).is_err());
}

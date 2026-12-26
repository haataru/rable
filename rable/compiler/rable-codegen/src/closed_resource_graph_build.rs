//! Production gate for the narrow closed compositional byte-owner profile.
//! Exact verified graph, fixed runtime, exhaustively checked bounded model
//! histories, one controlled ordinary process observation, then publication.
use super::{PreparedGraphFixture, RetainedGraphImage, check, link_graph_candidate_in};
use rable_logic::{
    VerifiedResourceProgram, prepare_bounded_resource_graph, prepare_closed_resource_plan,
};
use std::{
    collections::BTreeSet,
    fs,
    io::Seek,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

const PER_CHILD: Duration = Duration::from_secs(5);
const INPUT: &[u8] = b"unused closed resource build input";

/// Evidence for the exact published image. The modeled counts include every
/// full bounded allocator-response schedule, even schedules with unused
/// suffixes or identical return values. Native evidence is one ordinary
/// process exit and unchanged test descriptors, not a physical heap trace.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClosedResourceArtifactReport {
    pub max_positive_reserve_sites: usize,
    pub modeled_histories: usize,
    pub modeled_exit_codes: Vec<u8>,
    pub modeled_events: usize,
    pub modeled_allocation_responses: usize,
    pub modeled_retired_owners: usize,
    pub modeled_return_acceptances: usize,
    pub native_exit: u8,
}

// Private preparation marker. The only host launch below requires this
// exact retained, checked candidate. No supplied native status or output
// from another image can construct this marker.
struct NativeReady<'a, 'g, 'p, 'proof> {
    fixture: &'a PreparedGraphFixture<'g, 'p, 'proof>,
    image: &'a RetainedGraphImage,
    summary: ClosedResourceArtifactReport,
}

fn total(
    histories: &[check::CheckedHistory],
    count: impl Fn(&check::CheckedHistory) -> usize,
) -> Result<usize, String> {
    histories.iter().try_fold(0usize, |sum, history| {
        sum.checked_add(count(history))
            .ok_or_else(|| "closed resource modeled count overflow".into())
    })
}

impl<'a, 'g, 'p, 'proof> NativeReady<'a, 'g, 'p, 'proof> {
    fn new(
        fixture: &'a PreparedGraphFixture<'g, 'p, 'proof>,
        image: &'a RetainedGraphImage,
    ) -> Result<Self, String> {
        image.check(&fixture.bytes)?;
        let histories = check::all_histories(fixture)?;
        image.check(&fixture.bytes)?;
        let width = fixture.graph.entry_bound().positive_reserve_sites;
        if width > 3 || histories.len() != 1usize << width {
            return Err("closed resource full modeled history coverage differs".into());
        }
        // Binary lexicographic enumeration ends with all Available. The
        // checked history result came from source, then agreed with the
        // independent role reference and actual decoded machine.
        let expected = histories
            .last()
            .ok_or("missing complete resource history")?
            .result;
        let summary = ClosedResourceArtifactReport {
            max_positive_reserve_sites: width,
            modeled_histories: histories.len(),
            modeled_exit_codes: histories
                .iter()
                .map(|h| h.result)
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect(),
            modeled_events: total(&histories, |h| h.events.len())?,
            modeled_allocation_responses: total(&histories, |h| h.consumed)?,
            modeled_retired_owners: total(&histories, |h| h.retired.len())?,
            modeled_return_acceptances: total(&histories, |h| h.accepted.len())?,
            // Not returned publicly until the actual native status agrees.
            native_exit: expected,
        };
        Ok(Self {
            fixture,
            image,
            summary,
        })
    }

    fn complete(self) -> Result<ClosedResourceArtifactReport, String> {
        self.image.check(&self.fixture.bytes)?;
        let observed = run_original(&self);
        self.image.check(&self.fixture.bytes)?;
        let observed = observed?;
        if observed != self.summary.native_exit {
            return Err(format!(
                "closed resource ordinary process returned {observed}, expected {}",
                self.summary.native_exit
            ));
        }
        Ok(self.summary)
    }
}

fn file_length(path: &Path) -> Option<u64> {
    let info = fs::symlink_metadata(path).ok()?;
    info.is_file().then_some(info.len())
}

// Ordinary process observation on the exact model-checked retained image.
// This fixed child setup has no caller-controlled input, command-line args,
// runtime, containing directory, environment, or additional host effects.
// Polling and deadlines are regression guards, not an adversarial sandbox.
fn run_original(gate: &NativeReady<'_, '_, '_, '_>) -> Result<u8, String> {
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

    // Fixed trusted utility disables core dumps only for this process.
    // No AS sweep, shell, external command choice or user data.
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
    let deadline = Instant::now() + PER_CHILD;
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
                return Err(
                    "closed resource ordinary child failed or exceeded time/output bounds".into(),
                );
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
            "closed resource ordinary descriptor observation mismatch or deadline exceeded".into(),
        );
    }
    status
        .code()
        .and_then(|code| u8::try_from(code).ok())
        .ok_or_else(|| {
            format!("closed resource ordinary child did not return normally: {status:?}")
        })
}

/// Build a Linux x86-64 ELF for the exact verified, bounded closed
/// compositional `Vec<u8>` graph. The public caller cannot select a runtime,
/// allocation schedule, machine image, frame descriptor or host input.
/// The exact original ELF must pass every finite modeled history and one
/// controlled ordinary process check before same-filesystem no-clobber
/// publication. This is not a general machine-code equivalence proof,
/// security audit, or claim that the ordinary child took any particular
/// physical allocation path (matching exits can conceal that distinction).
pub fn build_closed_resource_elf(
    proof: &VerifiedResourceProgram,
    output: &Path,
) -> Result<ClosedResourceArtifactReport, String> {
    let name = output
        .file_name()
        .ok_or("closed resource output must name a file")?;
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = fs::canonicalize(parent).map_err(|e| e.to_string())?;
    let output = parent.join(name);
    match fs::symlink_metadata(&output) {
        Ok(_) => return Err(format!("output already exists: {}", output.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect output {}: {e}", output.display())),
    }
    let plan = proof
        .execution_plan()
        .map_err(|why| format!("closed resource execution plan: {why:?}"))?;
    let prepared = prepare_closed_resource_plan(plan)
        .map_err(|why| format!("closed resource preparation: {why:?}"))?;
    let graph = prepare_bounded_resource_graph(&prepared)
        .map_err(|why| format!("closed resource graph admission: {why:?}"))?;
    let directory = tempfile::tempdir_in(&parent).map_err(|e| e.to_string())?;
    let (fixture, image) = link_graph_candidate_in(&graph, directory)?;
    let report = NativeReady::new(&fixture, &image)?.complete()?;
    image.check(&fixture.bytes)?;
    fs::hard_link(&image.path, &output)
        .map_err(|e| format!("cannot publish {}: {e}", output.display()))?;
    Ok(report)
}

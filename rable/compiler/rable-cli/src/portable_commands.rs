//! Portable evidence generation can use the solver. Checking and building
//! use only the independent replay API's fresh private admission token.
use crate::report_json::quoted;
use rable_cli::portable_file;
use rable_logic::portable::{PortableProof, QueryEvidence};
use rable_logic::{VerifiedProgram, check_portable, generate_portable};
use std::fmt::Write as _;
use std::path::Path;

#[derive(Clone, Copy)]
struct Counts {
    sat: usize,
    unsat: usize,
}
impl Counts {
    fn of(proof: &PortableProof) -> Self {
        let sat = proof
            .queries
            .iter()
            .filter(|query| matches!(query.evidence, QueryEvidence::Sat(_)))
            .count();
        Self {
            sat,
            unsat: proof.queries.len() - sat,
        }
    }

    fn total(self) -> usize {
        self.sat + self.unsat
    }
}

struct Replay {
    verified: VerifiedProgram,
    counts: Counts,
}

struct Failure {
    stage: &'static str,
    message: String,
}
impl Failure {
    fn new(stage: &'static str, message: impl Into<String>) -> Self {
        Self {
            stage,
            message: message.into(),
        }
    }

    fn human(&self) -> String {
        format!("{}: {}", self.stage, self.message)
    }
}

fn independently_replay(source: &Path, artifact: &Path) -> Result<Replay, Failure> {
    let proof = portable_file::read_file(artifact).map_err(|e| Failure::new("artifact", e))?;
    let program = super::load_mir(source).map_err(|e| Failure::new("source", e.human(source)))?;
    // The returned token belongs to this freshly lowered source program.
    // No ordinary verification or solver fallback is available here.
    let verified =
        check_portable(&program, &proof).map_err(|e| Failure::new("replay", e.to_string()))?;
    Ok(Replay {
        verified,
        counts: Counts::of(&proof),
    })
}

pub(crate) fn generate(source: &Path, artifact: &Path) -> Result<u8, String> {
    let program = super::load_mir(source).map_err(|e| e.human(source))?;
    let proof = generate_portable(&program).map_err(|e| format!("portable generation: {e}"))?;
    // Generation is not the independent proof gate. Replay the evidence
    // using the same solver-free API used for imports before publication.
    check_portable(&program, &proof).map_err(|e| format!("independent portable replay: {e}"))?;
    portable_file::write_file(artifact, &proof)?;
    let counts = Counts::of(&proof);
    println!(
        "generated and independently replayed portable proof {} ({} queries: {} SAT witnesses, {} UNSAT certificates)",
        artifact.display(),
        counts.total(),
        counts.sat,
        counts.unsat
    );
    Ok(0)
}

fn document(source: &Path, artifact: &Path, replay: &Result<Replay, Failure>) -> String {
    let mut out = String::from("{\"schema_version\":1,\"source\":");
    quoted(&mut out, &source.to_string_lossy());
    out.push_str(",\"artifact\":");
    quoted(&mut out, &artifact.to_string_lossy());
    out.push_str(",\"solver_used\":false");
    match replay {
        Ok(replay) => {
            let counts = replay.counts;
            let _ = write!(
                out,
                ",\"status\":\"verified\",\"admitted\":true,\"queries\":{},\"sat_witnesses\":{},\"unsat_certificates\":{},\"stage\":null,\"message\":null",
                counts.total(),
                counts.sat,
                counts.unsat
            );
        }
        Err(failure) => {
            out.push_str(",\"status\":\"error\",\"admitted\":false,\"queries\":null,\"sat_witnesses\":null,\"unsat_certificates\":null,\"stage\":");
            quoted(&mut out, failure.stage);
            out.push_str(",\"message\":");
            quoted(&mut out, &failure.message);
        }
    }
    out.push('}');
    out
}

pub(crate) fn check(source: &Path, artifact: &Path, json: bool) -> Result<u8, String> {
    let replay = independently_replay(source, artifact);
    if json {
        println!("{}", document(source, artifact, &replay));
        return Ok(u8::from(replay.is_err()));
    }
    let replay = replay.map_err(|e| e.human())?;
    println!(
        "independently replayed portable proof {} for {} ({} queries; no solver)",
        artifact.display(),
        source.display(),
        replay.counts.total()
    );
    Ok(0)
}

pub(crate) fn build(source: &Path, artifact: &Path, output: &Path) -> Result<u8, String> {
    let replay = independently_replay(source, artifact).map_err(|e| e.human())?;
    // Use only the freshly returned private admission witness. In
    // particular, do not call the ordinary checked(source) helper here.
    #[cfg(feature = "legacy-cranelift")]
    {
        super::build(&replay.verified, output)?;
        println!(
            "built independently replayed portable proof {} ({} queries; no solver)",
            output.display(),
            replay.counts.total()
        );
        Ok(0)
    }
    #[cfg(not(feature = "legacy-cranelift"))]
    {
        // The independently replayed witness grants proof authority, not
        // access to an absent producer or permission to substitute one.
        let _ = (replay.verified, output);
        Err(super::backend_cli::legacy_native_unavailable(
            "build-portable",
        ))
    }
}

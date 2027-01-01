//! Explicit original LineStdio Build: no external image, arbitrary schedules,
//! legacy fallback or public runner. The same source-bound bytes first pass
//! the original complete finite model gate; only then may their held inode
//! execute the original native catalogue and become publishable.
use super::{
    OwnO0LineStdioLinkedArtifact, R, compile_experimental_own_line_stdio_linked,
    held_native::{Destination, Expected, Fixed, one},
    schedule,
};
use rable_logic::LineExitProof;
use rable_semantics::bounded_line_reference::{LineKind, ReadOutcome};
use std::path::Path;
const MODEL_ROWS: usize = 1863;
const MODEL_ONLY_ROWS: usize = 25;
const NATIVE_ROWS: usize = MODEL_ROWS - MODEL_ONLY_ROWS;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnO0LineStdioBuildReport {
    pub modeled_cases: usize,
    pub native_cases: usize,
    pub modeled_helper_calls: usize,
    pub model_only_prefix_errors: usize,
}

// The same original compiler-owned schedule catalogue, interpreted by the
// exact verified source. Never inject fake EOF or pretend that prefix EIO can
// arise from a regular file. Record all terminal kinds and exact consumed
// byte count, including LF / rejected overflow octet and unused suffix.
fn native_rows(proof: &LineExitProof) -> R<Vec<Expected>> {
    let mut cases = Vec::new();
    let mut model_only = 0;
    let mut total = 0;
    let mut kinds = std::collections::BTreeSet::new();
    for row in include_str!("../line_schedules.tsv").lines() {
        let reads = schedule(row)?;
        let result = proof
            .source()
            .interpret(&reads)
            .map_err(|why| format!("original line source: {why:?}"))?;
        let o = result.observation;
        let status =
            u8::try_from(result.result).map_err(|_| "original line status exceeds byte")?;
        if o.unused != &reads[usize::from(o.attempts)..] {
            return Err("original read suffix differs".into());
        }
        kinds.insert(o.kind.code());
        total += 1;
        if o.kind == LineKind::ReadError && o.used != 0 {
            model_only += 1;
            continue;
        }
        let [data @ .., ReadOutcome::Eof | ReadOutcome::Error] = reads.as_slice() else {
            return Err("original native schedule terminal absent".into());
        };
        let data = data
            .iter()
            .map(|r| match r {
                ReadOutcome::Byte(byte) => Ok(*byte),
                _ => Err("nonbyte in original native data"),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let read_error = o.kind == LineKind::ReadError;
        if read_error && (!data.is_empty() || o.consumed != 0) {
            return Err("original initial read error is not empty".into());
        }
        cases.push(Expected {
            data,
            status,
            consumed: u64::from(o.consumed),
            read_error,
        });
    }
    if total != MODEL_ROWS
        || model_only != MODEL_ONLY_ROWS
        || cases.len() != NATIVE_ROWS
        || kinds != [0, 1, 2, 3, 4].into()
    {
        return Err("original line finite coverage differs".into());
    }
    Ok(cases)
}

// Private construction token. This stage never changes any candidate mode
// to executable. Rebinding after staging observes the same immutable data.
struct Prepared<'p> {
    proof: &'p LineExitProof,
    artifact: OwnO0LineStdioLinkedArtifact<'p>,
    staged: Fixed,
    destination: Destination,
    cases: Vec<Expected>,
}
impl<'p> Prepared<'p> {
    fn new(proof: &'p LineExitProof, output: &Path) -> R<Self> {
        let destination = Destination::new(output)?;
        let artifact =
            compile_experimental_own_line_stdio_linked(proof).map_err(|why| why.to_string())?;
        let cases = native_rows(proof)?;
        let report = artifact.report();
        if report.modeled_complete_cases != MODEL_ROWS
            || report.modeled_callback_returns != 2 * MODEL_ROWS
            || report.modeled_incomplete_cases != 2
        {
            return Err("original own line model evidence differs".into());
        }
        let staged = Fixed::stage(artifact.bytes().to_vec(), Some(destination.parent()))?;
        artifact
            .check_binding(proof)
            .map_err(|why| why.to_string())?;
        staged.check(0o400)?;
        Ok(Self {
            proof,
            artifact,
            staged,
            destination,
            cases,
        })
    }

    fn execute(self) -> R<NativeAccepted<'p>> {
        let mut completed = 0;
        for (index, case) in self.cases.iter().enumerate() {
            one(&self.staged, index, case)
                .map_err(|why| format!("original own line native case {}: {why}", index + 1))?;
            completed += 1;
        }
        if completed != NATIVE_ROWS {
            return Err("original own line native catalogue incomplete".into());
        }
        self.staged.check(0o400)?;
        self.artifact
            .check_binding(self.proof)
            .map_err(|why| why.to_string())?;
        Ok(NativeAccepted {
            prepared: self,
            completed,
        })
    }
}

// Can only follow a successful run of every actual original native case.
// A publication failure destroys its private staging directory; no partial
// native report or executable authority escapes.
struct NativeAccepted<'p> {
    prepared: Prepared<'p>,
    completed: usize,
}
impl NativeAccepted<'_> {
    fn publish(self) -> R<OwnO0LineStdioBuildReport> {
        self.prepared.staged.check(0o400)?;
        let report = OwnO0LineStdioBuildReport {
            modeled_cases: MODEL_ROWS,
            native_cases: self.completed,
            modeled_helper_calls: 2 * MODEL_ROWS,
            model_only_prefix_errors: MODEL_ONLY_ROWS,
        };
        self.prepared.staged.publish(&self.prepared.destination)?;
        Ok(report)
    }
}

/// Explicit opted-in own compiler Build of an original proven LineStdio
/// program, Linux x86-64 only. All 1863 fixed model cases (and missing reads)
/// plus 1838 original controlled native cases on the held image must pass
/// before atomic no-replacement publication. The 25 prefix read errors
/// remain model-only. A proved but unsupported graph is rejected: no
/// alternate backend, arbitrary execution interface, or native claim about
/// schedules outside the original bounded finite catalogue.
pub fn build_experimental_own_line_stdio_elf(
    proof: &LineExitProof,
    output: &Path,
) -> R<OwnO0LineStdioBuildReport> {
    Prepared::new(proof, output)?.execute()?.publish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        fs,
        os::unix::fs::{PermissionsExt, symlink},
    };
    fn proof() -> LineExitProof {
        let source=rable_mir::pure_line_io::lower_project(vec![rable_mir::RawModuleUnit{
            path:vec![],offset:0,
            file:rable_syntax::parse_project_module("#[verified] fn main()->u64 effects[Io] ensures{result<=255}{let mut lo:u64=0;let mut hi:u64=0;let mut used:u64=0;let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);return used;}").unwrap(),
        }]).unwrap();
        rable_logic::prove_line_exit(rable_logic::verify_pure_line_io(&source).unwrap()).unwrap()
    }
    #[test]
    fn original_line_build_preflight_keeps_same_image_nonexecuting_without_launch() {
        let proof = proof();
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("line");
        let p = Prepared::new(&proof, &output).unwrap();
        assert_eq!(p.cases.len(), NATIVE_ROWS);
        assert!(p.cases.iter().any(|c| c.read_error));
        assert!(p.cases.iter().any(|c| c.consumed == 17));
        p.staged.check(0o400).unwrap();
        assert!(!output.exists());
        drop(p);
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
        fs::write(&output, b"untouched").unwrap();
        assert!(Prepared::new(&proof, &output).is_err());
        assert_eq!(fs::read(&output).unwrap(), b"untouched");
        let dangling = dir.path().join("dangling");
        symlink("absent", &dangling).unwrap();
        assert!(Prepared::new(&proof, &dangling).is_err());
        assert_eq!(fs::read_link(dangling).unwrap(), Path::new("absent"));
    }

    // Physically controllable representatives from the unchanged original
    // catalogue, not a new native acceptance catalogue. Include the same
    // 17-byte read bound reached by full LF and overflow, with unread suffix.
    #[test]
    #[ignore = "explicit representative original own line smoke; seven actual held-image launches, no publication"]
    fn original_line_build_native_representative_smoke_no_publication() {
        let proof = proof();
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("line");
        // Full original finite actual-image gate before selecting any
        // physical representative. All launches use this same held image.
        let p = Prepared::new(&proof, &output).unwrap();
        assert_eq!(p.cases.len(), NATIVE_ROWS);
        let rows = [
            ("\teof", LineKind::EmptyEof, 0, 0),
            ("3931203932\teof", LineKind::PartialEof, 5, 5),
            (
                "31323334353637384142434445464748\teof",
                LineKind::PartialEof,
                16,
                16,
            ),
            ("39312039320a6e657874\teof", LineKind::Lf, 5, 6),
            (
                "313233343536373841424344454647480a39312039320a69676e6f726564\teof",
                LineKind::Lf,
                16,
                17,
            ),
            (
                "20202020202020202020202020202020200a39312039320a69676e6f726564\teof",
                LineKind::Overflow,
                16,
                17,
            ),
            ("\terror", LineKind::ReadError, 0, 0),
        ];
        let catalogue = include_str!("../line_schedules.tsv");
        let mut selected = std::collections::BTreeSet::new();
        let mut kinds = std::collections::BTreeSet::new();
        for (row, kind, used, consumed) in rows {
            assert_eq!(catalogue.lines().filter(|r| *r == row).count(), 1);
            let reads = schedule(row).unwrap();
            let original = proof.source().interpret(&reads).unwrap();
            let o = original.observation;
            assert_eq!((o.kind, o.used, o.consumed), (kind, used, consumed));
            assert_eq!(o.unused, &reads[usize::from(o.attempts)..]);
            let [data @ .., ReadOutcome::Eof | ReadOutcome::Error] = reads.as_slice() else {
                panic!("original representative terminal is absent");
            };
            let data = data
                .iter()
                .map(|r| match r {
                    ReadOutcome::Byte(byte) => *byte,
                    _ => panic!("original representative data is not a byte"),
                })
                .collect::<Vec<_>>();
            let status = u8::try_from(original.result).unwrap();
            let index = p
                .cases
                .iter()
                .position(|c| {
                    c.data == data
                        && c.status == status
                        && c.consumed == u64::from(consumed)
                        && c.read_error == (kind == LineKind::ReadError)
                })
                .expect("exact physical representative is in original native catalogue");
            assert!(selected.insert(index));
            kinds.insert(kind.code());
            // Reuse the production supervisor; it checks actual input
            // consumption, no output, status, timeout and held identity.
            one(&p.staged, index, &p.cases[index]).unwrap();
            p.staged.check(0o400).unwrap();
            assert!(!output.exists());
        }
        assert_eq!(kinds, [0, 1, 2, 3, 4].into());
        assert_eq!(selected.len(), 7);
        // No NativeAccepted token or publication: this smoke is neither the
        // complete native catalogue nor authority to publish the artifact.
        drop(p);
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    }

    #[test]
    #[ignore = "explicit original own line native build; 1838 actual held-image launches"]
    fn original_line_build_native_corpus_and_no_clobber_publication() {
        let proof = proof();
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("line");
        let report = build_experimental_own_line_stdio_elf(&proof, &output).unwrap();
        assert_eq!(
            report,
            OwnO0LineStdioBuildReport {
                modeled_cases: 1863,
                native_cases: 1838,
                modeled_helper_calls: 3726,
                model_only_prefix_errors: 25
            }
        );
        assert_eq!(
            fs::metadata(&output).unwrap().permissions().mode() & 0o7777,
            0o500
        );
        let all = fs::read(&output).unwrap();
        assert!(build_experimental_own_line_stdio_elf(&proof, &output).is_err());
        assert_eq!(fs::read(&output).unwrap(), all);
    }
}

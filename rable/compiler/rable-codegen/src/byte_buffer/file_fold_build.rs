//! Reusable sampled model admission for a verified standalone bounded fold.
//! No application process is started at build time. The only runtime path
//! is the compiler-owned relative input.txt. This is finite independent
//! observation, not an exhaustive translation theorem or a sandbox.
use super::*;
pub(crate) use crate::file_fold_compare::compare_fold_trace;
use rable_logic::file_fold::FileFoldReport;
use rable_semantics::{
    FileClosePolicy, FileFoldFrame, FileFoldObservation, FileOpenPolicy, FileValidatorPolicy,
    FileValidatorRead, OpenFailure,
    bounded_file_fold_reference::Completion,
    file_validator_reference::{
        CloseResponse, Fault, Incomplete, OpenResponse, ReadResponse, ReleaseOutcome,
        ReserveOutcome, Schedule,
    },
    model_closed_file_fold_elf,
};
use std::os::unix::fs::{FileExt, MetadataExt};

const MAX_FUEL: u64 = 5_000_000;
const MAX_AGGREGATE: u64 = 96_000_000;
const MAX_CASES: usize = 80;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FileFoldArtifactReport {
    pub limit: u64,
    pub modeled_application_cases: usize,
    pub modeled_transport_cases: usize,
    pub modeled_negative_cases: usize,
    /// Completed-case decoded instructions; the aggregate gate additionally
    /// reserves two fixed MAX_FUEL negative-control budgets.
    pub modeled_instructions: u64,
    pub modeled_exit_codes: Vec<u8>,
}
struct Candidate<'p> {
    proof: &'p VerifiedFileFold,
    directory: tempfile::TempDir,
    path: std::path::PathBuf,
    bytes: Vec<u8>,
    held: fs::File,
    frame: FileFoldFrame,
    id: (u64, u64),
}
impl<'p> Candidate<'p> {
    fn new(proof: &'p VerifiedFileFold, parent: &Path) -> Result<Self, String> {
        let directory = tempfile::tempdir_in(parent).map_err(|e| e.to_string())?;
        fs::set_permissions(directory.path(), fs::Permissions::from_mode(0o700))
            .map_err(|e| e.to_string())?;
        let output = directory.path().join("model-file-fold");
        let (bytes, frame) = object::link_image(proof, &output, 0o400)?;
        let frame = FileFoldFrame {
            frame_size: frame.frame_size,
            slot_offset: frame.slot_offset,
            state_types: frame.state_types,
            read_site: frame.read_site,
            init_site: frame.init_site,
            step_site: frame.step_site,
            finish_site: frame.finish_site,
        };
        let path = fs::canonicalize(output).map_err(|e| e.to_string())?;
        let held = fs::File::open(&path).map_err(|e| e.to_string())?;
        let meta = held.metadata().map_err(|e| e.to_string())?;
        let c = Self {
            proof,
            directory,
            path,
            bytes,
            held,
            frame,
            id: (meta.dev(), meta.ino()),
        };
        c.check(0o400)?;
        Ok(c)
    }
    fn check(&self, mode: u32) -> Result<(), String> {
        let directory = fs::symlink_metadata(self.directory.path()).map_err(|e| e.to_string())?;
        let m = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        let held = self.held.metadata().map_err(|e| e.to_string())?;
        let mut contents = vec![0; self.bytes.len()];
        self.held
            .read_exact_at(&mut contents, 0)
            .map_err(|e| e.to_string())?;
        if !directory.is_dir()
            || directory.permissions().mode() & 0o7777 != 0o700
            || !held.is_file()
            || held.nlink() != 1
            || (held.dev(), held.ino()) != self.id
            || held.permissions().mode() & 0o7777 != mode
            || held.len() != self.bytes.len() as u64
            || contents != self.bytes
        {
            return Err("file-fold retained candidate descriptor differs".into());
        }
        if !m.is_file()
            || m.nlink() != 1
            || (m.dev(), m.ino()) != self.id
            || m.permissions().mode() & 0o7777 != mode
            || fs::canonicalize(&self.path).map_err(|e| e.to_string())? != self.path
            || self.path.parent()
                != Some(
                    fs::canonicalize(self.directory.path())
                        .map_err(|e| e.to_string())?
                        .as_path(),
                )
            || read_image(&self.path)? != self.bytes
        {
            return Err("file-fold exact candidate changed".into());
        }
        Ok(())
    }
    fn interpret(&self, p: FileValidatorPolicy<'_>) -> Result<FileFoldReport, String> {
        if self.proof.acquisition().plan().limit != p.max_bytes || p.allow_mmap_at_most > 4096 {
            return Err("file-fold sampled policy differs from proof".into());
        }
        let reads = p
            .reads
            .iter()
            .map(|r| match r {
                FileValidatorRead::Data(b) => ReadResponse::Data(b),
                FileValidatorRead::Eof => ReadResponse::Eof,
                FileValidatorRead::Error => ReadResponse::Error,
            })
            .collect::<Vec<_>>();
        let reserve = |cap| {
            if cap <= p.allow_mmap_at_most {
                ReserveOutcome::Available
            } else {
                ReserveOutcome::Denied
            }
        };
        self.proof
            .interpret(Schedule {
                path_reserve: reserve(9),
                main_reserve: reserve(p.max_bytes),
                probe_reserve: reserve(1),
                open: match p.open {
                    FileOpenPolicy::Opened => OpenResponse::Opened,
                    FileOpenPolicy::Deny(_) => OpenResponse::Denied,
                },
                reads: &reads,
                close: match p.close {
                    FileClosePolicy::Closed => CloseResponse::Closed,
                    FileClosePolicy::Error => CloseResponse::Error,
                },
                release: ReleaseOutcome::Released,
            })
            .map_err(|e| format!("file fold independent interpretation: {e:?}"))
    }
    fn observe(
        &self,
        p: FileValidatorPolicy<'_>,
        fuel: u64,
    ) -> Result<FileFoldObservation, String> {
        self.check(0o400)?;
        if fuel == 0 || fuel > MAX_FUEL {
            return Err("file-fold model fuel outside bound".into());
        }
        let result = model_closed_file_fold_elf(&self.bytes, fuel, p, &self.frame);
        self.check(0o400)?;
        result
    }
}
fn compare(
    p: FileValidatorPolicy<'_>,
    reference: &FileFoldReport,
    actual: &FileFoldObservation,
) -> Result<(bool, u8), String> {
    let (application, exit) = compare_fold_trace(p, reference, actual)?;
    if actual.file.elf.exit_arg != u64::from(exit) || actual.file.elf.exit != exit {
        return Err("file fold exit differs".into());
    }
    Ok((application, exit))
}
fn policy<'a>(n: u64, reads: &'a [FileValidatorRead<'a>]) -> FileValidatorPolicy<'a> {
    FileValidatorPolicy {
        max_bytes: n,
        open: FileOpenPolicy::Opened,
        reads,
        close: FileClosePolicy::Closed,
        allow_mmap_at_most: 4096,
    }
}
struct Ready<'a, 'p> {
    candidate: &'a Candidate<'p>,
    report: FileFoldArtifactReport,
}
impl<'a, 'p> Ready<'a, 'p> {
    fn new(c: &'a Candidate<'p>) -> Result<Self, String> {
        let n = c.proof.acquisition().plan().limit;
        let mut report = FileFoldArtifactReport {
            limit: n,
            modeled_application_cases: 0,
            modeled_transport_cases: 0,
            modeled_negative_cases: 0,
            modeled_instructions: 0,
            modeled_exit_codes: vec![],
        };
        let mut exits = BTreeSet::new();
        let data = (0..n)
            .map(|i| (i.wrapping_mul(173).wrapping_add(255)) as u8)
            .collect::<Vec<_>>();
        let mut run = |p: FileValidatorPolicy<'_>| -> Result<(), String> {
            if report.modeled_application_cases + report.modeled_transport_cases >= MAX_CASES {
                return Err("file fold model corpus budget".into());
            }
            let fuel = MAX_AGGREGATE
                .checked_sub(2 * MAX_FUEL + report.modeled_instructions)
                .ok_or("file fold aggregate fuel")?
                .min(MAX_FUEL);
            let reference = c.interpret(p)?;
            let observation = c.observe(p, fuel)?;
            let (app, exit) = compare(p, &reference, &observation)?;
            if app {
                report.modeled_application_cases += 1
            } else {
                report.modeled_transport_cases += 1
            }
            let work = observation.file.elf.instructions;
            if work == 0 || work > fuel {
                return Err("file fold observed instruction count outside budget".into());
            }
            report.modeled_instructions += work;
            exits.insert(exit);
            Ok(())
        };
        // Bounded content families include empty, one byte, the first chunk
        // boundary and its neighbors, nonuniform interior and exact limit.
        // Each uses different read partitions. This is not exhaustive input coverage.
        let lengths = BTreeSet::from([
            0,
            1.min(n),
            15.min(n),
            16.min(n),
            17.min(n),
            257.min(n),
            n.saturating_sub(1),
            n,
        ]);
        for len in lengths {
            for partition in [4096, 7] {
                let mut reads = data[..len as usize]
                    .chunks(partition)
                    .map(FileValidatorRead::Data)
                    .collect::<Vec<_>>();
                reads.push(FileValidatorRead::Eof);
                run(policy(n, &reads))?;
                if len == n {
                    let mut p = policy(n, &reads);
                    p.close = FileClosePolicy::Error;
                    run(p)?;
                }
            }
        }
        // Nonempty valid UTF-8 also follows the binary fold route. Vary
        // actual content, not only the prefix length and partition.
        if n > 0 {
            for octet in [0u8, b'A'] {
                let other = vec![octet; n as usize];
                let reads = [FileValidatorRead::Data(&other), FileValidatorRead::Eof];
                run(policy(n, &reads))?;
            }
        }
        let mut overflow = Vec::new();
        if n > 0 {
            overflow.push(FileValidatorRead::Data(&data))
        }
        overflow.push(FileValidatorRead::Data(&[255]));
        let p = policy(n, &overflow);
        run(p)?;
        let mut p = p;
        p.close = FileClosePolicy::Error;
        run(p)?;
        for len in BTreeSet::from([0, n.saturating_sub(1), n]) {
            let mut reads = Vec::new();
            if len > 0 {
                reads.push(FileValidatorRead::Data(&data[..len as usize]));
            }
            reads.push(FileValidatorRead::Error);
            for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
                let mut p = policy(n, &reads);
                p.close = close;
                run(p)?;
            }
        }
        for stage in OpenFailure::ALL {
            let mut p = policy(n, &[]);
            p.open = FileOpenPolicy::Deny(stage);
            run(p)?;
        }
        for limit in [0, 9] {
            if limit == 9 && n <= 9 {
                continue;
            }
            let mut p = policy(n, &[]);
            p.allow_mmap_at_most = limit;
            run(p)?;
        }
        // Model fault/incompleteness is never ordinary application output.
        for (index, reads) in [&[][..], &[FileValidatorRead::Data(&[])][..]]
            .into_iter()
            .enumerate()
        {
            let p = policy(n, reads);
            let independent = c.interpret(p)?;
            let expected = match (index, independent.completion) {
                (0, Completion::AcquisitionIncomplete(Incomplete::MissingReadResponse)) => {
                    "file validator read schedule exhausted (inconclusive)"
                }
                (
                    1,
                    Completion::AcquisitionFault(Fault::MalformedData {
                        requested,
                        actual: 0,
                    }),
                ) if requested == n.max(1) => {
                    "file validator supplied data outside bounds (inconclusive)"
                }
                _ => return Err("file fold negative reference classification differs".into()),
            };
            if !independent.attempted.is_empty() {
                return Err("file fold negative reference invoked callbacks".into());
            }
            let error = c
                .observe(p, MAX_FUEL)
                .err()
                .ok_or("file fold malformed decoded input accepted")?;
            let syscall_suffix = error
                .strip_prefix(expected)
                .and_then(|s| s.strip_prefix(" at 0x"))
                .and_then(|s| s.strip_suffix(" (Syscall)"));
            if error != expected
                && !syscall_suffix
                    .is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_hexdigit()))
            {
                return Err(format!(
                    "file fold negative model rejected for a different reason: {error}"
                ));
            }
            report.modeled_negative_cases += 1;
        }
        if report.modeled_application_cases == 0
            || report.modeled_transport_cases == 0
            || report.modeled_negative_cases != 2
        {
            return Err("file fold sampled coverage incomplete".into());
        }
        report.modeled_exit_codes = exits.into_iter().collect();
        c.check(0o400)?;
        Ok(Self {
            candidate: c,
            report,
        })
    }
    fn publish(self, output: &Path) -> Result<FileFoldArtifactReport, String> {
        self.candidate.check(0o400)?;
        fs::set_permissions(&self.candidate.path, fs::Permissions::from_mode(0o500))
            .map_err(|e| e.to_string())?;
        self.candidate.check(0o500)?;
        fs::hard_link(&self.candidate.path, output)
            .map_err(|e| format!("cannot publish file fold: {e}"))?;
        Ok(self.report)
    }
}

/// Build only the sealed verified file fold. No host child of any generated
/// ELF and no runtime-file access occur during compilation. Finite sampled
/// threshold policies do not cover every byte or every allocation outcome;
/// the separately checked acquisition proof covers the abstract lifecycle.
pub fn build_file_fold_elf(
    proof: &VerifiedFileFold,
    output: &Path,
) -> Result<FileFoldArtifactReport, String> {
    let name = output
        .file_name()
        .ok_or("file fold output must name a file")?;
    if name == "input.txt" {
        return Err("file fold output must differ from fixed runtime input.txt".into());
    }
    let parent = output
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let parent = fs::canonicalize(parent).map_err(|e| e.to_string())?;
    let output = parent.join(name);
    match fs::symlink_metadata(&output) {
        Ok(_) => return Err("file fold output already exists".into()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
        Err(e) => return Err(format!("cannot inspect file fold output: {e}")),
    }
    let candidate = Candidate::new(proof, &parent)?;
    Ready::new(&candidate)?.publish(&output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::verify_fixed_file_fold;
    use rable_mir::pure_file_fold::lower_standalone;
    #[test]
    fn reusable_file_fold_model_gate_publishes_without_child_or_input_access() {
        let source = super::super::model_cases::SOURCE;
        let sources = [
            source.to_owned(),
            source.replace("return cast::<u8>(last.check);", "return 23;"),
        ];
        for (src, n) in sources.iter().zip([4096, 17]) {
            let pure = lower_standalone(&rable_syntax::parse(src).unwrap()).unwrap();
            let proof = verify_fixed_file_fold(&pure, n).unwrap();
            let dir = tempfile::tempdir().unwrap();
            let file = dir.path().join("input.txt");
            let sentinel = b"compiler does not need runtime input";
            fs::write(&file, sentinel).unwrap();
            let output = dir.path().join("fold-elf");
            let report = build_file_fold_elf(&proof, &output).unwrap();
            assert_eq!(report.limit, n);
            assert!(report.modeled_application_cases >= 6 && report.modeled_transport_cases >= 20);
            assert_eq!(report.modeled_negative_cases, 2);
            assert!(
                report.modeled_instructions > 0 && report.modeled_instructions <= MAX_AGGREGATE
            );
            if n == 17 {
                assert!(report.modeled_exit_codes.contains(&23));
            }
            assert!(report.modeled_exit_codes.contains(&131));
            assert_eq!(fs::read(&file).unwrap(), sentinel);
            let bytes = fs::read(&output).unwrap();
            assert!(bytes.starts_with(b"\x7fELF"));
            assert_eq!(
                fs::symlink_metadata(&output).unwrap().permissions().mode() & 0o7777,
                0o500
            );
            assert!(
                build_file_fold_elf(&proof, &output)
                    .unwrap_err()
                    .contains("already exists")
            );
            assert_eq!(fs::read(&output).unwrap(), bytes);
            assert!(
                build_file_fold_elf(&proof, &file)
                    .unwrap_err()
                    .contains("fixed runtime input")
            );
        }
        let unsupported = format!("{source}\n#[verified] #[total] fn main()->u8{{return 0;}}");
        assert!(lower_standalone(&rable_syntax::parse(&unsupported).unwrap()).is_err());
        let false_contract = source.replace(
            "ensures{result<=127}\n{\n    return cast::<u8>(last.check);",
            "ensures{result==128}\n{\n    return cast::<u8>(last.check);",
        );
        assert_ne!(false_contract, source);
        let refuted = lower_standalone(&rable_syntax::parse(&false_contract).unwrap()).unwrap();
        assert!(verify_fixed_file_fold(&refuted, 4096).is_err());
        let pure = lower_standalone(&rable_syntax::parse(source).unwrap()).unwrap();
        assert!(verify_fixed_file_fold(&pure, 4097).is_err());
        let proof = verify_fixed_file_fold(&pure, 0).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let output = dir.path().join("empty-fold");
        let report = build_file_fold_elf(&proof, &output).unwrap();
        assert!(report.modeled_exit_codes.contains(&0));
        assert!(report.modeled_exit_codes.contains(&132));
        assert!(!dir.path().join("input.txt").exists());
        let broken = dir.path().join("broken-output");
        std::os::unix::fs::symlink(dir.path().join("absent-target"), &broken).unwrap();
        assert!(
            build_file_fold_elf(&proof, &broken)
                .unwrap_err()
                .contains("already exists")
        );
        assert!(
            fs::symlink_metadata(&broken)
                .unwrap()
                .file_type()
                .is_symlink()
        );
        assert!(!dir.path().join("absent-target").exists());
    }
    #[test]
    fn sampled_candidate_identity_and_atomic_no_clobber_without_child() {
        let source = super::super::model_cases::SOURCE;
        let pure = lower_standalone(&rable_syntax::parse(source).unwrap()).unwrap();
        let proof = verify_fixed_file_fold(&pure, 17).unwrap();
        let root = tempfile::tempdir().unwrap();
        let c = Candidate::new(&proof, root.path()).unwrap();
        assert_eq!(
            fs::symlink_metadata(&c.path).unwrap().permissions().mode() & 0o7777,
            0o400
        );
        fs::rename(&c.path, c.directory.path().join("retired")).unwrap();
        fs::write(&c.path, &c.bytes).unwrap();
        fs::set_permissions(&c.path, fs::Permissions::from_mode(0o400)).unwrap();
        assert!(Ready::new(&c).is_err());
        let c = Candidate::new(&proof, root.path()).unwrap();
        let ready = Ready::new(&c).unwrap();
        let output = root.path().join("racing-output");
        // Destination appears after model admission, before publication.
        fs::write(&output, b"preserve").unwrap();
        assert!(ready.publish(&output).is_err());
        assert_eq!(fs::read(output).unwrap(), b"preserve");
    }
}

//! Separate finite observation of a fixed compiler-produced file-prefix
//! composite. This reuses the existing file and positive mapping models.
//! No host file, descriptor, executable or arbitrary symbol is accepted.
use super::{
    CallWatch, Cpu, ElfFileValidatorObservation, FileClosePolicy, FileOpenObservation,
    FileOpenOutcome, FileOpenPolicy, FileValidatorPolicy, FileValidatorRead,
    FileValidatorReadObservation, FileValidatorReadRole, FileValidatorResponseKind, Image,
    Instruction, K, M, R, ResourceFixtureAllocation as A, byte_memory, closed_stream_fixture, err,
    file_io, model_observed,
};

const MAX_PREFIX: u64 = 16;
const MAX_REPLIES: usize = 17;
const PATH: &[u8] = b"input.txt";
const ENOMEM: u64 = (-12i64) as u64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FilePrefixCompositePolicy<'a> {
    pub max_bytes: u64,
    pub open: FileOpenPolicy,
    pub reads: &'a [FileValidatorRead<'a>],
    pub close: FileClosePolicy,
    pub allocations: &'a [A],
}

impl FilePrefixCompositePolicy<'_> {
    fn validate(self) -> Result<(), String> {
        if self.max_bytes > MAX_PREFIX
            || self.allocations.len() > allocation_bound(self.max_bytes)
            || self.reads.len() > MAX_REPLIES
        {
            return err("closed file prefix composite policy outside bounds (inconclusive)");
        }
        let mut bytes = 0usize;
        for reply in self.reads {
            if let FileValidatorRead::Data(data) = reply {
                bytes = bytes
                    .checked_add(data.len())
                    .ok_or("file prefix schedule size overflow")?;
                if data.is_empty() || bytes > MAX_REPLIES {
                    return err("file prefix supplied data outside bounds (inconclusive)");
                }
            }
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FilePrefixAllocationRole {
    Path,
    Main,
    Probe,
}

impl FilePrefixAllocationRole {
    fn index(self) -> usize {
        match self {
            Self::Path => 0,
            Self::Main => 1,
            Self::Probe => 2,
        }
    }

    fn size(self, n: u64) -> u64 {
        match self {
            Self::Path => PATH.len() as u64,
            Self::Main => n,
            Self::Probe => 1,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FilePrefixAllocationObservation {
    pub role: FilePrefixAllocationRole,
    pub size: u64,
    pub response: A,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FilePrefixCallObservation {
    pub lo: u64,
    pub hi: u64,
    pub used: u64,
    pub status: u64,
    pub value: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfFilePrefixCompositeObservation {
    pub file: ElfFileValidatorObservation,
    pub helper: Option<FilePrefixCallObservation>,
    pub allocations: Vec<FilePrefixAllocationObservation>,
    pub allocations_consumed: usize,
    pub unused_allocations: usize,
}

fn allocation_bound(n: u64) -> usize {
    if n == 0 { 2 } else { 3 }
}

fn role_at(n: u64, index: usize) -> Option<FilePrefixAllocationRole> {
    use FilePrefixAllocationRole as F;
    match (n, index) {
        (_, 0) => Some(F::Path),
        (0, 1) => Some(F::Probe),
        (_, 1) => Some(F::Main),
        (1..=MAX_PREFIX, 2) => Some(F::Probe),
        _ => None,
    }
}

fn packed_prefix(prefix: &[u8]) -> Result<[u64; 3], String> {
    if prefix.len() > MAX_PREFIX as usize {
        return err("file prefix active extent outside bounded composite");
    }
    let mut bytes = [0u8; 16];
    bytes[..prefix.len()].copy_from_slice(prefix);
    Ok([
        u64::from_le_bytes(bytes[..8].try_into().unwrap()),
        u64::from_le_bytes(bytes[8..].try_into().unwrap()),
        prefix.len() as u64,
    ])
}

// None denotes Ready, not a missing reply. All allocation attempts and read
// replies below have already been observed by the actual decoder.
fn expected_driver(
    n: u64,
    allocations: &[FilePrefixAllocationObservation],
    open: Option<&FileOpenObservation>,
    reads: &[FileValidatorReadObservation],
    close: Option<FileClosePolicy>,
) -> Result<Option<u8>, String> {
    let Some(path) = allocations.first() else {
        return err("file prefix ended without path allocation attempt");
    };
    for (index, attempt) in allocations.iter().enumerate() {
        if role_at(n, index) != Some(attempt.role)
            || attempt.size != attempt.role.size(n)
            || (attempt.response == A::Denied && index + 1 != allocations.len())
        {
            return err("file prefix allocation history order differs");
        }
    }
    if path.response == A::Denied {
        if open.is_some() || !reads.is_empty() || close.is_some() {
            return err("file prefix path denial followed by file operation");
        }
        return Ok(Some(133));
    }
    let opened = open.ok_or("file prefix did not complete open after path allocation")?;
    if opened.path != PATH {
        return err("file prefix actual pathname differs");
    }
    if matches!(opened.outcome, FileOpenOutcome::Denied(_)) {
        if allocations.len() != 1 || !reads.is_empty() || close.is_some() {
            return err("file prefix open denial followed by acquisition");
        }
        return Ok(Some(131));
    }
    let close = close.ok_or("file prefix did not consume opened descriptor")?;
    let primary = if allocations.last().is_some_and(|a| a.response == A::Denied) {
        // Both main and probe are reserved before the first read.
        if !reads.is_empty() {
            return err("file prefix allocation denial followed by read");
        }
        Some(133)
    } else {
        if allocations.len() != allocation_bound(n) {
            return err("file prefix successful allocation sequence incomplete");
        }
        let end = reads
            .last()
            .ok_or("file prefix acquisition lacks terminal read")?;
        match (end.role, end.response, end.actual) {
            (_, FileValidatorResponseKind::Error, 0) => Some(130),
            (_, FileValidatorResponseKind::Eof, 0) => None,
            (FileValidatorReadRole::Probe, FileValidatorResponseKind::Data, 1) => Some(132),
            _ => return err("file prefix acquisition lacks ordinary terminal reply"),
        }
    };
    Ok(if close == FileClosePolicy::Error {
        Some(135)
    } else {
        primary
    })
}

#[derive(Clone, Copy)]
struct ReturnSite {
    ip: u64,
    sp: u64,
}

#[derive(Clone, Copy)]
enum MappingPending {
    Allocate(FilePrefixAllocationRole),
    Drop(FilePrefixAllocationRole),
}

pub(super) struct Watch {
    n: u64,
    helper_range: (u64, u64),
    main_range: (u64, u64),
    allocations: Vec<FilePrefixAllocationObservation>,
    live: [Option<u64>; 3],
    mapping: Option<MappingPending>,
    main: Option<ReturnSite>,
    main_result: Option<u64>,
    pending: Option<([u64; 3], ReturnSite)>,
    helper: Option<FilePrefixCallObservation>,
}

impl Watch {
    fn new(n: u64, helper_range: (u64, u64), main_range: (u64, u64)) -> Self {
        Self {
            n,
            helper_range,
            main_range,
            allocations: vec![],
            live: [None; 3],
            mapping: None,
            main: None,
            main_result: None,
            pending: None,
            helper: None,
        }
    }

    pub(super) fn entry(&self) -> u64 {
        self.helper_range.0
    }

    pub(super) fn validate_entries(&self, image: &Image<'_>) -> Result<(), String> {
        image.instr(self.main_range.0)?;
        if image.entry == self.main_range.0 {
            return err("file prefix composite main cannot be process entry");
        }
        Ok(())
    }

    fn memory_consistency(&self, memory: &byte_memory::Memory) -> Result<(), String> {
        if memory.resource_consumed()? != self.allocations.len()
            || memory.resource_map_count()? != self.live.iter().flatten().count()
        {
            return err("file prefix model allocation ledger differs from actual maps");
        }
        Ok(())
    }

    fn before_map(&mut self, cpu: &Cpu<'_>, file: &file_io::Environment<'_>) -> Result<(), String> {
        let role = role_at(self.n, self.allocations.len()).ok_or("file prefix extra allocation")?;
        let (prefix, terminal, reads) = file.validator_progress()?;
        if self.allocations.iter().any(|a| a.response == A::Denied)
            || !reads.is_empty()
            || !prefix.is_empty()
            || terminal
            || file.close.is_some()
            || self.live[role.index()].is_some()
            || cpu.reg(R::RSI)? != role.size(self.n)
        {
            return err("file prefix allocation outside exact acquisition order");
        }
        match role {
            FilePrefixAllocationRole::Path
                if file.validator_open_phase() == file_io::ValidatorOpenPhase::NotStarted
                    && file.open.is_none() =>
            {
                ()
            }
            FilePrefixAllocationRole::Main | FilePrefixAllocationRole::Probe
                if file
                    .open
                    .as_ref()
                    .is_some_and(|o| o.outcome == FileOpenOutcome::Opened)
                    && file.validator_open_phase() == file_io::ValidatorOpenPhase::Completed
                    && self.live[FilePrefixAllocationRole::Path.index()].is_none() =>
            {
                ()
            }
            _ => return err("file prefix allocation outside exact descriptor phase"),
        }
        self.mapping = Some(MappingPending::Allocate(role));
        Ok(())
    }

    fn before_drop(
        &mut self,
        cpu: &Cpu<'_>,
        file: &file_io::Environment<'_>,
    ) -> Result<(), String> {
        let addr = cpu.reg(R::RDI)?;
        let role = [
            FilePrefixAllocationRole::Path,
            FilePrefixAllocationRole::Main,
            FilePrefixAllocationRole::Probe,
        ]
        .into_iter()
        .find(|r| self.live[r.index()] == Some(addr))
        .ok_or("file prefix drop did not match a live allocation role")?;
        let size = role.size(self.n);
        if cpu.reg(R::RSI)? != size {
            return err("file prefix drop extent differs");
        }
        let (prefix, _, reads) = file.validator_progress()?;
        let expected = match role {
            FilePrefixAllocationRole::Path
                if file.open.is_some()
                    && file.validator_open_phase() == file_io::ValidatorOpenPhase::Completed =>
            {
                PATH
            }
            FilePrefixAllocationRole::Probe if file.close.is_some() => reads
                .iter()
                .find(|r| r.role == FileValidatorReadRole::Probe)
                .map_or(&[][..], |r| r.prefix_after.as_slice()),
            FilePrefixAllocationRole::Main
                if file.close.is_some()
                    && self.live[FilePrefixAllocationRole::Probe.index()].is_none() =>
            {
                prefix
            }
            _ => return err("file prefix drop outside exact cleanup order"),
        };
        let memory = cpu.memory.as_ref().ok_or("missing file prefix memory")?;
        // The address is the actual previously observed map result, not a
        // caller address; validate precisely the initialized active prefix.
        if memory.resource_snapshot(addr, size, expected.len())?.0 != expected {
            return err("file prefix mapped initialized bytes changed before drop");
        }
        self.mapping = Some(MappingPending::Drop(role));
        Ok(())
    }

    fn before_read(&self, cpu: &Cpu<'_>, file: &file_io::Environment<'_>) -> Result<(), String> {
        let (prefix, terminal, _) = file.validator_progress()?;
        if terminal
            || file.close.is_some()
            || self.allocations.len() != allocation_bound(self.n)
            || self.allocations.iter().any(|a| a.response == A::Denied)
        {
            return err("file prefix read before all reserves or after terminal");
        }
        let used = prefix.len() as u64;
        let (role, offset, request) = if used < self.n {
            (FilePrefixAllocationRole::Main, used, self.n - used)
        } else {
            (FilePrefixAllocationRole::Probe, 0, 1)
        };
        let base = self.live[role.index()].ok_or("file prefix read role has no live map")?;
        if base.checked_add(offset) != Some(cpu.reg(R::RSI)?) || request != cpu.reg(R::RDX)? {
            return err("file prefix read did not address the exact observed allocation role");
        }
        Ok(())
    }

    fn path_for_open(&self, memory: &byte_memory::Memory) -> Result<(), String> {
        if self.allocations.as_slice()
            != [FilePrefixAllocationObservation {
                role: FilePrefixAllocationRole::Path,
                size: PATH.len() as u64,
                response: A::Available,
            }]
        {
            return err("file prefix open requires its exact successful path allocation first");
        }
        let base = self.live[FilePrefixAllocationRole::Path.index()]
            .ok_or("file prefix open requires live path allocation")?;
        if memory
            .resource_snapshot(base, PATH.len() as u64, PATH.len())?
            .0
            != PATH
        {
            return err("file prefix open path allocation does not contain initialized input.txt");
        }
        Ok(())
    }

    pub(super) fn before(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if i.mnemonic() != M::Syscall {
            return Ok(());
        }
        if self.mapping.is_some() || self.main.is_none() && self.main_result.is_none() {
            return err("file prefix syscall outside actual main activation");
        }
        let number = cpu.reg(R::RAX)?;
        if self.pending.is_some() || self.helper.is_some() || self.main_result.is_some() {
            if number == 60 && self.pending.is_none() && self.main_result.is_some() {
                return Ok(());
            }
            return err("file prefix effect after entering pure helper or returning main");
        }
        if number == 60 {
            return err("file prefix process exit before ordinary main return");
        }
        let file = cpu.file.as_ref().ok_or("missing file prefix environment")?;
        let memory = cpu.memory.as_ref().ok_or("missing file prefix memory")?;
        self.memory_consistency(memory)?;
        match number {
            9 => self.before_map(cpu, file),
            11 => self.before_drop(cpu, file),
            0 => self.before_read(cpu, file),
            // Existing fixed file environment independently validates these
            // exact descriptor phases and path; no syscall is added here.
            3 | 138 | 257 | 332 => {
                if file.validator_open_phase() != file_io::ValidatorOpenPhase::Completed {
                    self.path_for_open(memory)?;
                }
                Ok(())
            }
            _ => err("unsupported file prefix composite effect"),
        }
    }

    fn after_mapping(&mut self, cpu: &Cpu<'_>) -> Result<(), String> {
        let Some(pending) = self.mapping.take() else {
            return Ok(());
        };
        let memory = cpu.memory.as_ref().ok_or("missing file prefix memory")?;
        let result = cpu.reg(R::RAX)?;
        match pending {
            MappingPending::Allocate(role) => {
                let size = role.size(self.n);
                let response = if result == ENOMEM {
                    A::Denied
                } else {
                    if self.live.contains(&Some(result)) {
                        return err("file prefix allocation aliased another role");
                    }
                    memory.resource_snapshot(result, size, 0)?;
                    self.live[role.index()] = Some(result);
                    A::Available
                };
                self.allocations.push(FilePrefixAllocationObservation {
                    role,
                    size,
                    response,
                });
            }
            MappingPending::Drop(role) => {
                if result != 0 || self.live[role.index()].take().is_none() {
                    return err("file prefix exact release did not succeed");
                }
            }
        }
        self.memory_consistency(memory)
    }

    fn direct_call(i: &Instruction, target: u64) -> bool {
        i.mnemonic() == M::Call
            && i.op0_kind() == K::NearBranch64
            && i.near_branch_target() == target
    }

    fn returned(cpu: &Cpu<'_>, i: &Instruction, site: ReturnSite) -> Result<(), String> {
        if i.mnemonic() != M::Ret || site.sp.checked_add(8) != Some(cpu.reg(R::RSP)?) {
            return err("file prefix function did not return to exact actual caller");
        }
        Ok(())
    }

    fn ready_prefix(&self, cpu: &Cpu<'_>) -> Result<[u64; 3], String> {
        let file = cpu.file.as_ref().ok_or("missing file prefix environment")?;
        let memory = cpu.memory.as_ref().ok_or("missing file prefix memory")?;
        self.memory_consistency(memory)?;
        file.finish()?;
        let (prefix, terminal, reads) = file.validator_progress()?;
        if !terminal
            || memory.has_live_maps()
            || self.live.iter().any(Option::is_some)
            || expected_driver(
                self.n,
                &self.allocations,
                file.open.as_ref(),
                reads,
                file.close,
            )?
            .is_some()
        {
            return err("file prefix pure helper entered before successful EOF, close and drop");
        }
        packed_prefix(prefix)
    }

    pub(super) fn entered(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        self.after_mapping(cpu)?;
        if let Some((words, site)) = self.pending
            && cpu.ip == site.ip
        {
            Self::returned(cpu, i, site)?;
            let status = cpu.reg(R::RAX)?;
            let value = cpu.reg(R::RDX)?;
            if status != 0 || value > 127 {
                return err("file prefix helper returned noncanonical status or value");
            }
            let [lo, hi, used] = words;
            self.helper = Some(FilePrefixCallObservation {
                lo,
                hi,
                used,
                status,
                value,
            });
            self.pending = None;
        }
        if let Some(site) = self.main
            && cpu.ip == site.ip
        {
            Self::returned(cpu, i, site)?;
            if self.pending.is_some() {
                return err("file prefix main returned before helper returned");
            }
            self.main = None;
            self.main_result = Some(cpu.reg(R::RAX)?);
        }
        if cpu.ip == self.main_range.0 {
            if !Self::direct_call(i, cpu.ip) || self.main.is_some() || self.main_result.is_some() {
                return err("file prefix main must enter once by actual direct call");
            }
            self.main = Some(ReturnSite {
                ip: i.next_ip(),
                sp: cpu.reg(R::RSP)?,
            });
        } else if (self.main_range.0..self.main_range.1).contains(&cpu.ip) && self.main.is_none() {
            return err("file prefix entered main without tracked direct call");
        }
        if cpu.ip == self.entry() {
            if self.main.is_none()
                || self.pending.is_some()
                || self.helper.is_some()
                || !Self::direct_call(i, cpu.ip)
                || !(self.main_range.0..self.main_range.1).contains(&i.ip())
                || !(self.main_range.0..self.main_range.1).contains(&i.next_ip())
            {
                return err("file prefix requires exactly one direct main-to-helper call");
            }
            let expected = self.ready_prefix(cpu)?;
            let actual = [cpu.reg(R::RDI)?, cpu.reg(R::RSI)?, cpu.reg(R::RDX)?];
            if actual != expected {
                return err("file prefix helper arguments differ from observed initialized bytes");
            }
            self.pending = Some((
                actual,
                ReturnSite {
                    ip: i.next_ip(),
                    sp: cpu.reg(R::RSP)?,
                },
            ));
        } else if (self.helper_range.0..self.helper_range.1).contains(&cpu.ip)
            && self.pending.is_none()
        {
            return err("file prefix entered helper without tracked direct call");
        }
        Ok(())
    }

    pub(super) fn finish(&self, cpu: &Cpu<'_>, exit: u64) -> Result<(), String> {
        let file = cpu.file.as_ref().ok_or("missing file prefix environment")?;
        let memory = cpu.memory.as_ref().ok_or("missing file prefix memory")?;
        self.memory_consistency(memory)?;
        file.finish()?;
        if self.mapping.is_some()
            || self.pending.is_some()
            || self.main.is_some()
            || self.main_result != Some(exit)
            || memory.has_live_maps()
            || self.live.iter().any(Option::is_some)
        {
            return err("file prefix composite did not finish exact call and cleanup");
        }
        let (_, _, reads) = file.validator_progress()?;
        let driver = expected_driver(
            self.n,
            &self.allocations,
            file.open.as_ref(),
            reads,
            file.close,
        )?;
        match (driver, self.helper) {
            (Some(failure), None) if exit == u64::from(failure) => Ok(()),
            (None, Some(helper)) if exit == helper.value => Ok(()),
            _ => err("file prefix actual exit or helper presence differs from terminal class"),
        }
    }
}

/// Internal finite decoded observation of the compiler-owned fixed file and
/// pure continuation. All replies are model values; no host access, admission,
/// arbitrary symbol/address selection or new machine behavior occurs.
#[doc(hidden)]
pub fn model_closed_file_prefix_composite_elf(
    bytes: &[u8],
    fuel: u64,
    policy: FilePrefixCompositePolicy<'_>,
) -> Result<ElfFilePrefixCompositeObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("file prefix composite model budget exceeded (inconclusive)");
    }
    policy.validate()?;
    let [helper, main] = closed_stream_fixture::fixed_fixture_symbols(
        bytes,
        [
            (b"rable_entry_scalar\0" as &[u8], 0x12),
            (b"rable_main\0", 0x12),
        ],
    )?;
    let mut watch = Watch::new(policy.max_bytes, helper, main);
    let (elf, _, _, _, file) = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new_resource_fixture(
            policy.allocations,
        )?),
        None,
        None,
        None,
        Some(file_io::Environment::new_validator(FileValidatorPolicy {
            max_bytes: policy.max_bytes,
            open: policy.open,
            reads: policy.reads,
            close: policy.close,
            allow_mmap_at_most: 64,
        })?),
        Some(CallWatch::FilePrefixComposite(&mut watch)),
    )?;
    let file = file
        .ok_or("missing file prefix observation")?
        .finish_validator(elf)?;
    let allocations_consumed = watch.allocations.len();
    let unused_allocations = policy
        .allocations
        .len()
        .checked_sub(allocations_consumed)
        .ok_or("file prefix allocations exceed supplied schedule")?;
    if watch
        .allocations
        .iter()
        .map(|a| a.response)
        .ne(policy.allocations[..allocations_consumed].iter().copied())
    {
        return err("file prefix actual allocation replies differ from supplied schedule");
    }
    Ok(ElfFilePrefixCompositeObservation {
        file,
        helper: watch.helper,
        allocations: watch.allocations,
        allocations_consumed,
        unused_allocations,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use FilePrefixAllocationRole as F;
    use FileValidatorReadRole as Rr;
    use FileValidatorResponseKind as Reply;

    fn a(role: F, n: u64, response: A) -> FilePrefixAllocationObservation {
        FilePrefixAllocationObservation {
            role,
            size: role.size(n),
            response,
        }
    }
    fn read(role: Rr, reply: Reply, actual: u64) -> FileValidatorReadObservation {
        FileValidatorReadObservation {
            role,
            requested: 1,
            actual,
            response: reply,
            offset: 0,
            prefix_after: vec![],
        }
    }
    #[test]
    fn exact_packing_includes_all_sixteen_bytes_and_zero_suffix() {
        assert_eq!(packed_prefix(&[]), Ok([0, 0, 0]));
        assert_eq!(packed_prefix(&[0x80, 0xff, 0]), Ok([0xff80, 0, 3]));
        assert_eq!(
            packed_prefix(b"0123456789ABCDEF"),
            Ok([0x3736353433323130, 0x4645444342413938, 16])
        );
        assert!(packed_prefix(&[0; 17]).is_err());
    }
    #[test]
    fn driver_requires_preallocated_probe_and_preserves_close_precedence() {
        let n = 1;
        let opened = FileOpenObservation {
            path: PATH.to_vec(),
            outcome: FileOpenOutcome::Opened,
        };
        let path = a(F::Path, n, A::Available);
        let main = a(F::Main, n, A::Available);
        let probe = a(F::Probe, n, A::Available);
        let denied_probe = [path, main, a(F::Probe, n, A::Denied)];
        assert_eq!(
            expected_driver(
                n,
                &denied_probe,
                Some(&opened),
                &[],
                Some(FileClosePolicy::Closed)
            ),
            Ok(Some(133))
        );
        assert_eq!(
            expected_driver(
                n,
                &denied_probe,
                Some(&opened),
                &[],
                Some(FileClosePolicy::Error)
            ),
            Ok(Some(135))
        );
        assert!(
            expected_driver(
                n,
                &denied_probe,
                Some(&opened),
                &[read(Rr::Main, Reply::Data, 1)],
                Some(FileClosePolicy::Closed)
            )
            .is_err()
        );
        assert!(
            expected_driver(
                n,
                &[path, main],
                Some(&opened),
                &[read(Rr::Main, Reply::Eof, 0)],
                Some(FileClosePolicy::Closed)
            )
            .is_err()
        );
        let allocations = [path, main, probe];
        assert_eq!(
            expected_driver(
                n,
                &allocations,
                Some(&opened),
                &[read(Rr::Main, Reply::Eof, 0)],
                Some(FileClosePolicy::Closed)
            ),
            Ok(None)
        );
        let full = read(Rr::Main, Reply::Data, 1);
        assert_eq!(
            expected_driver(
                n,
                &allocations,
                Some(&opened),
                &[full.clone(), read(Rr::Probe, Reply::Data, 1)],
                Some(FileClosePolicy::Closed)
            ),
            Ok(Some(132))
        );
        assert_eq!(
            expected_driver(
                n,
                &allocations,
                Some(&opened),
                &[full, read(Rr::Probe, Reply::Error, 0)],
                Some(FileClosePolicy::Error)
            ),
            Ok(Some(135))
        );
        assert!(
            expected_driver(
                n,
                &allocations,
                Some(&opened),
                &[],
                Some(FileClosePolicy::Closed)
            )
            .is_err()
        );
        assert_eq!(
            expected_driver(
                0,
                &[a(F::Path, 0, A::Available), a(F::Probe, 0, A::Available)],
                Some(&opened),
                &[read(Rr::Probe, Reply::Eof, 0)],
                Some(FileClosePolicy::Closed)
            ),
            Ok(None)
        );
        assert!(
            expected_driver(
                0,
                &[a(F::Path, 0, A::Available), a(F::Main, 0, A::Available)],
                Some(&opened),
                &[],
                Some(FileClosePolicy::Closed)
            )
            .is_err()
        );
    }
    #[test]
    fn composite_open_requires_live_initialized_path_before_any_descriptor_step() {
        let mut memory = byte_memory::Memory::new_resource_fixture(&[A::Available]).unwrap();
        let mut watch = Watch::new(1, (100, 110), (200, 210));
        assert!(watch.path_for_open(&memory).is_err());
        let base = memory
            .map([0, PATH.len() as u64, 3, 0x22, u64::MAX, 0])
            .unwrap();
        watch.allocations.push(a(F::Path, 1, A::Available));
        watch.live[F::Path.index()] = Some(base);
        assert!(watch.path_for_open(&memory).is_err());
        assert!(memory.write(base, PATH));
        assert!(watch.path_for_open(&memory).is_ok());
        assert!(memory.write(base, b"x"));
        assert!(watch.path_for_open(&memory).is_err());
        assert!(memory.write(base, PATH));
        memory.unmap(base, PATH.len() as u64).unwrap();
        watch.live[F::Path.index()] = None;
        assert!(watch.path_for_open(&memory).is_err());
    }

    #[test]
    fn policy_bounds_include_unused_replies_and_zero_capacity_allocations() {
        let policy = FilePrefixCompositePolicy {
            max_bytes: 0,
            open: FileOpenPolicy::Opened,
            reads: &[FileValidatorRead::Eof],
            close: FileClosePolicy::Closed,
            allocations: &[A::Available, A::Denied],
        };
        assert!(policy.validate().is_ok());
        assert!(
            FilePrefixCompositePolicy {
                allocations: &[A::Available; 3],
                ..policy
            }
            .validate()
            .is_err()
        );
        assert!(
            FilePrefixCompositePolicy {
                max_bytes: 17,
                ..policy
            }
            .validate()
            .is_err()
        );
        assert!(
            FilePrefixCompositePolicy {
                reads: &[FileValidatorRead::Data(&[0; 18])],
                ..policy
            }
            .validate()
            .is_err()
        );
        assert!(
            FilePrefixCompositePolicy {
                reads: &[FileValidatorRead::Eof, FileValidatorRead::Data(&[])],
                ..policy
            }
            .validate()
            .is_err()
        );
    }
}

//! Opt-in raw decoded snapshots for the original bounded stream callers.
//! The caller binds probe offsets to exact original source packets. This
//! records raw caller slots and all live mapped bytes, not inferred bytes
//! from the prescribed schedule. It does not expose host execution.
use super::{
    CallWatch, Cpu, Instruction, M, R, bulk_stdio, byte_memory::Memory, byte_stdio, err,
    model_observed,
};
pub use crate::bulk_stdio::{BulkPendingStop, BulkTrace};
use crate::{BulkStreamPolicy, ElfBulkStreamObservation, ElfStreamObservation, StreamPolicy};
use std::cell::RefCell;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Point {
    Empty,
    Reserved,
    Header,
    Request,
    Read,
    Push,
    BeforeRelease,
    Released,
    PendingRead,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Snapshot {
    pub point: Point,
    pub words: [Option<u64>; 9],
    /// Count of completed responses in the actual abstract syscall environment.
    pub completed: usize,
    /// Full raw writable mapping, including its zero-initialized slack.
    pub mapping: Option<(u64, Vec<u8>)>,
}

pub(super) struct Watch {
    main: (u64, u64),
    limit: u64,
    probes: Vec<(usize, Point)>,
    frame: Option<u64>,
    returned: bool,
    snapshots: Vec<Snapshot>,
    last_syscall: Option<(u64, Snapshot)>,
}
impl Watch {
    pub(super) fn entry(&self) -> u64 {
        self.main.0
    }
    fn new(
        bytes: &[u8],
        limit: u64,
        probes: &[(usize, Point)],
        bulk: bool,
    ) -> Result<Self, String> {
        if !(if bulk {
            matches!(limit, 0 | 1 | 17 | 4096)
        } else {
            matches!(limit, 0 | 1 | 7 | 64)
        }) || probes.len() > 12
            || bytes.len() > 16 * 1024 * 1024
        {
            return err("original stream snapshot geometry exceeds fixed envelope");
        }
        Self::new_checked(bytes, limit, probes)
    }

    /// Separate canonical proof-route observer. The old fixed constructor
    /// above still rejects every nonfixture bound.
    fn canonical_scalar(
        bytes: &[u8],
        limit: u64,
        probes: &[(usize, Point)],
    ) -> Result<Self, String> {
        if limit > byte_stdio::MAX_STREAM_READS
            || probes.len() > 12
            || bytes.len() > 16 * 1024 * 1024
        {
            return err("canonical scalar stream exceeds bounded observer envelope");
        }
        Self::new_checked(bytes, limit, probes)
    }

    fn canonical_bulk(bytes: &[u8], limit: u64, probes: &[(usize, Point)]) -> Result<Self, String> {
        if limit > bulk_stdio::MAX_BULK_BYTES || probes.len() > 12 || bytes.len() > 16 * 1024 * 1024
        {
            return err("canonical bulk stream exceeds bounded observer envelope");
        }
        Self::new_checked(bytes, limit, probes)
    }

    fn new_checked(bytes: &[u8], limit: u64, probes: &[(usize, Point)]) -> Result<Self, String> {
        let ranges =
            super::closed_resource_fixture::bounded_resource_symbols(bytes, &[b"rable_main\0"], 0)?;
        let main = ranges[0];
        if probes.iter().any(|(p, point)| {
            *p < 11 || *p as u64 >= main.1 - main.0 || *point == Point::PendingRead
        }) {
            return err("original stream snapshot offset outside main");
        }
        Ok(Self {
            main,
            limit,
            probes: probes.into(),
            frame: None,
            returned: false,
            snapshots: vec![],
            last_syscall: None,
        })
    }
    fn snap(&self, cpu: &Cpu<'_>, point: Point) -> Result<Snapshot, String> {
        let frame = self.frame.ok_or("original stream caller frame absent")?;
        let mut words = [None; 9];
        for (i, w) in words.iter_mut().enumerate() {
            let address = frame
                .checked_sub((i as u64 + 1) * 8)
                .ok_or("stream source slot underflow")?;
            Cpu::stack_range(address, 8)?;
            let mut raw = [0; 8];
            let mut count = 0;
            for (off, b) in raw.iter_mut().enumerate() {
                if let Some(actual) = cpu.stack.get(&(address + off as u64)) {
                    *b = *actual;
                    count += 1;
                }
            }
            *w = match count {
                0 => None,
                8 => Some(u64::from_le_bytes(raw)),
                _ => return err("partially initialized stream source word"),
            };
        }
        let completed = match (&cpu.stream, &cpu.bulk) {
            (Some(s), None) => s.reads.len(),
            (None, Some(b)) => b.reads.len(),
            _ => return err("original stream observer environment differs"),
        };
        Ok(Snapshot {
            point,
            words,
            completed,
            mapping: cpu
                .memory
                .as_ref()
                .ok_or("stream memory absent")?
                .stream_owner_mapping(self.limit)?,
        })
    }
    pub(super) fn before(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if self.frame.is_none() || self.returned {
            return Ok(());
        }
        if (self.main.0..self.main.1).contains(&cpu.ip) {
            let offset = (cpu.ip - self.main.0) as usize;
            for &(_, point) in self.probes.iter().filter(|(p, _)| *p == offset) {
                let frame = self.frame.unwrap();
                if cpu.reg(R::RBP)? != frame || cpu.reg(R::RSP)? != frame - 96 {
                    return err("original stream caller frame differs at cutpoint");
                }
                if self.snapshots.len() >= 4 * (self.limit as usize) + 12 {
                    return err("original stream snapshot count exceeds fixed bound");
                }
                self.snapshots.push(self.snap(cpu, point)?);
            }
        } else if i.mnemonic() == M::Syscall && cpu.reg(R::RAX)? == 0 {
            self.last_syscall = Some((cpu.ip, self.snap(cpu, Point::PendingRead)?));
        }
        Ok(())
    }
    pub(super) fn entered(&mut self, cpu: &mut Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if cpu.ip == self.main.0 {
            if self.frame.is_some() || i.mnemonic() != M::Call || cpu.reg(R::RSP)? % 16 != 8 {
                return err("original stream caller entry differs");
            }
            self.frame = Some(
                cpu.reg(R::RSP)?
                    .checked_sub(8)
                    .ok_or("stream caller RBP underflow")?,
            );
        }
        if i.mnemonic() == M::Ret && (self.main.0..self.main.1).contains(&i.ip()) {
            self.returned = true;
        }
        Ok(())
    }
    fn finish(mut self, error: Option<&str>) -> Result<Vec<Snapshot>, String> {
        if let Some(error) = error {
            // Only admit the unchanged decoder's precise, pre-transfer read
            // stop. A stale snapshot from another syscall cannot satisfy.
            let (pc, snap) = self
                .last_syscall
                .take()
                .ok_or("no current stream read syscall")?;
            let suffix = format!(" at {pc:#x} (Syscall)");
            if !error.ends_with(&suffix)
                || self.returned
                || self
                    .snapshots
                    .last()
                    .is_none_or(|s| s.point != Point::Request)
            {
                return err("stream observer did not stop at original pending request");
            }
            self.snapshots.push(snap);
        } else if !self.returned {
            return err("stream caller did not return");
        }
        Ok(self.snapshots)
    }
}

/// Preserve the existing threshold-model result and additionally retain
/// actual decoded cutpoints even when a prescribed read is missing.
pub fn scalar(
    bytes: &[u8],
    fuel: u64,
    policy: StreamPolicy<'_>,
    probes: &[(usize, Point)],
) -> Result<(Result<ElfStreamObservation, String>, Vec<Snapshot>), String> {
    if fuel > 5_000_000 {
        return err("stream instruction budget outside profile");
    }
    let watch = Watch::new(bytes, policy.max_reads, probes, false)?;
    scalar_inner(bytes, fuel, policy, watch)
}

/// Distinct bounded canonical scalar observer, for the compiler-owned
/// source-bound model route. No expansion of the fixed test entry.
#[doc(hidden)]
pub fn canonical_scalar(
    bytes: &[u8],
    fuel: u64,
    policy: StreamPolicy<'_>,
    probes: &[(usize, Point)],
) -> Result<(Result<ElfStreamObservation, String>, Vec<Snapshot>), String> {
    if fuel > 5_000_000
        || policy.max_reads > byte_stdio::MAX_STREAM_READS
        || policy.reads.len() as u64 > policy.max_reads + 2
        || !(policy.allow_mmap_at_most == 0 || policy.allow_mmap_at_most == policy.max_reads)
    {
        return err("canonical scalar stream policy outside original bound");
    }
    let watch = Watch::canonical_scalar(bytes, policy.max_reads, probes)?;
    scalar_inner(bytes, fuel, policy, watch)
}

fn scalar_inner(
    bytes: &[u8],
    fuel: u64,
    policy: StreamPolicy<'_>,
    mut watch: Watch,
) -> Result<(Result<ElfStreamObservation, String>, Vec<Snapshot>), String> {
    let result = model_observed(
        bytes,
        fuel,
        Some(Memory::new(policy.allow_mmap_at_most)?),
        None,
        Some(byte_stdio::StreamEnvironment::new(policy)?),
        None,
        None,
        Some(CallWatch::StreamOwner(&mut watch)),
    )
    .and_then(|(elf, _, stream, _, _)| {
        Ok(ElfStreamObservation {
            elf,
            reads: stream.ok_or("stream environment absent")?.reads,
        })
    });
    let snapshots = watch.finish(result.as_ref().err().map(String::as_str))?;
    Ok((result, snapshots))
}

/// Distinct bulk model: requested extent and actual count remain separate
/// caller slots. Existing environment applies only actual transferred bytes.
pub fn bulk(
    bytes: &[u8],
    fuel: u64,
    policy: BulkStreamPolicy<'_>,
    probes: &[(usize, Point)],
) -> Result<(Result<ElfBulkStreamObservation, String>, Vec<Snapshot>), String> {
    if fuel > 5_000_000 {
        return err("bulk instruction budget outside profile");
    }
    let watch = Watch::new(bytes, policy.max_bytes, probes, true)?;
    bulk_inner(bytes, fuel, policy, watch, None)
}

/// Canonical source plan may use nonfixture limits. Keep the existing fixed
/// entry unchanged; bound schedule count and memory before any decoding.
#[doc(hidden)]
pub fn canonical_bulk(
    bytes: &[u8],
    fuel: u64,
    policy: BulkStreamPolicy<'_>,
    probes: &[(usize, Point)],
) -> Result<(Result<ElfBulkStreamObservation, String>, Vec<Snapshot>), String> {
    let watch = canonical_bulk_watch(bytes, fuel, policy, probes)?;
    bulk_inner(bytes, fuel, policy, watch, None)
}

fn canonical_bulk_watch(
    bytes: &[u8],
    fuel: u64,
    policy: BulkStreamPolicy<'_>,
    probes: &[(usize, Point)],
) -> Result<Watch, String> {
    if fuel > 5_000_000
        || policy.max_bytes > bulk_stdio::MAX_BULK_BYTES
        || policy.reads.len() as u64 > policy.max_bytes + 2
        || !(policy.allow_mmap_at_most == 0 || policy.allow_mmap_at_most == policy.max_bytes)
    {
        return err("canonical bulk stream policy outside original bound");
    }
    Watch::canonical_bulk(bytes, policy.max_bytes, probes)
}

/// Independently recorded syscall history, even on a typed pre-transfer
/// stop. The caller still binds all actual code and exact source cutpoints.
pub struct CanonicalBulkTraceRun {
    pub result: Result<ElfBulkStreamObservation, String>,
    pub snapshots: Vec<Snapshot>,
    pub trace: BulkTrace,
}

/// This variant retains only committed transfers and the actual typed
/// missing/malformed scheduling boundary, never a synthesized result.
#[doc(hidden)]
pub fn canonical_bulk_with_trace(
    bytes: &[u8],
    fuel: u64,
    policy: BulkStreamPolicy<'_>,
    probes: &[(usize, Point)],
) -> Result<CanonicalBulkTraceRun, String> {
    let watch = canonical_bulk_watch(bytes, fuel, policy, probes)?;
    bulk_trace_inner(bytes, fuel, policy, watch)
}

/// Exact existing CLI Validate memory-policy pair: denied = 0, available =
/// one MiB. Remain in the original bounded owner envelope (every requested
/// destination and live mapping still matches the exact source bound).
/// This does not broaden the canonical source-bound entry.
#[doc(hidden)]
pub fn legacy_validate_bulk_with_trace(
    bytes: &[u8],
    fuel: u64,
    policy: BulkStreamPolicy<'_>,
    probes: &[(usize, Point)],
) -> Result<CanonicalBulkTraceRun, String> {
    if fuel > 5_000_000
        || policy.max_bytes > bulk_stdio::MAX_BULK_BYTES
        || policy.reads.len() as u64 > policy.max_bytes + 2
        || !matches!(policy.allow_mmap_at_most, 0 | 1_048_576)
    {
        return err("legacy bulk Validate policy outside exact envelope");
    }
    let watch = Watch::canonical_bulk(bytes, policy.max_bytes, probes)?;
    bulk_trace_inner(bytes, fuel, policy, watch)
}

fn bulk_trace_inner(
    bytes: &[u8],
    fuel: u64,
    policy: BulkStreamPolicy<'_>,
    watch: Watch,
) -> Result<CanonicalBulkTraceRun, String> {
    let progress = RefCell::new(BulkTrace::default());
    let (result, snapshots) = bulk_inner(bytes, fuel, policy, watch, Some(&progress))?;
    let trace = progress.into_inner();
    match &result {
        Ok(r) if trace.pending.is_none() && trace.reads == r.reads && trace.total == r.total => {}
        Err(_) if trace.pending.is_some() => {}
        _ => return err("canonical bulk actual syscall trace/completion differs"),
    }
    if snapshots
        .last()
        .is_none_or(|s| s.completed != trace.reads.len())
    {
        return err("canonical bulk actual syscall trace/cutpoint count differs");
    }
    Ok(CanonicalBulkTraceRun {
        result,
        snapshots,
        trace,
    })
}

fn bulk_inner(
    bytes: &[u8],
    fuel: u64,
    policy: BulkStreamPolicy<'_>,
    mut watch: Watch,
    progress: Option<&RefCell<BulkTrace>>,
) -> Result<(Result<ElfBulkStreamObservation, String>, Vec<Snapshot>), String> {
    let environment = match progress {
        Some(p) => bulk_stdio::Environment::observed(policy, p)?,
        None => bulk_stdio::Environment::new(policy)?,
    };
    let result = model_observed(
        bytes,
        fuel,
        Some(Memory::new(policy.allow_mmap_at_most)?),
        None,
        None,
        Some(environment),
        None,
        Some(CallWatch::StreamOwner(&mut watch)),
    )
    .and_then(|(elf, _, _, bulk, _)| {
        let bulk = bulk.ok_or("bulk environment absent")?;
        Ok(ElfBulkStreamObservation {
            elf,
            reads: bulk.reads,
            total: bulk.total,
        })
    });
    let snapshots = watch.finish(result.as_ref().err().map(String::as_str))?;
    Ok((result, snapshots))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn canonical_bulk_bound_preserves_old_fixed_entry_and_rejects_bad_policy() {
        let policy = BulkStreamPolicy {
            reads: &[],
            max_bytes: 3,
            allow_mmap_at_most: 3,
        };
        assert_eq!(
            bulk(&[], 0, policy, &[]).unwrap_err(),
            "original stream snapshot geometry exceeds fixed envelope"
        );
        assert!(canonical_bulk(&[], 0, policy, &[]).is_err());
        let invalid = BulkStreamPolicy {
            allow_mmap_at_most: 2,
            ..policy
        };
        assert_eq!(
            canonical_bulk(&[], 0, invalid, &[]).unwrap_err(),
            "canonical bulk stream policy outside original bound"
        );
        let invalid = BulkStreamPolicy {
            max_bytes: 4097,
            ..policy
        };
        assert_eq!(
            canonical_bulk(&[], 0, invalid, &[]).unwrap_err(),
            "canonical bulk stream policy outside original bound"
        );
    }

    #[test]
    fn legacy_validate_bulk_policy_is_exact_pair_not_weakened_canonical_envelope() {
        let policy = BulkStreamPolicy {
            reads: &[],
            max_bytes: 3,
            allow_mmap_at_most: 1_048_576,
        };
        assert_eq!(
            canonical_bulk_with_trace(&[], 0, policy, &[])
                .err()
                .unwrap(),
            "canonical bulk stream policy outside original bound"
        );
        let error = legacy_validate_bulk_with_trace(&[], 0, policy, &[])
            .err()
            .unwrap();
        assert_ne!(error, "legacy bulk Validate policy outside exact envelope");
        let denied = BulkStreamPolicy {
            allow_mmap_at_most: 0,
            ..policy
        };
        assert_ne!(
            legacy_validate_bulk_with_trace(&[], 0, denied, &[])
                .err()
                .unwrap(),
            "legacy bulk Validate policy outside exact envelope"
        );
        for bad in [3, 4096, 1_048_577] {
            let invalid = BulkStreamPolicy {
                allow_mmap_at_most: bad,
                ..policy
            };
            assert_eq!(
                legacy_validate_bulk_with_trace(&[], 0, invalid, &[])
                    .err()
                    .unwrap(),
                "legacy bulk Validate policy outside exact envelope"
            );
        }
    }

    #[test]
    fn canonical_scalar_bound_is_distinct_from_old_fixed_observer() {
        let old = StreamPolicy {
            reads: &[],
            max_reads: 2,
            allow_mmap_at_most: 2,
        };
        assert_eq!(
            scalar(&[], 0, old, &[]).unwrap_err(),
            "original stream snapshot geometry exceeds fixed envelope"
        );
        // A nonfixture canonical bound reaches the independent ELF check;
        // it does not admit a malformed image or broaden the old entry.
        assert!(canonical_scalar(&[], 0, old, &[]).is_err());
        let outside = StreamPolicy {
            max_reads: 65,
            ..old
        };
        assert_eq!(
            canonical_scalar(&[], 0, outside, &[]).unwrap_err(),
            "canonical scalar stream policy outside original bound"
        );
    }
}

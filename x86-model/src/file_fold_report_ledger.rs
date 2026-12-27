//! Private report-specific frame/phase ledger prepared for an opt-in
//! FileFold report decoder. Boundary events are checked by the opt-in
//! CPU observer; separate tests exercise the ledger in isolation.
use super::{FileFoldFrame, ReportWriteObservation, ReportWriteReply, StreamFixtureScalar, err};
const REPORT_BYTES: usize = 24;
const MAX_SLOT: usize = 4248;
const WRITE_FAILURE: u8 = 136;
const NEGATIVE_ONE: u64 = u64::MAX;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FileFoldReportFrame {
    pub fold: FileFoldFrame,
    pub formatter_site: u32,
    pub write_site: u32,
}
impl FileFoldReportFrame {
    pub(super) fn validate(&self, n: usize, caller_bytes: u64) -> Result<(usize, usize), String> {
        let w = self.fold.state_types.len();
        if n > 4096
            || !(1..=8).contains(&w)
            || self.fold.read_site.is_some() != (n > 0)
            || self.fold.step_site.is_some() != (n > 0)
            || self.fold.frame_size > 8192
            || !self.fold.frame_size.is_multiple_of(16)
            || !self.fold.slot_offset.is_multiple_of(8)
        {
            return err("invalid file-fold report descriptor");
        }
        let offset = n.next_multiple_of(8) + 2 * w * 8;
        let size = offset + REPORT_BYTES;
        if size > MAX_SLOT || self.fold.slot_offset as usize + size > self.fold.frame_size as usize
        {
            return err("file-fold report scratch outside frame");
        }
        let mut sites = vec![
            self.fold.init_site,
            self.fold.finish_site,
            self.formatter_site,
            self.write_site,
        ];
        sites.extend(self.fold.read_site);
        sites.extend(self.fold.step_site);
        sites.sort_unstable();
        if sites
            .windows(2)
            .any(|p| u64::from(p[0]) + 5 > u64::from(p[1]))
            || sites.iter().any(|&s| u64::from(s) + 5 > caller_bytes)
        {
            return err("file-fold report call sites overlap or escape caller");
        }
        Ok((offset, size))
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Phase {
    BeforeFoldSuccess,
    ReadyToFormat,
    Formatting,
    ReadyToWrite,
    CallingWriter,
    Complete,
    WriteFailed,
}
#[derive(Debug)]
pub(super) struct Ledger {
    phase: Phase,
    types: Vec<StreamFixtureScalar>,
    state: Vec<u64>,
    source_status: Option<u8>,
    slot: u64,
    fresh: [bool; REPORT_BYTES],
    fields: [u8; REPORT_BYTES],
    inspected: [bool; REPORT_BYTES],
    words: Option<[u64; 3]>,
    writes: Vec<ReportWriteObservation>,
    pending: Option<u8>,
    response: Option<ReportWriteReply>,
}

impl Ledger {
    pub(super) fn new(types: Vec<StreamFixtureScalar>, slot: u64) -> Result<Self, String> {
        if !(1..=8).contains(&types.len())
            || slot == 0
            || !slot.is_multiple_of(8)
            || slot.checked_add(REPORT_BYTES as u64).is_none()
        {
            return err("invalid file-fold report slot");
        }
        Ok(Self {
            phase: Phase::BeforeFoldSuccess,
            types,
            state: vec![],
            source_status: None,
            slot,
            fresh: [false; REPORT_BYTES],
            fields: [0; REPORT_BYTES],
            inspected: [false; REPORT_BYTES],
            words: None,
            writes: vec![],
            pending: None,
            response: None,
        })
    }
    /// Only call this hook after the actual earlier FileFold Watch observed
    /// successful EOF/close, complete cleanup, all chunks and scalar finish.
    /// Final state and status must come from that watcher, not a descriptor.
    pub(super) fn completed_fold(&mut self, state: &[u64], status: u8) -> Result<(), String> {
        if self.phase != Phase::BeforeFoldSuccess
            || status > 127
            || state.len() != self.types.len()
            || !self
                .types
                .iter()
                .zip(state)
                .all(|(&ty, &word)| ty.canonical(word))
        {
            return err("invalid completed fold at report boundary");
        }
        self.state = state.to_owned();
        self.source_status = Some(status);
        self.phase = Phase::ReadyToFormat;
        Ok(())
    }
    /// Actual direct CALL args: hidden report slot followed by the exact
    /// declaration-order state words (including SysV stack words).
    pub(super) fn formatter_enter(
        &mut self,
        site: &FileFoldReportFrame,
        relative_call: u32,
        args: &[u64],
    ) -> Result<(), String> {
        if self.phase != Phase::ReadyToFormat
            || relative_call != site.formatter_site
            || args.first() != Some(&self.slot)
            || args.get(1..) != Some(self.state.as_slice())
            || self.fresh.iter().any(|&b| b)
        {
            return err("formatter call site, slot or exact state differs");
        }
        self.phase = Phase::Formatting;
        Ok(())
    }
    /// Actual decoded memory stores/loads in the isolated report region.
    /// This deliberately rejects duplicate same-value stores and any
    /// pre-format write or formatter self-read of result storage.
    pub(super) fn access(
        &mut self,
        main: bool,
        address: u64,
        value: &[u8],
        write: bool,
    ) -> Result<(), String> {
        let offset = address
            .checked_sub(self.slot)
            .ok_or("report slot access before start")? as usize;
        let end = offset
            .checked_add(value.len())
            .filter(|&v| v <= REPORT_BYTES)
            .ok_or("report slot access outside extent")?;
        if !matches!(value.len(), 1 | 2 | 4 | 8) {
            return err("report slot access width");
        }
        let range = offset..end;
        match (self.phase, write, main) {
            (Phase::Formatting, true, false) if self.fresh[range.clone()].iter().all(|v| !*v) => {
                self.fields[range.clone()].copy_from_slice(value);
                self.fresh[range].fill(true);
                Ok(())
            }
            (Phase::ReadyToWrite | Phase::Complete, false, true)
                if self.fresh[range.clone()].iter().all(|v| *v)
                    && self.fields[range.clone()] == *value =>
            {
                self.inspected[range].fill(true);
                Ok(())
            }
            _ => err("file-fold report slot access outside verified phase"),
        }
    }
    pub(super) fn formatter_return(&mut self, sentinel: u64) -> Result<(), String> {
        if self.phase != Phase::Formatting || sentinel != 0 || !self.fresh.iter().all(|&b| b) {
            return err("formatter failed to return all fresh result words");
        }
        let words = std::array::from_fn(|i| {
            u64::from_le_bytes(self.fields[i * 8..i * 8 + 8].try_into().unwrap())
        });
        if words[2] > 16 {
            return err("formatter returned extent above 16");
        }
        self.words = Some(words);
        self.phase = if words[2] == 0 {
            Phase::Complete
        } else {
            Phase::ReadyToWrite
        };
        Ok(())
    }
    pub(super) fn can_load_final_state(&self) -> bool {
        self.phase == Phase::ReadyToFormat
    }
    pub(super) fn words(&self) -> Option<[u64; 3]> {
        self.words
    }
    pub(super) fn writes(&self) -> &[ReportWriteObservation] {
        &self.writes
    }
    pub(super) fn validate_syscall(&self, fd: u64, requested: u64, byte: u8) -> Result<(), String> {
        if self.phase != Phase::CallingWriter
            || fd != 1
            || requested != 1
            || self.pending != Some(byte)
            || self.response.is_some()
        {
            return err("unexpected file-fold report stdout syscall");
        }
        Ok(())
    }
    /// Exactly one actual byte writer call per active byte. The syscall
    /// itself must observe the same byte before the runtime can return.
    pub(super) fn write_enter(
        &mut self,
        site: &FileFoldReportFrame,
        relative_call: u32,
        arg: u64,
    ) -> Result<(), String> {
        let words = self.words.ok_or("write without formatter return")?;
        let i = self.writes.len();
        if self.phase != Phase::ReadyToWrite
            || relative_call != site.write_site
            || i >= words[2] as usize
            || arg != u64::from(self.fields[i])
            || self.pending.is_some()
            || self.response.is_some()
            || !self.inspected[16..24].iter().all(|b| *b)
            || !self.inspected[i]
        {
            return err("write called before exact report byte/extent inspection or after stop");
        }
        self.pending = Some(arg as u8);
        self.phase = Phase::CallingWriter;
        Ok(())
    }
    /// Future CPU adapter delegates the actual checked SYS_write to the
    /// existing ReportWrites environment; this hook records only its
    /// completed one-byte response and checks against the pending argument.
    pub(super) fn syscall_completed(
        &mut self,
        fd: u64,
        requested: u64,
        byte: u8,
        reply: ReportWriteReply,
    ) -> Result<(), String> {
        if self.phase != Phase::CallingWriter
            || fd != 1
            || requested != 1
            || self.pending != Some(byte)
            || self.response.is_some()
        {
            return err("unexpected file-fold report stdout syscall");
        }
        self.response = Some(reply);
        Ok(())
    }
    pub(super) fn write_return(&mut self, ret: u64) -> Result<(), String> {
        if self.phase != Phase::CallingWriter {
            return err("report writer return outside actual call");
        }
        let byte = self.pending.take().ok_or("report writer lacks argument")?;
        let reply = self
            .response
            .take()
            .ok_or("report writer lacks completed syscall")?;
        let expected = if reply == ReportWriteReply::Success {
            0
        } else {
            NEGATIVE_ONE
        };
        if ret != expected {
            return err("report writer ABI result differs");
        }
        self.writes.push(ReportWriteObservation { byte, reply });
        self.phase = match reply {
            ReportWriteReply::Success
                if self.writes.len() == self.words.ok_or("report words absent")?[2] as usize =>
            {
                Phase::Complete
            }
            ReportWriteReply::Success => Phase::ReadyToWrite,
            ReportWriteReply::ZeroProgress | ReportWriteReply::Error => Phase::WriteFailed,
        };
        Ok(())
    }
    pub(super) fn finish(&self, exit: u64, transport: Option<u8>) -> Result<(), String> {
        let expected = match transport {
            Some(code @ 130..=135)
                if self.phase == Phase::BeforeFoldSuccess
                    && self.source_status.is_none()
                    && self.words.is_none()
                    && self.writes.is_empty()
                    && self.fresh.iter().all(|&b| !b) =>
            {
                code
            }
            None if self.phase == Phase::Complete && self.inspected[16..24].iter().all(|v| *v) => {
                self.source_status
                    .ok_or("successful report missing source status")?
            }
            None if self.phase == Phase::WriteFailed
                && self.inspected[16..24].iter().all(|v| *v) =>
            {
                WRITE_FAILURE
            }
            _ => return err("incomplete or unexpected file-fold report exit"),
        };
        if self.pending.is_some() || self.response.is_some() || exit != u64::from(expected) {
            return err("file-fold report exit differs");
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn descriptor(n: usize) -> FileFoldReportFrame {
        FileFoldReportFrame {
            fold: FileFoldFrame {
                frame_size: 8192,
                slot_offset: 0,
                state_types: vec![StreamFixtureScalar::U64; 8],
                read_site: (n > 0).then_some(0),
                init_site: 10,
                step_site: (n > 0).then_some(20),
                finish_site: 30,
            },
            formatter_site: 40,
            write_site: 50,
        }
    }
    #[test]
    fn exact_report_frame_geometry_and_call_sites_distinct() {
        let d = descriptor(4096);
        assert_eq!(d.validate(4096, 100).unwrap(), (4224, 4248));
        let z = descriptor(0);
        assert_eq!(z.validate(0, 100).unwrap(), (128, 152));
        let mut bad = d.clone();
        bad.write_site = 42;
        assert!(bad.validate(4096, 100).is_err());
        let mut bad = d.clone();
        bad.fold.slot_offset = 8192 - 4224;
        assert!(bad.validate(4096, 100).is_err());
        assert!(d.validate(4097, 100).is_err());
    }
    fn formatted(used: u64) -> (FileFoldReportFrame, Ledger) {
        let d = descriptor(17);
        let mut l = Ledger::new(d.fold.state_types.clone(), 0x8000).unwrap();
        let state = [1; 8];
        l.completed_fold(&state, 42).unwrap();
        let mut args = vec![l.slot];
        args.extend(state);
        l.formatter_enter(&d, d.formatter_site, &args).unwrap();
        let words = [
            u64::from_le_bytes(*b"abcdefgh"),
            u64::from_le_bytes(*b"ijklmnop"),
            used,
        ];
        for (i, w) in words.iter().enumerate() {
            l.access(false, l.slot + 8 * i as u64, &w.to_le_bytes(), true)
                .unwrap();
        }
        l.formatter_return(0).unwrap();
        for (i, w) in words.iter().enumerate() {
            l.access(true, l.slot + 8 * i as u64, &w.to_le_bytes(), false)
                .unwrap();
        }
        (d, l)
    }
    #[test]
    fn active_output_full_partial_zero_error_and_empty_preserve_status() {
        let (d, mut empty) = formatted(0);
        empty.finish(42, None).unwrap();
        assert!(empty.write_enter(&d, d.write_site, 97).is_err());
        for fail in [ReportWriteReply::ZeroProgress, ReportWriteReply::Error] {
            for accepted in 0..=16 {
                let (d, mut l) = formatted(16);
                for i in 0..accepted {
                    let byte = b"abcdefghijklmnop"[i];
                    l.write_enter(&d, d.write_site, u64::from(byte)).unwrap();
                    l.syscall_completed(1, 1, byte, ReportWriteReply::Success)
                        .unwrap();
                    l.write_return(0).unwrap();
                }
                if accepted == 16 {
                    l.finish(42, None).unwrap();
                } else {
                    let byte = b"abcdefghijklmnop"[accepted];
                    l.write_enter(&d, d.write_site, u64::from(byte)).unwrap();
                    l.syscall_completed(1, 1, byte, fail).unwrap();
                    l.write_return(NEGATIVE_ONE).unwrap();
                    l.finish(136, None).unwrap();
                    assert!(l.write_enter(&d, d.write_site, u64::from(byte)).is_err());
                }
                assert_eq!(l.source_status, Some(42));
                assert_eq!(
                    l.writes
                        .iter()
                        .filter(|w| w.reply == ReportWriteReply::Success)
                        .count(),
                    accepted
                );
            }
        }
        let d = descriptor(17);
        let l = Ledger::new(d.fold.state_types.clone(), 0x8000).unwrap();
        for transport in 130..=135 {
            l.finish(u64::from(transport), Some(transport)).unwrap();
        }
        assert!(l.finish(42, None).is_err());
    }
    #[test]
    fn wrong_state_duplicate_store_partial_result_and_wrong_syscall_reject() {
        let d = descriptor(17);
        let mut l = Ledger::new(d.fold.state_types.clone(), 0x8000).unwrap();
        assert!(l.access(false, l.slot, &[1; 8], true).is_err());
        l.completed_fold(&[1; 8], 42).unwrap();
        let mut args = vec![l.slot];
        args.extend([0; 8]);
        assert!(l.formatter_enter(&d, d.formatter_site, &args).is_err());
        args[1..].fill(1);
        l.formatter_enter(&d, d.formatter_site, &args).unwrap();
        l.access(false, l.slot, &[1; 8], true).unwrap();
        assert!(l.access(false, l.slot, &[1; 8], true).is_err());
        assert!(l.formatter_return(0).is_err());
        let (d, mut l) = formatted(2);
        assert!(l.write_enter(&d, d.write_site, 98).is_err());
        l.write_enter(&d, d.write_site, 97).unwrap();
        assert!(
            l.syscall_completed(2, 1, 97, ReportWriteReply::Success)
                .is_err()
        );
        assert!(
            l.syscall_completed(1, 2, 97, ReportWriteReply::Success)
                .is_err()
        );
        l.syscall_completed(1, 1, 97, ReportWriteReply::Success)
            .unwrap();
        assert!(l.write_return(NEGATIVE_ONE).is_err());
    }
}

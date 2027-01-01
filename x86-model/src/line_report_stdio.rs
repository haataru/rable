//! Separate modeled line report observation. Only existing one-byte standard
//! read/write semantics and the fixed six-word scalar transport are observed.
use super::{
    CallWatch, Cpu, ElfStreamObservation, Instruction, M, R, ReportWriteObservation,
    ReportWriteReply, Stdin, byte_memory, byte_stdio, err, line_stdio::terminal_kind,
    model_observed, pure_byte_helper_entry,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReportHelperCallObservation {
    pub lo: u64,
    pub hi: u64,
    pub used: u64,
    pub kind: u64,
    pub selector: u64,
    pub inspect: u64,
    pub status: u64,
    pub value: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReportWriteCompletion {
    Complete,
    ZeroProgress,
    WriteError,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfPureLineReportObservation {
    pub stream: ElfStreamObservation,
    pub calls: [ReportHelperCallObservation; 8],
    pub helper_entry: u64,
    pub writes: Vec<ReportWriteObservation>,
    pub completion: ReportWriteCompletion,
    /// Original pure status, not the process exit status on output failure.
    pub source_status: u8,
    pub unused_reads: usize,
    pub unused_writes: usize,
}

impl ElfPureLineReportObservation {
    pub fn accepted_bytes(&self) -> Vec<u8> {
        self.writes
            .iter()
            .filter(|w| w.reply == ReportWriteReply::Success)
            .map(|w| w.byte)
            .collect()
    }
}

/// Prefix at an *unanswered* syscall, not a process exit or a delivered byte.
/// Constructed by this decoder only when the actual response lookup failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LineReportMissing {
    Read {
        ip: u64,
        reads: Vec<Stdin>,
    },
    Write {
        ip: u64,
        reads: Vec<Stdin>,
        helper_entry: u64,
        calls: Box<[ReportHelperCallObservation; 8]>,
        writes: Vec<ReportWriteObservation>,
        attempted: u8,
    },
}

struct Pending {
    words: [u64; 6],
    return_ip: u64,
    entry_sp: u64,
}

pub(super) struct ReportCallWatch {
    pub(super) entry: u64,
    pending: Option<Pending>,
    calls: Vec<ReportHelperCallObservation>,
    read_count: Option<usize>,
    // Set only by the missing-response observer. No public terminal model
    // is reclassified; the captured request is not evidence until the
    // architectural step reaches the real response lookup.
    limits: Option<(usize, usize)>,
    request: Option<LineReportMissing>,
}

impl ReportCallWatch {
    fn new(entry: u64) -> Self {
        Self {
            entry,
            pending: None,
            calls: Vec::new(),
            read_count: None,
            limits: None,
            request: None,
        }
    }

    /// Report bytes are derived only from the actual successful selector
    /// responses. There is no externally supplied output target.
    fn report(&self) -> Result<([u8; 16], usize, u8), String> {
        let [_, lo, _, hi, _, used, _, status] = self.calls.as_slice() else {
            return err("report output before all field calls returned");
        };
        let used = usize::try_from(used.value)
            .ok()
            .filter(|n| *n <= 16)
            .ok_or("report extent outside bounded profile")?;
        let status = u8::try_from(status.value).map_err(|_| "report status outside u8")?;
        let mut bytes = [0; 16];
        bytes[..8].copy_from_slice(&lo.value.to_le_bytes());
        bytes[8..].copy_from_slice(&hi.value.to_le_bytes());
        Ok((bytes, used, status))
    }

    pub(super) fn before(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        if i.mnemonic() != M::Syscall {
            return Ok(());
        }
        match cpu.reg(R::RAX)? {
            0 => {
                let reads = &cpu
                    .stream
                    .as_ref()
                    .ok_or("missing report stream environment")?
                    .reads;
                if self.read_count.is_some() || terminal_kind(reads).is_some() {
                    return err("report read after completed line");
                }
                if self
                    .limits
                    .is_some_and(|(available, _)| available == reads.len())
                {
                    if self.pending.is_some()
                        || !self.calls.is_empty()
                        || !cpu
                            .stream
                            .as_ref()
                            .and_then(|s| s.report.as_ref())
                            .is_some_and(|r| r.events.is_empty())
                    {
                        return err("missing line read after report activity");
                    }
                    self.request = Some(LineReportMissing::Read {
                        ip: i.ip(),
                        reads: reads.clone(),
                    });
                }
                return Ok(());
            }
            1 => (),
            _ => return Ok(()),
        }
        // Gate before consuming any abstract stdout reply. The ordinary
        // syscall step independently checks descriptor, length and scratch.
        let (bytes, used, _) = self.report()?;
        let writes = &cpu
            .stream
            .as_ref()
            .and_then(|s| s.report.as_ref())
            .ok_or("missing report write environment")?
            .events;
        if self.pending.is_some()
            || writes
                .last()
                .is_some_and(|w| w.reply != ReportWriteReply::Success)
        {
            return err("report write after unsuccessful response or during helper");
        }
        if writes.len() >= used {
            return err("report write after active prefix completion");
        }
        let scratch = cpu
            .reg(R::RSP)?
            .checked_sub(1)
            .ok_or("missing report scratch")?;
        if cpu.stack.get(&scratch).copied() != Some(bytes[writes.len()]) {
            return err("report write byte differs from returned active prefix");
        }
        if self
            .limits
            .is_some_and(|(_, available)| available == writes.len())
        {
            self.request = Some(LineReportMissing::Write {
                ip: i.ip(),
                reads: cpu
                    .stream
                    .as_ref()
                    .ok_or("missing line reads")?
                    .reads
                    .clone(),
                helper_entry: self.entry,
                calls: Box::new(
                    self.calls
                        .as_slice()
                        .try_into()
                        .map_err(|_| "missing original field calls")?,
                ),
                writes: writes.clone(),
                attempted: *cpu
                    .stack
                    .get(&scratch)
                    .ok_or("missing attempted report byte")?,
            });
        }
        Ok(())
    }

    pub(super) fn entered(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let reads = &cpu
            .stream
            .as_ref()
            .ok_or("missing report stream environment")?
            .reads;
        if self.read_count.is_some_and(|n| reads.len() != n) {
            return err("report helper read trace changed");
        }
        if let Some(pending) = &self.pending
            && cpu.ip == pending.return_ip
        {
            if i.mnemonic() != M::Ret || cpu.reg(R::RSP)? != pending.entry_sp + 8 {
                return err("report helper did not return to its direct caller");
            }
            let [lo, hi, used, kind, selector, inspect] = pending.words;
            let status = cpu.reg(R::RAX)?;
            let value = cpu.reg(R::RDX)?;
            if status != 0 || (inspect == 1 && value != 1) {
                return err("report helper did not return successful domain inspection/result");
            }
            if inspect == 0 && ((selector == 2 && value > 16) || (selector == 3 && value > 255)) {
                return err("report helper returned unrepresentable extent/status");
            }
            self.calls.push(ReportHelperCallObservation {
                lo,
                hi,
                used,
                kind,
                selector,
                inspect,
                status,
                value,
            });
            self.pending = None;
        }
        if cpu.ip != self.entry {
            return Ok(());
        }
        if i.mnemonic() != M::Call || self.pending.is_some() || self.calls.len() >= 8 {
            return err("report helper requires exactly eight separate completed calls");
        }
        let expected_kind =
            terminal_kind(reads).ok_or("report helper called before complete bounded line")?;
        let words = [
            cpu.reg(R::RDI)?,
            cpu.reg(R::RSI)?,
            cpu.reg(R::RDX)?,
            cpu.reg(R::RCX)?,
            cpu.reg(R::R8)?,
            cpu.reg(R::R9)?,
        ];
        let [lo, hi, used, kind, selector, inspect] = words;
        if kind != expected_kind || used != (reads.len() - 1) as u64 {
            return err("report helper physical length or category differs from completed replies");
        }
        if selector != (self.calls.len() / 2) as u64 || inspect != (1 - self.calls.len() % 2) as u64
        {
            return err("report helper fields must inspect then evaluate in selector order");
        }
        if let Some(first) = self.calls.first()
            && [lo, hi, used, kind] != [first.lo, first.hi, first.used, first.kind]
        {
            return err("report helper tuple differs between fields");
        }
        self.read_count = Some(reads.len());
        self.pending = Some(Pending {
            words,
            return_ip: i.next_ip(),
            entry_sp: cpu.reg(R::RSP)?,
        });
        Ok(())
    }

    fn finish(
        &self,
        stream: &byte_stdio::StreamEnvironment<'_>,
    ) -> Result<(ReportWriteCompletion, u8), String> {
        if self.pending.is_some() || self.read_count != Some(stream.reads.len()) {
            return err("report helper observation did not finish");
        }
        let (bytes, used, source_status) = self.report()?;
        let writes = &stream
            .report
            .as_ref()
            .ok_or("missing report write observation")?
            .events;
        if writes.len() > used
            || !writes
                .iter()
                .zip(bytes)
                .all(|(event, byte)| event.byte == byte)
        {
            return err("report trace differs from returned active prefix");
        }
        let mut completion = ReportWriteCompletion::Complete;
        for (index, event) in writes.iter().enumerate() {
            match event.reply {
                ReportWriteReply::Success => (),
                ReportWriteReply::ZeroProgress | ReportWriteReply::Error => {
                    if index + 1 != writes.len() {
                        return err("report trace continued after failed write");
                    }
                    completion = match event.reply {
                        ReportWriteReply::ZeroProgress => ReportWriteCompletion::ZeroProgress,
                        _ => ReportWriteCompletion::WriteError,
                    };
                }
            }
        }
        if completion == ReportWriteCompletion::Complete && writes.len() != used {
            return err("report exited before active prefix completed");
        }
        Ok((completion, source_status))
    }
}

/// Observe an incomplete, finite schedule only. A matching error message is
/// insufficient: the real one-byte syscall must reach its response ledger
/// after descriptor/length/address checks and the source-phase watch. Eof,
/// zero progress, errors and budget exhaustion are not missing replies.
pub fn model_missing_line_report_reply(
    bytes: &[u8],
    fuel: u64,
    reads: &[Stdin],
    replies: &[ReportWriteReply],
) -> Result<LineReportMissing, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("pure line report model budget exceeded (inconclusive)");
    }
    let progress = byte_stdio::ScheduleProgress::default();
    let mut watch = ReportCallWatch::new(pure_byte_helper_entry(bytes)?);
    watch.limits = Some((reads.len(), replies.len()));
    let result = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(0)?),
        None,
        Some(byte_stdio::StreamEnvironment::new_line_report_observed(
            reads, replies, &progress,
        )?),
        None,
        None,
        Some(CallWatch::Report(&mut watch)),
    );
    let Err(why) = result else {
        return err("line report terminated without a missing response");
    };
    watch.finish_missing(&progress, why)
}

impl ReportCallWatch {
    fn finish_missing(
        &mut self,
        progress: &byte_stdio::ScheduleProgress,
        why: String,
    ) -> Result<LineReportMissing, String> {
        use byte_stdio::ScheduleEnd;
        let Some(request) = self.request.take() else {
            return Err(why);
        };
        let (end, read_count, write_count, ip, prefix) = match &request {
            LineReportMissing::Read { ip, reads } => {
                (ScheduleEnd::Read, reads.len(), 0, *ip, "stream read")
            }
            LineReportMissing::Write {
                ip, reads, writes, ..
            } => (
                ScheduleEnd::Write,
                reads.len(),
                writes.len(),
                *ip,
                "report write",
            ),
        };
        if progress.exhaustion() != Some((end, read_count, write_count))
            || why != format!("{prefix} schedule exhausted (inconclusive) at {ip:#x} (Syscall)")
        {
            return Err(why);
        }
        Ok(request)
    }
}

/// Concrete observation of a compiler-produced bounded report fixture with
/// abstract completed standard input and one-byte output responses. No host
/// execution or admission; callers still compare the fixed actual input words,
/// field values, trace and full decoded exit with independent source semantics.
pub fn model_linux_pure_line_report_elf(
    bytes: &[u8],
    fuel: u64,
    reads: &[Stdin],
    replies: &[ReportWriteReply],
) -> Result<ElfPureLineReportObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("pure line report model budget exceeded (inconclusive)");
    }
    let helper_entry = pure_byte_helper_entry(bytes)?;
    let mut watch = ReportCallWatch::new(helper_entry);
    let (elf, _, stream, _, _) = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(0)?),
        None,
        Some(byte_stdio::StreamEnvironment::new_report(reads, replies)?),
        None,
        None,
        Some(CallWatch::Report(&mut watch)),
    )?;
    let stream = stream.ok_or("missing report stream observation")?;
    let (completion, source_status) = watch.finish(&stream)?;
    let writes = stream.report.ok_or("missing report writes")?.events;
    let unused_writes = replies.len() - writes.len();
    let unused_reads = reads.len() - stream.reads.len();
    let calls = watch
        .calls
        .try_into()
        .map_err(|_| "report helper did not return eight times".to_string())?;
    Ok(ElfPureLineReportObservation {
        stream: ElfStreamObservation {
            elf,
            reads: stream.reads,
        },
        calls,
        helper_entry,
        writes,
        completion,
        source_status,
        unused_reads,
        unused_writes,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Decoder, DecoderOptions, Flags, Image, Reg, STACK_TOP};
    use std::collections::BTreeMap;

    const ENTRY: u64 = 0x200;
    const CALLER: u64 = 0x100;
    const REPORT: [u8; 16] = *b"0123456789abcde\n";

    // Private model-state fixture: no ELF is emitted or executed. Actual
    // decoded call/ret/syscall steps validate the observation hooks. Helper
    // return words are supplied separately, not claimed as compiler output.
    fn fixture_cpu<'a>(reads: &'a [Stdin], replies: &'a [ReportWriteReply]) -> Cpu<'a> {
        let mut cpu = Cpu {
            image: Image {
                entry: CALLER,
                byte_profile: true,
                code: Vec::new(),
                readonly: Vec::new(),
            },
            r: [Reg::default(); 16],
            stack: BTreeMap::new(),
            file_fold_window: None,
            mini_stack: None,
            fixture_result: None,
            repeated_state_slot: None,
            resource_frames: Vec::new(),
            memory: Some(byte_memory::Memory::new(0).unwrap()),
            stdio: None,
            stream: Some(byte_stdio::StreamEnvironment::new_report(reads, replies).unwrap()),
            bulk: None,
            file: None,
            xmm: [None; 16],
            flags: Flags::default(),
            ip: CALLER,
        };
        cpu.setreg(R::RSP, STACK_TOP).unwrap();
        cpu
    }

    fn instruction(bytes: &[u8], ip: u64) -> Instruction {
        Decoder::with_ip(64, bytes, ip, DecoderOptions::NONE).decode()
    }

    fn step(cpu: &mut Cpu<'_>, watch: &mut ReportCallWatch, i: Instruction) -> Result<(), String> {
        watch.before(cpu, &i)?;
        assert_eq!(cpu.step(&i)?, None);
        watch.entered(cpu, &i)
    }

    fn io(
        cpu: &mut Cpu<'_>,
        watch: &mut ReportCallWatch,
        number: u64,
        byte: u8,
    ) -> Result<u64, String> {
        let scratch = cpu.reg(R::RSP)? - 1;
        for (reg, value) in [
            (R::RAX, number),
            (R::RDI, number),
            (R::RSI, scratch),
            (R::RDX, 1),
        ] {
            cpu.setreg(reg, value)?;
        }
        cpu.setmem(scratch, 1, u64::from(byte))?;
        step(cpu, watch, instruction(&[0x0f, 0x05], CALLER))?;
        cpu.reg(R::RAX)
    }

    fn enter(
        cpu: &mut Cpu<'_>,
        watch: &mut ReportCallWatch,
        words: [u64; 6],
    ) -> Result<(), String> {
        for (register, value) in [R::RDI, R::RSI, R::RDX, R::RCX, R::R8, R::R9]
            .into_iter()
            .zip(words)
        {
            cpu.setreg(register, value)?;
        }
        // Fixed relative CALL from 0x100 to 0x200, then observed RET.
        step(cpu, watch, instruction(&[0xe8, 0xfb, 0, 0, 0], CALLER))
    }

    fn return_words(
        cpu: &mut Cpu<'_>,
        watch: &mut ReportCallWatch,
        status: u64,
        value: u64,
    ) -> Result<(), String> {
        cpu.setreg(R::RAX, status)?;
        cpu.setreg(R::RDX, value)?;
        step(cpu, watch, instruction(&[0xc3], ENTRY))
    }

    fn fields(
        cpu: &mut Cpu<'_>,
        watch: &mut ReportCallWatch,
        input: [u64; 4],
        used: u64,
        status: u64,
    ) {
        let expected = [
            u64::from_le_bytes(REPORT[..8].try_into().unwrap()),
            u64::from_le_bytes(REPORT[8..].try_into().unwrap()),
            used,
            status,
        ];
        for (selector, value) in expected.into_iter().enumerate() {
            for (inspect, returned) in [(1, 1), (0, value)] {
                enter(
                    cpu,
                    watch,
                    [
                        input[0],
                        input[1],
                        input[2],
                        input[3],
                        selector as u64,
                        inspect,
                    ],
                )
                .unwrap();
                return_words(cpu, watch, 0, returned).unwrap();
            }
        }
    }

    fn stream<'a, 'b>(cpu: &'b Cpu<'a>) -> &'b byte_stdio::StreamEnvironment<'a> {
        cpu.stream.as_ref().unwrap()
    }
    fn writes(cpu: &Cpu<'_>) -> Vec<ReportWriteObservation> {
        stream(cpu).report.as_ref().unwrap().events.clone()
    }

    #[test]
    fn missing_line_report_needs_actual_lookup_not_error_text_or_pre_step_request() {
        let progress = byte_stdio::ScheduleProgress::default();
        let mut cpu = fixture_cpu(&[], &[]);
        cpu.stream = Some(
            byte_stdio::StreamEnvironment::new_line_report_observed(&[], &[], &progress).unwrap(),
        );
        let mut watch = ReportCallWatch::new(ENTRY);
        watch.limits = Some((0, 0));
        let op = instruction(&[0x0f, 0x05], CALLER);
        let scratch = cpu.reg(R::RSP).unwrap() - 1;
        for (reg, value) in [(R::RAX, 0), (R::RDI, 2), (R::RSI, scratch), (R::RDX, 1)] {
            cpu.setreg(reg, value).unwrap();
        }
        cpu.setmem(scratch, 1, 0).unwrap();
        let diagnostic =
            format!("stream read schedule exhausted (inconclusive) at {CALLER:#x} (Syscall)");
        // The pre-step hook can see a request, but the wrong descriptor
        // rejects it before response lookup. Even exact text cannot promote it.
        watch.before(&cpu, &op).unwrap();
        assert!(cpu.step(&op).is_err());
        assert_eq!(progress.exhaustion(), None);
        assert!(watch.finish_missing(&progress, diagnostic.clone()).is_err());
        cpu.setreg(R::RDI, 0).unwrap();
        watch.before(&cpu, &op).unwrap();
        let why = cpu.step(&op).unwrap_err();
        assert_eq!(format!("{why} at {CALLER:#x} (Syscall)"), diagnostic);
        assert_eq!(
            watch.finish_missing(&progress, diagnostic).unwrap(),
            LineReportMissing::Read {
                ip: CALLER,
                reads: vec![]
            }
        );
    }

    #[test]
    fn full_read_and_write_bounds_and_exact_completed_report() {
        let mut reads = vec![Stdin::Byte(b'X'); 16];
        reads.extend([Stdin::Eof, Stdin::Error]);
        let replies = [ReportWriteReply::Success; 17];
        let mut cpu = fixture_cpu(&reads, &replies);
        let mut watch = ReportCallWatch::new(ENTRY);
        for _ in 0..16 {
            assert_eq!(io(&mut cpu, &mut watch, 0, 0).unwrap(), 1);
        }
        assert_eq!(io(&mut cpu, &mut watch, 0, 0).unwrap(), 0);
        assert!(io(&mut cpu, &mut watch, 0, 0).is_err());
        assert_eq!(stream(&cpu).reads, reads[..17]);
        let packed = u64::from_le_bytes([b'X'; 8]);
        fields(&mut cpu, &mut watch, [packed, packed, 16, 1], 16, 255);
        for byte in REPORT {
            assert_eq!(io(&mut cpu, &mut watch, 1, byte).unwrap(), 1);
        }
        assert_eq!(
            watch.finish(stream(&cpu)).unwrap(),
            (ReportWriteCompletion::Complete, 255)
        );
        assert_eq!(stream(&cpu).reads, reads[..17]);
        assert_eq!(
            writes(&cpu).iter().map(|w| w.byte).collect::<Vec<_>>(),
            REPORT
        );
        assert!(io(&mut cpu, &mut watch, 1, 0).is_err());
        assert!(io(&mut cpu, &mut watch, 0, 0).is_err());
        assert_eq!(writes(&cpu).len(), 16);
        assert_eq!(watch.calls.len(), 8);
    }

    #[test]
    fn first_failed_reply_preserves_prefix_and_cannot_consume_more() {
        let reads = [Stdin::Eof];
        for failed in [ReportWriteReply::ZeroProgress, ReportWriteReply::Error] {
            let replies = [ReportWriteReply::Success, failed, ReportWriteReply::Success];
            let mut cpu = fixture_cpu(&reads, &replies);
            let mut watch = ReportCallWatch::new(ENTRY);
            io(&mut cpu, &mut watch, 0, 0).unwrap();
            fields(&mut cpu, &mut watch, [0, 0, 0, 2], 16, 81);
            assert_eq!(io(&mut cpu, &mut watch, 1, REPORT[0]).unwrap(), 1);
            let got = io(&mut cpu, &mut watch, 1, REPORT[1]).unwrap();
            assert_eq!(
                got,
                if failed == ReportWriteReply::ZeroProgress {
                    0
                } else {
                    (-9i64) as u64
                }
            );
            assert_eq!(
                watch.finish(stream(&cpu)).unwrap(),
                (
                    if failed == ReportWriteReply::ZeroProgress {
                        ReportWriteCompletion::ZeroProgress
                    } else {
                        ReportWriteCompletion::WriteError
                    },
                    81
                )
            );
            assert_eq!(
                writes(&cpu),
                [
                    ReportWriteObservation {
                        byte: REPORT[0],
                        reply: ReportWriteReply::Success
                    },
                    ReportWriteObservation {
                        byte: REPORT[1],
                        reply: failed
                    }
                ]
            );
            assert!(io(&mut cpu, &mut watch, 1, REPORT[2]).is_err());
            assert_eq!(writes(&cpu).len(), 2);
        }
    }

    #[test]
    fn output_requires_actual_complete_fields_and_exact_bytes() {
        let reads = [Stdin::Eof];
        let replies = [ReportWriteReply::Success];
        let mut cpu = fixture_cpu(&reads, &replies);
        let mut watch = ReportCallWatch::new(ENTRY);
        assert!(io(&mut cpu, &mut watch, 1, REPORT[0]).is_err());
        assert!(writes(&cpu).is_empty());
        io(&mut cpu, &mut watch, 0, 0).unwrap();
        enter(&mut cpu, &mut watch, [0, 0, 0, 2, 0, 1]).unwrap();
        return_words(&mut cpu, &mut watch, 0, 1).unwrap();
        assert!(io(&mut cpu, &mut watch, 1, REPORT[0]).is_err());
        assert!(writes(&cpu).is_empty());
        // Recreate a clean observation, then test missing schedule, wrong
        // byte, and a fixture exiting before its reported length.
        let mut cpu = fixture_cpu(&reads, &replies);
        let mut watch = ReportCallWatch::new(ENTRY);
        io(&mut cpu, &mut watch, 0, 0).unwrap();
        fields(&mut cpu, &mut watch, [0, 0, 0, 2], 2, 0);
        assert!(io(&mut cpu, &mut watch, 1, 255).is_err());
        assert!(writes(&cpu).is_empty());
        io(&mut cpu, &mut watch, 1, REPORT[0]).unwrap();
        assert!(io(&mut cpu, &mut watch, 1, REPORT[1]).is_err());
        assert_eq!(writes(&cpu).len(), 1);
        assert!(watch.finish(stream(&cpu)).is_err());
    }

    #[test]
    fn empty_report_requires_no_output_and_old_streams_are_read_only() {
        let reads = [Stdin::Eof];
        let replies = [ReportWriteReply::Error];
        let mut cpu = fixture_cpu(&reads, &replies);
        let mut watch = ReportCallWatch::new(ENTRY);
        io(&mut cpu, &mut watch, 0, 0).unwrap();
        fields(&mut cpu, &mut watch, [0, 0, 0, 2], 0, 0);
        assert_eq!(
            watch.finish(stream(&cpu)).unwrap(),
            (ReportWriteCompletion::Complete, 0)
        );
        assert!(io(&mut cpu, &mut watch, 1, REPORT[0]).is_err());
        assert!(writes(&cpu).is_empty());
        assert!(
            byte_stdio::StreamEnvironment::new_line(&reads)
                .unwrap()
                .report
                .is_none()
        );
        assert!(
            byte_stdio::StreamEnvironment::new(crate::StreamPolicy {
                reads: &reads,
                max_reads: 1,
                allow_mmap_at_most: 0
            })
            .unwrap()
            .report
            .is_none()
        );
    }

    fn checked_call_prefix(cpu: &mut Cpu<'_>, watch: &mut ReportCallWatch, count: usize) {
        let values = [
            u64::from_le_bytes(REPORT[..8].try_into().unwrap()),
            u64::from_le_bytes(REPORT[8..].try_into().unwrap()),
            16,
            255,
        ];
        io(cpu, watch, 0, 0).unwrap();
        for ordinal in 0..count {
            let selector = ordinal / 2;
            let inspect = 1 - ordinal % 2;
            enter(cpu, watch, [0, 0, 0, 2, selector as u64, inspect as u64]).unwrap();
            return_words(
                cpu,
                watch,
                0,
                if inspect == 1 { 1 } else { values[selector] },
            )
            .unwrap();
        }
    }

    #[test]
    fn every_wrong_selector_or_inspection_order_rejects_without_output() {
        let reads = [Stdin::Eof];
        let replies = [ReportWriteReply::Success];
        for ordinal in 0..8 {
            let expected = ((ordinal / 2) as u64, (1 - ordinal % 2) as u64);
            for selector in [0, 1, 2, 3, 4, 255, 256] {
                for inspect in [0, 1, 2, 255, 256] {
                    if (selector, inspect) == expected {
                        continue;
                    }
                    let mut cpu = fixture_cpu(&reads, &replies);
                    let mut watch = ReportCallWatch::new(ENTRY);
                    checked_call_prefix(&mut cpu, &mut watch, ordinal);
                    assert!(enter(&mut cpu, &mut watch, [0, 0, 0, 2, selector, inspect]).is_err());
                    assert_eq!(watch.calls.len(), ordinal);
                    assert!(writes(&cpu).is_empty());
                    assert!(watch.finish(stream(&cpu)).is_err());
                }
            }
        }
    }

    #[test]
    fn every_changed_input_word_across_fields_rejects_without_output() {
        let reads = [Stdin::Eof];
        let replies = [ReportWriteReply::Success];
        for ordinal in 1..8 {
            for word in 0..4 {
                let mut cpu = fixture_cpu(&reads, &replies);
                let mut watch = ReportCallWatch::new(ENTRY);
                checked_call_prefix(&mut cpu, &mut watch, ordinal);
                let mut words = [0, 0, 0, 2, (ordinal / 2) as u64, (1 - ordinal % 2) as u64];
                words[word] += 1;
                assert!(enter(&mut cpu, &mut watch, words).is_err());
                assert_eq!(watch.calls.len(), ordinal);
                assert!(writes(&cpu).is_empty());
                assert!(watch.finish(stream(&cpu)).is_err());
            }
        }
    }

    #[test]
    fn unsuccessful_queries_results_and_unrepresentable_fields_reject() {
        let reads = [Stdin::Eof];
        let replies = [ReportWriteReply::Success];
        let negative_returns = (0..8)
            .flat_map(|ordinal| {
                let values = if ordinal % 2 == 0 {
                    vec![(0, 0), (0, 2), (1, 1), (255, 1)]
                } else {
                    vec![(1, 0), (255, 0)]
                };
                values
                    .into_iter()
                    .map(move |(status, value)| (ordinal, status, value))
            })
            .chain([(5, 0, 17), (7, 0, 256)]);
        for (ordinal, status, value) in negative_returns {
            let mut cpu = fixture_cpu(&reads, &replies);
            let mut watch = ReportCallWatch::new(ENTRY);
            checked_call_prefix(&mut cpu, &mut watch, ordinal);
            enter(
                &mut cpu,
                &mut watch,
                [0, 0, 0, 2, (ordinal / 2) as u64, (1 - ordinal % 2) as u64],
            )
            .unwrap();
            assert!(return_words(&mut cpu, &mut watch, status, value).is_err());
            assert_eq!(watch.calls.len(), ordinal);
            assert!(writes(&cpu).is_empty());
            assert!(watch.finish(stream(&cpu)).is_err());
        }
    }

    #[test]
    fn ninth_helper_call_and_old_read_only_stdout_request_are_rejected() {
        let reads = [Stdin::Eof];
        let replies = [ReportWriteReply::Success];
        let mut cpu = fixture_cpu(&reads, &replies);
        let mut watch = ReportCallWatch::new(ENTRY);
        checked_call_prefix(&mut cpu, &mut watch, 8);
        assert!(enter(&mut cpu, &mut watch, [0, 0, 0, 2, 0, 1]).is_err());
        assert_eq!(watch.calls.len(), 8);
        assert!(writes(&cpu).is_empty());

        // The actual decoded syscall step rejects standard output under both
        // older stream policies, even with an otherwise valid fixed scratch
        // byte, descriptor and count. The new report watcher is not involved.
        for stream in [
            byte_stdio::StreamEnvironment::new_line(&reads).unwrap(),
            byte_stdio::StreamEnvironment::new(crate::StreamPolicy {
                reads: &reads,
                max_reads: 1,
                allow_mmap_at_most: 0,
            })
            .unwrap(),
        ] {
            let mut cpu = fixture_cpu(&reads, &replies);
            cpu.stream = Some(stream);
            let scratch = cpu.reg(R::RSP).unwrap() - 1;
            for (reg, value) in [(R::RAX, 1), (R::RDI, 1), (R::RSI, scratch), (R::RDX, 1)] {
                cpu.setreg(reg, value).unwrap();
            }
            cpu.setmem(scratch, 1, u64::from(b'X')).unwrap();
            assert_eq!(
                cpu.step(&instruction(&[0x0f, 0x05], CALLER)).unwrap_err(),
                "stdout unsupported in stream loop profile"
            );
            let stream = cpu.stream.unwrap();
            assert!(stream.reads.is_empty());
            assert!(stream.report.is_none());
        }
    }
}

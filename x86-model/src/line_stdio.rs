//! Observe the fixed scalar continuation ABI in a bounded read-only line
//! fixture. No new instruction, syscall or host behavior is modeled here.
use super::{
    CallWatch, Cpu, ElfStreamObservation, Instruction, M, R, Stdin, byte_memory, byte_stdio, err,
    model_observed, pure_byte_helper_entry,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LineHelperCallObservation {
    pub lo: u64,
    pub hi: u64,
    pub used: u64,
    pub kind: u64,
    pub inspect: u64,
    pub status: u64,
    pub value: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfPureLineStdioObservation {
    pub stream: ElfStreamObservation,
    /// Both calls entered the same fixed linked definition and returned.
    pub calls: [LineHelperCallObservation; 2],
    pub helper_entry: u64,
}

struct Pending {
    words: [u64; 5],
    return_ip: u64,
    entry_sp: u64,
}

pub(super) struct LineCallWatch {
    pub(super) entry: u64,
    pending: Option<Pending>,
    calls: Vec<LineHelperCallObservation>,
    read_count: Option<usize>,
}

pub(super) fn terminal_kind(reads: &[Stdin]) -> Option<u64> {
    let (last, prefix) = reads.split_last()?;
    if prefix.len() > 16
        || !prefix
            .iter()
            .all(|r| matches!(r, Stdin::Byte(b) if *b != b'\n'))
    {
        return None;
    }
    match last {
        Stdin::Byte(b'\n') => Some(0),
        Stdin::Eof if prefix.is_empty() => Some(2),
        Stdin::Eof => Some(1),
        Stdin::Byte(_) if prefix.len() == 16 => Some(3),
        Stdin::Error => Some(4),
        _ => None,
    }
}

impl LineCallWatch {
    pub(super) fn entered(&mut self, cpu: &Cpu<'_>, i: &Instruction) -> Result<(), String> {
        let reads = &cpu
            .stream
            .as_ref()
            .ok_or("missing line stream environment")?
            .reads;
        if self.read_count.is_some_and(|count| reads.len() != count) {
            return err("line helper was followed by another read");
        }
        if let Some(pending) = &self.pending
            && cpu.ip == pending.return_ip
        {
            if i.mnemonic() != M::Ret || cpu.reg(R::RSP)? != pending.entry_sp + 8 {
                return err("line helper did not return to its direct caller");
            }
            let [lo, hi, used, kind, inspect] = pending.words;
            let status = cpu.reg(R::RAX)?;
            let value = cpu.reg(R::RDX)?;
            if status != 0 || (inspect == 1 && value != 1) {
                return err("line helper did not return successful domain inspection/result");
            }
            self.calls.push(LineHelperCallObservation {
                lo,
                hi,
                used,
                kind,
                inspect,
                status,
                value,
            });
            self.pending = None;
        }
        if cpu.ip != self.entry {
            return Ok(());
        }
        if i.mnemonic() != M::Call || self.pending.is_some() || self.calls.len() >= 2 {
            return err("line helper requires exactly two separate completed calls");
        }
        let kind_expected =
            terminal_kind(reads).ok_or("line helper called before complete bounded line")?;
        let words = [
            cpu.reg(R::RDI)?,
            cpu.reg(R::RSI)?,
            cpu.reg(R::RDX)?,
            cpu.reg(R::RCX)?,
            cpu.reg(R::R8)?,
        ];
        let [lo, hi, used, kind, inspect] = words;
        if kind != kind_expected || used != (reads.len() - 1) as u64 {
            return err("line helper physical length or category differs from completed replies");
        }
        if let Some(first) = self.calls.first() {
            if inspect != 0 || [lo, hi, used, kind] != [first.lo, first.hi, first.used, first.kind]
            {
                return err("line continuation arguments differ from inspected tuple");
            }
        } else if inspect != 1 {
            return err("line helper must inspect the domain before continuation");
        }
        self.read_count = Some(reads.len());
        self.pending = Some(Pending {
            words,
            return_ip: i.next_ip(),
            entry_sp: cpu.reg(R::RSP)?,
        });
        Ok(())
    }
}

/// One read-only concrete observation of the compiler-produced line fixture.
/// The helper target is the same fixed internal scalar symbol as the existing
/// byte profile; callers cannot select an address, symbol or mutation hook.
/// The caller still compares packed words and result with independent source
/// semantics. No real stdio or executable admission occurs.
pub fn model_linux_pure_line_stdio_elf(
    bytes: &[u8],
    fuel: u64,
    reads: &[Stdin],
) -> Result<ElfPureLineStdioObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 {
        return err("pure line stdio model budget exceeded (inconclusive)");
    }
    let helper_entry = pure_byte_helper_entry(bytes)?;
    let mut watch = LineCallWatch {
        entry: helper_entry,
        pending: None,
        calls: Vec::new(),
        read_count: None,
    };
    let (elf, _, stream, _, _) = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new(0)?),
        None,
        Some(byte_stdio::StreamEnvironment::new_line(reads)?),
        None,
        None,
        Some(CallWatch::Line(&mut watch)),
    )?;
    let stream = stream.ok_or("missing line stream observation")?;
    if watch.pending.is_some() || watch.read_count != Some(stream.reads.len()) {
        return err("line helper observation did not finish");
    }
    let calls = watch
        .calls
        .try_into()
        .map_err(|_| "line helper did not return twice".to_string())?;
    Ok(ElfPureLineStdioObservation {
        stream: ElfStreamObservation {
            elf,
            reads: stream.reads,
        },
        calls,
        helper_entry,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_completed_read_categories() {
        let prefix = [Stdin::Byte(b'X'); 16];
        for used in 0..=16 {
            let mut replies = prefix[..used].to_vec();
            assert_eq!(terminal_kind(&replies), None);
            for (event, expected) in [
                (Stdin::Byte(b'\n'), Some(0)),
                (Stdin::Eof, Some(if used == 0 { 2 } else { 1 })),
                (Stdin::Error, Some(4)),
                (Stdin::Byte(b'Y'), if used == 16 { Some(3) } else { None }),
            ] {
                replies.push(event);
                assert_eq!(terminal_kind(&replies), expected);
                replies.pop();
            }
        }
        assert_eq!(terminal_kind(&[Stdin::Eof, Stdin::Byte(b'\n')]), None);
        assert_eq!(terminal_kind(&[Stdin::Byte(b'X'); 18]), None);
    }

    #[test]
    fn dedicated_stream_policy_is_bounded_and_disallows_mapping() {
        let replies = [Stdin::Byte(b'X'); 18];
        let mut env = byte_stdio::StreamEnvironment::new_line(&replies).unwrap();
        assert!(!env.allow_mapping);
        for _ in 0..17 {
            assert_eq!(env.read().unwrap(), (1, Some(b'X')));
        }
        assert_eq!(env.reads, replies[..17]);
        assert!(env.read().is_err());
        let general = byte_stdio::StreamEnvironment::new(crate::StreamPolicy {
            reads: &replies,
            max_reads: 18,
            allow_mmap_at_most: 0,
        })
        .unwrap();
        assert!(general.allow_mapping);
    }
}

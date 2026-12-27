//! Closed repeated-read observation for the fixed input.txt validator.
//! All data and descriptors are model values; no host file is ever read.
use super::{DescriptorEvent, FileClosePolicy, FileOpenObservation, FileOpenPolicy};
use crate::{ElfObservation, byte_memory::Memory};

pub const MAX_VALIDATOR_BYTES: u64 = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileValidatorRead<'a> {
    Data(&'a [u8]),
    Eof,
    Error,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FileValidatorPolicy<'a> {
    pub max_bytes: u64,
    pub open: FileOpenPolicy,
    pub reads: &'a [FileValidatorRead<'a>],
    pub close: FileClosePolicy,
    pub allow_mmap_at_most: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileValidatorReadRole {
    Main,
    Probe,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileValidatorResponseKind {
    Data,
    Eof,
    Error,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FileValidatorReadObservation {
    pub role: FileValidatorReadRole,
    pub requested: u64,
    pub actual: u64,
    pub response: FileValidatorResponseKind,
    pub offset: u64,
    pub prefix_after: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElfFileValidatorObservation {
    pub elf: ElfObservation,
    pub open: Option<FileOpenObservation>,
    pub reads: Vec<FileValidatorReadObservation>,
    pub close: Option<FileClosePolicy>,
    pub descriptors: Vec<DescriptorEvent>,
    pub reads_consumed: usize,
    pub unused_reads: usize,
}

pub(super) struct Validator<'a> {
    policy: FileValidatorPolicy<'a>,
    pub(super) reads: Vec<FileValidatorReadObservation>,
    main: Vec<u8>,
    main_base: Option<u64>,
    terminal: bool,
}

impl<'a> Validator<'a> {
    pub(super) fn new(policy: FileValidatorPolicy<'a>) -> Result<Self, String> {
        if policy.max_bytes > MAX_VALIDATOR_BYTES
            || policy.reads.len() > MAX_VALIDATOR_BYTES as usize + 1
        {
            return Err("closed file validator policy outside bounds (inconclusive)".into());
        }
        // Bound supplied data even when a schedule has an unused suffix.
        let mut supplied = 0usize;
        for response in policy.reads {
            if let FileValidatorRead::Data(bytes) = response {
                supplied = supplied
                    .checked_add(bytes.len())
                    .ok_or("file validator schedule size overflow")?;
                if bytes.is_empty() || supplied > MAX_VALIDATOR_BYTES as usize + 1 {
                    return Err("file validator supplied data outside bounds (inconclusive)".into());
                }
            }
        }
        Ok(Self {
            policy,
            reads: vec![],
            main: vec![],
            main_base: None,
            terminal: false,
        })
    }

    pub(super) fn finish(&self) -> Result<(), String> {
        if !self.reads.is_empty() && !self.terminal {
            return Err("file validator ended after a nonterminal main read".into());
        }
        Ok(())
    }

    // Internal observation only: the existing validator established the
    // prefix from actual modeled reads. Never expose its mapping address.
    pub(super) fn progress(&self) -> (&[u8], bool, &[FileValidatorReadObservation]) {
        (&self.main, self.terminal, &self.reads)
    }

    pub(super) fn unused_reads(&self) -> usize {
        self.policy.reads.len() - self.reads.len()
    }

    // Reflect the actual live mapping contents, not a prefix guessed from
    // the supplied schedule. The mapping base is never exported.
    fn prefix(memory: &Memory, base: u64, count: usize) -> Result<Vec<u8>, String> {
        let mut bytes = vec![0; count];
        if !memory.read(base, &mut bytes) {
            return Err("file validator prefix is not in live modeled memory".into());
        }
        Ok(bytes)
    }

    pub(super) fn read(
        &mut self,
        memory: &mut Memory,
        addr: u64,
        requested: u64,
    ) -> Result<u64, String> {
        let total = self.main.len() as u64;
        let n = self.policy.max_bytes;
        if self.terminal || self.reads.len() as u64 > n {
            return Err("file validator read after terminal response or request cap".into());
        }
        let (role, offset, base) = if total < n {
            let base = memory.bulk_target(addr, total, requested, n)?;
            if self.main_base.is_some_and(|old| old != base) {
                return Err("file validator main mapping changed across reads".into());
            }
            if Self::prefix(memory, base, total as usize)? != self.main {
                return Err("file validator previous main prefix changed".into());
            }
            (FileValidatorReadRole::Main, total, base)
        } else {
            // Exactly one positive probe of a distinct one-byte mapping.
            let base = memory.bulk_target(addr, 0, requested, 1)?;
            if let Some(main_base) = self.main_base
                && (main_base == base
                    || Self::prefix(memory, main_base, self.main.len())? != self.main)
            {
                return Err("file validator probe aliases main or main prefix changed".into());
            }
            (FileValidatorReadRole::Probe, 0, base)
        };
        let reply = self
            .policy
            .reads
            .get(self.reads.len())
            .copied()
            .ok_or("file validator read schedule exhausted (inconclusive)")?;
        let (response, data, result) = match reply {
            FileValidatorRead::Data(data) if !data.is_empty() && data.len() as u64 <= requested => {
                (FileValidatorResponseKind::Data, data, data.len() as u64)
            }
            FileValidatorRead::Data(_) => {
                return Err("file validator malformed read count (inconclusive)".into());
            }
            FileValidatorRead::Eof => (FileValidatorResponseKind::Eof, &[][..], 0),
            FileValidatorRead::Error => (FileValidatorResponseKind::Error, &[][..], super::EIO),
        };
        let actual = data.len();
        if actual != 0 {
            memory.write_bulk_prefix(addr, requested, data)?;
        }
        let prefix_after = Self::prefix(memory, base, offset as usize + actual)?;
        if role == FileValidatorReadRole::Main {
            self.main_base = Some(base);
            self.main.extend_from_slice(data);
            if prefix_after != self.main {
                return Err("file validator observed main prefix differs".into());
            }
        } else if prefix_after != data {
            return Err("file validator observed probe prefix differs".into());
        }
        self.reads.push(FileValidatorReadObservation {
            role,
            requested,
            actual: actual as u64,
            response,
            offset,
            prefix_after,
        });
        self.terminal = role == FileValidatorReadRole::Probe || actual == 0;
        Ok(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn policy<'a>(n: u64, reads: &'a [FileValidatorRead<'a>]) -> FileValidatorPolicy<'a> {
        FileValidatorPolicy {
            max_bytes: n,
            open: FileOpenPolicy::Opened,
            reads,
            close: FileClosePolicy::Closed,
            allow_mmap_at_most: 4096,
        }
    }
    fn map(m: &mut Memory, len: u64) -> u64 {
        m.map([0, len, 3, 0x22, u64::MAX, 0]).unwrap()
    }

    #[test]
    fn exact_short_reads_then_distinct_probe_observe_prefix_and_unused_suffix() {
        let replies = [
            FileValidatorRead::Data(&[0xc2]),
            FileValidatorRead::Data(&[0xa2, b'x']),
            FileValidatorRead::Eof,
            FileValidatorRead::Error,
        ];
        let mut v = Validator::new(policy(3, &replies)).unwrap();
        let mut m = Memory::new(4096).unwrap();
        let main = map(&mut m, 3);
        let probe = map(&mut m, 1);
        assert_eq!(v.read(&mut m, main, 3), Ok(1));
        assert_eq!(v.read(&mut m, main + 1, 2), Ok(2));
        assert_eq!(v.read(&mut m, probe, 1), Ok(0));
        assert_eq!(v.reads[0].prefix_after, [0xc2]);
        assert_eq!(v.reads[1].prefix_after, [0xc2, 0xa2, b'x']);
        assert_eq!(v.reads[2].role, FileValidatorReadRole::Probe);
        assert!(v.reads[2].prefix_after.is_empty());
        assert_eq!(v.unused_reads(), 1);
        assert!(v.read(&mut m, probe, 1).is_err());
    }

    #[test]
    fn zero_cap_probe_and_ordinary_error_do_not_modify_main() {
        let mut m = Memory::new(4096).unwrap();
        let probe = map(&mut m, 1);
        let mut zero = Validator::new(policy(0, &[FileValidatorRead::Data(&[42])])).unwrap();
        assert_eq!(zero.read(&mut m, probe, 1), Ok(1));
        assert_eq!(zero.reads[0].role, FileValidatorReadRole::Probe);
        let mut v = Validator::new(policy(
            2,
            &[FileValidatorRead::Data(&[7]), FileValidatorRead::Error],
        ))
        .unwrap();
        let main = map(&mut m, 2);
        assert_eq!(v.read(&mut m, main, 2), Ok(1));
        assert_eq!(v.read(&mut m, main + 1, 1), Ok(super::super::EIO));
        assert_eq!(v.reads[1].prefix_after, [7]);
        assert_eq!(v.reads[1].actual, 0);
        assert!(v.read(&mut m, main + 1, 1).is_err());
    }

    #[test]
    fn malformed_extent_missing_reply_reassigned_or_changed_main_and_alias_probe_reject() {
        let mut m = Memory::new(4096).unwrap();
        let main = map(&mut m, 2);
        let other = map(&mut m, 2);
        let replies = [FileValidatorRead::Data(&[7]), FileValidatorRead::Eof];
        let mut v = Validator::new(policy(2, &replies)).unwrap();
        assert!(v.read(&mut m, main, 1).is_err());
        assert!(v.read(&mut m, main + 1, 2).is_err());
        assert_eq!(v.read(&mut m, main, 2), Ok(1));
        assert!(v.read(&mut m, other + 1, 1).is_err());
        assert!(m.write(main, &[8]));
        assert!(v.read(&mut m, main + 1, 1).is_err());
        let mut missing = Validator::new(policy(2, &[])).unwrap();
        assert!(missing.read(&mut m, other, 2).is_err());
        let mut over = Validator::new(policy(2, &[FileValidatorRead::Data(&[1, 2, 3])])).unwrap();
        assert!(over.read(&mut m, other, 2).is_err());
        let one = map(&mut m, 1);
        let mut alias = Validator::new(policy(1, &replies)).unwrap();
        assert_eq!(alias.read(&mut m, one, 1), Ok(1));
        assert!(alias.read(&mut m, one, 1).is_err());
        assert!(Validator::new(policy(4097, &[])).is_err());
        assert!(Validator::new(policy(1, &[FileValidatorRead::Data(&[])])).is_err());
    }
}

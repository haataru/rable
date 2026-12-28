//! Fixed original File source plus the existing threshold/file observer.
//! Exact correlation with independently checked source return/open/read/close
//! observations. Not arbitrary allocation schedules, host paths or files.
use rable_logic::{
    ProofFileNormalObservation as Obs, ProofFileOpenObservation as Open,
    ProofFileOpenOutcome as OpenResult, ProofFileReadObservation as Read,
    ProofFileReadOutcome as ReadResult, ProofValue, VerifiedFileBuffer,
};
use rable_mir::ownership::byte_buffer::{self as ir, Op};
use rable_semantics::{
    DescriptorEvent, DescriptorRole, ElfFileObservation, FileClosePolicy, FileOpenObservation,
    FileOpenOutcome, FileOpenPolicy, FilePolicy, FileReadObservation, FileReadPolicy, OpenFailure,
};
use std::collections::BTreeSet;
type R<T> = Result<T, String>;
const SOURCE: &str = include_str!("../../../rable-mir/tests/fixtures/byte-buffer/file-read.rb");
const LARGE: u64 = 1_048_576;
fn err(s: &str) -> String {
    format!("implicit File threshold: {s}")
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Case {
    Base,
    Payload,
    Large,
    StrictNonUtf8,
    RawNonUtf8,
}
impl Case {
    pub(super) const ALL: [Self; 5] = [
        Self::Base,
        Self::Payload,
        Self::Large,
        Self::StrictNonUtf8,
        Self::RawNonUtf8,
    ];
    fn source(self) -> String {
        let source = SOURCE.replace("\r\n", "\n");
        match self {
            Self::Base=>source,
            Self::Large=>source.replace("vec_try_reserve(&mut bytes, 1)","vec_try_reserve(&mut bytes, 1048576)"),
            Self::StrictNonUtf8=>source.replace("97","255"),
            Self::RawNonUtf8=>source.replace("97","255").replace("let valid: bool = file_path_valid(&path);\n    let invalid: bool = valid == false;\n    if invalid { vec_drop(path); return 6; }", ""),
            // Same original payload-check source from file_buffer_native.rs;
            // not a synthetic result substitution or newly admitted operation.
            Self::Payload=>source.replace("result == 7 }","result == 7 || result == 8 }").replace(
                "let closed: bool = file_close(reader);\n            vec_drop(bytes);\n            if closed { return status; } else { return 7; }",
                r#"let closed: bool = file_close(reader);
            if closed {
                let length: u64 = vec_len(&bytes);
                let data: bool = status == 0;
                if data {
                    let one_actual: bool = actual == 1;
                    let one_length: bool = length == 1;
                    if one_actual {
                        if one_length {
                            let contents: u8 = vec_at(&bytes, 0);
                            let expected: bool = contents == 42;
                            vec_drop(bytes);
                            if expected { return 0; }
                            return 8;
                        }
                    }
                    vec_drop(bytes);
                    return 99;
                }
                let zero_actual: bool = actual == 0;
                let zero_length: bool = length == 0;
                vec_drop(bytes);
                if zero_actual {
                    if zero_length { return status; }
                }
                return 99;
            }
            vec_drop(bytes);
            return 7;"#),
        }
    }
    pub(super) fn proof(self) -> R<VerifiedFileBuffer> {
        let ast = rable_syntax::parse(&self.source())
            .map_err(|why| format!("fixed File parse: {why:?}"))?;
        let (f, allowed) = rable_mir::byte_buffer::lower_source_file(&ast)
            .map_err(|why| format!("fixed File source: {why:?}"))?;
        rable_logic::verify_byte_buffer_file(&f, &allowed)
            .map_err(|why| format!("fixed File proof: {why:?}"))
    }
    fn path(self) -> &'static [u8] {
        if matches!(self, Self::StrictNonUtf8 | Self::RawNonUtf8) {
            &[255]
        } else {
            b"a"
        }
    }
    fn capacity(self) -> u64 {
        if self == Self::Large { LARGE } else { 1 }
    }
    fn row(
        self,
        threshold: u64,
        open: FileOpenPolicy,
        read: Option<FileReadPolicy>,
        close: FileClosePolicy,
        destination: usize,
    ) -> R<Row> {
        let p = FilePolicy {
            path: self.path(),
            open,
            read,
            close,
            allow_mmap_at_most: threshold,
        };
        let mut source = Obs {
            return_value: ProofValue::U8(5),
            open: None,
            read: None,
            close: None,
        };
        let mut kernel_open = None;
        let mut kernel_read = None;
        let mut kernel_close = None;
        if threshold == 0 {
            if read.is_some() {
                return Err(err("unexpected read after path allocation denial"));
            }
        } else if self == Self::StrictNonUtf8 {
            if read.is_some() {
                return Err(err("unexpected read after application pathname rejection"));
            }
            source.return_value = ProofValue::U8(6);
        } else {
            let (source_result, kernel_result) = match open {
                FileOpenPolicy::Opened => (OpenResult::Opened, FileOpenOutcome::Opened),
                FileOpenPolicy::Deny(f) => (OpenResult::Error(1), FileOpenOutcome::Denied(f)),
            };
            source.open = Some(Open {
                path: p.path.to_vec(),
                outcome: source_result,
            });
            kernel_open = Some(FileOpenObservation {
                path: p.path.to_vec(),
                outcome: kernel_result,
            });
            if open != FileOpenPolicy::Opened {
                if read.is_some() {
                    return Err(err("unexpected read after denied open"));
                }
                source.return_value = ProofValue::U8(3);
            } else {
                let closed = close == FileClosePolicy::Closed;
                source.close = Some(closed);
                kernel_close = Some(close);
                if threshold < self.capacity() {
                    if read.is_some() {
                        return Err(err("unexpected read after destination allocation denial"));
                    }
                    source.return_value = ProofValue::U8(if closed { 5 } else { 7 });
                } else {
                    let response = read.ok_or_else(|| err("missing fixed read response"))?;
                    let (result, count, prefix, status) = match response {
                        FileReadPolicy::Data(b) => (
                            ReadResult::Data(b),
                            1,
                            vec![b],
                            if self == Self::Payload && b != 42 {
                                8
                            } else {
                                0
                            },
                        ),
                        FileReadPolicy::Eof => (ReadResult::Eof, 0, vec![], 1),
                        FileReadPolicy::Error => (ReadResult::Error, 0, vec![], 2),
                    };
                    source.read = Some(Read {
                        destination,
                        requested: 1,
                        outcome: result,
                        prefix_after: prefix.clone(),
                    });
                    kernel_read = Some(FileReadObservation {
                        requested: 1,
                        actual: count,
                        response,
                        offset: 0,
                        prefix_after: prefix,
                    });
                    source.return_value = ProofValue::U8(if closed { status } else { 7 });
                }
            }
        }
        Ok(Row {
            policy: p,
            source,
            kernel_open,
            kernel_read,
            kernel_close,
        })
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Row {
    pub(super) policy: FilePolicy<'static>,
    source: Obs,
    kernel_open: Option<FileOpenObservation>,
    kernel_read: Option<FileReadObservation>,
    kernel_close: Option<FileClosePolicy>,
}
impl Row {
    fn descriptor_check(&self, events: &[DescriptorEvent]) -> R<()> {
        use DescriptorRole::{Directory, Probe, Readable};
        use OpenFailure::*;
        let expected: &[DescriptorRole] = if self.kernel_open.is_none() {
            &[]
        } else {
            match self.policy.open {
                FileOpenPolicy::Deny(ProbeOpen) => &[],
                FileOpenPolicy::Deny(
                    ProbeStat
                    | ProbeMissingMask
                    | ProbeNotRegular
                    | ProbeFilesystem
                    | ProbeUnsupportedFilesystem
                    | DirectoryOpen,
                ) => &[Probe],
                FileOpenPolicy::Deny(
                    DirectoryFilesystem | DirectoryWrongFilesystem | ReadableOpen,
                ) => &[Probe, Directory],
                _ => &[Probe, Directory, Readable],
            }
        };
        let mut acquired = vec![];
        let mut live = vec![];
        for event in events {
            match *event {
                DescriptorEvent::Acquired(role) => {
                    if acquired.contains(&role) {
                        return Err(err("duplicate acquired descriptor role"));
                    }
                    acquired.push(role);
                    live.push(role);
                }
                DescriptorEvent::Released { role, success } => {
                    let pos = live
                        .iter()
                        .position(|&r| r == role)
                        .ok_or_else(|| err("unacquired or duplicate descriptor release"))?;
                    live.remove(pos);
                    let fail = matches!(
                        (self.policy.open, role),
                        (FileOpenPolicy::Deny(DirectoryClose), Directory)
                            | (FileOpenPolicy::Deny(ProbeClose), Probe)
                    ) || self.kernel_close == Some(FileClosePolicy::Error)
                        && role == Readable;
                    if success == fail {
                        return Err(err("descriptor release status differs"));
                    }
                }
            }
        }
        if acquired != expected || !live.is_empty() {
            return Err(err("exact descriptor lifecycle differs"));
        }
        if self.kernel_close.is_some()
            && events
                != [
                    DescriptorEvent::Acquired(Probe),
                    DescriptorEvent::Acquired(Directory),
                    DescriptorEvent::Acquired(Readable),
                    DescriptorEvent::Released {
                        role: Directory,
                        success: true,
                    },
                    DescriptorEvent::Released {
                        role: Probe,
                        success: true,
                    },
                    DescriptorEvent::Released {
                        role: Readable,
                        success: self.kernel_close == Some(FileClosePolicy::Closed),
                    },
                ]
        {
            return Err(err("ordinary descriptor release chronology differs"));
        }
        Ok(())
    }
    pub(super) fn compare(&self, actual: &ElfFileObservation) -> R<()> {
        let ProofValue::U8(exit) = self.source.return_value else {
            return Err(err("non-byte fixed original result"));
        };
        if actual.elf.exit_arg != u64::from(exit)
            || actual.elf.exit != exit
            || actual.open != self.kernel_open
            || actual.read != self.kernel_read
            || actual.close != self.kernel_close
        {
            return Err(err(
                "full result or exact open/read/close observation differs",
            ));
        }
        self.descriptor_check(&actual.descriptors)
    }
}
pub(super) struct Catalog<'p> {
    proof: &'p VerifiedFileBuffer,
    rows: Vec<Row>,
}
impl<'p> Catalog<'p> {
    pub(super) fn prepare(case: Case, proof: &'p VerifiedFileBuffer) -> R<Self> {
        let original = case.proof()?;
        if proof.function() != original.function()
            || proof.allowed_returns() != original.allowed_returns()
            || proof.observed_normal_observations() != original.observed_normal_observations()
        {
            return Err(err("detached original fixed File source"));
        }
        let reference =
            rable_semantics::byte_buffer_cfg::explore_closed_file(proof.function(), 65_536)
                .map_err(|why| format!("fixed File reference: {why:?}"))?;
        proof
            .check_reference_observations(&reference)
            .map_err(|why| format!("fixed File observation relation: {why:?}"))?;
        let read_sites: Vec<_> = proof
            .function()
            .blocks
            .iter()
            .flat_map(|b| &b.ops)
            .filter_map(|op| match op {
                Op::FileReadInto { owner, .. } => Some(*owner),
                _ => None,
            })
            .collect();
        let [destination] = read_sites.as_slice() else {
            return Err(err("original fixed one read site differs"));
        };
        use FileClosePolicy::{Closed, Error};
        use FileOpenPolicy::{Deny, Opened};
        let mut rows = vec![case.row(0, Opened, None, Closed, *destination)?];
        if case == Case::StrictNonUtf8 {
            rows.push(case.row(1, Opened, None, Closed, *destination)?);
        } else {
            for f in OpenFailure::ALL {
                rows.push(case.row(1, Deny(f), None, Closed, *destination)?);
            }
            if case == Case::Large {
                for close in [Closed, Error] {
                    rows.push(case.row(1, Opened, None, close, *destination)?);
                }
            }
            let responses: Vec<_> = if matches!(case, Case::Base | Case::Payload) {
                (0..=u8::MAX)
                    .map(FileReadPolicy::Data)
                    .chain([FileReadPolicy::Eof, FileReadPolicy::Error])
                    .collect()
            } else {
                vec![
                    FileReadPolicy::Data(42),
                    FileReadPolicy::Data(255),
                    FileReadPolicy::Eof,
                    FileReadPolicy::Error,
                ]
            };
            for read in responses {
                for close in [Closed, Error] {
                    rows.push(case.row(
                        case.capacity(),
                        Opened,
                        Some(read),
                        close,
                        *destination,
                    )?);
                }
            }
        }
        let observations: BTreeSet<_> = proof
            .observed_normal_observations()
            .iter()
            .cloned()
            .collect();
        if rows.iter().any(|r| !observations.contains(&r.source)) {
            return Err(err(
                "literal threshold row absent from complete independent original source relation",
            ));
        }
        Ok(Self { proof, rows })
    }
    pub(super) fn rows(&self, proof: &VerifiedFileBuffer) -> R<&[Row]> {
        if !std::ptr::eq(proof, self.proof) {
            return Err(err("detached original File threshold catalog"));
        }
        Ok(&self.rows)
    }
}
#[test]
fn exact_fixed_original_file_source_threshold_catalog_no_link() {
    let mut total = 0;
    for (case, count) in Case::ALL.into_iter().zip([535, 535, 29, 2, 27]) {
        let proof = case.proof().unwrap();
        let catalog = Catalog::prepare(case, &proof).unwrap();
        assert_eq!(catalog.rows(&proof).unwrap().len(), count);
        assert!(catalog.rows(&proof.clone()).is_err());
        total += count;
    }
    assert_eq!(total, 1128);
}

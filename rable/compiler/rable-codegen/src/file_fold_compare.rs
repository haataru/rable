//! Backend-neutral complete FileFold source/reference comparison.
//! No object producer, linker, publication or native-ready authority.
use rable_logic::file_fold::{CopyFileFoldState, FileFoldReport};
use rable_semantics::{
    DescriptorEvent, DescriptorRole, FileClosePolicy, FileFoldObservation, FileOpenOutcome,
    FileOpenPolicy, FileValidatorPolicy, FileValidatorReadRole, FileValidatorResponseKind,
    OpenFailure, Value as SourceValue,
    bounded_file_fold_reference::{Completion, Stage},
    file_validator_reference::{CloseStatus, LiveResources, OpenOutcome, Region},
};

fn state(s: &CopyFileFoldState) -> Result<Vec<u64>, String> {
    s.fields()
        .iter()
        .map(|v| {
            Ok(match v {
                SourceValue::U64(v) => *v,
                SourceValue::U32(v) => u64::from(*v),
                SourceValue::U16(v) => u64::from(*v),
                SourceValue::U8(v) => u64::from(*v),
                SourceValue::I64(v) => *v as u64,
                SourceValue::I32(v) => i64::from(*v) as u64,
                SourceValue::I16(v) => i64::from(*v) as u64,
                SourceValue::I8(v) => i64::from(*v) as u64,
                SourceValue::Bool(v) => u64::from(*v),
                _ => return Err("non-scalar independent file fold state".into()),
            })
        })
        .collect()
}
fn descriptors(p: FileValidatorPolicy<'_>, actual: &[DescriptorEvent]) -> bool {
    use DescriptorRole::{Directory, Probe, Readable};
    use OpenFailure::*;
    let expected: &[DescriptorRole] = if p.allow_mmap_at_most < 9 {
        &[]
    } else {
        match p.open {
            FileOpenPolicy::Deny(ProbeOpen) => &[],
            FileOpenPolicy::Deny(
                ProbeStat
                | ProbeMissingMask
                | ProbeNotRegular
                | ProbeFilesystem
                | ProbeUnsupportedFilesystem
                | DirectoryOpen,
            ) => &[Probe],
            FileOpenPolicy::Deny(DirectoryFilesystem | DirectoryWrongFilesystem | ReadableOpen) => {
                &[Probe, Directory]
            }
            _ => &[Probe, Directory, Readable],
        }
    };
    let mut acquired = vec![];
    let mut live = vec![];
    for e in actual {
        match *e {
            DescriptorEvent::Acquired(role) => {
                if acquired.contains(&role) {
                    return false;
                }
                acquired.push(role);
                live.push(role);
            }
            DescriptorEvent::Released { role, success } => {
                let Some(i) = live.iter().position(|&x| x == role) else {
                    return false;
                };
                live.remove(i);
                let failed = matches!(
                    (p.open, role),
                    (FileOpenPolicy::Deny(DirectoryClose), Directory)
                        | (FileOpenPolicy::Deny(ProbeClose), Probe)
                ) || (p.open == FileOpenPolicy::Opened
                    && role == Readable
                    && p.close == FileClosePolicy::Error);
                if success == failed {
                    return false;
                }
            }
        }
    }
    acquired == expected && live.is_empty()
}
pub(crate) fn compare_fold_trace(
    p: FileValidatorPolicy<'_>,
    reference: &FileFoldReport,
    actual: &FileFoldObservation,
) -> Result<(bool, u8), String> {
    let a = &reference.acquisition;
    let f = &actual.file;
    if a.live_resources
        != (LiveResources {
            path: false,
            main: false,
            probe: false,
            files: 0,
        })
        || f.close
            != a.close.map(|c| match c {
                CloseStatus::Closed => FileClosePolicy::Closed,
                CloseStatus::Error => FileClosePolicy::Error,
            })
        || !descriptors(p, &f.descriptors)
        || f.reads.len() != a.reads.len()
        || f.reads_consumed != a.reads.len()
        || p.reads.len().checked_sub(a.reads.len()) != Some(f.unused_reads)
    {
        return Err("file-fold acquisition lifecycle differs".into());
    }
    match (&a.open, &f.open) {
        (None, None) => (),
        (Some(r), Some(m))
            if r.path == m.path
                && match (r.outcome, p.open) {
                    (OpenOutcome::Opened, FileOpenPolicy::Opened) => {
                        m.outcome == FileOpenOutcome::Opened
                    }
                    (OpenOutcome::Denied, FileOpenPolicy::Deny(stage)) => {
                        m.outcome == FileOpenOutcome::Denied(stage)
                    }
                    _ => false,
                } => {}
        _ => return Err("file fold opening differs".into()),
    }
    let mut main = Vec::new();
    let mut probe = Vec::new();
    for (got, want) in f.reads.iter().zip(&a.reads) {
        let (role, prefix) = match want.region {
            Region::Main => (FileValidatorReadRole::Main, &mut main),
            Region::Probe => (FileValidatorReadRole::Probe, &mut probe),
        };
        let response = match want.status {
            0 => FileValidatorResponseKind::Data,
            1 => FileValidatorResponseKind::Eof,
            2 => FileValidatorResponseKind::Error,
            _ => return Err("file fold independent unknown status".into()),
        };
        if got.role != role
            || got.offset != prefix.len() as u64
            || got.requested != want.requested
            || got.actual != want.actual
            || got.response != response
        {
            return Err("file fold read transcript differs".into());
        }
        prefix.extend_from_slice(&want.bytes);
        if got.prefix_after.as_slice() != prefix.as_slice() {
            return Err("file fold initialized read bytes differ".into());
        }
    }
    if (!a
        .main_prefix
        .as_ref()
        .map_or_else(|| main.is_empty(), |r| r.bytes == main))
        || (!a
            .probe_prefix
            .as_ref()
            .map_or_else(|| probe.is_empty(), |r| r.bytes == probe))
    {
        return Err("file fold independent acquisition prefix differs".into());
    }
    let (application, exit) = match reference.completion {
        Completion::Application(value) => {
            if actual.snapshot != main
                || actual.value != Some(value)
                || actual.initial != reference.initial.as_ref().map(state).transpose()?
                || actual.final_state != reference.final_state.as_ref().map(state).transpose()?
                || actual.steps.len() != reference.transitions.len()
                || actual.initial.is_none()
                || actual.final_state.is_none()
            {
                return Err("file fold application initial/final/snapshot differs".into());
            }
            let mut attempted = vec![Stage::Init];
            let chunks = main.chunks(16);
            if chunks.len() != actual.steps.len() {
                return Err("file fold chunk count differs".into());
            }
            for (i, ((decoded, interpreted), chunk)) in actual
                .steps
                .iter()
                .zip(&reference.transitions)
                .zip(chunks)
                .enumerate()
            {
                let offset = i * 16;
                let mut padded = [0; 16];
                padded[..chunk.len()].copy_from_slice(chunk);
                let lo = u64::from_le_bytes(padded[..8].try_into().unwrap());
                let hi = u64::from_le_bytes(padded[8..].try_into().unwrap());
                if (decoded.offset, decoded.lo, decoded.hi, decoded.used)
                    != (offset, lo, hi, chunk.len() as u64)
                    || (
                        interpreted.chunk.offset,
                        interpreted.chunk.lo,
                        interpreted.chunk.hi,
                        interpreted.chunk.used,
                    ) != (offset as u64, lo, hi, chunk.len() as u64)
                    || decoded.before != state(&interpreted.before)?
                    || decoded.after != state(&interpreted.after)?
                {
                    return Err("file fold callback arguments or state differs".into());
                }
                attempted.push(Stage::Step {
                    offset: offset as u64,
                });
            }
            attempted.push(Stage::Finish);
            if reference.attempted != attempted {
                return Err("file fold call chronology differs".into());
            }
            (true, value)
        }
        Completion::Transport(t) => {
            if !actual.snapshot.is_empty()
                || actual.initial.is_some()
                || actual.final_state.is_some()
                || !actual.steps.is_empty()
                || actual.value.is_some()
                || reference.initial.is_some()
                || reference.final_state.is_some()
                || !reference.transitions.is_empty()
                || !reference.attempted.is_empty()
            {
                return Err("file fold called application on failed transport".into());
            }
            (false, t.code())
        }
        _ => return Err("file fold source/reference incomplete or rejected".into()),
    };
    Ok((application, exit))
}

//! Decode the repository-generated readonly-file acceptance fixture.
//! No host file identified by this fixture is ever opened.
use rable_x86_model::{
    DescriptorEvent, ElfFileObservation, FileClosePolicy, FileOpenOutcome, FileOpenPolicy,
    FilePolicy, FileReadPolicy, OpenFailure, model_linux_file_elf,
};
use std::{env, fs, io::Read, process::ExitCode};

fn observe(
    bytes: &[u8],
    policy: FilePolicy<'_>,
    expected: u64,
) -> Result<ElfFileObservation, String> {
    let obs = model_linux_file_elf(bytes, 5_000_000, policy)?;
    if obs.elf.exit_arg != expected || obs.elf.exit != expected as u8 {
        return Err(format!("expected {expected}, observed {:?}", obs));
    }
    let acquires = obs
        .descriptors
        .iter()
        .filter(|e| matches!(e, DescriptorEvent::Acquired(_)))
        .count();
    let releases = obs
        .descriptors
        .iter()
        .filter(|e| matches!(e, DescriptorEvent::Released { .. }))
        .count();
    if acquires != releases {
        return Err("unbalanced descriptor observations".into());
    }
    Ok(obs)
}

fn check() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let path = args
        .next()
        .ok_or("usage: check_readonly_file <trusted generated readonly-file ELF>")?;
    if args.next().is_some() {
        return Err("unexpected argument".into());
    }
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|f| f.take(16 * 1024 * 1024 + 1).read_to_end(&mut bytes))
        .map_err(|e| e.to_string())?;
    let base = FilePolicy {
        path: b"a",
        open: FileOpenPolicy::Opened,
        read: None,
        close: FileClosePolicy::Closed,
        allow_mmap_at_most: 1,
    };
    let mut cases = 0;
    let mut instructions = 0;
    let denied = observe(
        &bytes,
        FilePolicy {
            allow_mmap_at_most: 0,
            ..base
        },
        5,
    )?;
    if denied.open.is_some()
        || denied.read.is_some()
        || denied.close.is_some()
        || !denied.descriptors.is_empty()
    {
        return Err("initial reserve denial attempted file effect".into());
    }
    cases += 1;
    instructions += denied.elf.instructions;
    for failure in OpenFailure::ALL {
        let obs = observe(
            &bytes,
            FilePolicy {
                open: FileOpenPolicy::Deny(failure),
                ..base
            },
            3,
        )?;
        let open = obs.open.ok_or("missing denied open observation")?;
        if open.path != b"a"
            || open.outcome != FileOpenOutcome::Denied(failure)
            || obs.read.is_some()
            || obs.close.is_some()
        {
            return Err(format!("wrong denied-open trace for {failure:?}"));
        }
        cases += 1;
        instructions += obs.elf.instructions;
    }
    for read in (0..=u8::MAX)
        .map(FileReadPolicy::Data)
        .chain([FileReadPolicy::Eof, FileReadPolicy::Error])
    {
        for close in [FileClosePolicy::Closed, FileClosePolicy::Error] {
            let expected = if close == FileClosePolicy::Error {
                7
            } else {
                match read {
                    FileReadPolicy::Data(b'A') => 0,
                    FileReadPolicy::Data(0) => 8,
                    FileReadPolicy::Data(_) => 9,
                    FileReadPolicy::Eof => 1,
                    FileReadPolicy::Error => 2,
                }
            };
            let obs = observe(
                &bytes,
                FilePolicy {
                    read: Some(read),
                    close,
                    ..base
                },
                expected,
            )?;
            let open = obs.open.ok_or("missing successful open observation")?;
            let got = obs.read.ok_or("missing one-byte read observation")?;
            let prefix = match read {
                FileReadPolicy::Data(b) => vec![b],
                _ => vec![],
            };
            if open.path != b"a"
                || open.outcome != FileOpenOutcome::Opened
                || got.requested != 1
                || got.offset != 0
                || got.actual != prefix.len() as u64
                || got.response != read
                || got.prefix_after != prefix
                || obs.close != Some(close)
                || obs.descriptors.len() != 6
            {
                return Err(format!("wrong success trace for {read:?}, {close:?}"));
            }
            cases += 1;
            instructions += obs.elf.instructions;
        }
    }
    let err =
        model_linux_file_elf(&bytes, 5_000_000, base).expect_err("missing read reply must reject");
    if !err.contains("file read response missing") {
        return Err(err);
    }
    println!(
        "PASS {cases} decoded readonly-file policies; {instructions} modeled instructions; full returns and correlated host events"
    );
    Ok(())
}
fn main() -> ExitCode {
    match check() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

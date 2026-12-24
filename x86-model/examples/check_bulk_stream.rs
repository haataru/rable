//! Independent decoded observation of a trusted generated canonical bulk loop.
//! Compare the whole return and exact scheduled syscall trace, not a proof of
//! native buffer-content equivalence. Does not execute a host process.
use rable_x86_model::{
    BulkReadObservation, BulkResponseKind, BulkStdin, BulkStreamPolicy, MAX_BULK_BYTES,
    model_linux_bulk_stream_elf,
};
use std::{env, fs, io::Read, process::ExitCode};

fn compare(bytes: &[u8], n: u64, schedule: &[BulkStdin<'_>], limit: u64) -> Result<u64, String> {
    let mut total = 0;
    let mut reads = Vec::new();
    if limit >= n {
        for &response in schedule {
            if total == n {
                break;
            }
            let requested = n - total;
            let (response, status, data) = match response {
                BulkStdin::Data(data) => (BulkResponseKind::Data, 0, data),
                BulkStdin::Eof => (BulkResponseKind::Eof, 1, &[][..]),
                BulkStdin::Error => (BulkResponseKind::Error, 2, &[][..]),
            };
            let actual = data.len() as u64;
            if actual > requested || (status == 0 && actual == 0) {
                return Err("invalid positive response in oracle schedule".into());
            }
            reads.push(BulkReadObservation {
                response,
                requested,
                actual,
                status,
                bytes: data.to_vec(),
            });
            total += actual;
            if status != 0 {
                break;
            }
        }
        if total < n && reads.last().is_none_or(|r| r.status == 0) {
            return Err("oracle case omitted a required response".into());
        }
    }
    let observed = model_linux_bulk_stream_elf(
        bytes,
        5_000_000,
        BulkStreamPolicy {
            reads: schedule,
            max_bytes: n,
            allow_mmap_at_most: limit,
        },
    )?;
    if observed.elf.exit_arg != total
        || observed.elf.exit != total as u8
        || observed.total != total
        || observed.reads != reads
    {
        return Err(format!(
            "N={n}, allocation={limit}: decoded observation mismatch"
        ));
    }
    Ok(observed.elf.instructions)
}

fn check() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let path = args
        .next()
        .ok_or("usage: check_bulk_stream <trusted canonical bulk ELF> <N>")?;
    let n: u64 = args
        .next()
        .and_then(|s| s.to_str()?.parse().ok())
        .ok_or("expected canonical literal N in 0..=4096")?;
    if n > MAX_BULK_BYTES || args.next().is_some() {
        return Err("unsupported bound or extra arguments".into());
    }
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|f| f.take(16 * 1024 * 1024 + 1).read_to_end(&mut bytes))
        .map_err(|e| e.to_string())?;
    let data: Vec<_> = (0..n).map(|i| (i * 37) as u8).collect();
    let mut count = 0;
    let mut steps = 0;
    let mut run = |schedule: &[BulkStdin<'_>], limit| -> Result<(), String> {
        steps += compare(&bytes, n, schedule, limit)?;
        count += 1;
        Ok(())
    };
    run(&[BulkStdin::Data(&[255]), BulkStdin::Error], 0)?;
    let limit = 1024 * 1024;
    for terminal in [BulkStdin::Eof, BulkStdin::Error] {
        run(&[terminal, BulkStdin::Data(&[255])], limit)?;
        // Boundary lengths including a full-width return whose exit byte wraps.
        for len in [1, 2, 255, 256, 257, n / 2, n.saturating_sub(1), n] {
            if len > 0 && len <= n {
                run(&[BulkStdin::Data(&data[..len as usize]), terminal], limit)?;
            }
        }
        // Every one-byte response in sequence; includes all byte values at N>=256.
        let mut schedule: Vec<_> = data.chunks(1).map(BulkStdin::Data).collect();
        schedule.push(terminal);
        run(&schedule, limit)?;
        // Many deterministic short positive-transfer partitions.
        for width in [2, 3, 5, 7, 17, 63, 64, 65, 255, 256, 1024, 4096] {
            let mut schedule: Vec<_> = data.chunks(width).map(BulkStdin::Data).collect();
            schedule.push(terminal);
            run(&schedule, limit)?;
            if n > 1 {
                let mut short: Vec<_> = data[..n as usize - 1]
                    .chunks(width)
                    .map(BulkStdin::Data)
                    .collect();
                short.push(terminal);
                run(&short, limit)?;
            }
        }
    }
    if n > 0 {
        let err = model_linux_bulk_stream_elf(
            &bytes,
            5_000_000,
            BulkStreamPolicy {
                reads: &[],
                max_bytes: n,
                allow_mmap_at_most: limit,
            },
        )
        .expect_err("missing response cannot be a normal return");
        if !err.contains("schedule exhausted") {
            return Err(format!("unexpected missing-response rejection: {err}"));
        }
    }
    println!(
        "PASS {count} decoded bulk policies at N={n}; {steps} modeled instructions; full returns and exact read traces"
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

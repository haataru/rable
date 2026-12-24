//! Independent decoded oracle for a trusted generated canonical stream loop.
//! The program is never executed on the host. Return count and exact read
//! trace are checked, not the machine's internal initialized buffer contents.
use rable_x86_model::{MAX_STREAM_READS, Stdin, StreamPolicy, model_linux_stream_elf};
use std::{env, fs, io::Read, process::ExitCode};

fn compare(bytes: &[u8], n: u64, schedule: &[Stdin], limit: u64) -> Result<u64, String> {
    let mut expected = Vec::new();
    if limit >= n {
        for &response in schedule.iter().take(n as usize) {
            expected.push(response);
            if !matches!(response, Stdin::Byte(_)) {
                break;
            }
        }
        // Every ordinary sampled case must supply a terminal response or
        // all required bytes. Do not equate missing schedule with EOF.
        if (expected.len() as u64) < n
            && expected.last().is_none_or(|r| matches!(r, Stdin::Byte(_)))
        {
            return Err("oracle case omitted a required response".into());
        }
    }
    let count = expected
        .iter()
        .filter(|r| matches!(r, Stdin::Byte(_)))
        .count() as u64;
    let observed = model_linux_stream_elf(
        bytes,
        100_000,
        StreamPolicy {
            reads: schedule,
            max_reads: n,
            allow_mmap_at_most: limit,
        },
    )?;
    if observed.elf.exit_arg != count
        || observed.elf.exit != count as u8
        || observed.reads != expected
    {
        return Err(format!(
            "N={n} allocation={limit} schedule={schedule:?}: expected return {count}, reads {expected:?}; observed {observed:?}"
        ));
    }
    Ok(observed.elf.instructions)
}

fn check() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let path = args
        .next()
        .ok_or("usage: check_bounded_stream <trusted canonical stream ELF> <N>")?;
    let n: u64 = args
        .next()
        .and_then(|s| s.to_str()?.parse().ok())
        .ok_or("expected canonical literal N in 0..=64")?;
    if n > MAX_STREAM_READS || args.next().is_some() {
        return Err("unsupported bound or extra arguments".into());
    }
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|f| f.take(16 * 1024 * 1024 + 1).read_to_end(&mut bytes))
        .map_err(|e| e.to_string())?;
    let mut cases = 0;
    let mut instructions = 0;
    // Initial denial, including N=0, must not consume supplied input.
    instructions += compare(&bytes, n, &[Stdin::Byte(255), Stdin::Eof], 0)?;
    cases += 1;
    // All lengths and terminal responses. For the length-N case, terminal
    // and extra data are deliberately unused.
    for len in 0..=n {
        let data: Vec<_> = (0..len).map(|i| Stdin::Byte((i * 37) as u8)).collect();
        for terminal in [Stdin::Eof, Stdin::Error] {
            let mut schedule = data.clone();
            schedule.extend([terminal, Stdin::Byte(255)]);
            instructions += compare(&bytes, n, &schedule, 1024 * 1024)?;
            cases += 1;
        }
    }
    // Every possible first byte, including NUL and non-UTF8 byte values.
    for byte in 0..=u8::MAX {
        instructions += compare(&bytes, n, &[Stdin::Byte(byte), Stdin::Eof], 1024 * 1024)?;
        cases += 1;
    }
    // Positive N requires a concrete first response on the successful
    // allocation path. Missing it must not become a normal return.
    if n > 0 {
        let error = model_linux_stream_elf(
            &bytes,
            100_000,
            StreamPolicy {
                reads: &[],
                max_reads: n,
                allow_mmap_at_most: 1024 * 1024,
            },
        )
        .expect_err("missing response must not be a normal observation");
        if !error.contains("schedule exhausted") {
            return Err(format!("unexpected missing-response error: {error}"));
        }
    }
    println!(
        "PASS {cases} decoded stream policies at N={n}; {instructions} modeled instructions; full returns and exact read traces"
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

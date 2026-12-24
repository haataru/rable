//! Compare the repository's trusted generated echo fixture to its explicit
//! expected byte and exit values under every one-byte policy. No host execution.
use rable_x86_model::{Stdin, StdioPolicy, Stdout, WriteObservation, model_linux_stdio_elf};
use std::{env, fs, io::Read, process::ExitCode};

fn check() -> Result<(), String> {
    let path = env::args_os()
        .nth(1)
        .ok_or("usage: check_stdio_echo <trusted echo elf>")?;
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|f| f.take(16 * 1024 * 1024 + 1).read_to_end(&mut bytes))
        .map_err(|e| e.to_string())?;
    let mut count = 0;
    for input in (0..=u8::MAX)
        .map(Stdin::Byte)
        .chain([Stdin::Eof, Stdin::Error])
    {
        for stdout in [Stdout::Success, Stdout::Error] {
            let got = model_linux_stdio_elf(
                &bytes,
                100_000,
                StdioPolicy {
                    stdin: input,
                    stdout,
                    allow_mmap_at_most: None,
                },
            )?;
            let (exit, write) = match input {
                Stdin::Byte(byte) => (
                    if stdout == Stdout::Success { 0 } else { 3 },
                    Some(WriteObservation {
                        byte,
                        outcome: stdout,
                    }),
                ),
                Stdin::Eof => (1, None),
                Stdin::Error => (2, None),
            };
            let output = write
                .filter(|w| w.outcome == Stdout::Success)
                .map(|w| w.byte);
            if got.elf.exit_arg != exit
                || got.elf.exit != exit as u8
                || got.stdin != Some(input)
                || got.stdout != write
                || got.stdout_byte() != output
            {
                return Err(format!("policy {input:?}/{stdout:?}: unexpected {got:?}"));
            }
            count += 1;
        }
    }
    println!("PASS {count} decoded echo policies (full exit arguments and exact output)");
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

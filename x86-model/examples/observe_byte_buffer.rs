//! Inspect a trusted fixture under one deterministic allocation policy.
//! This does not execute the ELF on the host.
use rable_x86_model::model_linux_byte_buffer_elf;
use std::{env, fs, io::Read, process::ExitCode};

fn inspect() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let path = args
        .next()
        .ok_or("usage: observe_byte_buffer <elf> <instruction-budget> <largest-allowed-mmap>")?;
    let fuel = args
        .next()
        .and_then(|s| s.to_str()?.parse().ok())
        .ok_or("expected an unsigned instruction budget")?;
    let limit = args
        .next()
        .and_then(|s| s.to_str()?.parse().ok())
        .ok_or("expected an unsigned allocation limit")?;
    if args.next().is_some() {
        return Err("unexpected extra argument".into());
    }
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|f| f.take(16 * 1024 * 1024 + 1).read_to_end(&mut bytes))
        .map_err(|e| e.to_string())?;
    let result = model_linux_byte_buffer_elf(&bytes, fuel, limit)?;
    println!(
        "exit={} exit_arg={} instructions={}",
        result.exit, result.exit_arg, result.instructions
    );
    Ok(())
}
fn main() -> ExitCode {
    match inspect() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            ExitCode::FAILURE
        }
    }
}

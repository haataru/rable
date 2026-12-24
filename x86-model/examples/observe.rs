//! Inspect one trusted ELF fixture without executing it on the host.
use rable_x86_model::model_linux_elf;
use std::io::Read;
use std::{env, fs, process::ExitCode};

fn inspect() -> Result<(), String> {
    let mut args = env::args_os().skip(1);
    let path = args
        .next()
        .ok_or("usage: observe <elf> <instruction-budget>")?;
    let fuel: u64 = args
        .next()
        .and_then(|s| s.to_str()?.parse().ok())
        .ok_or("expected an unsigned instruction budget")?;
    if args.next().is_some() {
        return Err("usage: observe <elf> <instruction-budget>".into());
    }
    const MAX_IMAGE: u64 = 16 * 1024 * 1024;
    let mut bytes = Vec::new();
    fs::File::open(path)
        .and_then(|f| f.take(MAX_IMAGE + 1).read_to_end(&mut bytes))
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 > MAX_IMAGE {
        return Err("example accepts ELF fixtures up to 16 MiB".into());
    }
    let obs = model_linux_elf(&bytes, fuel)?;
    println!(
        "exit={} exit_arg={} instructions={}",
        obs.exit, obs.exit_arg, obs.instructions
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

use std::{env, path::Path, process::ExitCode};
use tessera::document::{Kind, check_file};

const USAGE: &str = "Usage: tessera check FILE.rproof|FILE.rmodule";

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let Some(command) = args.next() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    if (command == "--help" || command == "-h") && args.len() == 0 {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    if command != "check" || args.len() != 1 {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    }
    let file = args.next().expect("checked argument count");
    let path = Path::new(&file);
    let kind = match path.extension().and_then(|ext| ext.to_str()) {
        Some("rproof") => Kind::Theorem,
        Some("rmodule") => Kind::Module,
        _ => {
            eprintln!("{}: expected a .rproof or .rmodule file", path.display());
            return ExitCode::from(2);
        }
    };
    match check_file(path, kind) {
        Ok(summary) => {
            println!("{}", summary.describe(path));
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{}: {error}", path.display());
            ExitCode::FAILURE
        }
    }
}

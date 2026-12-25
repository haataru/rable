use std::{env, path::Path, process::ExitCode};
use tessera::document::{Kind, check_file};

const USAGE: &str = "Usage: tessera check FILE.rproof|FILE.rmodule";
const HELP: &str = "\
Check an explicit theorem (.rproof) or all declarations in a named module
(.rmodule). The input must be UTF-8.

Exit status:
  0  Checking succeeded, or help was displayed
  1  Input could not be checked successfully (including resource exhaustion)
  2  Invalid command line

Help: tessera --help or tessera check --help";

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1);
    let Some(command) = args.next() else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    if (command == "--help" || command == "-h") && args.len() == 0 {
        println!("{USAGE}\n\n{HELP}");
        return ExitCode::SUCCESS;
    }
    if command != "check" || args.len() != 1 {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    }
    let file = args.next().expect("checked argument count");
    if file == "--help" || file == "-h" {
        println!("{USAGE}\n\n{HELP}");
        return ExitCode::SUCCESS;
    }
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

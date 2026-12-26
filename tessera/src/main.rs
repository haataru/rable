mod report;

use std::{
    env,
    path::{Path, PathBuf},
    process::ExitCode,
};
use tessera::document::{Kind, check_file_detailed, check_module_files_detailed};

const USAGE: &str =
    "Usage: tessera check FILE.rproof|FILE.rmodule [--json] [--library LIBRARY.rmodule]...";
const HELP: &str = "\
Check an explicit theorem (.rproof) or all declarations in a named module
(.rmodule). The input must be UTF-8.

Use --json for a single structured document check result on stdout.
For a .rmodule only, repeat --library LIBRARY.rmodule to supply explicit
local sources. Libraries are rechecked in dependency order; each module
must select declarations with use. No library is discovered implicitly.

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
    if command != "check" {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    }
    let mut args = args.peekable();
    if args.len() == 1
        && args
            .peek()
            .is_some_and(|arg| arg == "--help" || arg == "-h")
    {
        println!("{USAGE}\n\n{HELP}");
        return ExitCode::SUCCESS;
    }
    let mut file = None;
    let mut json = false;
    let mut libraries = Vec::new();
    while let Some(arg) = args.next() {
        if arg == "--json" && !json {
            json = true;
        } else if arg == "--library" {
            let Some(library) = args.next().map(PathBuf::from) else {
                eprintln!("--library requires a .rmodule file");
                return ExitCode::from(2);
            };
            if library.extension().and_then(|ext| ext.to_str()) != Some("rmodule") {
                eprintln!("{}: --library requires a .rmodule file", library.display());
                return ExitCode::from(2);
            }
            libraries.push(library);
        } else if arg == "--json" || arg == "--help" || arg == "-h" || file.is_some() {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        } else {
            file = Some(arg);
        }
    }
    let Some(file) = file else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let path = Path::new(&file);
    let kind = match path.extension().and_then(|ext| ext.to_str()) {
        Some("rproof") => Kind::Theorem,
        Some("rmodule") => Kind::Module,
        _ => {
            eprintln!("{}: expected a .rproof or .rmodule file", path.display());
            return ExitCode::from(2);
        }
    };
    if kind == Kind::Theorem && !libraries.is_empty() {
        eprintln!("--library is only valid for a .rmodule client");
        return ExitCode::from(2);
    }
    let checked = if libraries.is_empty() {
        check_file_detailed(path, kind)
    } else {
        check_module_files_detailed(path, &libraries)
    };
    if json {
        println!("{}", report::json(path, kind, &checked));
        return if checked.is_ok() {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        };
    }
    match checked {
        Ok(summary) => {
            println!("{}", summary.describe(path));
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("{}: {}", path.display(), error.diagnostic);
            ExitCode::FAILURE
        }
    }
}

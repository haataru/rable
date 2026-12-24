//! An executable small-step CFG semantics. See SEMANTICS.md for the model's boundaries.
mod machine;
mod process;
pub use process::{
    ElfObservation, compare_linux_exit, compare_model_return, expected_linux_exit, model_linux_elf,
};

use rable_mir::Program;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    I64(i64),
    U64(u64),
    Bool(bool),
    Unit,
    Array(Vec<Value>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Returned(Value),
    Trapped(String),
    StepLimit,
}

/// Execute an entry with typed *values*, never host pointers. Fuel exhaustion is
/// inconclusive, and never an observed return or evidence of nontermination.
pub fn execute(program: &Program, entry: &str, args: &[Value], fuel: u64) -> Outcome {
    let mut matching = program.functions.iter().filter(|f| f.name == entry);
    let Some(function) = matching.next() else {
        return Outcome::Trapped(format!("no function named {entry}"));
    };
    if matching.next().is_some() {
        return Outcome::Trapped(format!("ambiguous function {entry}"));
    }
    match machine::invoke(function, args, fuel) {
        Ok(v) => Outcome::Returned(v),
        Err(machine::Stop::Limit) => Outcome::StepLimit,
        Err(machine::Stop::Trap(reason)) => Outcome::Trapped(reason),
    }
}

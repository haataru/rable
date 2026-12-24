mod config;
mod variants;
mod state;
mod operations;
mod consumer;
use crate::consumer::exercise as run_table;

#[verified]
#[total]
fn exercise(first: u16) -> u64
    ensures { result == cast::<u64>(first) + 41 }
{
    return run_table(first);
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    return exercise(1);
}

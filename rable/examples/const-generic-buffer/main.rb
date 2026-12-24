mod config;
mod types;
mod queue4;
mod other_capacities;
mod consumer;
use crate::consumer::exercise as run_buffers;

#[verified]
#[total]
fn exercise(first:u16) -> u64
    ensures { result == cast::<u64>(first) + 41 }
{
    return run_buffers(first);
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    return exercise(1);
}

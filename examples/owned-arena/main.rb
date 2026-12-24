mod config;
mod variants;
mod state;
mod operations;
mod consumer;
use crate::consumer::exercise as run_arena;
use crate::consumer::separate;

#[verified]
#[total]
fn exercise(first:u16) -> u64
    ensures { result == cast::<u64>(first) + 41 }
{
    assert(separate());
    return run_arena(first);
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    return exercise(1);
}

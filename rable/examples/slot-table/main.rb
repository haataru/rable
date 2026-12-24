mod config;
mod types;
mod table;
mod consumer;
use crate::types::Filled;
use crate::consumer::fill;
use crate::consumer::recycle;

#[verified]
#[total]
fn exercise(first: u16) -> u64
    ensures { result == cast::<u64>(first) + 41 }
{
    let filled: Filled = fill(first);
    let remembered: u16 = recycle(filled);
    return cast::<u64>(remembered) + 41;
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    return exercise(1);
}

mod config;
mod types;
mod queue4;
mod other_capacities;
mod consumer;
use crate::consumer::exercise;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 65576 }
{
    return exercise(65535);
}

mod config;
mod variants;
mod state;
mod operations;
mod consumer;
use crate::consumer::exercise;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 65576 }
{
    return exercise(65535);
}

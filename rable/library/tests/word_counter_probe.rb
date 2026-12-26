mod counter;
mod word_counter;
use crate::word_counter::elapsed;

// A scalar export per register width tests the actual specialized ABI.
#[verified]
#[total]
fn delta8(a:u8, b:u8) -> u64 { return elapsed::<u8>(a,b); }

#[verified]
#[total]
fn delta16(a:u16, b:u16) -> u64 { return elapsed::<u16>(a,b); }

#[verified]
#[total]
fn delta32(a:u32, b:u32) -> u64 { return elapsed::<u32>(a,b); }

#[verified]
#[total]
fn delta64(a:u64, b:u64) -> u64 { return elapsed::<u64>(a,b); }

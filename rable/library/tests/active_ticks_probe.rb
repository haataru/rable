mod counter;
mod intervals;
mod active_ticks;
use crate::active_ticks::account;

#[verified]
#[total]
fn activity_probe(previous:u64,current:u64,last:u64,start:u64,stop:u64,field:u64) -> u64 {
    if previous > last || current > last || start > stop { return 0; }
    let p = account(previous,current,last,start,stop);
    if field == 0 { return p.elapsed; }
    if field == 1 { return p.active; }
    return p.idle;
}

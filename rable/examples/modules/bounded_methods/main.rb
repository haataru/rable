mod ratings;
mod sample;
use crate::sample::Sample as Reading;

#[total]
fn main()->u64 {
    let n:Reading<u64> = new Reading<u64>{value: 297};
    let flag:Reading<bool> = new Reading<bool>{value: true};
    return n.measure() + flag.measure();
}

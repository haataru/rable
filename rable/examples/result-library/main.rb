mod stdlib;
mod arithmetic;
mod lookup;
mod consumer;

use crate::consumer::signed;
use crate::consumer::unsigned;
use crate::consumer::read_or;
use crate::consumer::result_flags;

#[verified]
#[total]
fn main() -> i64
    ensures { result == 42 }
{
    let a: [i64; 4] = [-10, 20, 42, 60];
    let lower: i16 = signed(-127, -1);
    let under: i16 = signed(-128, -1);
    let upper: i16 = signed(126, 1);
    let over: i16 = signed(127, 1);
    let uok: u32 = unsigned(65534, 1);
    let uover: u32 = unsigned(65535, 1);
    let present: i64 = read_or(&a[1..3], 1, -1);
    let absent: i64 = read_or(&a[1..3], 2, -1);
    let empty: i64 = read_or(&a[4..4], 0, -1);
    if lower == -128 && under == -1000 && upper == 127 && over == 1000 &&
       uok == 65535 && uover == 65536 && absent == -1 && empty == -1 && result_flags() {
        return present;
    }
    return 0;
}

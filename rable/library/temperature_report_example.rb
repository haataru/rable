mod outcome;
mod temperature_excursions;
mod temperature_report;
use crate::temperature_excursions::status;
use crate::temperature_report::format_status;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let code = status([-22,91,92,70],4,20,80);
    let r = format_status(code);
    assert(r.used == 8 && r.bytes[0] == 97 && r.bytes[1] == 98 &&
           r.bytes[2] == 111 && r.bytes[3] == 118 && r.bytes[4] == 101 &&
           r.bytes[5] == 32 && r.bytes[6] == 49 && r.bytes[7] == 10);
    return 42;
}

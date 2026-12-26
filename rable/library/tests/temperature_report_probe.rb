mod temperature_report;
use crate::temperature_report::format_status;

#[verified]
#[total]
fn sample(code:u64, field:u64) -> u64 {
    if code > 8 { return 255; }
    let line = format_status(code);
    if field >= 14 { return line.used; }
    return cast::<u64>(line.bytes[field]);
}

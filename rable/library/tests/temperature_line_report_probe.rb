mod temperature_report;
mod temperature_line_report;
use crate::temperature_line_report::format_line_status;

#[verified]
#[total]
fn exercise(code:u64, field:u64) -> u64 {
    let report = format_line_status(code);
    if field < 16 { return cast::<u64>(report.bytes[field]); }
    if field == 16 { return report.used; }
    if report.known { return 1; }
    return 0;
}

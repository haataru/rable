mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_line_transport;
mod temperature_excursions;
mod temperature_line_compact;
mod temperature_line_classification;
mod temperature_report;
mod temperature_line_report;
mod temperature_line_presentation;
use crate::temperature_line_classification::measurement_line_code;
use crate::temperature_line_compact::decode_compact_line_status;
use crate::temperature_line_presentation::Presentation;
use crate::temperature_line_presentation::present_line_code;

#[verified]
#[total]
fn field(p:Presentation, selector:u64) -> u64 {
    if selector == 0 { return p.code; }
    if selector == 1 { return cast::<u64>(p.compact); }
    if selector == 2 { return p.report.used; }
    if selector == 3 {
        if p.report.known { return 1; }
        return 0;
    }
    if selector == 4 { return p.lo; }
    if selector == 5 { return p.hi; }
    if selector < 22 { return cast::<u64>(p.report.bytes[selector-6]); }
    return 1024;
}

// Reject out-of-domain synthetic framing arguments in the test probe. Actual
// completed observations obey the classifier's ordinary preconditions.
#[verified]
#[total]
fn exercise_completed(lo:u64, hi:u64, used:u64, kind:u8, selector:u64) -> u64 {
    if kind > 4 || used > 16 { return 18446744073709551615; }
    if kind == 1 && used == 0 { return 18446744073709551615; }
    if kind == 2 && used != 0 { return 18446744073709551615; }
    if kind == 3 && used != 16 { return 18446744073709551615; }
    let code = measurement_line_code(lo,hi,used,kind);
    let p = present_line_code(code);
    assert(p.report.known);
    return field(p,selector);
}

#[verified]
#[total]
fn exercise_compact(compact:u8, selector:u64) -> u64 {
    let decoded = decode_compact_line_status(compact);
    let p = present_line_code(decoded.code);
    assert(p.report.known == decoded.known);
    assert(!decoded.known || p.compact == compact);
    assert(decoded.known || p.compact == 255);
    return field(p,selector);
}

mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_line_transport;
mod line_accumulator;
mod temperature_line_event;
mod temperature_tracker;
mod temperature_batch_tracker;
mod temperature_report;
mod temperature_line_report;
mod temperature_line_compact;
mod temperature_line_presentation;
mod temperature_stream_step;
use crate::temperature_tracker::Tracker;
use crate::temperature_tracker::start;
use crate::temperature_stream_step::advance_line;

#[verified]
#[total]
fn exercise(streak:i8,lo:u64,hi:u64,used:u64,kind:u8,selector:u64) -> u64 {
    if streak < -2 || streak > 2 || used > 16 || kind > 4 ||
        (kind == 1 && used == 0) || (kind == 2 && used != 0) || (kind == 3 && used != 16) { return 255; }
    let s = new Tracker {low:20,high:80,streak};
    let r = advance_line(s,lo,hi,used,kind);
    if selector == 0 { return cast::<u64>(r.status); }
    if selector == 1 { return cast::<u64>(r.next.streak+2); }
    if selector == 2 { return cast::<u64>(r.next.low); }
    if selector == 3 { return cast::<u64>(r.next.high); }
    if selector == 4 { if r.stop { return 1; } return 0; }
    if selector == 5 { return r.report.used; }
    if selector == 6 { return r.report.lo; }
    return r.report.hi;
}

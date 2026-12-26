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
fn main() -> u64
    ensures { result == 42 || result == 1 }
{
    // These are supplied completed observations, not actual stdin calls.
    let s = start(20,80);
    let a = advance_line(s,0x3139,0,2,0); // "91"
    let b = advance_line(a.next,0x3239,0,2,0); // "92"
    let c = advance_line(b.next,0x3339,0,2,0); // "93"
    let d = advance_line(c.next,0x3037,0,2,0); // "70"
    let e = advance_line(d.next,0x3139,0,2,0);
    let bad = advance_line(e.next,0x646162,0,3,0); // "bad"
    let f = advance_line(bad.next,0x3239,0,2,0);
    let g = advance_line(f.next,0x3339,0,2,1); // partial EOF
    // Separate empty-EOF case: do not resume after terminal partial EOF.
    let eof = advance_line(c.next,0,0,0,2);
    assert(eof.stop && eof.report.used == 0 && eof.next.streak == c.next.streak);
    if a.status == 0 && b.status == 2 && c.status == 0 && d.status == 0 &&
        e.status == 0 && bad.status == 64 && bad.next.streak == 0 &&
        f.status == 0 && g.status == 2 && g.stop && eof.status == 80 {
        return 42;
    }
    return 1;
}

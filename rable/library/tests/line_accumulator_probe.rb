mod line_accumulator;
mod temperature_line_transport;
use crate::line_accumulator::LineState;
use crate::line_accumulator::feed;
use crate::line_accumulator::finish;
use crate::temperature_line_transport::unpack_line_words;

// Translate the scalar test ABI into a valid partial state, not language I/O.
#[verified]
#[total]
fn observed(bytes:[u8;16], used:u64, overlong:bool, input:u64, field:u64) -> u64 {
    if used > 16 || (overlong && used != 16) || input > 256 { return 1024; }

    let mut at:u64 = 0;
    while at < 16
        invariant { at <= 16 }
        invariant { forall k:u64 in 0..16 { k >= at || k >= used || bytes[k] != 10 } }
        invariant { forall k:u64 in 0..16 { k >= at || k < used || bytes[k] == 0 } }
        decreases { 16-at }
    {
        if at < used {
            if bytes[at] == 10 { return 1024; }
        } else {
            if bytes[at] != 0 { return 1024; }
        }
        at = at+1;
    }
    let s = new LineState { bytes, used, overlong, ready:false };
    if input == 256 { return view(finish(s),field); }
    return view(feed(s,cast::<u8>(input)),field);
}

#[verified]
#[total]
fn view(r:LineState, field:u64) -> u64 {
    if field < 16 { return cast::<u64>(r.bytes[field]); }
    if field == 16 { return r.used; }
    if field == 17 {
        if r.overlong { return 1; }
        return 0;
    }
    if r.ready { return 1; }
    return 0;
}

#[verified]
#[total]
fn exercise(lo:u64, hi:u64, used:u64, overlong:bool, input:u64, field:u64) -> u64 {
    return observed(unpack_line_words(lo,hi),used,overlong,input,field);
}
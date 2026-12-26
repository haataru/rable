mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_line_transport;
mod line_accumulator;
use crate::outcome::Result;
use crate::temperature_line::Batch;
use crate::temperature_line::parse_line;
use crate::temperature_line::LINE_TOO_LONG;
use crate::temperature_line_transport::pack_line_prefix;
use crate::temperature_line_transport::unpack_line_words;
use crate::line_accumulator::LineState;
use crate::line_accumulator::feed;
use crate::line_accumulator::completed_transport_length;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 4 }
{
    let full = new LineState { bytes:[32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32],
                               used:16, overlong:false, ready:false };
    let ready = feed(feed(full,55),10);
    let extent = completed_transport_length(ready);
    assert(extent == 17);
    let p = pack_line_prefix(ready.bytes,extent);
    assert(p.too_long && p.used == 17 && p.lo == 0 && p.hi == 0);
    let src = unpack_line_words(p.lo,p.hi);
    let parsed = parse_line(src,p.used);
    assert(is_variant(parsed,Result::<Batch,u8>::Err) &&
        payload(parsed,Result::<Batch,u8>::Err,0) == LINE_TOO_LONG);
    return cast::<u64>(payload(parsed,Result::<Batch,u8>::Err,0));
}

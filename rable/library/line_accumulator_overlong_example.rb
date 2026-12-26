mod outcome;
mod line_accumulator;
mod temperature_token;
mod temperature_line;
mod temperature_line_event;
use crate::outcome::Result;
use crate::line_accumulator::LineState;
use crate::line_accumulator::feed;
use crate::temperature_line::Batch;
use crate::temperature_line_event::decode_completed;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 4 }
{
    // A valid 16-byte prefix containing only ASCII spaces. Its 17th data byte
    // must mark the line overlong, not turn that prefix into a valid empty batch.
    let full = new LineState { bytes:[32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32],
                               used:16, overlong:false, ready:false };
    let line = feed(feed(full,55),10);
    let decoded = decode_completed(line);
    match decoded {
        Result::<Batch,u8>::Ok(b) => { return 0; },
        Result::<Batch,u8>::Err(e) => { return cast::<u64>(e); },
    }
}

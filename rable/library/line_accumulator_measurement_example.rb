mod outcome;
mod line_accumulator;
mod temperature_token;
mod temperature_line;
mod temperature_line_event;
mod temperature_excursions;
use crate::outcome::Result;
use crate::line_accumulator::empty_line;
use crate::line_accumulator::feed;
use crate::line_accumulator::finish;
use crate::temperature_line::Batch;
use crate::temperature_line_event::decode_completed;
use crate::temperature_excursions::status;

#[verified]
#[total]
fn main() -> u64
    ensures { result <= 8 || (result >= 17 && result <= 20) }
{
    let s = feed(empty_line(),57);
    let s1 = feed(s,49);
    let s2 = feed(s1,32);
    let s3 = feed(s2,57);
    let s4 = feed(s3,50);
    let line = finish(s4);
    let decoded = decode_completed(line);
    match decoded {
        Result::<Batch,u8>::Ok(b) => { return status(b.readings,b.used,20,80); },
        Result::<Batch,u8>::Err(e) => { return 16+cast::<u64>(e); },
    }
}

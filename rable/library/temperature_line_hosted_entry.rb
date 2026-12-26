mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_line_transport;
mod temperature_excursions;
use crate::outcome::Result;
use crate::temperature_line::Batch;
use crate::temperature_line::parse_line;
use crate::temperature_line_transport::unpack_line_words;
use crate::temperature_excursions::status;

// Default calibration 20..80 tenths. Return alarm protocol 0..6 or
// typed line error 40001..40004. Host never supplies decoded numbers.
#[verified]
#[total]
fn line_status(lo:u64,hi:u64,used:u64) -> u64
    ensures { result <= 6 || (result >= 40001 && result <= 40004) }
    ensures { (result == 40004) == (used > 16) }
{
    let src = unpack_line_words(lo,hi);
    let parsed = parse_line(src,used);
    match parsed {
        Result::<Batch,u8>::Ok(batch) => {
            return status(batch.readings,batch.used,20,80);
        },
        Result::<Batch,u8>::Err(error) => {
            return 40000 + cast::<u64>(error);
        },
    }
}

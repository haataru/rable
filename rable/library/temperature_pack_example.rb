mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_line_transport;
mod line_accumulator;
mod temperature_excursions;
use crate::outcome::Result;
use crate::temperature_line::Batch;
use crate::temperature_line::parse_line;
use crate::temperature_line_transport::pack_line_prefix;
use crate::temperature_line_transport::unpack_line_words;
use crate::line_accumulator::empty_line;
use crate::line_accumulator::feed;
use crate::line_accumulator::finish;
use crate::line_accumulator::completed_transport_length;
use crate::temperature_excursions::status;

// Check the full mathematical byte-prefix roundtrip. Unused source suffix
// is not retained and overlong input cannot be passed to this helper.
#[verified]
#[total]
fn roundtrip(src:[u8;16], used:u64) -> [u8;16]
    requires { used <= 16 }
    ensures { forall k:u64 in 0..16 { k >= used || result[k] == src[k] } }
    ensures { forall k:u64 in 0..16 { k < used || result[k] == 0 } }
{
    let p = pack_line_prefix(src,used);
    return unpack_line_words(p.lo,p.hi);
}

#[verified]
#[total]
fn main() -> u64
    ensures { result <= 8 || (result >= 101 && result <= 104) }
{
    // One supplied line with 91,92. Real EOF completion is a separate concern.
    let s0 = empty_line();
    let s1 = feed(s0,57);
    let s2 = feed(s1,49);
    let s3 = feed(s2,32);
    let s4 = feed(s3,57);
    let s5 = feed(s4,50);
    let s = finish(s5);
    assert(s.ready && !s.overlong && s.used == 5);
    let used = completed_transport_length(s);
    let src = roundtrip(s.bytes,used);
    let line = parse_line(src,used);
    match line {
        Result::<Batch,u8>::Ok(batch) => { return status(batch.readings,batch.used,20,80); },
        Result::<Batch,u8>::Err(error) => { return 100+cast::<u64>(error); }
    }
}

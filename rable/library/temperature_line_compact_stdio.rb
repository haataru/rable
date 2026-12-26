// One bounded line, one compact scalar process result. This source currently
// uses the modeled line-read continuation gate, not a native stdin route.
mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_line_transport;
mod temperature_excursions;
mod temperature_line_compact;
use crate::outcome::Result;
use crate::temperature_line::Batch;
use crate::temperature_line::parse_line;
use crate::temperature_line_transport::unpack_line_words;
use crate::temperature_excursions::status;
use crate::temperature_line_compact::compact_line_status;

#[verified]
fn main() -> u64 effects [Io]
    ensures { result <= 255 }
    ensures { result <= 6 || (result >= 64 && result <= 67) || result == 80 || result == 81 }
{
    let mut lo:u64=0;
    let mut hi:u64=0;
    let mut used:u64=0;
    let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);
    if kind == 2 {
        assert(used == 0);
        return cast::<u64>(compact_line_status(50001));
    }
    if kind == 4 { return cast::<u64>(compact_line_status(50002)); }

    assert(kind == 0 || kind == 1 || kind == 3);
    if kind == 3 { assert(used == 16); used = 17; }
    assert((used > 16) == (kind == 3));
    let src = unpack_line_words(lo,hi);
    let parsed = parse_line(src,used);
    match parsed {
        Result::<Batch,u8>::Ok(batch) => {
            assert(kind != 3);
            return cast::<u64>(compact_line_status(status(batch.readings,batch.used,20,80)));
        },
        Result::<Batch,u8>::Err(error) => {
            assert((error == 4) == (kind == 3));
            return cast::<u64>(compact_line_status(40000+cast::<u64>(error)));
        },
    }
}

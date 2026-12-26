// Pure classification of an already supplied bounded-line observation. The
// terminal kind is data, not a host operation. The domain mirrors the ordinary
// continuation proof; packed words are deliberately allowed to range freely.
use crate::outcome::Result;
use crate::temperature_line::Batch;
use crate::temperature_line::parse_line;
use crate::temperature_line_transport::unpack_line_words;
use crate::temperature_excursions::status;

#[verified]
#[total]
pub fn measurement_line_code(lo:u64, hi:u64, used:u64, kind:u8) -> u64
    requires { kind <= 4 && used <= 16 }
    requires { kind != 1 || used > 0 }
    requires { kind != 2 || used == 0 }
    requires { kind != 3 || used == 16 }
    ensures { result <= 6 || (result >= 40001 && result <= 40004) || result == 50001 || result == 50002 }
    ensures { (result == 40004) == (kind == 3) }
    ensures { (result == 50001) == (kind == 2) }
    ensures { (result == 50002) == (kind == 4) }
{
    if kind == 2 { return 50001; }
    if kind == 4 { return 50002; }
    let mut extent:u64 = used;
    if kind == 3 { extent = 17; }
    let bytes = unpack_line_words(lo,hi);
    let parsed = parse_line(bytes,extent);
    match parsed {
        Result::<Batch,u8>::Ok(batch) => {
            return status(batch.readings,batch.used,20,80);
        },
        Result::<Batch,u8>::Err(error) => {
            return 40000 + cast::<u64>(error);
        },
    }
}

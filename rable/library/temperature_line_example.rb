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
#[verified] #[total]
fn main()->u64 ensures {result <= 8 || result == 9} {
    let decoded = parse_line([45,50,50,32,57,49,32,57,50,32,55,48,255,255,255,255],12);
    match decoded {
        Result::<Batch,u8>::Ok(b) => {return status(b.readings,b.used,20,80);},
        Result::<Batch,u8>::Err(e) => {return 9;},
    }
}

// Independent scalar ABI observation of a parsed batch; not an app input path.
#[verified] #[total]
fn exercise(lo:u64,hi:u64,used:u64,field:u64) -> i64 {
    let src = unpack_line_words(lo,hi);
    let decoded = parse_line(src,used);
    match decoded {
        Result::<Batch,u8>::Ok(b) => {
            if field == 0 {return cast::<i64>(b.used);}
            if field <= 4 {return cast::<i64>(b.readings[field-1]);}
            return cast::<i64>(status(b.readings,b.used,20,80));
        },
        Result::<Batch,u8>::Err(e) => {return 40000+cast::<i64>(e);},
    }
}

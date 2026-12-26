use crate::outcome::Result;
use crate::line_accumulator::LineState;
use crate::temperature_line::Batch;
use crate::temperature_line::parse_line;
use crate::temperature_line::LINE_TOO_LONG;
use crate::temperature_line::TOO_MANY_SAMPLES;
use crate::temperature_token::MALFORMED;
use crate::temperature_token::OUT_OF_RANGE;

// Never decode a truncated overlong line, even if its stored prefix would
// otherwise be a valid numerical batch.
#[verified]
#[total]
pub fn decode_completed(s:LineState) -> Result<Batch,u8>
    requires { s.ready && s.used <= 16 && (!s.overlong || s.used == 16) }
    ensures { (is_variant(result,Result::<Batch,u8>::Err) &&
        payload(result,Result::<Batch,u8>::Err,0) == LINE_TOO_LONG) == s.overlong }
    ensures { !is_variant(result,Result::<Batch,u8>::Err) ||
        payload(result,Result::<Batch,u8>::Err,0) == LINE_TOO_LONG ||
        payload(result,Result::<Batch,u8>::Err,0) == TOO_MANY_SAMPLES ||
        payload(result,Result::<Batch,u8>::Err,0) == MALFORMED ||
        payload(result,Result::<Batch,u8>::Err,0) == OUT_OF_RANGE }
    ensures { !is_variant(result,Result::<Batch,u8>::Ok) ||
        payload(result,Result::<Batch,u8>::Ok,0).used <= 4 }
{
    if s.overlong { return Result::<Batch,u8>::Err(LINE_TOO_LONG); }
    return parse_line(s.bytes,s.used);
}

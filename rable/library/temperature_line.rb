use crate::outcome::Result;
use crate::temperature_token::parse_tenths;
use crate::temperature_token::MALFORMED;
use crate::temperature_token::OUT_OF_RANGE;

// These are line errors in addition to the token errors 1 and 2.
pub const TOO_MANY_SAMPLES:u8 = 3;
pub const LINE_TOO_LONG:u8 = 4;
pub struct Batch { readings:[i16;4], used:u64 }

// Token scan over an already supplied bounded line. A token of length >6
// retains its actual length but only its first six bytes. The numeric
// decoder rejects that length; no truncation can masquerade as a value.
pub struct TokenSpan { start:u64, end:u64, bytes:[u8;6] }

#[verified]
#[total]
fn separator(b:u8) -> bool
    ensures { result == (b == 32 || b == 9 || b == 11 || b == 12 || b == 13) }
{
    return b == 32 || b == 9 || b == 11 || b == 12 || b == 13;
}

#[verified]
#[total]
pub fn next_token(src:[u8;16], used:u64, cursor:u64) -> TokenSpan
    requires { cursor <= used && used <= 16 }
    ensures { cursor <= result.start && result.start <= result.end && result.end <= used }
    ensures { result.start == used || result.start < result.end }
    ensures { forall k:u64 in 0..16 {
        k < cursor || k >= result.start ||
        src[k] == 32 || src[k] == 9 || src[k] == 11 || src[k] == 12 || src[k] == 13
    } }
    ensures { forall k:u64 in 0..16 {
        k < result.start || k >= result.end ||
        !(src[k] == 32 || src[k] == 9 || src[k] == 11 || src[k] == 12 || src[k] == 13)
    } }
    ensures { result.end == used ||
        src[result.end] == 32 || src[result.end] == 9 || src[result.end] == 11 ||
        src[result.end] == 12 || src[result.end] == 13 }
    ensures { forall k:u64 in 0..6 {
        k >= result.end-result.start || result.bytes[k] == src[result.start+k]
    } }
    ensures { forall k:u64 in 0..6 {
        k < result.end-result.start || result.bytes[k] == 0
    } }
{
    let mut at:u64 = cursor;
    while at < used
        invariant { cursor <= at && at <= used }
        invariant { forall k:u64 in 0..16 {
            k < cursor || k >= at ||
            src[k] == 32 || src[k] == 9 || src[k] == 11 || src[k] == 12 || src[k] == 13
        } }
        decreases { used-at }
    {
        let ws:bool = separator(src[at]);
        if !ws { break; }
        at = at+1;
    }
    let start:u64 = at;
    while at < used
        invariant { start <= at && at <= used }
        invariant { start == used || !(src[start] == 32 || src[start] == 9 || src[start] == 11 || src[start] == 12 || src[start] == 13) }
        invariant { forall k:u64 in 0..16 {
            k < start || k >= at ||
            !(src[k] == 32 || src[k] == 9 || src[k] == 11 || src[k] == 12 || src[k] == 13)
        } }
        decreases { used-at }
    {
        let ws:bool = separator(src[at]);
        if ws { break; }
        at = at+1;
    }
    let mut bytes:[u8;6] = [0,0,0,0,0,0];
    if at-start > 0 { bytes[0]=src[start]; }
    if at-start > 1 { bytes[1]=src[start+1]; }
    if at-start > 2 { bytes[2]=src[start+2]; }
    if at-start > 3 { bytes[3]=src[start+3]; }
    if at-start > 4 { bytes[4]=src[start+4]; }
    if at-start > 5 { bytes[5]=src[start+5]; }
    return new TokenSpan { start:start,end:at,bytes:bytes };
}

// Establish the numerical relation to the selected original line span.
// The scanner discharges the byte-prefix correspondence precondition.
#[verified]
#[total]
fn decode_selected(src:[u8;16], span:TokenSpan) -> Result<i16,u8>
    requires { span.start < span.end && span.end <= 16 }
    requires { forall k:u64 in 0..6 {
        k >= span.end-span.start || span.bytes[k] == src[span.start+k]
    } }
    ensures { !is_variant(result,Result::<i16,u8>::Ok) ||
        span.end-span.start <= 6 }
    ensures { forall k:u64 in 0..16 {
        !is_variant(result,Result::<i16,u8>::Ok) ||
        k < span.start || k >= span.end ||
        (k == span.start && (src[k] == 43 || src[k] == 45)) ||
        (src[k] >= 48 && src[k] <= 57)
    } }
    ensures { !is_variant(result,Result::<i16,u8>::Ok) ||
        ((src[span.start] == 43 || src[span.start] == 45) && span.end-span.start >= 2) ||
        (src[span.start] >= 48 && src[span.start] <= 57 && span.end-span.start <= 5) }
    ensures { !is_variant(result,Result::<i16,u8>::Err) ||
        payload(result,Result::<i16,u8>::Err,0) == MALFORMED ||
        payload(result,Result::<i16,u8>::Err,0) == OUT_OF_RANGE }
    ensures { span.end-span.start != 1 || !(src[span.start] != 43 && src[span.start] != 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[span.start]) - 48)) }
    ensures { span.end-span.start != 2 || !(src[span.start] != 43 && src[span.start] != 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[span.start]) - 48) * 10 + (cast::<i32>(src[span.start+1]) - 48)) }
    ensures { span.end-span.start != 3 || !(src[span.start] != 43 && src[span.start] != 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[span.start]) - 48) * 100 + (cast::<i32>(src[span.start+1]) - 48) * 10 + (cast::<i32>(src[span.start+2]) - 48)) }
    ensures { span.end-span.start != 4 || !(src[span.start] != 43 && src[span.start] != 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[span.start]) - 48) * 1000 + (cast::<i32>(src[span.start+1]) - 48) * 100 + (cast::<i32>(src[span.start+2]) - 48) * 10 + (cast::<i32>(src[span.start+3]) - 48)) }
    ensures { span.end-span.start != 5 || !(src[span.start] != 43 && src[span.start] != 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[span.start]) - 48) * 10000 + (cast::<i32>(src[span.start+1]) - 48) * 1000 + (cast::<i32>(src[span.start+2]) - 48) * 100 + (cast::<i32>(src[span.start+3]) - 48) * 10 + (cast::<i32>(src[span.start+4]) - 48)) }
    ensures { span.end-span.start != 2 || !(src[span.start] == 43) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[span.start+1]) - 48)) }
    ensures { span.end-span.start != 3 || !(src[span.start] == 43) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[span.start+1]) - 48) * 10 + (cast::<i32>(src[span.start+2]) - 48)) }
    ensures { span.end-span.start != 4 || !(src[span.start] == 43) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[span.start+1]) - 48) * 100 + (cast::<i32>(src[span.start+2]) - 48) * 10 + (cast::<i32>(src[span.start+3]) - 48)) }
    ensures { span.end-span.start != 5 || !(src[span.start] == 43) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[span.start+1]) - 48) * 1000 + (cast::<i32>(src[span.start+2]) - 48) * 100 + (cast::<i32>(src[span.start+3]) - 48) * 10 + (cast::<i32>(src[span.start+4]) - 48)) }
    ensures { span.end-span.start != 6 || !(src[span.start] == 43) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == ((cast::<i32>(src[span.start+1]) - 48) * 10000 + (cast::<i32>(src[span.start+2]) - 48) * 1000 + (cast::<i32>(src[span.start+3]) - 48) * 100 + (cast::<i32>(src[span.start+4]) - 48) * 10 + (cast::<i32>(src[span.start+5]) - 48)) }
    ensures { span.end-span.start != 2 || !(src[span.start] == 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == -((cast::<i32>(src[span.start+1]) - 48)) }
    ensures { span.end-span.start != 3 || !(src[span.start] == 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == -((cast::<i32>(src[span.start+1]) - 48) * 10 + (cast::<i32>(src[span.start+2]) - 48)) }
    ensures { span.end-span.start != 4 || !(src[span.start] == 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == -((cast::<i32>(src[span.start+1]) - 48) * 100 + (cast::<i32>(src[span.start+2]) - 48) * 10 + (cast::<i32>(src[span.start+3]) - 48)) }
    ensures { span.end-span.start != 5 || !(src[span.start] == 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == -((cast::<i32>(src[span.start+1]) - 48) * 1000 + (cast::<i32>(src[span.start+2]) - 48) * 100 + (cast::<i32>(src[span.start+3]) - 48) * 10 + (cast::<i32>(src[span.start+4]) - 48)) }
    ensures { span.end-span.start != 6 || !(src[span.start] == 45) || !is_variant(result,Result::<i16,u8>::Ok) ||
        cast::<i32>(payload(result,Result::<i16,u8>::Ok,0)) == -((cast::<i32>(src[span.start+1]) - 48) * 10000 + (cast::<i32>(src[span.start+2]) - 48) * 1000 + (cast::<i32>(src[span.start+3]) - 48) * 100 + (cast::<i32>(src[span.start+4]) - 48) * 10 + (cast::<i32>(src[span.start+5]) - 48)) }
{
    return parse_tenths(span.bytes,span.end-span.start);
}

pub struct Sample { start:u64, next:u64, found:bool, value:i16 }

// One ordinary pure scanner/decode step, separated from batch induction.
#[verified]
#[total]
pub fn next_sample(src:[u8;16], used:u64, cursor:u64) -> Result<Sample,u8>
    requires { cursor <= used && used <= 16 }
    ensures { !is_variant(result,Result::<Sample,u8>::Ok) ||
        cursor <= payload(result,Result::<Sample,u8>::Ok,0).next &&
        payload(result,Result::<Sample,u8>::Ok,0).next <= used }
    ensures { !is_variant(result,Result::<Sample,u8>::Ok) ||
        !payload(result,Result::<Sample,u8>::Ok,0).found ||
        cursor < payload(result,Result::<Sample,u8>::Ok,0).next }
    ensures { !is_variant(result,Result::<Sample,u8>::Ok) ||
        payload(result,Result::<Sample,u8>::Ok,0).found ||
        payload(result,Result::<Sample,u8>::Ok,0).next == used }
    ensures { !is_variant(result,Result::<Sample,u8>::Err) ||
        payload(result,Result::<Sample,u8>::Err,0) == MALFORMED ||
        payload(result,Result::<Sample,u8>::Err,0) == OUT_OF_RANGE }
    ensures { (is_variant(result,Result::<Sample,u8>::Ok) &&
        !payload(result,Result::<Sample,u8>::Ok,0).found) ==
        (forall k:u64 in 0..16 { k < cursor || k >= used ||
            src[k] == 32 || src[k] == 9 || src[k] == 11 || src[k] == 12 || src[k] == 13 }) }
    ensures { !is_variant(result,Result::<Sample,u8>::Ok) ||
        cursor <= payload(result,Result::<Sample,u8>::Ok,0).start &&
        payload(result,Result::<Sample,u8>::Ok,0).start <= payload(result,Result::<Sample,u8>::Ok,0).next }
    ensures { !is_variant(result,Result::<Sample,u8>::Ok) ||
        !payload(result,Result::<Sample,u8>::Ok,0).found ||
        payload(result,Result::<Sample,u8>::Ok,0).start < payload(result,Result::<Sample,u8>::Ok,0).next &&
        payload(result,Result::<Sample,u8>::Ok,0).next - payload(result,Result::<Sample,u8>::Ok,0).start <= 6 }
    ensures { forall k:u64 in 0..16 {
        !is_variant(result,Result::<Sample,u8>::Ok) ||
        !payload(result,Result::<Sample,u8>::Ok,0).found ||
        k < payload(result,Result::<Sample,u8>::Ok,0).start ||
        k >= payload(result,Result::<Sample,u8>::Ok,0).next ||
        (k == payload(result,Result::<Sample,u8>::Ok,0).start && (src[k] == 43 || src[k] == 45)) ||
        (src[k] >= 48 && src[k] <= 57)
    } }
    ensures { !is_variant(result,Result::<Sample,u8>::Ok) ||
        !payload(result,Result::<Sample,u8>::Ok,0).found ||
        payload(result,Result::<Sample,u8>::Ok,0).start >= 16 ||
        payload(result,Result::<Sample,u8>::Ok,0).next != payload(result,Result::<Sample,u8>::Ok,0).start + 1 ||
        payload(result,Result::<Sample,u8>::Ok,0).value ==
            cast::<i16>(src[payload(result,Result::<Sample,u8>::Ok,0).start]) - 48 }
{
    let token = next_token(src,used,cursor);
    if token.start == used {
        return Result::<Sample,u8>::Ok(new Sample {start:used,next:used,found:false,value:0});
    }
    let decoded = decode_selected(src,token);
    match decoded {
        Result::<i16,u8>::Ok(v) => {
            return Result::<Sample,u8>::Ok(new Sample {start:token.start,next:token.end,found:true,value:v});
        },
        Result::<i16,u8>::Err(e) => {return Result::<Sample,u8>::Err(e);},
    }
}
// Do not stop scanning at the fifth valid token: a later invalid token
// retains its numeric syntax/range error. The first bad token wins.
#[verified]
#[total]
pub fn parse_line(src:[u8;16], used:u64) -> Result<Batch,u8>
    ensures { (is_variant(result,Result::<Batch,u8>::Err) &&
        payload(result,Result::<Batch,u8>::Err,0) == LINE_TOO_LONG) == (used > 16) }
    ensures { !is_variant(result,Result::<Batch,u8>::Err) ||
        payload(result,Result::<Batch,u8>::Err,0) == LINE_TOO_LONG ||
        payload(result,Result::<Batch,u8>::Err,0) == TOO_MANY_SAMPLES ||
        payload(result,Result::<Batch,u8>::Err,0) == MALFORMED ||
        payload(result,Result::<Batch,u8>::Err,0) == OUT_OF_RANGE }
    ensures { !is_variant(result,Result::<Batch,u8>::Ok) ||
        payload(result,Result::<Batch,u8>::Ok,0).used <= 4 &&
        payload(result,Result::<Batch,u8>::Ok,0).used <= used }
    ensures { forall k:u64 in 0..4 {
        !is_variant(result,Result::<Batch,u8>::Ok) ||
        k < payload(result,Result::<Batch,u8>::Ok,0).used ||
        payload(result,Result::<Batch,u8>::Ok,0).readings[k] == 0
    } }
    ensures { used != 0 || (is_variant(result,Result::<Batch,u8>::Ok) &&
        payload(result,Result::<Batch,u8>::Ok,0).used == 0) }
{
    if used > 16 { return Result::<Batch,u8>::Err(LINE_TOO_LONG); }
    let mut at:u64 = 0;
    let mut count:u64 = 0;
    let mut readings:[i16;4] = [0,0,0,0];
    while at < used
        invariant { at <= used && count <= at }
        invariant { forall k:u64 in 0..4 { k < count || readings[k] == 0 } }
        decreases { used-at }
    {
        let decoded = next_sample(src,used,at);
        match decoded {
            Result::<Sample,u8>::Ok(step) => {
                if !step.found { break; }
                if count < 4 { readings[count]=step.value; }
                count = count+1;
                at = step.next;
            },
            Result::<Sample,u8>::Err(e) => { return Result::<Batch,u8>::Err(e); },
        }
    }
    if count > 4 { return Result::<Batch,u8>::Err(TOO_MANY_SAMPLES); }
    return Result::<Batch,u8>::Ok(new Batch { readings:readings,used:count });
}

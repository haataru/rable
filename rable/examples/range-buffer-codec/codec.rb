use crate::format::VERSION;
use crate::format::PAYLOAD_LEN;
use crate::format::LEN;
use crate::format::ENVELOPE;
use crate::format::Reading;
use crate::format::Result;

#[verified]
#[total]
fn checksum(data:&[u8]) -> u16
    requires { (*data).len() == LEN }
    ensures { result == cast::<u16>(old(*data)[0]) + cast::<u16>(old(*data)[1]) +
        cast::<u16>(old(*data)[2]) + cast::<u16>(old(*data)[3]) + cast::<u16>(old(*data)[4]) }
    ensures { result <= 1275 }
{
    let mut sum:u16 = 0;
    for i:u64 in 0..5
        invariant { sum <= 1275 && i <= 5 }
        invariant { i != 0 || sum == 0 }
        invariant { i != 1 || sum == cast::<u16>((*data)[0]) }
        invariant { i != 2 || sum == cast::<u16>((*data)[0]) + cast::<u16>((*data)[1]) }
        invariant { i != 3 || sum == cast::<u16>((*data)[0]) + cast::<u16>((*data)[1]) + cast::<u16>((*data)[2]) }
        invariant { i != 4 || sum == cast::<u16>((*data)[0]) + cast::<u16>((*data)[1]) + cast::<u16>((*data)[2]) + cast::<u16>((*data)[3]) }
        invariant { i != 5 || sum == cast::<u16>((*data)[0]) + cast::<u16>((*data)[1]) + cast::<u16>((*data)[2]) + cast::<u16>((*data)[3]) + cast::<u16>((*data)[4]) }
    {
        sum = sum + cast::<u16>((*data)[i]);
    }
    return sum;
}

#[verified]
#[total]
pub fn encode(r:Reading) -> [u8;LEN]
    requires { r.flags <= 7 }
    ensures { result[0] == VERSION && result[1] == PAYLOAD_LEN && result[4] == old(r).flags }
    ensures { cast::<u16>(result[2]) * 256 + cast::<u16>(result[3]) == old(r).value }
    ensures { cast::<u16>(result[5]) + cast::<u16>(result[6]) * 256 ==
        cast::<u16>(result[0]) + cast::<u16>(result[1]) + cast::<u16>(result[2]) +
        cast::<u16>(result[3]) + cast::<u16>(result[4]) }
{
    let mut bytes:[u8;LEN] = [
        VERSION, PAYLOAD_LEN, cast::<u8>(r.value / 256), cast::<u8>(r.value % 256), r.flags, 0, 0
    ];
    let sum:u16 = checksum(&bytes[0..LEN]);
    bytes[5] = cast::<u8>(sum % 256);
    bytes[6] = cast::<u8>(sum / 256);
    return bytes;
}

// Exact acceptance: length first, then version, payload length, reserved
// flag range and checksum. Invalid ordinary data is a typed Err, not a trap.
#[verified]
#[total]
pub fn decode(data:&[u8]) -> Result<Reading,bool>
    ensures { is_variant(result,Result::<Reading,bool>::Ok) ==
        ((*data).len() == LEN && old(*data)[0] == VERSION &&
         old(*data)[1] == PAYLOAD_LEN && old(*data)[4] <= 7 &&
         cast::<u16>(old(*data)[5]) + cast::<u16>(old(*data)[6]) * 256 ==
           cast::<u16>(old(*data)[0]) + cast::<u16>(old(*data)[1]) +
           cast::<u16>(old(*data)[2]) + cast::<u16>(old(*data)[3]) + cast::<u16>(old(*data)[4])) }
    ensures { !is_variant(result,Result::<Reading,bool>::Ok) ||
        (payload(result,Result::<Reading,bool>::Ok,0).value ==
            cast::<u16>(old(*data)[2]) * 256 + cast::<u16>(old(*data)[3]) &&
         payload(result,Result::<Reading,bool>::Ok,0).flags == old(*data)[4]) }
    ensures { !is_variant(result,Result::<Reading,bool>::Err) || payload(result,Result::<Reading,bool>::Err,0) }
{
    if (*data).len() != LEN { return Result::<Reading,bool>::Err(true); }
    if (*data)[0] != VERSION || (*data)[1] != PAYLOAD_LEN || (*data)[4] > 7 {
        return Result::<Reading,bool>::Err(true);
    }
    let expected:u16 = checksum(data);
    let supplied:u16 = cast::<u16>((*data)[5]) + cast::<u16>((*data)[6]) * 256;
    if supplied != expected { return Result::<Reading,bool>::Err(true); }
    let value:u16 = cast::<u16>((*data)[2]) * 256 + cast::<u16>((*data)[3]);
    return Result::<Reading,bool>::Ok(new Reading { value:value, flags:(*data)[4] });
}

// Put the encoded record into an owned envelope. Exact frame applies to
// both surrounding bytes, independently of record content and offset.
#[verified]
#[total]
pub fn place(dst:[u8;ENVELOPE], bytes:[u8;LEN], offset:u64) -> [u8;ENVELOPE]
    requires { offset <= ENVELOPE - LEN }
    ensures { forall k:u64 in 0..LEN { result[offset+k] == old(bytes)[k] } }
    ensures { forall k:u64 in 0..ENVELOPE {
        (k >= offset && k < offset + LEN) || result[k] == old(dst)[k]
    } }
{
    let mut out:[u8;ENVELOPE] = dst;
    for i:u64 in 0..LEN
        invariant { i <= LEN }
        invariant { forall k:u64 in 0..i { out[offset+k] == bytes[k] } }
        invariant { forall k:u64 in 0..ENVELOPE {
            (k >= offset && k < offset+i) || out[k] == dst[k]
        } }
    {
        out[offset+i] = bytes[i];
    }
    return out;
}

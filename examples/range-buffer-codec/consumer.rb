use crate::format::LEN;
use crate::format::ENVELOPE;
use crate::format::Reading;
use crate::format::Result;
use crate::codec::encode;
use crate::codec::decode;
use crate::codec::place;

#[verified]
#[total]
pub fn roundtrip(r:Reading) -> Reading
    requires { r.flags <= 7 }
    ensures { result.value == old(r).value && result.flags == old(r).flags }
{
    let bytes:[u8;LEN] = encode(r);
    let before:[u8;ENVELOPE] = [170,0,0,0,0,0,0,0,187];
    let envelope:[u8;ENVELOPE] = place(before,bytes,1);
    assert(envelope[0] == 170 && envelope[8] == 187);
    let parsed:Result<Reading,bool> = decode(&envelope[1..8]);
    assert(is_variant(parsed,Result::<Reading,bool>::Ok));
    return payload(parsed,Result::<Reading,bool>::Ok,0);
}

#[verified]
#[total]
pub fn invalid_examples() -> bool
    ensures { result }
{
    let r:Reading = new Reading { value:42,flags:3 };
    let valid:[u8;LEN] = encode(r);
    let short:Result<Reading,bool> = decode(&valid[0..6]);
    let empty:Result<Reading,bool> = decode(&valid[0..0]);
    let long:[u8;8] = [1,3,0,42,3,49,0,0];
    let trailing:Result<Reading,bool> = decode(&long[0..8]);
    let mut bad:[u8;LEN] = valid;
    bad[0] = 2;
    let version:Result<Reading,bool> = decode(&bad[0..LEN]);
    bad = valid;
    bad[1] = 2;
    let length:Result<Reading,bool> = decode(&bad[0..LEN]);
    bad = valid;
    bad[4] = 8;
    let flag:Result<Reading,bool> = decode(&bad[0..LEN]);
    bad = valid;
    bad[5] = 0;
    bad[6] = 0;
    let sum:Result<Reading,bool> = decode(&bad[0..LEN]);
    return is_variant(short,Result::<Reading,bool>::Err) &&
           is_variant(empty,Result::<Reading,bool>::Err) &&
           is_variant(trailing,Result::<Reading,bool>::Err) &&
           is_variant(version,Result::<Reading,bool>::Err) &&
           is_variant(length,Result::<Reading,bool>::Err) &&
           is_variant(flag,Result::<Reading,bool>::Err) &&
           is_variant(sum,Result::<Reading,bool>::Err);
}

#[verified]
#[total]
pub fn observed(r:Reading) -> u64
    requires { r.flags <= 7 }
    ensures { result <= 72057594037927935 }
{
    let parsed:Reading = roundtrip(r);
    let bytes:[u8;LEN] = encode(parsed);
    // Packed scalar for the C test harness; the codec itself uses bytes.
    return cast::<u64>(bytes[0]) + cast::<u64>(bytes[1])*256 +
           cast::<u64>(bytes[2])*65536 + cast::<u64>(bytes[3])*16777216 +
           cast::<u64>(bytes[4])*4294967296 + cast::<u64>(bytes[5])*1099511627776 +
           cast::<u64>(bytes[6])*281474976710656;
}

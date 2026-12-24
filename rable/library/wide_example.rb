mod outcome;
mod text;
mod wide_decimal;
use crate::outcome::Result;
use crate::wide_decimal::Decimal20;
use crate::wide_decimal::DecimalParts;
use crate::wide_decimal::normalize;
use crate::wide_decimal::decode_parts;
use crate::wide_decimal::combine;
use crate::wide_decimal::roundtrip;
#[verified]
#[total]
fn main() -> u64
    ensures { result == 18446744073709551615 }
{
    let raw: [u8;20] = [49,56,52,52,54,55,52,52,48,55,51,55,48,57,53,53,49,54,49,53];
    let p:Result<Decimal20,u8> = normalize(&raw[0..20]);
    assert(is_variant(p,Result::<Decimal20,u8>::Ok));
    let r:Result<DecimalParts,u8> = decode_parts(payload(p,Result::<Decimal20,u8>::Ok,0));
    assert(is_variant(r,Result::<DecimalParts,u8>::Ok));
    let v:Result<u64,u8> = combine(payload(r,Result::<DecimalParts,u8>::Ok,0));
    assert(is_variant(v,Result::<u64,u8>::Ok));
    return roundtrip(payload(v,Result::<u64,u8>::Ok,0));
}

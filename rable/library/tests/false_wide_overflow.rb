mod outcome;
mod text;
mod wide_decimal;
use crate::outcome::Result;
use crate::wide_decimal::DecimalParts;
use crate::wide_decimal::combine;

#[verified]
#[total]
fn main() -> bool
    ensures { result }
{
    let p:DecimalParts = new DecimalParts { g0:1844,g1:6744,g2:737,g3:955,g4:1616 };
    let value:Result<u64,u8> = combine(p);
    return is_variant(value,Result::<u64,u8>::Ok);
}

mod outcome;
mod text;
use crate::outcome::Result;
use crate::text::decimal::decimal_octet;
use crate::text::utf8::utf8_valid_up_to;

// Host tests transport scalar bytes only. No raw pointer enters Rable.
#[verified]
#[total]
fn decimal(a: u8, b: u8, c: u8, d: u8, n: u64) -> u64
{
    if n > 4 { return 0; }
    let bytes: [u8; 4] = [a,b,c,d];
    let r: Result<u8,u8> = decimal_octet(&bytes[0..n]);
    match r {
        Result::<u8,u8>::Ok(v) => { return cast::<u64>(v); },
        Result::<u8,u8>::Err(e) => { return 256 + cast::<u64>(e); },
    }
}

#[verified]
#[total]
fn utf8(a: u8, b: u8, c: u8, d: u8, n: u64) -> u64
    ensures { result <= n }
{
    if n > 4 { return 0; }
    let bytes: [u8; 4] = [a,b,c,d];
    return utf8_valid_up_to(&bytes[0..n]);
}

#[verified]
#[total]
fn main() -> u64 { return 0; }

use crate::outcome::Result;
use crate::text::decimal::EMPTY;
use crate::text::decimal::TOO_LONG;
use crate::text::decimal::NOT_DIGIT;
use crate::text::decimal::OVERFLOW;

pub struct Decimal20 { digits: [u8; 20] }
// Groups are base - 10000 limbs (big endian). Exposing these alongside the
// value lets the verifier express the complete mathematical relation in
// small obligations instead of one huge polynomial.
pub struct DecimalParts { g0: u16, g1: u16, g2: u16, g3: u16, g4: u16 }

#[verified]
#[total]
fn group(a: u8, b: u8, c: u8, d: u8) -> u16
    requires { a >= 48 && a <= 57 && b >= 48 && b <= 57 }
    requires { c >= 48 && c <= 57 && d >= 48 && d <= 57 }
    ensures { result <= 9999 }
    ensures { result == (cast::<u16>(a) - 48) * 1000 + (cast::<u16>(b) - 48) * 100 + (cast::<u16>(c) - 48) * 10 +
               cast::<u16>(d) - 48 }
{
    return cast::<u16>(a - 48) * 1000 + cast::<u16>(b - 48) * 100 + cast::<u16>(c - 48) * 10 +
               cast::<u16>(d - 48);
}

#[verified]
#[total]
pub fn combine(p: DecimalParts) -> Result<u64, u8>
    requires { p.g0 <= 9999 && p.g1 <= 9999 && p.g2 <= 9999 && p.g3 <= 9999 && p.g4 <= 9999 }
    ensures { is_variant(result, Result::<u64, u8>::Ok) ==
               (cast::<u64>(p.g0) * 10000000000000000 + cast::<u64>(p.g1) * 1000000000000 +
               cast::<u64>(p.g2) * 100000000 + cast::<u64>(p.g3) * 10000 +
               cast::<u64>(p.g4) <= 18446744073709551615) }
    ensures { !is_variant(result, Result::<u64, u8>::Ok) ||
               payload(result, Result::<u64, u8>::Ok, 0) == cast::<u64>(p.g0) * 10000000000000000 +
               cast::<u64>(p.g1) * 1000000000000 + cast::<u64>(p.g2) * 100000000 + cast::<u64>(p.g3) * 10000 +
               cast::<u64>(p.g4) }
    ensures { !is_variant(result, Result::<u64, u8>::Err) ||
               payload(result, Result::<u64, u8>::Err, 0) == OVERFLOW }
{
    let first: u64 = cast::<u64>(p.g0) * 1000000000000 + cast::<u64>(p.g1) * 100000000 +
               cast::<u64>(p.g2) * 10000 + cast::<u64>(p.g3);
    let last: u64 = cast::<u64>(p.g4);
    if first > 1844674407370955 || (first == 1844674407370955 && last > 1615) {
        return Result::<u64, u8>::Err(OVERFLOW);
    }
    return Result::<u64, u8>::Ok(first * 10000 + last);
}

#[verified]
#[total]
pub fn decode_parts(src: Decimal20) -> Result<DecimalParts, u8>
    ensures { is_variant(result, Result::<DecimalParts, u8>::Err) ==
               (exists i: u64 in 0..20 { src.digits[i] < 48 || src.digits[i] > 57 }) }
    ensures { !is_variant(result, Result::<DecimalParts, u8>::Err) ||
               payload(result, Result::<DecimalParts, u8>::Err, 0) == NOT_DIGIT }
    ensures { !is_variant(result, Result::<DecimalParts, u8>::Ok) ||
               payload(result, Result::<DecimalParts, u8>::Ok, 0).g0 == (cast::<u16>(src.digits[0]) - 48) * 1000 +
               (cast::<u16>(src.digits[1]) - 48) * 100 + (cast::<u16>(src.digits[2]) - 48) * 10 +
               (cast::<u16>(src.digits[3]) - 48) }
    ensures { !is_variant(result, Result::<DecimalParts, u8>::Ok) ||
               payload(result, Result::<DecimalParts, u8>::Ok, 0).g0 <= 9999 }
    ensures { !is_variant(result, Result::<DecimalParts, u8>::Ok) ||
               payload(result, Result::<DecimalParts, u8>::Ok, 0).g1 == (cast::<u16>(src.digits[4]) - 48) * 1000 +
               (cast::<u16>(src.digits[5]) - 48) * 100 + (cast::<u16>(src.digits[6]) - 48) * 10 +
               (cast::<u16>(src.digits[7]) - 48) }
    ensures { !is_variant(result, Result::<DecimalParts, u8>::Ok) ||
               payload(result, Result::<DecimalParts, u8>::Ok, 0).g1 <= 9999 }
    ensures { !is_variant(result, Result::<DecimalParts, u8>::Ok) ||
               payload(result, Result::<DecimalParts, u8>::Ok, 0).g2 == (cast::<u16>(src.digits[8]) - 48) * 1000 +
               (cast::<u16>(src.digits[9]) - 48) * 100 + (cast::<u16>(src.digits[10]) - 48) * 10 +
               (cast::<u16>(src.digits[11]) - 48) }
    ensures { !is_variant(result, Result::<DecimalParts, u8>::Ok) ||
               payload(result, Result::<DecimalParts, u8>::Ok, 0).g2 <= 9999 }
    ensures { !is_variant(result, Result::<DecimalParts, u8>::Ok) ||
               payload(result, Result::<DecimalParts, u8>::Ok, 0).g3 == (cast::<u16>(src.digits[12]) - 48) * 1000 +
               (cast::<u16>(src.digits[13]) - 48) * 100 + (cast::<u16>(src.digits[14]) - 48) * 10 +
               (cast::<u16>(src.digits[15]) - 48) }
    ensures { !is_variant(result, Result::<DecimalParts, u8>::Ok) ||
               payload(result, Result::<DecimalParts, u8>::Ok, 0).g3 <= 9999 }
    ensures { !is_variant(result, Result::<DecimalParts, u8>::Ok) ||
               payload(result, Result::<DecimalParts, u8>::Ok, 0).g4 == (cast::<u16>(src.digits[16]) - 48) * 1000 +
               (cast::<u16>(src.digits[17]) - 48) * 100 + (cast::<u16>(src.digits[18]) - 48) * 10 +
               (cast::<u16>(src.digits[19]) - 48) }
    ensures { !is_variant(result, Result::<DecimalParts, u8>::Ok) ||
               payload(result, Result::<DecimalParts, u8>::Ok, 0).g4 <= 9999 }
{
    let mut i: u64 = 0;
    while i < 20
        invariant { i <= 20 }
        invariant { forall k: u64 in 0..20 { k >= i || (src.digits[k] >= 48 && src.digits[k] <= 57) } }
        decreases { 20 - i }
    {
        if src.digits[i] < 48 || src.digits[i] > 57 { return Result::<DecimalParts, u8>::Err(NOT_DIGIT); }
        i = i + 1;
    }
    let g0: u16 = group(src.digits[0], src.digits[1], src.digits[2], src.digits[3]);
    let g1: u16 = group(src.digits[4], src.digits[5], src.digits[6], src.digits[7]);
    let g2: u16 = group(src.digits[8], src.digits[9], src.digits[10], src.digits[11]);
    let g3: u16 = group(src.digits[12], src.digits[13], src.digits[14], src.digits[15]);
    let g4: u16 = group(src.digits[16], src.digits[17], src.digits[18], src.digits[19]);
    return Result::<DecimalParts, u8>::Ok(new DecimalParts { g0: g0, g1: g1, g2: g2, g3: g3, g4: g4 });
}

#[verified]
#[total]
fn pad_at(src: &[u8], i: u64) -> u8
    requires { (*src).len() <= 20 && i < 20 }
    ensures { i >= 20 - old(*src).len() || result == 48 }
    ensures { i < 20 - old(*src).len() || result == old(*src)[i - (20 - old(*src).len())] }
{
    let base: u64 = 20 - (*src).len();
    if i < base { return 48; }
    return (*src)[i-base];
}

#[verified]
#[total]
pub fn normalize(src: &[u8]) -> Result<Decimal20, u8>
    ensures { is_variant(result, Result::<Decimal20, u8>::Ok) == (old(*src).len() > 0 && old(*src).len() <= 20) }
    ensures { !is_variant(result, Result::<Decimal20, u8>::Err) ||
               ((old(*src).len() == 0 && payload(result, Result::<Decimal20, u8>::Err, 0) == EMPTY) ||
               (old(*src).len() > 20 && payload(result, Result::<Decimal20, u8>::Err, 0) == TOO_LONG)) }
    ensures { !is_variant(result, Result::<Decimal20, u8>::Ok) || (forall k: u64 in 0..20 {
               k >= 20 - old(*src).len() || payload(result, Result::<Decimal20, u8>::Ok, 0).digits[k] == 48 }) }
    ensures { !is_variant(result, Result::<Decimal20, u8>::Ok) || (forall k: u64 in 0..old(*src).len() {
               payload(result, Result::<Decimal20, u8>::Ok, 0).digits[20 - old(*src).len() +
               k] == old(*src)[k] }) }
{
    let n: u64 = (*src).len();
    if n == 0 { return Result::<Decimal20, u8>::Err(EMPTY); }
    if n > 20 { return Result::<Decimal20, u8>::Err(TOO_LONG); }
    let digits:[u8;20] = [
        pad_at(src, 0), pad_at(src, 1), pad_at(src, 2), pad_at(src, 3),
        pad_at(src, 4), pad_at(src, 5), pad_at(src, 6), pad_at(src, 7),
        pad_at(src, 8), pad_at(src, 9), pad_at(src, 10), pad_at(src, 11),
        pad_at(src, 12), pad_at(src, 13), pad_at(src, 14), pad_at(src, 15),
        pad_at(src, 16), pad_at(src, 17), pad_at(src, 18), pad_at(src, 19),
    ];
    return Result::<Decimal20, u8>::Ok(new Decimal20 { digits: digits });
}


struct QuotRem { quotient: u64, remainder: u16 }

#[verified]
#[total]
fn split(x: u64) -> QuotRem
    ensures { result.remainder < 10000 }
    ensures { result.quotient * 10000 + cast::<u64>(result.remainder) == x }
{
    let q: u64 = x / 10000;
    let r: u64 = x % 10000;
    return new QuotRem { quotient: q, remainder: cast::<u16>(r) };
}

#[verified]
#[total]
pub fn parts(x: u64) -> DecimalParts
    ensures { result.g0 <= 9999 && result.g1 <= 9999 && result.g2 <= 9999 && result.g3 <= 9999 &&
               result.g4 <= 9999 }
    ensures { x == cast::<u64>(result.g0) * 10000000000000000 + cast::<u64>(result.g1) * 1000000000000 +
                   cast::<u64>(result.g2) * 100000000 + cast::<u64>(result.g3) * 10000 + cast::<u64>(result.g4) }
{
    let a: QuotRem = split(x);
    let b: QuotRem = split(a.quotient);
    let c: QuotRem = split(b.quotient);
    let d: QuotRem = split(c.quotient);
    let e: QuotRem = split(d.quotient);
    return new DecimalParts { g0: e.remainder, g1: d.remainder, g2: c.remainder, g3: b.remainder, g4: a.remainder };
}


#[verified]
#[total]
fn encode_group(x: u16) -> [u8;4]
    requires { x <= 9999 }
    ensures { forall k: u64 in 0..4 { result[k] >= 48 && result[k] <= 57 } }
    ensures { x == (cast::<u16>(result[0]) - 48) * 1000 + (cast::<u16>(result[1]) - 48) * 100 +
                   (cast::<u16>(result[2]) - 48) * 10 + cast::<u16>(result[3]) - 48 }
{
    let thousands: u16 = x / 1000;
    let rest: u16 = x % 1000;
    let hundreds: u16 = rest / 100;
    let tens: u16 = (rest % 100) / 10;
    let units: u16 = rest % 10;
    return [cast::<u8>(thousands) + 48, cast::<u8>(hundreds) + 48, cast::<u8>(tens) + 48, cast::<u8>(units) + 48];
}

#[verified]
#[total]
pub fn encode_parts(p: DecimalParts) -> Decimal20
    requires { p.g0 <= 9999 && p.g1 <= 9999 && p.g2 <= 9999 && p.g3 <= 9999 && p.g4 <= 9999 }
    ensures { forall k: u64 in 0..20 { result.digits[k] >= 48 && result.digits[k] <= 57 } }
    ensures { p.g0 == (cast::<u16>(result.digits[0]) - 48) * 1000 +
               (cast::<u16>(result.digits[1]) - 48) * 100 + (cast::<u16>(result.digits[2]) - 48) * 10 +
               (cast::<u16>(result.digits[3]) - 48) }
    ensures { p.g1 == (cast::<u16>(result.digits[4]) - 48) * 1000 +
               (cast::<u16>(result.digits[5]) - 48) * 100 + (cast::<u16>(result.digits[6]) - 48) * 10 +
               (cast::<u16>(result.digits[7]) - 48) }
    ensures { p.g2 == (cast::<u16>(result.digits[8]) - 48) * 1000 +
               (cast::<u16>(result.digits[9]) - 48) * 100 + (cast::<u16>(result.digits[10]) - 48) * 10 +
               (cast::<u16>(result.digits[11]) - 48) }
    ensures { p.g3 == (cast::<u16>(result.digits[12]) - 48) * 1000 +
               (cast::<u16>(result.digits[13]) - 48) * 100 + (cast::<u16>(result.digits[14]) - 48) * 10 +
               (cast::<u16>(result.digits[15]) - 48) }
    ensures { p.g4 == (cast::<u16>(result.digits[16]) - 48) * 1000 +
               (cast::<u16>(result.digits[17]) - 48) * 100 + (cast::<u16>(result.digits[18]) - 48) * 10 +
               (cast::<u16>(result.digits[19]) - 48) }
{
    let a0:[u8;4] = encode_group(p.g0);
    let a1:[u8;4] = encode_group(p.g1);
    let a2:[u8;4] = encode_group(p.g2);
    let a3:[u8;4] = encode_group(p.g3);
    let a4:[u8;4] = encode_group(p.g4);
    return new Decimal20 { digits: [
        a0[0], a0[1], a0[2], a0[3],
        a1[0], a1[1], a1[2], a1[3],
        a2[0], a2[1], a2[2], a2[3],
        a3[0], a3[1], a3[2], a3[3],
        a4[0], a4[1], a4[2], a4[3],
    ] };
}

pub struct FormattedDecimal { digits:[u8;20], parts: DecimalParts }

#[verified]
#[total]
pub fn format_u64(x: u64) -> FormattedDecimal
    ensures { forall k: u64 in 0..20 { result.digits[k] >= 48 && result.digits[k] <= 57 } }
    ensures { x == cast::<u64>(result.parts.g0) * 10000000000000000 +
               cast::<u64>(result.parts.g1) * 1000000000000 +
                   cast::<u64>(result.parts.g2) * 100000000 + cast::<u64>(result.parts.g3) * 10000 +
               cast::<u64>(result.parts.g4) }
    ensures { result.parts.g0 == (cast::<u16>(result.digits[0]) - 48) * 1000 +
               (cast::<u16>(result.digits[1]) - 48) * 100 +
               (cast::<u16>(result.digits[2]) - 48) * 10 + cast::<u16>(result.digits[3]) - 48 }
    ensures { result.parts.g1 == (cast::<u16>(result.digits[4]) - 48) * 1000 +
               (cast::<u16>(result.digits[5]) - 48) * 100 +
               (cast::<u16>(result.digits[6]) - 48) * 10 + cast::<u16>(result.digits[7]) - 48 }
    ensures { result.parts.g2 == (cast::<u16>(result.digits[8]) - 48) * 1000 +
               (cast::<u16>(result.digits[9]) - 48) * 100 +
               (cast::<u16>(result.digits[10]) - 48) * 10 + cast::<u16>(result.digits[11]) - 48 }
    ensures { result.parts.g3 == (cast::<u16>(result.digits[12]) - 48) * 1000 +
               (cast::<u16>(result.digits[13]) - 48) * 100 +
               (cast::<u16>(result.digits[14]) - 48) * 10 + cast::<u16>(result.digits[15]) - 48 }
    ensures { result.parts.g4 == (cast::<u16>(result.digits[16]) - 48) * 1000 +
               (cast::<u16>(result.digits[17]) - 48) * 100 +
               (cast::<u16>(result.digits[18]) - 48) * 10 + cast::<u16>(result.digits[19]) - 48 }
{
    let p: DecimalParts = parts(x);
    let bytes: Decimal20 = encode_parts(p);
    return new FormattedDecimal { digits: bytes.digits, parts: p };
}

#[verified]
#[total]
fn parse_padded_value(d: Decimal20) -> Result<u64, u8>
    ensures { !(is_variant(result, Result::<u64, u8>::Err) &&
               payload(result, Result::<u64, u8>::Err, 0) == OVERFLOW) || d.digits[0] != 48 }
    ensures { (is_variant(result, Result::<u64, u8>::Err) &&
               payload(result, Result::<u64, u8>::Err, 0) == NOT_DIGIT) ==
               (exists i: u64 in 0..20 { d.digits[i] < 48 || d.digits[i] > 57 }) }
    ensures { !is_variant(result, Result::<u64, u8>::Err) ||
               payload(result, Result::<u64, u8>::Err, 0) == NOT_DIGIT ||
               payload(result, Result::<u64, u8>::Err, 0) == OVERFLOW }
{
    let p: Result<DecimalParts, u8> = decode_parts(d);
    match p {
        Result::<DecimalParts, u8>::Err(e) => { return Result::<u64, u8>::Err(e); },
        Result::<DecimalParts, u8>::Ok(groups) => { return combine(groups); },
    }
}

#[verified]
#[total]
pub fn parse_u64(src:&[u8]) -> Result<u64, u8>
    ensures { !(is_variant(result, Result::<u64, u8>::Err) &&
               payload(result, Result::<u64, u8>::Err, 0) == OVERFLOW) || old(*src).len() == 20 }
    ensures { (is_variant(result, Result::<u64, u8>::Err) &&
               payload(result, Result::<u64, u8>::Err, 0) == NOT_DIGIT) ==
               (old(*src).len() > 0 && old(*src).len() <= 20 &&
                (exists i: u64 in 0..old(*src).len() { old(*src)[i] < 48 || old(*src)[i] > 57 })) }
    ensures { (is_variant(result, Result::<u64, u8>::Err) &&
               payload(result, Result::<u64, u8>::Err, 0) == EMPTY) == (old(*src).len() == 0) }
    ensures { (is_variant(result, Result::<u64, u8>::Err) &&
               payload(result, Result::<u64, u8>::Err, 0) == TOO_LONG) == (old(*src).len() > 20) }
    ensures { !is_variant(result, Result::<u64, u8>::Err) ||
               (payload(result, Result::<u64, u8>::Err, 0) >= EMPTY &&
               payload(result, Result::<u64, u8>::Err, 0) <= OVERFLOW) }
{
    let d: Result<Decimal20, u8> = normalize(src);
    match d {
        Result::<Decimal20, u8>::Err(e) => { return Result::<u64, u8>::Err(e); },
        Result::<Decimal20, u8>::Ok(v) => { return parse_padded_value(v); },
    }
}

// Prove a round trip for every u64 through the exact formatting/parsing
// stages; neither runtime comparison nor a finite sample is the proof.
#[verified]
#[total]
pub fn roundtrip(x: u64) -> u64
    ensures { result == x }
{
    let formatted: FormattedDecimal = format_u64(x);
    let bytes: Decimal20 = new Decimal20 { digits: formatted.digits };
    let decoded: Result<DecimalParts, u8> = decode_parts(bytes);
    assert(is_variant(decoded, Result::<DecimalParts, u8>::Ok));
    let value: Result<u64, u8> = combine(payload(decoded, Result::<DecimalParts, u8>::Ok, 0));
    assert(is_variant(value, Result::<u64, u8>::Ok));
    return payload(value, Result::<u64, u8>::Ok, 0);
}

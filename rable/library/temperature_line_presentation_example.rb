mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_line_transport;
mod temperature_excursions;
mod temperature_line_compact;
mod temperature_line_classification;
mod temperature_report;
mod temperature_line_report;
mod temperature_line_presentation;
use crate::temperature_line_classification::measurement_line_code;
use crate::temperature_line_compact::decode_compact_line_status;
use crate::temperature_line_presentation::present_line_code;
use crate::temperature_line_transport::pack_line_prefix;
use crate::temperature_line_transport::unpack_line_words;

// Exact compositional inverse on the recognized compact subset. All other
// compact values are explicitly unknown and canonicalize to 255.
#[verified]
#[total]
fn check_compact_roundtrip(compact:u8) -> u8
    ensures { !(compact <= 6 || (compact >= 64 && compact <= 67) || compact == 80 || compact == 81) || result == compact }
    ensures { compact <= 6 || (compact >= 64 && compact <= 67) || compact == 80 || compact == 81 || result == 255 }
{
    let decoded = decode_compact_line_status(compact);
    let p = present_line_code(decoded.code);
    assert(p.report.known == decoded.known);
    return p.compact;
}

// Prove that the packed text really retains all 16 initialized bytes.
#[verified]
#[total]
fn check_packed_roundtrip(code:u64) -> bool
    ensures { result }
{
    let p = present_line_code(code);
    let bytes = unpack_line_words(p.lo,p.hi);
    assert(bytes[0] == p.report.bytes[0]);
    assert(bytes[1] == p.report.bytes[1]);
    assert(bytes[2] == p.report.bytes[2]);
    assert(bytes[3] == p.report.bytes[3]);
    assert(bytes[4] == p.report.bytes[4]);
    assert(bytes[5] == p.report.bytes[5]);
    assert(bytes[6] == p.report.bytes[6]);
    assert(bytes[7] == p.report.bytes[7]);
    assert(bytes[8] == p.report.bytes[8]);
    assert(bytes[9] == p.report.bytes[9]);
    assert(bytes[10] == p.report.bytes[10]);
    assert(bytes[11] == p.report.bytes[11]);
    assert(bytes[12] == p.report.bytes[12]);
    assert(bytes[13] == p.report.bytes[13]);
    assert(bytes[14] == p.report.bytes[14]);
    assert(bytes[15] == p.report.bytes[15]);
    return true;
}

#[verified]
#[total]
fn main() -> u64
    ensures { result > 0 && result <= 16 }
{
    // Supplied completed line only; this does not read or write a stream.
    let raw = pack_line_prefix([57,49,32,57,50,255,255,255,255,255,255,255,255,255,255,255],5);
    let code = measurement_line_code(raw.lo,raw.hi,raw.used,0);
    let p = present_line_code(code);
    assert(p.report.known && p.report.bytes[p.report.used-1] == 10);
    assert(check_compact_roundtrip(p.compact) == p.compact);
    assert(check_packed_roundtrip(code));
    return p.report.used;
}

// Deliberately separate eight-bit process-exit representation for the full
// mathematical line protocol. It is not presentation on stdout.
#[verified]
#[total]
pub fn compact_line_status(code:u64) -> u8
    ensures { (result <= 6) == (code <= 6) }
    ensures { code > 6 || cast::<u64>(result) == code }
    ensures { (result == 64) == (code == 40001) }
    ensures { (result == 65) == (code == 40002) }
    ensures { (result == 66) == (code == 40003) }
    ensures { (result == 67) == (code == 40004) }
    ensures { (result == 80) == (code == 50001) }
    ensures { (result == 81) == (code == 50002) }
    ensures { (result == 255) == !(code <= 6 || (code >= 40001 && code <= 40004) || code == 50001 || code == 50002) }
    ensures { result <= 6 || (result >= 64 && result <= 67) || result == 80 || result == 81 || result == 255 }
{
    if code <= 6 { return cast::<u8>(code); }
    if code == 40001 { return 64; }
    if code == 40002 { return 65; }
    if code == 40003 { return 66; }
    if code == 40004 { return 67; }
    if code == 50001 { return 80; }
    if code == 50002 { return 81; }
    return 255;
}

// Inversion of the recognized compact subset. Unknown eight-bit values have
// one canonical unrecognized mathematical code (255), never a clear result.
pub struct DecodedStatus { code:u64, known:bool }

#[verified]
#[total]
pub fn decode_compact_line_status(compact:u8) -> DecodedStatus
    ensures { result.known == (compact <= 6 || (compact >= 64 && compact <= 67) || compact == 80 || compact == 81) }
    ensures { (result.code <= 6) == (compact <= 6) }
    ensures { compact > 6 || result.code == cast::<u64>(compact) }
    ensures { (result.code == 40001) == (compact == 64) }
    ensures { (result.code == 40002) == (compact == 65) }
    ensures { (result.code == 40003) == (compact == 66) }
    ensures { (result.code == 40004) == (compact == 67) }
    ensures { (result.code == 50001) == (compact == 80) }
    ensures { (result.code == 50002) == (compact == 81) }
    ensures { (result.code == 255) == !result.known }
    ensures { result.code <= 6 || (result.code >= 40001 && result.code <= 40004) || result.code == 50001 || result.code == 50002 || result.code == 255 }
{
    if compact <= 6 { return new DecodedStatus {code:cast::<u64>(compact),known:true}; }
    if compact == 64 { return new DecodedStatus {code:40001,known:true}; }
    if compact == 65 { return new DecodedStatus {code:40002,known:true}; }
    if compact == 66 { return new DecodedStatus {code:40003,known:true}; }
    if compact == 67 { return new DecodedStatus {code:40004,known:true}; }
    if compact == 80 { return new DecodedStatus {code:50001,known:true}; }
    if compact == 81 { return new DecodedStatus {code:50002,known:true}; }
    return new DecodedStatus {code:255,known:false};
}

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

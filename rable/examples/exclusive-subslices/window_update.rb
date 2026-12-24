// Checked pure single-child exclusive subslice reborrows.
// Ordinary initialized scalar array only. No heap/host/machine semantics.
const TRUNCATED: u32 = 65536;
const BAD_WINDOW: u32 = 65537;

#[verified]
#[total]
fn write_be16(field: &mut [u8], high: u8, low: u8) -> u16
    requires { (*field).len() == 2 }
    ensures { (*field).len() == old(*field).len() }
    ensures { result == cast::<u16>(old(*field)[0]) * 256 +
                        cast::<u16>(old(*field)[1]) }
    ensures { (*field)[0] == high && (*field)[1] == low }
{
    let previous: u16 = cast::<u16>((*field)[0]) * 256 +
                        cast::<u16>((*field)[1]);
    (*field)[0] = high;
    (*field)[1] = low;
    return previous;
}

#[verified]
#[total]
fn replace_at(r: &mut [u8], offset: u64, high: u8, low: u8) -> u16
    requires { offset + 2 <= (*r).len() }
    ensures { (*r).len() == old(*r).len() }
    ensures { result == cast::<u16>(old(*r)[offset]) * 256 +
                        cast::<u16>(old(*r)[offset + 1]) }
    ensures { (*r)[offset] == high && (*r)[offset + 1] == low }
    ensures { forall j:u64 in 0..(*r).len() {
        j == offset || j == offset + 1 || (*r)[j] == old(*r)[j]
    } }
{
    let end: u64 = offset + 2;
    let previous: u16 = write_be16(&mut (*r)[offset..end], high, low);
    return previous;
}

#[verified]
#[total]
fn replace_in_window(r: &mut [u8], lo: u64, hi: u64, offset: u64,
                     high: u8, low: u8) -> u32
    ensures { (*r).len() == old(*r).len() }
    ensures { (result == BAD_WINDOW) == (lo > hi || hi > old(*r).len()) }
    ensures { (result == TRUNCATED) == (lo <= hi && hi <= old(*r).len() &&
                                         offset + 2 > hi - lo) }
    ensures { lo > hi || hi > old(*r).len() || offset + 2 > hi - lo ||
              result == cast::<u32>(old(*r)[lo + offset]) * 256 +
                        cast::<u32>(old(*r)[lo + offset + 1]) }
    ensures { lo > hi || hi > old(*r).len() || offset + 2 > hi - lo ||
              ((*r)[lo + offset] == high && (*r)[lo + offset + 1] == low) }
    ensures { forall j:u64 in 0..(*r).len() {
        (lo <= hi && hi <= old(*r).len() && offset + 2 <= hi - lo &&
         (j == lo + offset || j == lo + offset + 1)) ||
        (*r)[j] == old(*r)[j]
    } }
{
    if lo > hi || hi > (*r).len() { return BAD_WINDOW; }
    let extent: u64 = hi - lo;
    if offset > extent { return TRUNCATED; }
    let remaining: u64 = extent - offset;
    if remaining < 2 { return TRUNCATED; }
    // A single exclusive child at each call boundary. replace_at
    // derives the descendant using its own relative coordinates.
    let previous: u16 = replace_at(&mut (*r)[lo..hi], offset, high, low);

    // Normal return restores the original parent extent and contents.
    // Read it after the child loan ends; the consistency sentinel is
    // excluded by the exact ordinary postconditions.
    let position: u64 = lo + offset;
    let written: u8 = (*r)[position];
    if written == high { return cast::<u32>(previous); }
    return 65538;
}

#[verified]
#[total]
fn no_cells(field: &mut [u8])
    requires { (*field).len() == 0 }
    ensures { (*field).len() == old(*field).len() }
{
    return;
}

#[verified]
#[total]
fn empty_window(r: &mut [u8], end: u64) -> u64
    requires { end <= (*r).len() }
    ensures { result == old(*r).len() }
    ensures { (*r).len() == old(*r).len() }
    ensures { forall j:u64 in 0..(*r).len() { (*r)[j] == old(*r)[j] } }
{
    no_cells(&mut (*r)[end..end]);
    return (*r).len();
}

#[verified]
#[total]
fn stamp_single(value: u8, field: &mut [u8])
    requires { (*field).len() == 1 }
    ensures { (*field).len() == old(*field).len() }
    ensures { (*field)[0] == value }
{
    (*field)[0] = value;
    return;
}

#[verified]
#[total]
fn copy_marker(r: &mut [u8], position: u64)
    requires { position < (*r).len() }
    ensures { (*r).len() == old(*r).len() }
    ensures { (*r)[position] == old(*r)[0] }
    ensures { forall j:u64 in 0..(*r).len() {
        j == position || (*r)[j] == old(*r)[j]
    } }
{
    let end: u64 = position + 1;
    // Materialize the earlier scalar read before suspending the parent.
    stamp_single((*r)[0], &mut (*r)[position..end]);
    return;
}

#[verified]
#[total]
fn main() -> u32
    ensures { result == 42 }
{
    let mut frame: [u8; 10] = [99, 10, 1, 2, 3, 4, 5, 6, 7, 88];
    // Outer sentinels are outside the borrowed parent. The two
    // descendant writes target physical indices 4 and 5 only.
    let previous: u32 = replace_in_window(&mut frame[1..9], 2, 6, 1, 255, 255);
    let restored_len: u64 = empty_window(&mut frame[1..9], 8);
    copy_marker(&mut frame[1..9], 6);

    let reversed: u32 = replace_in_window(&mut frame[1..9], 6, 2, 0, 0, 0);
    let outside: u32 = replace_in_window(&mut frame[1..9], 0, 9, 0, 0, 0);
    let empty: u32 = replace_in_window(&mut frame[1..9], 8, 8, 0, 0, 0);
    let short: u32 = replace_in_window(&mut frame[1..9], 2, 4, 1, 0, 0);
    let huge: u32 = replace_in_window(&mut frame[1..9], 2, 6,
                                      18446744073709551615, 0, 0);

    if previous == 772 && restored_len == 8 &&
       reversed == BAD_WINDOW && outside == BAD_WINDOW &&
       empty == TRUNCATED && short == TRUNCATED && huge == TRUNCATED &&
       frame[0] == 99 && frame[1] == 10 && frame[2] == 1 &&
       frame[3] == 2 && frame[4] == 255 && frame[5] == 255 &&
       frame[6] == 5 && frame[7] == 10 && frame[8] == 7 &&
       frame[9] == 88 {
        return 42;
    }
    return 99;
}

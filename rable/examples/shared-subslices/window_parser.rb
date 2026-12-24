// Pure checked field parser using call-only shared dynamic subslices.
// The u32 return domain leaves 65536 and 65537 as distinct errors.
const TRUNCATED: u32 = 65536;
const BAD_WINDOW: u32 = 65537;

#[verified]
#[total]
fn read_be16(r: &[u8]) -> u16
    requires { (*r).len() == 2 }
    ensures { result == cast::<u16>(old(*r)[0]) * 256 + cast::<u16>(old(*r)[1]) }
{
    return cast::<u16>((*r)[0]) * 256 + cast::<u16>((*r)[1]);
}

#[verified]
#[total]
fn read_at(r: &[u8], offset: u64) -> u32
    ensures { (result == TRUNCATED) == (offset + 2 > old(*r).len()) }
    ensures { offset + 2 > old(*r).len() ||
              result == cast::<u32>(old(*r)[offset]) * 256 + cast::<u32>(old(*r)[offset + 1]) }
{
    let size: u64 = (*r).len();
    // Check subtraction before using it, and reject even an offset
    // of u64::MAX without evaluating an overflowing end coordinate.
    if offset > size { return TRUNCATED; }
    let remaining: u64 = size - offset;
    if remaining < 2 { return TRUNCATED; }
    let end: u64 = offset + 2;
    return cast::<u32>(read_be16(&(*r)[offset..end]));
}

#[verified]
#[total]
fn read_window(r: &[u8], lo: u64, hi: u64, offset: u64) -> u32
    ensures { (result == BAD_WINDOW) == (lo > hi || hi > old(*r).len()) }
    ensures { (result == TRUNCATED) ==
              (lo <= hi && hi <= old(*r).len() && offset + 2 > hi - lo) }
    ensures { lo > hi || hi > old(*r).len() || offset + 2 > hi - lo ||
              result == cast::<u32>(old(*r)[lo + offset]) * 256 + cast::<u32>(old(*r)[lo + offset + 1]) }
{
    // Offset is relative to the selected window, not the backing array.
    if lo > hi || hi > (*r).len() { return BAD_WINDOW; }
    return read_at(&(*r)[lo..hi], offset);
}

#[verified]
#[total]
fn read_and_parent(r: &[u8], offset: u64) -> u32
    requires { offset + 2 <= (*r).len() }
    ensures { result == cast::<u32>(old(*r)[offset]) * 256 + cast::<u32>(old(*r)[offset + 1]) +
                        cast::<u32>(old(*r)[offset]) }
{
    let field: u32 = read_at(r, offset);
    // The parent's immutable view is still live after the child returns.
    return field + cast::<u32>((*r)[offset]);
}

#[verified]
#[total]
fn size_of(r: &[u8]) -> u64
    ensures { result == old(*r).len() }
{
    return (*r).len();
}

#[verified]
#[total]
fn window_size(r: &[u8], lo: u64, hi: u64) -> u64
    requires { lo <= hi && hi <= (*r).len() }
    ensures { result == hi - lo }
{
    return size_of(&(*r)[lo..hi]);
}

#[verified]
#[total]
fn two_fields(a: &[u8], b: &[u8]) -> u32
    requires { (*a).len() == 2 && (*b).len() == 2 }
    ensures { result == cast::<u32>(old(*a)[0]) * 256 + cast::<u32>(old(*a)[1]) +
                        cast::<u32>(old(*b)[0]) * 256 + cast::<u32>(old(*b)[1]) }
{
    return cast::<u32>(read_be16(a)) + cast::<u32>(read_be16(b));
}

#[verified]
#[total]
fn overlapping_fields(r: &[u8], lo: u64) -> u32
    requires { lo + 3 <= (*r).len() }
    ensures { result == cast::<u32>(old(*r)[lo]) * 256 + cast::<u32>(old(*r)[lo + 1]) +
                        cast::<u32>(old(*r)[lo + 1]) * 256 + cast::<u32>(old(*r)[lo + 2]) }
{
    // Both child views overlap at the middle byte and are shared.
    let middle: u64 = lo + 1;
    let first_end: u64 = lo + 2;
    let last_end: u64 = lo + 3;
    return two_fields(&(*r)[lo..first_end], &(*r)[middle..last_end]);
}

#[verified]
#[total]
fn main() -> u32
    ensures { result == 42 }
{
    // The logical parent view excludes both outer sentinel bytes.
    let record: [u8; 9] = [99, 10, 1, 2, 255, 255, 8, 7, 88];
    let first: u32 = read_window(&record[1..8], 1, 5, 0);
    let largest: u32 = read_window(&record[1..8], 1, 5, 2);
    let short: u32 = read_window(&record[1..8], 1, 5, 3);
    let reversed: u32 = read_window(&record[1..8], 6, 2, 0);
    let outside: u32 = read_window(&record[1..8], 0, 8, 0);
    let empty: u32 = read_window(&record[1..8], 7, 7, 0);
    let huge: u32 = read_at(&record[1..8], 18446744073709551615);
    let empty_parent: u32 = read_window(&record[9..9], 0, 0, 0);
    let zero_extent: u64 = window_size(&record[1..8], 7, 7);
    let full_extent: u64 = window_size(&record[1..8], 0, 7);
    let unchanged: u32 = read_and_parent(&record[1..8], 1);
    let overlap: u32 = overlapping_fields(&record[1..8], 1);

    if first == 258 && largest == 65535 && short == TRUNCATED &&
       reversed == BAD_WINDOW && outside == BAD_WINDOW && empty == TRUNCATED &&
       huge == TRUNCATED && empty_parent == TRUNCATED &&
       zero_extent == 0 && full_extent == 7 &&
       unchanged == 259 && overlap == 1025 {
        return 42;
    }
    return 99;
}

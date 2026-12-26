mod temperature_line_compact;
use crate::temperature_line_compact::compact_line_status;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 67 }
{
    assert(compact_line_status(0) == 0);
    assert(compact_line_status(6) == 6);
    assert(compact_line_status(40001) == 64);
    assert(compact_line_status(50001) == 80 && compact_line_status(50002) == 81);
    assert(compact_line_status(7) == 255);
    assert(compact_line_status(18446744073709551615) == 255);
    return cast::<u64>(compact_line_status(40004));
}

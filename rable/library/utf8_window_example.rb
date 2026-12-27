mod outcome;
mod text;
use crate::text::utf8_window::Utf8Boundary;
use crate::text::utf8_window::utf8_window_boundary;

// A stream has obtained only the lead and first continuation of a
// four-byte scalar. Buffering two more bytes must be distinguished from
// malformed input, and the inactive suffix must not affect the answer.
#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let partial:Utf8Boundary = utf8_window_boundary([240,159,255,255],2);
    assert(partial.status == 1 && partial.width == 4);
    let valid:Utf8Boundary = utf8_window_boundary([240,159,146,169],4);
    assert(valid.status == 0 && valid.width == 4);
    let malformed:Utf8Boundary = utf8_window_boundary([237,160,0,0],2);
    assert(malformed.status == 3 && malformed.width == 0);
    return 42;
}

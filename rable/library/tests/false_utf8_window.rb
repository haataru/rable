mod outcome;
mod text;
use crate::text::utf8_window::Utf8Boundary;
use crate::text::utf8_window::utf8_window_boundary;

#[verified]
#[total]
fn main() -> u8
    ensures { result == 1 }
{
    // E0 9F cannot be completed without an overlong scalar.
    let a:Utf8Boundary = utf8_window_boundary([224,159,0,0],2);
    return a.status;
}

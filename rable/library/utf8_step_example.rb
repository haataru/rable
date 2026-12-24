mod outcome;
mod text;
use crate::text::utf8::ScalarStep;
use crate::text::utf8::utf8_step;

// A caller advances by the returned byte cursor, never by a guessed number
// of bytes or by a Unicode scalar count.
#[verified]
#[total]
fn main() -> u64
    ensures { result == 128169 }
{
    let bytes: [u8; 7] = [65, 194, 162, 240, 159, 146, 169];
    let a: ScalarStep = utf8_step(&bytes[0..7], 0);
    assert(is_variant(a, ScalarStep::Scalar));
    assert(payload(a, ScalarStep::Scalar, 0) == 65);
    let b: ScalarStep = utf8_step(&bytes[0..7], payload(a, ScalarStep::Scalar, 1));
    assert(is_variant(b, ScalarStep::Scalar));
    assert(payload(b, ScalarStep::Scalar, 0) == 162);
    let c: ScalarStep = utf8_step(&bytes[0..7], payload(b, ScalarStep::Scalar, 1));
    assert(is_variant(c, ScalarStep::Scalar));
    let end: ScalarStep = utf8_step(&bytes[0..7], payload(c, ScalarStep::Scalar, 1));
    assert(is_variant(end, ScalarStep::End));
    return cast::<u64>(payload(c, ScalarStep::Scalar, 0));
}

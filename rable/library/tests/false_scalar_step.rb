mod outcome;
mod text;
use crate::text::utf8::ScalarStep;
use crate::text::utf8::utf8_step;

#[verified]
#[total]
fn main() -> u64
{
    let data: [u8; 2] = [194, 162];
    let step: ScalarStep = utf8_step(&data[0..2], 0);
    assert(is_variant(step, ScalarStep::Scalar));
    assert(payload(step, ScalarStep::Scalar, 0) == 163);
    return 0;
}

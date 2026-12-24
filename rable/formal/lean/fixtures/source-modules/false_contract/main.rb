mod alpha;
use crate::alpha::compute;
fn main()->i64 ensures { result==11 } { return compute(10); }

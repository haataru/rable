mod alpha;
mod beta;
use crate::alpha::compute as alpha_compute;
use crate::beta::compute as beta_compute;

#[verified]
fn main() -> i64 ensures { result == 23 } {
    let alpha_compute: i64 = 10;
    return alpha_compute(alpha_compute) + beta_compute(alpha_compute);
}

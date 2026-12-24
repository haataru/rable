struct Sample { id: i64, magnitude: i64, valid: bool }
#[verified]
#[total]
fn main() -> i64 ensures { result == 93 } {
    let p: Sample = new Sample { id: 7, magnitude: -13, valid: true };
    let mut q: Sample = p;
    q = new Sample { id: 99, magnitude: q.magnitude, valid: q.valid };
    return p.id + q.id + p.magnitude;
}

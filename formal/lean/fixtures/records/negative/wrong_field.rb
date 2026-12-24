struct Sample { id: i64, magnitude: i64, valid: bool }
#[verified]
#[total]
fn wrong(p: Sample) -> i64
    requires { p.id == 7 }
    ensures { result == old(p).id }
{
    return p.magnitude;
}

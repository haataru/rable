#[verified] #[total]
fn bad(x:i64)->[i64;2]
    requires {x == 1}
    ensures {result[1] == x}
{
    return [x,x+1];
}

#[verified]
fn main()->i64 { return bad(1)[1]; }

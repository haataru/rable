#[verified] #[total]
fn make_pair(x:i64)->[i64;2]
    requires {0 <= x && x < 100}
    ensures {result[0] == x}
    ensures {result[1] == x + 1}
{
    return [x,x+1];
}

#[verified]
fn main()->i64 ensures {result == 5} {
    return make_pair(4)[1];
}

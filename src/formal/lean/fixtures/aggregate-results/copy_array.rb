#[verified] #[total]
fn copy_pair(a:[i64;2])->[i64;2]
    ensures {result[0] == old(a)[0]}
    ensures {result[1] == old(a)[1]}
{
    return a;
}

#[verified]
fn main()->i64 ensures {result == 14} {
    let source:[i64;2] = [3,4];
    let copied = copy_pair(source);
    let mut modified = copied;
    modified[0] = 7;
    return source[0] + modified[0] + copied[1];
}

#[verified] #[total]
fn copy(src:&[i64],dst:&mut [i64])
    requires {(*src).len() == 1 && (*dst).len() == 1}
    ensures {(*dst)[0] == old(*src)[0]}
{
    (*dst)[0] = (*src)[0];
    return;
}

#[verified]
fn main()->i64 ensures {result == 47} {
    let source:[i64;3] = [5,13,9];
    let mut target:[i64;3] = [3,0,4];
    copy(&source[1..2],&mut target[1..2]);
    assert(target[0] == 3 && target[2] == 4);
    return source[0] + source[1] + source[2] + target[0] + target[1] + target[2];
}

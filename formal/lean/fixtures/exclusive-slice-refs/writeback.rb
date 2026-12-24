#[verified] #[total]
fn set(r:&mut [i64],i:u64,v:i64)
    requires {i < (*r).len() && (*r).len() <= 2}
    ensures {(*r).len() == old(*r).len()}
    ensures {(*r)[i] == v}
    ensures {forall j:u64 in 0..(*r).len() {j==i || (*r)[j]==old(*r)[j]}}
{
    (*r)[i] = v;
    return;
}

#[verified]
fn main()->i64 ensures {result == 79} {
    let mut data:[i64;4] = [10,20,30,40];
    let mut lo:u64 = 1;
    let mut hi:u64 = 3;
    if true {
        let s = &mut data[lo..hi];
        lo = 0;
        hi = 4;
        set(s,1,9);
        assert(s.len() == 2 && s[0] == 20 && s[1] == 9);
    }
    assert(data[0] == 10 && data[3] == 40);
    return data[0] + data[1] + data[2] + data[3];
}

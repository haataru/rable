#[verified] #[total]
fn swap(a:&mut i8, b:&mut i8)
    ensures { *a == old(*b) && *b == old(*a) }
{
    let saved = *a;
    *a = *b;
    *b = saved;
}

#[verified]
fn main()->i8 ensures {result==-128} {
    let mut lo:i8=-128;
    let mut hi:i8=127;
    swap(&mut lo,&mut hi);
    if lo==127 { return hi; }
    return 0;
}

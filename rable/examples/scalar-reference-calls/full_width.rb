#[verified] #[total]
fn replace<T>(p: &mut T, value: T) -> T
    ensures { result == old(*p) && *p == value }
{
    let old_value = *p;
    *p = value;
    return old_value;
}

#[verified]
fn main() -> u64 ensures {result==18446744073709551615} {
    let mut x:u64=18446744073709551615;
    let mut y:bool=false;
    let full = replace::<u64>(&mut x,0);
    let flag = replace::<bool>(&mut y,true);
    if !flag && y && x==0 { return full; }
    return 0;
}

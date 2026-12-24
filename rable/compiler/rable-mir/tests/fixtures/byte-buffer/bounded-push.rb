#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 42 || result == 0 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 1048576);
    let mut last: u8 = 0;
    if reserved {
        for i: u64 in 0..4 {
            let pushed: bool = vec_try_push(&mut v, 42);
            if pushed {
                last = vec_at(&v, i);
            } else {
                vec_drop(v);
                return 0;
            }
        }
    }
    vec_drop(v);
    return last;
}

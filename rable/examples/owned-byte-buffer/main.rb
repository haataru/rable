#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 42 || result == 0 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 1048576);
    if reserved {
        let pushed: bool = vec_try_push(&mut v, 42);
        if pushed {
            let count: u64 = vec_len(&v);
            let value: u8 = vec_at(&v, 0);
            vec_drop(v);
            return value;
        }
    }
    vec_drop(v);
    return 0;
}

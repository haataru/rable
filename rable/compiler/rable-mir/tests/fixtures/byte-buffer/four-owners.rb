#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 11 || result == 0 }
{
    let mut a: Vec<u8> = vec_empty::<u8>();
    let mut b: Vec<u8> = vec_empty::<u8>();
    let mut c: Vec<u8> = vec_empty::<u8>();
    let mut d: Vec<u8> = vec_empty::<u8>();
    let ra: bool = vec_try_reserve(&mut a, 1);
    let rb: bool = vec_try_reserve(&mut b, 1);
    let rc: bool = vec_try_reserve(&mut c, 1);
    let rd: bool = vec_try_reserve(&mut d, 1);
    let pa: bool = vec_try_push(&mut a, 11);
    let pb: bool = vec_try_push(&mut b, 22);
    let pc: bool = vec_try_push(&mut c, 33);
    let pd: bool = vec_try_push(&mut d, 44);
    let a_moved: Vec<u8> = a;
    if pa {
        let value: u8 = vec_at(&a_moved, 0);
        vec_drop(d);
        vec_drop(c);
        vec_drop(b);
        vec_drop(a_moved);
        return value;
    }
    vec_drop(d);
    vec_drop(c);
    vec_drop(b);
    vec_drop(a_moved);
    return 0;
}

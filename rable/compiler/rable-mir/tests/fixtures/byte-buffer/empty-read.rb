#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 0 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let x: u8 = vec_at(&v, 0);
    vec_drop(v);
    return x;
}

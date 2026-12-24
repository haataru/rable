#[verified]
fn main() -> bool effects [Alloc]
ensures { result == true }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let valid: bool = vec_utf8_valid(&v);
    vec_drop(v);
    return valid;
}

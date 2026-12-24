#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 65 || result == 0 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 2);
    let pushed: bool = vec_try_push(&mut v, 65);
    let s: String = string_from_verified_utf8(v);
    let renamed: String = s;
    let length: u64 = string_byte_len(&renamed);
    if pushed {
        let byte: u8 = string_byte_at(&renamed, 0);
        string_drop(renamed);
        return byte;
    }
    let mut b: Vec<u8> = string_into_bytes(renamed);
    let reserve_again: bool = vec_try_reserve(&mut b, 2);
    vec_drop(b);
    return 0;
}

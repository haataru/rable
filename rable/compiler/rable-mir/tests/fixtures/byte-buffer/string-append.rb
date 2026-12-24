#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 66 || result == 0 }
{
    let mut a: Vec<u8> = vec_empty::<u8>();
    let mut b: Vec<u8> = vec_empty::<u8>();
    let ra: bool = vec_try_reserve(&mut a, 1);
    let rb: bool = vec_try_reserve(&mut b, 1);
    let pa: bool = vec_try_push(&mut a, 65);
    let pb: bool = vec_try_push(&mut b, 66);
    let mut left: String = string_from_verified_utf8(a);
    let right: String = string_from_verified_utf8(b);
    let appended: bool = string_try_append(&mut left, &right);
    if pa {
        if pb {
            if appended {
                let value: u8 = string_byte_at(&left, 1);
                string_drop(right);
                string_drop(left);
                return value;
            }
        }
    }
    string_drop(right);
    string_drop(left);
    return 0;
}

#[verified]
fn main() -> u8 effects [Alloc]
ensures { result == 0 || result == 1 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 1);
    let pushed: bool = vec_try_push(&mut v, 255);
    let converted:Result<String,Vec<u8>>=string_try_from_utf8(v);
    match converted {
        Result::<String,Vec<u8>>::Ok(text) => {
            let length: u64 = string_byte_len(&text);
            string_drop(text);
            return 0;
        },
        Result::<String,Vec<u8>>::Err(bytes) => {
            let length: u64 = vec_len(&bytes);
            vec_drop(bytes);
            return 1;
        }
    }
}

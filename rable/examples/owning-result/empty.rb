// Empty sentinel: direct consuming match, success without a mapping.
#[verified]
fn main() -> u8 effects [Alloc]
    ensures { result == 7 }
{
    let mut bytes: Vec<u8> = vec_empty::<u8>();
    match string_try_from_utf8(bytes) {
        Result::<String, Vec<u8>>::Err(raw) => {
            vec_drop(raw);
            return 99;
        },
        Result::<String, Vec<u8>>::Ok(text) => {
            let size: u64 = string_byte_len(&text);
            let empty: bool = size == 0;
            string_drop(text);
            if empty { return 7; }
            return 99;
        }
    }
}

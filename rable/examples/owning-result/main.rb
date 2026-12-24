// Classify one input byte through the consuming UTF-8 conversion.
// A single byte is a complete UTF-8 string exactly for ASCII (incl. NUL).
// Both match arms observe and dispose of the original owner.
#[verified]
fn main() -> u8 effects [Alloc, Io]
    ensures { result == 1 || result == 2 || result == 3 ||
              result == 4 || result == 5 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 1048576);
    if reserved {
        let mut byte: u8 = 0;
        let status: u8 = io_read_byte(&mut byte);
        let received: bool = status == 0;
        if received {
            let pushed: bool = vec_try_push(&mut v, byte);
            if pushed {
                let r: Result<String, Vec<u8>> = string_try_from_utf8(v);
                match r {
                    Result::<String, Vec<u8>>::Ok(text) => {
                        let length: u64 = string_byte_len(&text);
                        let exact_length: bool = length == 1;
                        let first: u8 = string_byte_at(&text, 0);
                        let same: bool = first == byte;
                        string_drop(text);
                        if exact_length {
                            if same { return 1; }
                        }
                        return 99;
                    },
                    Result::<String, Vec<u8>>::Err(bytes) => {
                        let length: u64 = vec_len(&bytes);
                        let exact_length: bool = length == 1;
                        let first: u8 = vec_at(&bytes, 0);
                        let same: bool = first == byte;
                        vec_drop(bytes);
                        if exact_length {
                            if same { return 2; }
                        }
                        return 99;
                    }
                }
            }
            vec_drop(v);
            return 99;
        }
        vec_drop(v);
        let eof: bool = status == 1;
        if eof { return 3; }
        return 4;
    }
    vec_drop(v);
    return 5;
}

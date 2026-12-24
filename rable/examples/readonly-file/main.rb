// Check the first octet of a regular local file named "a".
// Only a marker byte is checked; this does not validate the rest of the file.
#[verified]
fn main() -> u8 effects [Alloc, Io]
    ensures { result == 0 || result == 1 || result == 2 ||
              result == 3 || result == 5 || result == 6 ||
              result == 7 || result == 8 || result == 9 }
{
    let mut path: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut path, 1);
    let no_reserve: bool = reserved == false;
    if no_reserve { vec_drop(path); return 5; }
    let pushed: bool = vec_try_push(&mut path, 97);
    let no_push: bool = pushed == false;
    if no_push { vec_drop(path); return 5; }
    let valid: bool = file_path_valid(&path);
    let invalid: bool = valid == false;
    if invalid { vec_drop(path); return 6; }
    let opened: Result<File, u8> = file_open_readonly(&path);
    match opened {
        Result::<File, u8>::Ok(f) => {
            let mut reader: File = f;
            vec_drop(path);
            let mut bytes: Vec<u8> = vec_empty::<u8>();
            let space: bool = vec_try_reserve(&mut bytes, 1);
            let no_space: bool = space == false;
            if no_space {
                let closed: bool = file_close(reader);
                vec_drop(bytes);
                if closed { return 5; } else { return 7; }
            }
            let mut actual: u64 = 0;
            let status: u8 = file_read_into(&mut reader, &mut bytes, 1, &mut actual);
            let data: bool = status == 0;
            let length: u64 = vec_len(&bytes);
            let mut outcome: u8 = 99;
            if data {
                let actual_ok: bool = actual == 1;
                let len_ok: bool = length == 1;
                let first: u8 = vec_at(&bytes, 0);
                if actual_ok {
                    if len_ok {
                        outcome = 9;
                        let marker: bool = first == 65;
                        if marker { outcome = 0; }
                        let zero: bool = first == 0;
                        if zero { outcome = 8; }
                    }
                }
            } else {
                let actual_ok: bool = actual == 0;
                let len_ok: bool = length == 0;
                if actual_ok {
                    if len_ok { outcome = status; }
                }
            }
            let closed: bool = file_close(reader);
            vec_drop(bytes);
            if closed { return outcome; } else { return 7; }
        },
        Result::<File, u8>::Err(code) => {
            vec_drop(path);
            return 3;
        }
    }
}

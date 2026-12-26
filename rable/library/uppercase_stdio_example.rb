// Use the same ordinary library helper as other pure ASCII examples.
// The compiler resolves the import before binding the typed stdio call.
mod ascii_case;
use crate::ascii_case::uppercase_ascii as normalize;

#[verified]
fn main() -> u8 effects [Io]
    ensures { result == 0 || result == 1 || result == 2 || result == 3 }
{
    let mut byte:u8 = 0;
    let status:u8 = io_read_byte(&mut byte);
    let received:bool = status == 0;
    if received {
        let output:u8 = normalize(byte);
        let written:bool = io_write_byte(output);
        if written { return 0; }
        return 3;
    }
    return status;
}

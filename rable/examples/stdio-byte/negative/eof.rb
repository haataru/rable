// Falsely assumes a byte will always arrive.
#[verified]
fn main() -> u8 effects [Io]
    ensures { result == 0 || result == 2 }
{
    let mut byte: u8 = 99;
    let status: u8 = io_read_byte(&mut byte);
    return status;
}

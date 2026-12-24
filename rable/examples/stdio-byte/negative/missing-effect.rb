// A real I/O operation cannot be admitted as a pure function.
#[verified]
fn main() -> u8 effects []
    ensures { result == 0 || result == 1 || result == 2 }
{
    let mut byte: u8 = 0;
    let status: u8 = io_read_byte(&mut byte);
    return status;
}

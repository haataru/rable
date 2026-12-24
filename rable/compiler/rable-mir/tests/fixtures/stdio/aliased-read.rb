#[verified]
fn main() effects [Io]
ensures { true }
{
    let mut byte: u8 = 0;
    byte = io_read_byte(&mut byte);
    return;
}

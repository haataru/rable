#[verified]
fn main() -> u8 effects [Io]
ensures { result == 0 || result == 1 || result == 2 }
{
    let mut byte: u8 = 0;
    let status: u8 = io_read_byte(&mut byte);
    let good: bool = status == 0;
    if good {
        let sent: bool = io_write_byte(byte);
        if sent { return 0; }
        return 2;
    }
    return status;
}

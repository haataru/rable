// Read and echo exactly one byte. No allocation, no hidden retries.
// Exit status: 0 copied; 1 EOF; 2 read error; 3 write error.
#[verified]
fn main() -> u8 effects [Io]
    ensures { result == 0 || result == 1 || result == 2 || result == 3 }
{
    let mut byte: u8 = 0;
    let status: u8 = io_read_byte(&mut byte);
    let received: bool = status == 0;
    if received {
        let written: bool = io_write_byte(byte);
        if written { return 0; }
        return 3;
    }
    return status;
}

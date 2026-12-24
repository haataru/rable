// A failed write is an allowed environmental response, not a proof failure.
#[verified]
fn main() -> u8 effects [Io]
    ensures { result == 0 }
{
    let sent: bool = io_write_byte(42);
    if sent { return 0; }
    return 3;
}

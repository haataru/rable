// One standalone typed call from the bounded scalar stdio profile.
// Native build is available only through the dedicated checked stdio gate.
#[verified] #[total]
fn uppercase_ascii(value:u8) -> u8
    ensures { value < 97 || value > 122 || result == value - 32 }
    ensures { (value >= 97 && value <= 122) || result == value }
{
    if value >= 97 && value <= 122 { return value - 32; }
    return value;
}

#[verified]
fn main() -> u8 effects [Io]
    ensures { result == 0 || result == 1 || result == 2 || result == 3 }
{
    let mut byte:u8 = 0;
    let status:u8 = io_read_byte(&mut byte);
    let received:bool = status == 0;
    if received {
        let output:u8 = uppercase_ascii(byte);
        let written:bool = io_write_byte(output);
        if written { return 0; }
        return 3;
    }
    return status;
}

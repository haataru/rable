// One ordinary pure literal call; the compiler proves its exact result,
// folds it and re-verifies the existing write-only effect program.
#[verified]
#[total]
fn uppercase_ascii(value:u8) -> u8
    ensures { value < 97 || value > 122 || result == value - 32 }
    ensures { (value >= 97 && value <= 122) || result == value }
{
    if value >= 97 && value <= 122 { return value - 32; }
    return value;
}

#[verified]
fn main() -> u8 effects [Io]
    ensures { result == 0 || result == 3 }
{
    let output:u8 = uppercase_ascii(97);
    let ok:bool = io_write_byte(output);
    if ok { return 0; }
    return 3;
}

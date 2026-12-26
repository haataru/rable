// Ordinary pure shared helper, independent of input framing or effect code.
#[verified]
#[total]
pub fn advance_count(count:u8) -> u8
    requires { count <= 32 }
    ensures { result <= 32 }
    ensures { count == 32 || result == count+1 }
    ensures { count != 32 || result == 32 }
{
    if count < 32 { return count+1; }
    return count;
}

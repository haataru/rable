#[verified]
#[total]
pub fn set_dirty(word: u8) -> u8
    ensures { result == (old(word) | 32) }
    ensures { (result & 32) == 32 }
    ensures { (result & ~32) == (old(word) & ~32) }
{
    return word | 32;
}

#[verified]
#[total]
pub fn clear_dirty(word: u8) -> u8
    ensures { result == (old(word) & ~32) }
    ensures { (result & 32) == 0 }
    ensures { (result & ~32) == (old(word) & ~32) }
{
    return word & ~32;
}

#[verified]
#[total]
pub fn toggle_valid(word: u8) -> u8
    ensures { result == (old(word) ^ 64) }
    ensures { (result & 64) == ((old(word) & 64) ^ 64) }
    ensures { (result & ~64) == (old(word) & ~64) }
{
    return word ^ 64;
}

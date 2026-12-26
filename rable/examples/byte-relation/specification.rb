// Independently stated mathematical byte classification: identity except
// the lowercase ASCII interval, whose output is in the uppercase interval.
#[verified]
#[total]
pub fn expected(value:u8) -> u8
    ensures { value <= 96 || value >= 123 || result + 32 == value }
    ensures { (value > 96 && value < 123) || result == value }
{
    if value <= 96 {return value;}
    if value >= 123 {return value;}
    // An independently expressed offset, from interval origin to target.
    return (value-97)+65;
}

mod outcome;
use crate::outcome::Option;
use crate::outcome::Result;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 298 }
{
    let number: Option<u64> = Option::<u64>::Some(298);
    let absent: Option<u64> = Option::<u64>::None;
    let yes: Result<bool, u64> = Result::<bool, u64>::Ok(true);
    let no: Result<bool, u64> = Result::<bool, u64>::Err(9);
    if number.is_some() && !absent.is_some() && yes.is_ok() && !no.is_ok() {
        if yes.value_or(false) && !no.value_or(false) {
            return absent.value_or(number.value_or(0));
        }
    }
    return 0;
}

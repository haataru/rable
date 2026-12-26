mod outcome;
use crate::outcome::Option as Maybe;
use crate::outcome::Result;

#[total]
fn require_value<T, E>(item: Maybe<T>, error: E) -> Result<T, E>
    ensures { is_variant(result, Result::<T, E>::Ok) ==
              is_variant(old(item), Maybe::<T>::Some) }
    ensures { !is_variant(old(item), Maybe::<T>::Some) ||
              payload(result, Result::<T, E>::Ok, 0) ==
              payload(old(item), Maybe::<T>::Some, 0) }
    ensures { !is_variant(old(item), Maybe::<T>::None) ||
              payload(result, Result::<T, E>::Err, 0) == old(error) }
{
    return item.ok_or::<E>(error);
}

#[verified]
#[total]
fn main() -> u64
    ensures { result == 298 }
{
    let number: Maybe<u64> = Maybe::<u64>::Some(298);
    let absent: Maybe<u64> = Maybe::<u64>::None;
    let flag: Maybe<bool> = Maybe::<bool>::Some(true);
    let missing: Maybe<bool> = Maybe::<bool>::None;
    let yes: Result<bool, u64> = require_value::<bool, u64>(flag, 9);
    let no: Result<bool, u64> = require_value::<bool, u64>(missing, 9);
    let success: Result<u64, bool> = require_value::<u64, bool>(number, false);
    let failure: Result<u64, bool> = require_value::<u64, bool>(absent, true);
    if !success.is_ok() || success.value_or(0) != 298 { return 0; }
    match failure {
        Result::<u64, bool>::Ok(unexpected) => { return 0; },
        Result::<u64, bool>::Err(reason) => { if !reason { return 0; } },
    }
    match no {
        Result::<bool, u64>::Ok(unexpected) => { return 0; },
        Result::<bool, u64>::Err(reason) => { if reason != 9 { return 0; } },
    }
    if number.is_some() && !absent.is_some() && yes.is_ok() && !no.is_ok() {
        if yes.value_or(false) && !no.value_or(false) {
            return absent.value_or(number.value_or(0));
        }
    }
    return 0;
}

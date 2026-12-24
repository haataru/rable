mod stdlib;
use crate::stdlib::option::Option;
use crate::stdlib::option::unwrap_or;
use crate::stdlib::result_types::Result as Outcome;
use crate::stdlib::result_types::is_ok;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 18446744073709551615 }
{
    let full: Option<u64> = Option::<u64>::Some(18446744073709551615);
    let empty: Option<bool> = Option::<bool>::None;
    let r: Outcome<bool, u64> = Outcome::<bool, u64>::Ok(true);
    if !unwrap_or::<bool>(empty, false) && is_ok::<bool, u64>(r) {
        return unwrap_or::<u64>(full, 0);
    }
    return 0;
}

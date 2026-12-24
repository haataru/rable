// A full-domain API: the native public boundary need only check canonical
// transport, never an unsupported external source-level precondition.
#[verified]
#[total]
pub fn saturate(x: u64) -> u64
    ensures { x == 18446744073709551615 || result == x + 1 }
    ensures { x != 18446744073709551615 || result == x }
{
    if x == 18446744073709551615 {
        return x;
    }
    return x + 1;
}

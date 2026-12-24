// Independent read-only validation on the logical page. No assumption that
// the payload is initialized or that the caller has called prepare.
#[verified]
#[total]
pub fn check(words: &[u16], marker: u16, value: u16) -> bool
    requires { 0 < (*words).len() && (*words).len() <= 8 }
    ensures { result == ((*words)[0] == marker && (forall k: u64 in 1..(*words).len() { (*words)[k] == value })) }
{
    let n: u64 = (*words).len();
    let mut good: bool = (*words)[0] == marker;
    let mut i: u64 = 1;
    while i < n
        invariant { n == (*words).len() && n <= 8 && 1 <= i && i <= n }
        invariant { good == ((*words)[0] == marker && (forall k: u64 in 1..i { (*words)[k] == value })) }
        decreases { n - i }
    {
        good = good && (*words)[i] == value;
        i = i + 1;
    }
    return good;
}

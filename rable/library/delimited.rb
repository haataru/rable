// Bounded delimiter-framed sequences over supplied bytes, ordinary values.
// Length counts data bytes only. Once capacity is exceeded, the first N bytes
// remain exact, and overflow persists until a completed event is consumed.
pub struct Delimited<const N:u64> {
    bytes:[u8;N], used:u64, delimiter:u8, overlong:bool, ready:bool
}

#[verified]
#[total]
pub fn empty<const N:u64>(backing:[u8;N], delimiter:u8) -> Delimited<const N>
    ensures { result.used == 0 && !result.overlong && !result.ready }
    ensures { result.delimiter == delimiter }
    ensures { forall k:u64 in 0..N { result.bytes[k] == 0 } }
{
    let mut bytes:[u8;N] = backing;
    let mut i:u64 = 0;
    while i < N
        invariant { i <= N }
        invariant { forall k:u64 in 0..N { k >= i || bytes[k] == 0 } }
        decreases { N-i }
    {
        bytes[i] = 0;
        i = i+1;
    }
    return new Delimited<const N>{bytes, used:0, delimiter, overlong:false, ready:false};
}

// A delimiter completes even an empty sequence, never occupying storage.
#[verified]
#[total]
pub fn feed<const N:u64>(s:Delimited<const N>, b:u8) -> Delimited<const N>
    requires { s.used <= N && !s.ready && (!s.overlong || s.used == N) }
    requires { forall k:u64 in 0..N { k >= s.used || s.bytes[k] != s.delimiter } }
    requires { forall k:u64 in 0..N { k < s.used || s.bytes[k] == 0 } }
    ensures { result.used <= N && (!result.overlong || result.used == N) }
    ensures { result.delimiter == s.delimiter }
    ensures { forall k:u64 in 0..N { k >= result.used || result.bytes[k] != result.delimiter } }
    ensures { forall k:u64 in 0..N { k < result.used || result.bytes[k] == 0 } }
    ensures { result.ready == (b == s.delimiter) }
    ensures { result.overlong == (s.overlong || (b != s.delimiter && s.used == N)) }
    ensures { (b != s.delimiter && s.used < N) || result.used == s.used }
    ensures { b == s.delimiter || s.used == N || result.used == s.used+1 }
    ensures { forall k:u64 in 0..N {
        b == s.delimiter || s.used == N || k != s.used || result.bytes[k] == b
    } }
    ensures { forall k:u64 in 0..N {
        (b != s.delimiter && s.used < N && k == s.used) || result.bytes[k] == s.bytes[k]
    } }
{
    let mut next = s;
    if b == s.delimiter {
        next.ready = true;
        return next;
    }
    if s.used == N {
        next.overlong = true;
        return next;
    }
    next.bytes[s.used] = b;
    next.used = s.used+1;
    return next;
}

// EOF emits a nonempty or overlong partial sequence. In particular at N=0,
// any data byte sets overlong even though used necessarily stays zero.
#[verified]
#[total]
pub fn finish<const N:u64>(s:Delimited<const N>) -> Delimited<const N>
    requires { s.used <= N && !s.ready && (!s.overlong || s.used == N) }
    requires { forall k:u64 in 0..N { k >= s.used || s.bytes[k] != s.delimiter } }
    requires { forall k:u64 in 0..N { k < s.used || s.bytes[k] == 0 } }
    ensures { result.used == s.used && result.overlong == s.overlong }
    ensures { result.ready == (s.used > 0 || s.overlong) && result.delimiter == s.delimiter }
    ensures { result.used <= N && (!result.overlong || result.used == N) }
    ensures { forall k:u64 in 0..N { k >= result.used || result.bytes[k] != result.delimiter } }
    ensures { forall k:u64 in 0..N { k < result.used || result.bytes[k] == 0 } }
    ensures { forall k:u64 in 0..N { result.bytes[k] == s.bytes[k] } }
{
    let mut next = s;
    next.ready = s.used > 0 || s.overlong;
    return next;
}

// A deliberate reset consumes a ready event and retains framing configuration.
#[verified]
#[total]
pub fn reset<const N:u64>(s:Delimited<const N>) -> Delimited<const N>
    requires { s.ready }
    ensures { result.used == 0 && !result.overlong && !result.ready }
    ensures { result.delimiter == s.delimiter }
    ensures { forall k:u64 in 0..N { result.bytes[k] == 0 } }
{
    return empty::<const N>(s.bytes,s.delimiter);
}

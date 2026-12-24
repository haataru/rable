// Pure borrowed byte operations. Current shared/exclusive slice limit is 64.
// No allocation, I/O, encoding assumption, or escaping reference.
#[verified]
#[total]
pub fn equal(a: &[u8], b: &[u8]) -> bool
    ensures { result == (old(*a).len() == old(*b).len() &&
                         (forall k: u64 in 0..old(*a).len() { old(*a)[k] == old(*b)[k] })) }
{
    if (*a).len() != (*b).len() { return false; }
    return starts_with(a, b);
}

#[verified]
#[total]
pub fn starts_with(bytes: &[u8], prefix: &[u8]) -> bool
    ensures { result == (old(*prefix).len() <= old(*bytes).len() &&
                         (forall k: u64 in 0..old(*prefix).len() { old(*prefix)[k] == old(*bytes)[k] })) }
{
    let n: u64 = (*prefix).len();
    if n > (*bytes).len() { return false; }
    let mut i: u64 = 0;
    while i < n
        invariant { n == (*prefix).len() && n <= (*bytes).len() && i <= n }
        invariant { forall k: u64 in 0..i { (*prefix)[k] == (*bytes)[k] } }
        decreases { n - i }
    {
        if (*prefix)[i] != (*bytes)[i] { return false; }
        i = i + 1;
    }
    return true;
}

// A numeric search witness is shared by the tagged result and cursor users.
// The current solver can prove this quantified search at length 16; the
// tagged result wrapper and exact mutable copy use a smaller length bound.
#[verified]
#[total]
pub fn find_offset(bytes: &[u8], value: u8) -> u64
    requires { (*bytes).len() <= 16 }
    ensures { result <= old(*bytes).len() }
    ensures { result == old(*bytes).len() || old(*bytes)[result] == value }
    ensures { forall k: u64 in 0..result { old(*bytes)[k] != value } }
{
    let n: u64 = (*bytes).len();
    let mut i: u64 = 0;
    while i < n
        invariant { n == (*bytes).len() && n <= 16 && i <= n }
        invariant { forall k: u64 in 0..i { (*bytes)[k] != value } }
        decreases { n - i }
    {
        if (*bytes)[i] == value { return i; }
        i = i + 1;
    }
    return n;
}

pub enum ByteIndex { None, Some(u64) }

#[verified]
#[total]
pub fn find_byte(bytes: &[u8], value: u8) -> ByteIndex
    requires { (*bytes).len() <= 8 }
    ensures { !is_variant(result, ByteIndex::None) ||
              (forall k: u64 in 0..old(*bytes).len() { old(*bytes)[k] != value }) }
    ensures { !is_variant(result, ByteIndex::Some) ||
               payload(result, ByteIndex::Some, 0) < old(*bytes).len() }
    ensures { !is_variant(result, ByteIndex::Some) ||
               old(*bytes)[payload(result, ByteIndex::Some, 0)] == value }
    ensures { !is_variant(result, ByteIndex::Some) ||
               (forall k: u64 in 0..payload(result, ByteIndex::Some, 0) { old(*bytes)[k] != value }) }
{
    let at: u64 = find_offset(bytes, value);
    if at == (*bytes).len() { return ByteIndex::None; }
    return ByteIndex::Some(at);
}
// Copy the complete source slice only when the extents match. The existing
// conservative borrow rule requires distinct mutable/shared backing owners;
// this is not an overlapping move or an allocation.
#[verified]
#[total]
pub fn copy_from(dst: &mut [u8], src: &[u8]) -> bool
    requires { (*dst).len() <= 8 && (*src).len() <= 8 }
    ensures { (*dst).len() == old(*dst).len() }
    ensures { result == (old(*dst).len() == old(*src).len()) }
    ensures { !result || (forall k: u64 in 0..old(*dst).len() { (*dst)[k] == old(*src)[k] }) }
    ensures { result || (forall k: u64 in 0..old(*dst).len() { (*dst)[k] == old(*dst)[k] }) }
{
    let n: u64 = (*src).len();
    if n != (*dst).len() { return false; }
    let mut i: u64 = 0;
    while i < n
        invariant { n == (*src).len() && n == (*dst).len() && n <= 8 && i <= n }
        invariant { forall k: u64 in 0..i { (*dst)[k] == (*src)[k] } }
        decreases { n - i }
    {
        (*dst)[i] = (*src)[i];
        i = i + 1;
    }
    return true;
}

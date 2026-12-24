// Read one Unicode scalar's encoding. Zero is not a continuation, so zero
// padding unavailable tail bytes rejects truncation without a speculative load.
#[verified]
#[total]
fn width(a: u8, b: u8, c: u8, d: u8) -> u64
    ensures { result <= 4 }
    ensures { (result == 1) == (a < 128) }
    ensures { (result == 2) == (a >= 194 && a <= 223 && b >= 128 && b <= 191) }
    ensures { (result == 3) == (a >= 224 && a <= 239 && b >= 128 && b <= 191 && (a != 224 || b >= 160) &&
               (a != 237 || b <= 159) && c >= 128 && c <= 191) }
    ensures { (result == 4) == (a >= 240 && a <= 244 && b >= 128 && b <= 191 && (a != 240 || b >= 144) &&
               (a != 244 || b <= 143) && c >= 128 && c <= 191 && d >= 128 && d <= 191) }
{
    if a < 128 { return 1; }
    if a >= 194 && a <= 223 && b >= 128 && b <= 191 { return 2; }
    if a < 224 || a > 244 || b < 128 || b > 191 || c < 128 || c > 191 { return 0; }
    if a <= 239 {
        if (a == 224 && b < 160) || (a == 237 && b > 159) { return 0; }
        return 3;
    }
    if d < 128 || d > 191 || (a == 240 && b < 144) || (a == 244 && b > 143) { return 0; }
    return 4;
}

#[verified]
#[total]
pub fn utf8_width_at(src: &[u8], i: u64) -> u64
    ensures { result <= 4 }
    ensures { i < old(*src).len() || result == 0 }
    ensures { result == 0 || result <= old(*src).len() - i }
    ensures { (result == 1) == (i + 1 <= old(*src).len() &&
               old(*src)[i] < 128) }
    ensures { (result == 2) == (i + 2 <= old(*src).len() &&
               old(*src)[i] >= 194 && old(*src)[i] <= 223 && old(*src)[i + 1] >= 128 &&
               old(*src)[i + 1] <= 191) }
    ensures { (result == 3) == (i + 3 <= old(*src).len() &&
               old(*src)[i] >= 224 && old(*src)[i] <= 239 && old(*src)[i + 1] >= 128 &&
               old(*src)[i + 1] <= 191 && (old(*src)[i] != 224 || old(*src)[i + 1] >= 160) &&
               (old(*src)[i] != 237 || old(*src)[i + 1] <= 159) && old(*src)[i + 2] >= 128 &&
               old(*src)[i + 2] <= 191) }
    ensures { (result == 4) == (i + 4 <= old(*src).len() &&
               old(*src)[i] >= 240 && old(*src)[i] <= 244 && old(*src)[i + 1] >= 128 &&
               old(*src)[i + 1] <= 191 && (old(*src)[i] != 240 || old(*src)[i + 1] >= 144) &&
               (old(*src)[i] != 244 || old(*src)[i + 1] <= 143) && old(*src)[i + 2] >= 128 &&
               old(*src)[i + 2] <= 191 && old(*src)[i + 3] >= 128 && old(*src)[i + 3] <= 191) }
{
    let n: u64 = (*src).len();
    if i >= n { return 0; }
    let left: u64 = n - i;
    let a: u8 = (*src)[i];
    let mut b: u8 = 0;
    let mut c: u8 = 0;
    let mut d: u8 = 0;
    if left >= 2 { b = (*src)[i + 1]; }
    if left >= 3 { c = (*src)[i + 2]; }
    if left >= 4 { d = (*src)[i + 3]; }
    return width(a, b, c, d);
}

// Returns the byte offset where a scalar cannot be decoded, or the length
// of the entire slice when it is well-formed.
#[verified]
#[total]
pub fn utf8_valid_up_to(src: &[u8]) -> u64
    ensures { result <= old(*src).len() }
    ensures { result == old(*src).len() || old(*src)[result] >= 128 }
{
    let n: u64 = (*src).len();
    let mut i: u64 = 0;
    while i < n
        invariant { i <= n }
        decreases { n - i }
    {
        let w: u64 = utf8_width_at(src, i);
        if w == 0 {
            assert((*src)[i] >= 128);
            return i;
        }
        i = i + w;
    }
    return n;
}
// A Unicode scalar and the next byte offset, or a distinct terminal/error
// condition. Scalar zero is ordinary data, not a sentinel. This is a byte
// cursor, not a grapheme iterator or a claim that the preceding bytes decode.
pub enum ScalarStep { Scalar(u32, u64), End, Invalid, OutOfBounds }

#[verified]
#[total]
pub fn utf8_step(src: &[u8], i: u64) -> ScalarStep
    ensures { is_variant(result, ScalarStep::End) == (i == old(*src).len()) }
    ensures { is_variant(result, ScalarStep::OutOfBounds) == (i > old(*src).len()) }
    ensures { !is_variant(result, ScalarStep::Invalid) || i < old(*src).len() }
    ensures { !is_variant(result, ScalarStep::Scalar) ||
               (i < old(*src).len() && payload(result, ScalarStep::Scalar, 1) > i &&
                payload(result, ScalarStep::Scalar, 1) <= old(*src).len() &&
                payload(result, ScalarStep::Scalar, 1) - i <= 4) }
    ensures { !is_variant(result, ScalarStep::Scalar) ||
               (payload(result, ScalarStep::Scalar, 0) <= 1114111 &&
                (payload(result, ScalarStep::Scalar, 0) < 55296 ||
                 payload(result, ScalarStep::Scalar, 0) > 57343)) }
    ensures { (is_variant(result, ScalarStep::Scalar) && payload(result, ScalarStep::Scalar, 1) == i + 1) ==
               (i + 1 <= old(*src).len() && old(*src)[i] < 128) }
    ensures { (is_variant(result, ScalarStep::Scalar) && payload(result, ScalarStep::Scalar, 1) == i + 2) ==
               (i + 2 <= old(*src).len() && old(*src)[i] >= 194 && old(*src)[i] <= 223 &&
                old(*src)[i + 1] >= 128 && old(*src)[i + 1] <= 191) }
    ensures { (is_variant(result, ScalarStep::Scalar) && payload(result, ScalarStep::Scalar, 1) == i + 3) ==
               (i + 3 <= old(*src).len() && old(*src)[i] >= 224 && old(*src)[i] <= 239 &&
                old(*src)[i + 1] >= 128 && old(*src)[i + 1] <= 191 &&
                (old(*src)[i] != 224 || old(*src)[i + 1] >= 160) &&
                (old(*src)[i] != 237 || old(*src)[i + 1] <= 159) &&
                old(*src)[i + 2] >= 128 && old(*src)[i + 2] <= 191) }
    // Split the width-four equivalence into necessary conditions and the
    // three canonical lead-byte cases to respect the expression-size bound.
    ensures { !is_variant(result, ScalarStep::Scalar) || payload(result, ScalarStep::Scalar, 1) != i + 4 ||
               (i + 4 <= old(*src).len() && old(*src)[i] >= 240 && old(*src)[i] <= 244) }
    ensures { !is_variant(result, ScalarStep::Scalar) || payload(result, ScalarStep::Scalar, 1) != i + 4 ||
               (old(*src)[i + 1] >= 128 && old(*src)[i + 1] <= 191 &&
                (old(*src)[i] != 240 || old(*src)[i + 1] >= 144) &&
                (old(*src)[i] != 244 || old(*src)[i + 1] <= 143)) }
    ensures { !is_variant(result, ScalarStep::Scalar) || payload(result, ScalarStep::Scalar, 1) != i + 4 ||
               (old(*src)[i + 2] >= 128 && old(*src)[i + 2] <= 191 &&
                old(*src)[i + 3] >= 128 && old(*src)[i + 3] <= 191) }
    ensures { !(i + 4 <= old(*src).len() && old(*src)[i] == 240 &&
                old(*src)[i + 1] >= 144 && old(*src)[i + 1] <= 191 &&
                old(*src)[i + 2] >= 128 && old(*src)[i + 2] <= 191 &&
                old(*src)[i + 3] >= 128 && old(*src)[i + 3] <= 191) ||
               (is_variant(result, ScalarStep::Scalar) && payload(result, ScalarStep::Scalar, 1) == i + 4) }
    ensures { !(i + 4 <= old(*src).len() && old(*src)[i] >= 241 && old(*src)[i] <= 243 &&
                old(*src)[i + 1] >= 128 && old(*src)[i + 1] <= 191 &&
                old(*src)[i + 2] >= 128 && old(*src)[i + 2] <= 191 &&
                old(*src)[i + 3] >= 128 && old(*src)[i + 3] <= 191) ||
               (is_variant(result, ScalarStep::Scalar) && payload(result, ScalarStep::Scalar, 1) == i + 4) }
    ensures { !(i + 4 <= old(*src).len() && old(*src)[i] == 244 &&
                old(*src)[i + 1] >= 128 && old(*src)[i + 1] <= 143 &&
                old(*src)[i + 2] >= 128 && old(*src)[i + 2] <= 191 &&
                old(*src)[i + 3] >= 128 && old(*src)[i + 3] <= 191) ||
               (is_variant(result, ScalarStep::Scalar) && payload(result, ScalarStep::Scalar, 1) == i + 4) }
    ensures { !is_variant(result, ScalarStep::Scalar) || payload(result, ScalarStep::Scalar, 1) != i + 1 ||
               payload(result, ScalarStep::Scalar, 0) == cast::<u32>(old(*src)[i]) }
    ensures { !is_variant(result, ScalarStep::Scalar) || payload(result, ScalarStep::Scalar, 1) != i + 2 ||
               payload(result, ScalarStep::Scalar, 0) == (cast::<u32>(old(*src)[i]) - 192) * 64 +
                cast::<u32>(old(*src)[i + 1]) - 128 }
    ensures { !is_variant(result, ScalarStep::Scalar) || payload(result, ScalarStep::Scalar, 1) != i + 3 ||
               payload(result, ScalarStep::Scalar, 0) == (cast::<u32>(old(*src)[i]) - 224) * 4096 +
                (cast::<u32>(old(*src)[i + 1]) - 128) * 64 + cast::<u32>(old(*src)[i + 2]) - 128 }
    ensures { !is_variant(result, ScalarStep::Scalar) || payload(result, ScalarStep::Scalar, 1) != i + 4 ||
               payload(result, ScalarStep::Scalar, 0) == (cast::<u32>(old(*src)[i]) - 240) * 262144 +
                (cast::<u32>(old(*src)[i + 1]) - 128) * 4096 +
                (cast::<u32>(old(*src)[i + 2]) - 128) * 64 + cast::<u32>(old(*src)[i + 3]) - 128 }
{
    let n: u64 = (*src).len();
    if i == n { return ScalarStep::End; }
    if i > n { return ScalarStep::OutOfBounds; }
    let w: u64 = utf8_width_at(src, i);
    if w == 0 { return ScalarStep::Invalid; }
    let a: u32 = cast::<u32>((*src)[i]);
    if w == 1 { return ScalarStep::Scalar(a, i + 1); }
    let b: u32 = cast::<u32>((*src)[i + 1]) - 128;
    if w == 2 { return ScalarStep::Scalar((a - 192) * 64 + b, i + 2); }
    let c: u32 = cast::<u32>((*src)[i + 2]) - 128;
    if w == 3 { return ScalarStep::Scalar((a - 224) * 4096 + b * 64 + c, i + 3); }
    let d: u32 = cast::<u32>((*src)[i + 3]) - 128;
    return ScalarStep::Scalar((a - 240) * 262144 + b * 4096 + c * 64 + d, i + 4);
}

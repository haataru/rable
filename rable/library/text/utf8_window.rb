//! Bounded UTF-8 framing for a streaming caller which has not necessarily
//! acquired all bytes of the next scalar. No memory, I/O or String effects.

// width is the complete scalar width, even when bytes are still missing.
// status: 0 complete, 1 needs more bytes, 2 empty, 3 malformed, 4 invalid
// active extent. A complete first scalar ignores bytes belonging to later
// scalars, and all states ignore bytes past used.
pub struct Utf8Boundary { width:u64, status:u8 }

#[verified]
#[total]
pub fn utf8_window_boundary(bytes:[u8;4], used:u64) -> Utf8Boundary
    ensures { result.width <= 4 && result.status <= 4 }
    ensures { (result.status == 4) == (used > 4) }
    ensures { (result.status == 2) == (used == 0) }
    ensures { (result.status == 3) == (used >= 1 && used <= 4 && result.width == 0) }
    ensures { (result.status == 0) == (result.width > 0 && result.width <= used) }
    ensures { (result.status == 1) == (result.width > used && used > 0) }
    ensures { (result.width == 1) == (used >= 1 && used <= 4 && bytes[0] < 128) }
    ensures { (result.width == 2) == (used >= 1 && used <= 4 && bytes[0] >= 194 && bytes[0] <= 223 &&
               (used < 2 || (bytes[1] >= 128 && bytes[1] <= 191))) }
    ensures { (result.width == 3) == (used >= 1 && used <= 4 && bytes[0] >= 224 && bytes[0] <= 239 &&
               (used < 2 || (bytes[1] >= 128 && bytes[1] <= 191 && (bytes[0] != 224 || bytes[1] >= 160) &&
               (bytes[0] != 237 || bytes[1] <= 159))) &&
               (used < 3 || (bytes[2] >= 128 && bytes[2] <= 191))) }
    ensures { (result.width == 4) == (used >= 1 && used <= 4 && bytes[0] >= 240 && bytes[0] <= 244 &&
               (used < 2 || (bytes[1] >= 128 && bytes[1] <= 191 && (bytes[0] != 240 || bytes[1] >= 144) &&
               (bytes[0] != 244 || bytes[1] <= 143))) &&
               (used < 3 || (bytes[2] >= 128 && bytes[2] <= 191)) &&
               (used < 4 || (bytes[3] >= 128 && bytes[3] <= 191))) }
{
    if used > 4 { return new Utf8Boundary {width:0,status:4}; }
    if used == 0 { return new Utf8Boundary {width:0,status:2}; }
    let a:u8 = bytes[0];
    if a < 128 { return new Utf8Boundary {width:1,status:0}; }

    if a < 194 || a > 244 { return new Utf8Boundary {width:0,status:3}; }
    if used >= 2 {
        let b:u8 = bytes[1];
        if b < 128 || b > 191 ||
           (a == 224 && b < 160) || (a == 237 && b > 159) ||
           (a == 240 && b < 144) || (a == 244 && b > 143) {
            return new Utf8Boundary {width:0,status:3};
        }
    }
    if a <= 223 {
        if used < 2 { return new Utf8Boundary {width:2,status:1}; }
        return new Utf8Boundary {width:2,status:0};
    }
    if used >= 3 && (bytes[2] < 128 || bytes[2] > 191) {
        return new Utf8Boundary {width:0,status:3};
    }
    if a <= 239 {
        if used < 3 { return new Utf8Boundary {width:3,status:1}; }
        return new Utf8Boundary {width:3,status:0};
    }
    if used >= 4 && (bytes[3] < 128 || bytes[3] > 191) {
        return new Utf8Boundary {width:0,status:3};
    }
    if used < 4 { return new Utf8Boundary {width:4,status:1}; }
    return new Utf8Boundary {width:4,status:0};
}


// A decoded scalar is a Copy value, not an owned String, iterator, or
// character index. Width/status preserve the framing contract above; value
// is zero on every non-complete status (including empty/incomplete).
pub struct Utf8Scalar { width:u64, status:u8, value:u64 }

#[verified]
#[total]
pub fn utf8_window_decode(bytes:[u8;4], used:u64) -> Utf8Scalar
    ensures { result.width <= 4 && result.status <= 4 }
    ensures { (result.status == 4) == (used > 4) }
    ensures { (result.status == 2) == (used == 0) }
    ensures { (result.status == 3) == (used >= 1 && used <= 4 && result.width == 0) }
    ensures { (result.status == 0) == (result.width > 0 && result.width <= used) }
    ensures { (result.status == 1) == (result.width > used && used > 0) }
    ensures { (result.width == 1) == (used >= 1 && used <= 4 && bytes[0] < 128) }
    ensures { (result.width == 2) == (used >= 1 && used <= 4 && bytes[0] >= 194 && bytes[0] <= 223 &&
               (used < 2 || (bytes[1] >= 128 && bytes[1] <= 191))) }
    ensures { (result.width == 3) == (used >= 1 && used <= 4 && bytes[0] >= 224 && bytes[0] <= 239 &&
               (used < 2 || (bytes[1] >= 128 && bytes[1] <= 191 && (bytes[0] != 224 || bytes[1] >= 160) &&
               (bytes[0] != 237 || bytes[1] <= 159))) &&
               (used < 3 || (bytes[2] >= 128 && bytes[2] <= 191))) }
    ensures { (result.width == 4) == (used >= 1 && used <= 4 && bytes[0] >= 240 && bytes[0] <= 244 &&
               (used < 2 || (bytes[1] >= 128 && bytes[1] <= 191 && (bytes[0] != 240 || bytes[1] >= 144) &&
               (bytes[0] != 244 || bytes[1] <= 143))) &&
               (used < 3 || (bytes[2] >= 128 && bytes[2] <= 191)) &&
               (used < 4 || (bytes[3] >= 128 && bytes[3] <= 191))) }
    ensures { result.status == 0 || result.value == 0 }
    ensures { result.value <= 1114111 && (result.value < 55296 || result.value > 57343) }
    ensures { result.status != 0 || result.width != 1 || result.value == cast::<u64>(bytes[0]) }
    ensures { result.status != 0 || result.width != 2 || result.value ==
              (cast::<u64>(bytes[0])-192)*64 + cast::<u64>(bytes[1])-128 }
    ensures { result.status != 0 || result.width != 3 || result.value ==
              (cast::<u64>(bytes[0])-224)*4096 + (cast::<u64>(bytes[1])-128)*64 + cast::<u64>(bytes[2])-128 }
    ensures { result.status != 0 || result.width != 4 || result.value ==
              (cast::<u64>(bytes[0])-240)*262144 + (cast::<u64>(bytes[1])-128)*4096 +
              (cast::<u64>(bytes[2])-128)*64 + cast::<u64>(bytes[3])-128 }
    ensures { result.status != 0 || result.width != 1 || result.value < 128 }
    ensures { result.status != 0 || result.width != 2 || (result.value >= 128 && result.value <= 2047) }
    ensures { result.status != 0 || result.width != 3 || (result.value >= 2048 && result.value <= 65535) }
    ensures { result.status != 0 || result.width != 4 || result.value >= 65536 }
{
    // The existing boundary function performs framing and Unicode validity once.
    // These arithmetic branches only decode the complete scalar payload.
    let boundary:Utf8Boundary = utf8_window_boundary(bytes,used);
    if boundary.status != 0 {
        return new Utf8Scalar {width:boundary.width,status:boundary.status,value:0};
    }
    let a:u64 = cast::<u64>(bytes[0]);
    if boundary.width == 1 {
        return new Utf8Scalar {width:1,status:0,value:a};
    }
    let b:u64 = cast::<u64>(bytes[1]);
    if boundary.width == 2 {
        let cp:u64 = (a-192)*64 + b-128;
        return new Utf8Scalar {width:2,status:0,value:cp};
    }
    let c:u64 = cast::<u64>(bytes[2]);
    if boundary.width == 3 {
        let cp:u64 = (a-224)*4096 + (b-128)*64 + c-128;
        return new Utf8Scalar {width:3,status:0,value:cp};
    }
    let d:u64 = cast::<u64>(bytes[3]);
    let cp:u64 = (a-240)*262144 + (b-128)*4096 + (c-128)*64 + d-128;
    return new Utf8Scalar {width:4,status:0,value:cp};
}
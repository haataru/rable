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

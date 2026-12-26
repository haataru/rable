// Bounded LF-framed line transitions over supplied bytes, without I/O.
// After a ready event the caller consumes it and explicitly calls empty_line.
pub struct LineState { bytes:[u8;16], used:u64, overlong:bool, ready:bool }

#[verified]
#[total]
pub fn empty_line() -> LineState
    ensures { result.used == 0 && !result.overlong && !result.ready }
    ensures { forall k:u64 in 0..16 { result.bytes[k] == 0 } }
{
    return new LineState { bytes:[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
                           used:0, overlong:false, ready:false };
}

#[verified]
#[total]
pub fn feed(s:LineState, b:u8) -> LineState
    requires { s.used <= 16 && !s.ready && (!s.overlong || s.used == 16) }
    requires { forall k:u64 in 0..16 { k >= s.used || s.bytes[k] != 10 } }
    requires { forall k:u64 in 0..16 { k < s.used || s.bytes[k] == 0 } }
    ensures { result.used <= 16 && (!result.overlong || result.used == 16) }
    ensures { forall k:u64 in 0..16 { k >= result.used || result.bytes[k] != 10 } }
    ensures { forall k:u64 in 0..16 { k < result.used || result.bytes[k] == 0 } }
    ensures { result.ready == (b == 10) }
    ensures { result.overlong == (s.overlong || (b != 10 && s.used == 16)) }
    ensures { b != 10 && s.used < 16 || result.used == s.used }
    ensures { b == 10 || s.used == 16 || result.used == s.used+1 }
    ensures { forall k:u64 in 0..16 {
        b == 10 || s.used == 16 || k != s.used || result.bytes[k] == b
    } }
    ensures { forall k:u64 in 0..16 {
        (b != 10 && s.used < 16 && k == s.used) || result.bytes[k] == s.bytes[k]
    } }
{
    if b == 10 {
        return new LineState { bytes:s.bytes, used:s.used, overlong:s.overlong, ready:true };
    }
    if s.used == 16 {
        return new LineState { bytes:s.bytes, used:s.used, overlong:true, ready:false };
    }
    let mut bytes:[u8;16] = s.bytes;
    bytes[s.used] = b;
    return new LineState { bytes, used:s.used+1, overlong:false, ready:false };
}

// An empty partial line at EOF is not an event; an LF at an empty line is.
#[verified]
#[total]
pub fn finish(s:LineState) -> LineState
    requires { s.used <= 16 && !s.ready && (!s.overlong || s.used == 16) }
    requires { forall k:u64 in 0..16 { k >= s.used || s.bytes[k] != 10 } }
    requires { forall k:u64 in 0..16 { k < s.used || s.bytes[k] == 0 } }
    ensures { result.used == s.used && result.overlong == s.overlong }
    ensures { result.ready == (s.used > 0) }
    ensures { result.used <= 16 && (!result.overlong || result.used == 16) }
    ensures { forall k:u64 in 0..16 { k >= result.used || result.bytes[k] != 10 } }
    ensures { forall k:u64 in 0..16 { k < result.used || result.bytes[k] == 0 } }
    ensures { forall k:u64 in 0..16 { result.bytes[k] == s.bytes[k] } }
{
    return new LineState { bytes:s.bytes, used:s.used, overlong:s.overlong, ready:s.used>0 };
}

// Wire extent for a completed bounded line. An overlong stream has lost its
// exact original length; 17 is only the rejected-overflow sentinel, not a
// claimed byte count. Preserve the distinction from a valid full 16 bytes.
#[verified]
#[total]
pub fn completed_transport_length(s:LineState) -> u64
    requires { s.ready && s.used <= 16 && (!s.overlong || s.used == 16) }
    ensures { (result == 17) == s.overlong }
    ensures { s.overlong || result == s.used }
    ensures { result <= 17 }
{
    if s.overlong { return 17; }
    return s.used;
}

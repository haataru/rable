// Host transport for a 16-byte source buffer. No parsing or I/O.
// Bytes 0..7 are the low-to-high octets of lo; bytes 8..15 of hi.

struct SplitOctet { byte:u8, rest:u64 }

#[verified]
#[total]
fn split_octet(word:u64) -> SplitOctet
    ensures { word == cast::<u64>(result.byte) + result.rest * 256 }
    ensures { result.rest <= 72057594037927935 }
{
    return new SplitOctet {byte:cast::<u8>(word%256),rest:word/256};
}

#[verified]
#[total]
fn unpack_word(word:u64) -> [u8;8]
    ensures { word == cast::<u64>(result[0]) + cast::<u64>(result[1]) * 256 + cast::<u64>(result[2]) * 65536 + cast::<u64>(result[3]) * 16777216 + cast::<u64>(result[4]) * 4294967296 + cast::<u64>(result[5]) * 1099511627776 + cast::<u64>(result[6]) * 281474976710656 + cast::<u64>(result[7]) * 72057594037927936 }
{
    let x0 = split_octet(word);
    let x1 = split_octet(x0.rest);
    let x2 = split_octet(x1.rest);
    let x3 = split_octet(x2.rest);
    let x4 = split_octet(x3.rest);
    let x5 = split_octet(x4.rest);
    let x6 = split_octet(x5.rest);
    let x7 = split_octet(x6.rest);
    return [x0.byte,x1.byte,x2.byte,x3.byte,x4.byte,x5.byte,x6.byte,x7.byte];
}

#[verified]
#[total]
pub fn unpack_line_words(lo:u64,hi:u64) -> [u8;16]
    ensures { lo == cast::<u64>(result[0]) + cast::<u64>(result[1]) * 256 + cast::<u64>(result[2]) * 65536 + cast::<u64>(result[3]) * 16777216 + cast::<u64>(result[4]) * 4294967296 + cast::<u64>(result[5]) * 1099511627776 + cast::<u64>(result[6]) * 281474976710656 + cast::<u64>(result[7]) * 72057594037927936 }
    ensures { hi == cast::<u64>(result[8]) + cast::<u64>(result[9]) * 256 + cast::<u64>(result[10]) * 65536 + cast::<u64>(result[11]) * 16777216 + cast::<u64>(result[12]) * 4294967296 + cast::<u64>(result[13]) * 1099511627776 + cast::<u64>(result[14]) * 281474976710656 + cast::<u64>(result[15]) * 72057594037927936 }
{
    let l = unpack_word(lo);
    let h = unpack_word(hi);
    return [l[0],l[1],l[2],l[3],l[4],l[5],l[6],l[7],h[0],h[1],h[2],h[3],h[4],h[5],h[6],h[7]];
}

// Canonical little-endian transport for an already initialized prefix.
// Overlong input is explicitly rejected; its truncated prefix cannot be used.
pub struct PackedLine { lo:u64, hi:u64, used:u64, too_long:bool }

#[verified]
#[total]
fn pack_word(bytes:[u8;8]) -> u64
    ensures { result == cast::<u64>(bytes[0]) + cast::<u64>(bytes[1])*256 + cast::<u64>(bytes[2])*65536 + cast::<u64>(bytes[3])*16777216 + cast::<u64>(bytes[4])*4294967296 + cast::<u64>(bytes[5])*1099511627776 + cast::<u64>(bytes[6])*281474976710656 + cast::<u64>(bytes[7])*72057594037927936 }
{
    return cast::<u64>(bytes[0]) + cast::<u64>(bytes[1])*256 + cast::<u64>(bytes[2])*65536 + cast::<u64>(bytes[3])*16777216 + cast::<u64>(bytes[4])*4294967296 + cast::<u64>(bytes[5])*1099511627776 + cast::<u64>(bytes[6])*281474976710656 + cast::<u64>(bytes[7])*72057594037927936;
}

#[verified]
#[total]
fn zero_suffix(src:[u8;16], used:u64) -> [u8;16]
    requires { used <= 16 }
    ensures { forall k:u64 in 0..16 { k >= used || result[k] == src[k] } }
    ensures { forall k:u64 in 0..16 { k < used || result[k] == 0 } }
{
    let mut next = src;
    let mut i:u64 = used;
    while i < 16
        invariant { used <= i && i <= 16 }
        invariant { forall k:u64 in 0..16 { (k >= used && k < i) || next[k] == src[k] } }
        invariant { forall k:u64 in 0..16 { k < used || k >= i || next[k] == 0 } }
        decreases { 16-i }
    {
        next[i] = 0;
        i = i+1;
    }
    return next;
}

#[verified]
#[total]
pub fn pack_line_prefix(src:[u8;16], used:u64) -> PackedLine
    ensures { result.used == used && result.too_long == (used > 16) }
    ensures { !result.too_long || (result.lo == 0 && result.hi == 0) }
    ensures { result.too_long || used != 0 || result.lo == 0 }
    ensures { result.too_long || used != 1 || result.lo == cast::<u64>(src[0]) }
    ensures { result.too_long || used != 2 || result.lo == cast::<u64>(src[0]) + cast::<u64>(src[1])*256 }
    ensures { result.too_long || used != 3 || result.lo == cast::<u64>(src[0]) + cast::<u64>(src[1])*256 + cast::<u64>(src[2])*65536 }
    ensures { result.too_long || used != 4 || result.lo == cast::<u64>(src[0]) + cast::<u64>(src[1])*256 + cast::<u64>(src[2])*65536 + cast::<u64>(src[3])*16777216 }
    ensures { result.too_long || used != 5 || result.lo == cast::<u64>(src[0]) + cast::<u64>(src[1])*256 + cast::<u64>(src[2])*65536 + cast::<u64>(src[3])*16777216 + cast::<u64>(src[4])*4294967296 }
    ensures { result.too_long || used != 6 || result.lo == cast::<u64>(src[0]) + cast::<u64>(src[1])*256 + cast::<u64>(src[2])*65536 + cast::<u64>(src[3])*16777216 + cast::<u64>(src[4])*4294967296 + cast::<u64>(src[5])*1099511627776 }
    ensures { result.too_long || used != 7 || result.lo == cast::<u64>(src[0]) + cast::<u64>(src[1])*256 + cast::<u64>(src[2])*65536 + cast::<u64>(src[3])*16777216 + cast::<u64>(src[4])*4294967296 + cast::<u64>(src[5])*1099511627776 + cast::<u64>(src[6])*281474976710656 }
    ensures { result.too_long || used < 8 || result.lo == cast::<u64>(src[0]) + cast::<u64>(src[1])*256 + cast::<u64>(src[2])*65536 + cast::<u64>(src[3])*16777216 + cast::<u64>(src[4])*4294967296 + cast::<u64>(src[5])*1099511627776 + cast::<u64>(src[6])*281474976710656 + cast::<u64>(src[7])*72057594037927936 }
    ensures { result.too_long || used > 8 || result.hi == 0 }
    ensures { result.too_long || used != 9 || result.hi == cast::<u64>(src[8]) }
    ensures { result.too_long || used != 10 || result.hi == cast::<u64>(src[8]) + cast::<u64>(src[9])*256 }
    ensures { result.too_long || used != 11 || result.hi == cast::<u64>(src[8]) + cast::<u64>(src[9])*256 + cast::<u64>(src[10])*65536 }
    ensures { result.too_long || used != 12 || result.hi == cast::<u64>(src[8]) + cast::<u64>(src[9])*256 + cast::<u64>(src[10])*65536 + cast::<u64>(src[11])*16777216 }
    ensures { result.too_long || used != 13 || result.hi == cast::<u64>(src[8]) + cast::<u64>(src[9])*256 + cast::<u64>(src[10])*65536 + cast::<u64>(src[11])*16777216 + cast::<u64>(src[12])*4294967296 }
    ensures { result.too_long || used != 14 || result.hi == cast::<u64>(src[8]) + cast::<u64>(src[9])*256 + cast::<u64>(src[10])*65536 + cast::<u64>(src[11])*16777216 + cast::<u64>(src[12])*4294967296 + cast::<u64>(src[13])*1099511627776 }
    ensures { result.too_long || used != 15 || result.hi == cast::<u64>(src[8]) + cast::<u64>(src[9])*256 + cast::<u64>(src[10])*65536 + cast::<u64>(src[11])*16777216 + cast::<u64>(src[12])*4294967296 + cast::<u64>(src[13])*1099511627776 + cast::<u64>(src[14])*281474976710656 }
    ensures { result.too_long || used != 16 || result.hi == cast::<u64>(src[8]) + cast::<u64>(src[9])*256 + cast::<u64>(src[10])*65536 + cast::<u64>(src[11])*16777216 + cast::<u64>(src[12])*4294967296 + cast::<u64>(src[13])*1099511627776 + cast::<u64>(src[14])*281474976710656 + cast::<u64>(src[15])*72057594037927936 }
{
    if used > 16 {
        return new PackedLine {lo:0,hi:0,used,too_long:true};
    }
    let bytes = zero_suffix(src,used);
    let lo = pack_word([bytes[0],bytes[1],bytes[2],bytes[3],bytes[4],bytes[5],bytes[6],bytes[7]]);
    let hi = pack_word([bytes[8],bytes[9],bytes[10],bytes[11],bytes[12],bytes[13],bytes[14],bytes[15]]);
    return new PackedLine {lo,hi,used,too_long:false};
}

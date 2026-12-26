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

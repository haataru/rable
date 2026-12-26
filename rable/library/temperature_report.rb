// Compact ASCII presentation of temperature_excursions::status.
// The first index is zero based; padding is not part of the line.
pub struct StatusLine { bytes:[u8;14], used:u64 }

#[verified]
#[total]
pub fn format_status(code:u64) -> StatusLine
    requires { code <= 8 }
    ensures { result.used <= 14 }
    ensures { forall k:u64 in 0..14 { k < result.used || result.bytes[k] == 0 } }
    ensures { !(code == 0) ||
        result.used == 6 && result.bytes[0] == 99 && result.bytes[1] == 108 &&
        result.bytes[2] == 101 && result.bytes[3] == 97 && result.bytes[4] == 114 &&
        result.bytes[5] == 10
    }
    ensures { !(code == 7) ||
        result.used == 14 && result.bytes[0] == 105 && result.bytes[1] == 110 &&
        result.bytes[2] == 118 && result.bytes[3] == 97 && result.bytes[4] == 108 &&
        result.bytes[5] == 105 && result.bytes[6] == 100 && result.bytes[7] == 32 &&
        result.bytes[8] == 99 && result.bytes[9] == 111 && result.bytes[10] == 117 &&
        result.bytes[11] == 110 && result.bytes[12] == 116 && result.bytes[13] == 10
    }
    ensures { !(code == 8) ||
        result.used == 14 && result.bytes[0] == 105 && result.bytes[1] == 110 &&
        result.bytes[2] == 118 && result.bytes[3] == 101 && result.bytes[4] == 114 &&
        result.bytes[5] == 116 && result.bytes[6] == 101 && result.bytes[7] == 100 &&
        result.bytes[8] == 32 && result.bytes[9] == 98 && result.bytes[10] == 97 &&
        result.bytes[11] == 110 && result.bytes[12] == 100 && result.bytes[13] == 10
    }
    ensures { !(code == 1 || code == 3 || code == 5) ||
        result.used == 8 && result.bytes[0] == 98 && result.bytes[1] == 101 &&
        result.bytes[2] == 108 && result.bytes[3] == 111 && result.bytes[4] == 119 &&
        result.bytes[5] == 32 && 2*cast::<u64>(result.bytes[6]) == code+95 && result.bytes[7] == 10
    }
    ensures { !(code == 2 || code == 4 || code == 6) ||
        result.used == 8 && result.bytes[0] == 97 && result.bytes[1] == 98 &&
        result.bytes[2] == 111 && result.bytes[3] == 118 && result.bytes[4] == 101 &&
        result.bytes[5] == 32 && 2*cast::<u64>(result.bytes[6]) == code+94 && result.bytes[7] == 10
    }
{
    if code == 0 {
        return new StatusLine { bytes:[99,108,101,97,114,10,0,0,0,0,0,0,0,0], used:6 };
    }
    if code == 7 {
        return new StatusLine { bytes:[105,110,118,97,108,105,100,32,99,111,117,110,116,10], used:14 };
    }
    if code == 8 {
        return new StatusLine { bytes:[105,110,118,101,114,116,101,100,32,98,97,110,100,10], used:14 };
    }
    let first:u8 = 48 + cast::<u8>((code-1)/2);
    if code % 2 == 1 {
        return new StatusLine { bytes:[98,101,108,111,119,32,first,10,0,0,0,0,0,0], used:8 };
    }
    return new StatusLine { bytes:[97,98,111,118,101,32,first,10,0,0,0,0,0,0], used:8 };
}

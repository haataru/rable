// Presentation for the full bounded-line continuation protocol. This is pure
// formatting; it neither reads nor writes a stream. Unlike batch-only 7/8,
// this protocol has explicit parser failures, empty EOF and read failure.
use crate::temperature_report::format_status;

pub struct LineReport { bytes:[u8;16], used:u64, known:bool }

#[verified]
#[total]
pub fn format_line_status(code:u64) -> LineReport
    ensures { result.known == (code <= 6 || (code >= 40001 && code <= 40004) || code == 50001 || code == 50002) }
    ensures { result.used > 0 && result.used <= 16 }
    ensures { result.bytes[result.used-1] == 10 }
    ensures { forall k:u64 in 0..16 { k < result.used || result.bytes[k] == 0 } }
    ensures { forall k:u64 in 0..16 {
        k+1 >= result.used || (result.bytes[k] >= 32 && result.bytes[k] <= 126)
    } }
    ensures { code != 0 || (result.used == 6 && result.bytes[0] == 99 &&
        result.bytes[1] == 108 && result.bytes[2] == 101 &&
        result.bytes[3] == 97 && result.bytes[4] == 114 && result.bytes[5] == 10) }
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
    ensures { code != 40001 || result.used == 10 }
    ensures { code != 40001 || (result.bytes[0] == 109 && result.bytes[1] == 97 && result.bytes[2] == 108 && result.bytes[3] == 102) }
    ensures { code != 40001 || (result.bytes[4] == 111 && result.bytes[5] == 114 && result.bytes[6] == 109 && result.bytes[7] == 101) }
    ensures { code != 40001 || (result.bytes[8] == 100 && result.bytes[9] == 10) }
    ensures { code != 40002 || result.used == 13 }
    ensures { code != 40002 || (result.bytes[0] == 111 && result.bytes[1] == 117 && result.bytes[2] == 116 && result.bytes[3] == 32) }
    ensures { code != 40002 || (result.bytes[4] == 111 && result.bytes[5] == 102 && result.bytes[6] == 32 && result.bytes[7] == 114) }
    ensures { code != 40002 || (result.bytes[8] == 97 && result.bytes[9] == 110 && result.bytes[10] == 103 && result.bytes[11] == 101) }
    ensures { code != 40002 || (result.bytes[12] == 10) }
    ensures { code != 40003 || result.used == 14 }
    ensures { code != 40003 || (result.bytes[0] == 105 && result.bytes[1] == 110 && result.bytes[2] == 118 && result.bytes[3] == 97) }
    ensures { code != 40003 || (result.bytes[4] == 108 && result.bytes[5] == 105 && result.bytes[6] == 100 && result.bytes[7] == 32) }
    ensures { code != 40003 || (result.bytes[8] == 99 && result.bytes[9] == 111 && result.bytes[10] == 117 && result.bytes[11] == 110) }
    ensures { code != 40003 || (result.bytes[12] == 116 && result.bytes[13] == 10) }
    ensures { code != 40004 || result.used == 14 }
    ensures { code != 40004 || (result.bytes[0] == 108 && result.bytes[1] == 105 && result.bytes[2] == 110 && result.bytes[3] == 101) }
    ensures { code != 40004 || (result.bytes[4] == 32 && result.bytes[5] == 116 && result.bytes[6] == 111 && result.bytes[7] == 111) }
    ensures { code != 40004 || (result.bytes[8] == 32 && result.bytes[9] == 108 && result.bytes[10] == 111 && result.bytes[11] == 110) }
    ensures { code != 40004 || (result.bytes[12] == 103 && result.bytes[13] == 10) }
    ensures { code != 50001 || result.used == 10 }
    ensures { code != 50001 || (result.bytes[0] == 101 && result.bytes[1] == 109 && result.bytes[2] == 112 && result.bytes[3] == 116) }
    ensures { code != 50001 || (result.bytes[4] == 121 && result.bytes[5] == 32 && result.bytes[6] == 101 && result.bytes[7] == 111) }
    ensures { code != 50001 || (result.bytes[8] == 102 && result.bytes[9] == 10) }
    ensures { code != 50002 || result.used == 11 }
    ensures { code != 50002 || (result.bytes[0] == 114 && result.bytes[1] == 101 && result.bytes[2] == 97 && result.bytes[3] == 100) }
    ensures { code != 50002 || (result.bytes[4] == 32 && result.bytes[5] == 101 && result.bytes[6] == 114 && result.bytes[7] == 114) }
    ensures { code != 50002 || (result.bytes[8] == 111 && result.bytes[9] == 114 && result.bytes[10] == 10) }
    ensures { result.known || result.used == 15 }
    ensures { result.known || (result.bytes[0] == 105 && result.bytes[1] == 110 && result.bytes[2] == 118 && result.bytes[3] == 97) }
    ensures { result.known || (result.bytes[4] == 108 && result.bytes[5] == 105 && result.bytes[6] == 100 && result.bytes[7] == 32) }
    ensures { result.known || (result.bytes[8] == 115 && result.bytes[9] == 116 && result.bytes[10] == 97 && result.bytes[11] == 116) }
    ensures { result.known || (result.bytes[12] == 117 && result.bytes[13] == 115 && result.bytes[14] == 10) }
{
    if code <= 6 {
        let r = format_status(code);
        return new LineReport {bytes:[r.bytes[0],r.bytes[1],r.bytes[2],r.bytes[3],
            r.bytes[4],r.bytes[5],r.bytes[6],r.bytes[7],r.bytes[8],r.bytes[9],
            r.bytes[10],r.bytes[11],r.bytes[12],r.bytes[13],0,0], used:r.used, known:true};
    }
    if code == 40001 { return new LineReport {bytes:[109,97,108,102,111,114,109,101,100,10,0,0,0,0,0,0], used:10, known:true}; }
    if code == 40002 { return new LineReport {bytes:[111,117,116,32,111,102,32,114,97,110,103,101,10,0,0,0], used:13, known:true}; }
    if code == 40003 { return new LineReport {bytes:[105,110,118,97,108,105,100,32,99,111,117,110,116,10,0,0], used:14, known:true}; }
    if code == 40004 { return new LineReport {bytes:[108,105,110,101,32,116,111,111,32,108,111,110,103,10,0,0], used:14, known:true}; }
    if code == 50001 { return new LineReport {bytes:[101,109,112,116,121,32,101,111,102,10,0,0,0,0,0,0], used:10, known:true}; }
    if code == 50002 { return new LineReport {bytes:[114,101,97,100,32,101,114,114,111,114,10,0,0,0,0,0], used:11, known:true}; }
    return new LineReport {bytes:[105,110,118,97,108,105,100,32,115,116,97,116,117,115,10,0], used:15, known:false};
}

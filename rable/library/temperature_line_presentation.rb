// One ordinary value containing the mathematical code, interim exit status,
// exact human text, and two canonical little-endian words of that text.
// The implementation composes existing pure helpers; the contracts expose
// their exact relations across this modular call boundary.
use crate::temperature_line_compact::compact_line_status;
use crate::temperature_line_report::LineReport;
use crate::temperature_line_report::format_line_status;
use crate::temperature_line_transport::pack_line_prefix;

pub struct Presentation {
    code:u64, compact:u8, report:LineReport, lo:u64, hi:u64
}

#[verified]
#[total]
pub fn present_line_code(code:u64) -> Presentation
    ensures { result.code == code }
    ensures { (result.compact <= 6) == (code <= 6) }
    ensures { code > 6 || cast::<u64>(result.compact) == code }
    ensures { (result.compact == 64) == (code == 40001) }
    ensures { (result.compact == 65) == (code == 40002) }
    ensures { (result.compact == 66) == (code == 40003) }
    ensures { (result.compact == 67) == (code == 40004) }
    ensures { (result.compact == 80) == (code == 50001) }
    ensures { (result.compact == 81) == (code == 50002) }
    ensures { (result.compact == 255) == !(code <= 6 || (code >= 40001 && code <= 40004) || code == 50001 || code == 50002) }
    ensures { result.compact <= 6 || (result.compact >= 64 && result.compact <= 67) || result.compact == 80 || result.compact == 81 || result.compact == 255 }
    ensures { result.report.known == (code <= 6 || (code >= 40001 && code <= 40004) || code == 50001 || code == 50002) }
    ensures { result.report.used > 0 && result.report.used <= 16 }
    ensures { result.report.bytes[result.report.used-1] == 10 }
    ensures { forall k:u64 in 0..16 { k < result.report.used || result.report.bytes[k] == 0 } }
    ensures { forall k:u64 in 0..16 {
        k+1 >= result.report.used || (result.report.bytes[k] >= 32 && result.report.bytes[k] <= 126)
    } }
    ensures { code != 0 || (result.report.used == 6 && result.report.bytes[0] == 99 &&
        result.report.bytes[1] == 108 && result.report.bytes[2] == 101 &&
        result.report.bytes[3] == 97 && result.report.bytes[4] == 114 && result.report.bytes[5] == 10) }
    ensures { !(code == 1 || code == 3 || code == 5) ||
        result.report.used == 8 && result.report.bytes[0] == 98 && result.report.bytes[1] == 101 &&
        result.report.bytes[2] == 108 && result.report.bytes[3] == 111 && result.report.bytes[4] == 119 &&
        result.report.bytes[5] == 32 && 2*cast::<u64>(result.report.bytes[6]) == code+95 && result.report.bytes[7] == 10
    }
    ensures { !(code == 2 || code == 4 || code == 6) ||
        result.report.used == 8 && result.report.bytes[0] == 97 && result.report.bytes[1] == 98 &&
        result.report.bytes[2] == 111 && result.report.bytes[3] == 118 && result.report.bytes[4] == 101 &&
        result.report.bytes[5] == 32 && 2*cast::<u64>(result.report.bytes[6]) == code+94 && result.report.bytes[7] == 10
    }
    ensures { code != 40001 || result.report.used == 10 }
    ensures { code != 40001 || (result.report.bytes[0] == 109 && result.report.bytes[1] == 97 && result.report.bytes[2] == 108 && result.report.bytes[3] == 102) }
    ensures { code != 40001 || (result.report.bytes[4] == 111 && result.report.bytes[5] == 114 && result.report.bytes[6] == 109 && result.report.bytes[7] == 101) }
    ensures { code != 40001 || (result.report.bytes[8] == 100 && result.report.bytes[9] == 10) }
    ensures { code != 40002 || result.report.used == 13 }
    ensures { code != 40002 || (result.report.bytes[0] == 111 && result.report.bytes[1] == 117 && result.report.bytes[2] == 116 && result.report.bytes[3] == 32) }
    ensures { code != 40002 || (result.report.bytes[4] == 111 && result.report.bytes[5] == 102 && result.report.bytes[6] == 32 && result.report.bytes[7] == 114) }
    ensures { code != 40002 || (result.report.bytes[8] == 97 && result.report.bytes[9] == 110 && result.report.bytes[10] == 103 && result.report.bytes[11] == 101) }
    ensures { code != 40002 || (result.report.bytes[12] == 10) }
    ensures { code != 40003 || result.report.used == 14 }
    ensures { code != 40003 || (result.report.bytes[0] == 105 && result.report.bytes[1] == 110 && result.report.bytes[2] == 118 && result.report.bytes[3] == 97) }
    ensures { code != 40003 || (result.report.bytes[4] == 108 && result.report.bytes[5] == 105 && result.report.bytes[6] == 100 && result.report.bytes[7] == 32) }
    ensures { code != 40003 || (result.report.bytes[8] == 99 && result.report.bytes[9] == 111 && result.report.bytes[10] == 117 && result.report.bytes[11] == 110) }
    ensures { code != 40003 || (result.report.bytes[12] == 116 && result.report.bytes[13] == 10) }
    ensures { code != 40004 || result.report.used == 14 }
    ensures { code != 40004 || (result.report.bytes[0] == 108 && result.report.bytes[1] == 105 && result.report.bytes[2] == 110 && result.report.bytes[3] == 101) }
    ensures { code != 40004 || (result.report.bytes[4] == 32 && result.report.bytes[5] == 116 && result.report.bytes[6] == 111 && result.report.bytes[7] == 111) }
    ensures { code != 40004 || (result.report.bytes[8] == 32 && result.report.bytes[9] == 108 && result.report.bytes[10] == 111 && result.report.bytes[11] == 110) }
    ensures { code != 40004 || (result.report.bytes[12] == 103 && result.report.bytes[13] == 10) }
    ensures { code != 50001 || result.report.used == 10 }
    ensures { code != 50001 || (result.report.bytes[0] == 101 && result.report.bytes[1] == 109 && result.report.bytes[2] == 112 && result.report.bytes[3] == 116) }
    ensures { code != 50001 || (result.report.bytes[4] == 121 && result.report.bytes[5] == 32 && result.report.bytes[6] == 101 && result.report.bytes[7] == 111) }
    ensures { code != 50001 || (result.report.bytes[8] == 102 && result.report.bytes[9] == 10) }
    ensures { code != 50002 || result.report.used == 11 }
    ensures { code != 50002 || (result.report.bytes[0] == 114 && result.report.bytes[1] == 101 && result.report.bytes[2] == 97 && result.report.bytes[3] == 100) }
    ensures { code != 50002 || (result.report.bytes[4] == 32 && result.report.bytes[5] == 101 && result.report.bytes[6] == 114 && result.report.bytes[7] == 114) }
    ensures { code != 50002 || (result.report.bytes[8] == 111 && result.report.bytes[9] == 114 && result.report.bytes[10] == 10) }
    ensures { result.report.known || result.report.used == 15 }
    ensures { result.report.known || (result.report.bytes[0] == 105 && result.report.bytes[1] == 110 && result.report.bytes[2] == 118 && result.report.bytes[3] == 97) }
    ensures { result.report.known || (result.report.bytes[4] == 108 && result.report.bytes[5] == 105 && result.report.bytes[6] == 100 && result.report.bytes[7] == 32) }
    ensures { result.report.known || (result.report.bytes[8] == 115 && result.report.bytes[9] == 116 && result.report.bytes[10] == 97 && result.report.bytes[11] == 116) }
    ensures { result.report.known || (result.report.bytes[12] == 117 && result.report.bytes[13] == 115 && result.report.bytes[14] == 10) }
    ensures { result.lo == cast::<u64>(result.report.bytes[0]) + cast::<u64>(result.report.bytes[1])*256 + cast::<u64>(result.report.bytes[2])*65536 + cast::<u64>(result.report.bytes[3])*16777216 + cast::<u64>(result.report.bytes[4])*4294967296 + cast::<u64>(result.report.bytes[5])*1099511627776 + cast::<u64>(result.report.bytes[6])*281474976710656 + cast::<u64>(result.report.bytes[7])*72057594037927936 }
    ensures { result.hi == cast::<u64>(result.report.bytes[8]) + cast::<u64>(result.report.bytes[9])*256 + cast::<u64>(result.report.bytes[10])*65536 + cast::<u64>(result.report.bytes[11])*16777216 + cast::<u64>(result.report.bytes[12])*4294967296 + cast::<u64>(result.report.bytes[13])*1099511627776 + cast::<u64>(result.report.bytes[14])*281474976710656 + cast::<u64>(result.report.bytes[15])*72057594037927936 }
{
    let compact = compact_line_status(code);
    let report = format_line_status(code);
    let packed = pack_line_prefix(report.bytes,report.used);
    assert(!packed.too_long && packed.used == report.used);
    return new Presentation {code, compact, report, lo:packed.lo, hi:packed.hi};
}

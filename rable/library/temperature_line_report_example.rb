mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_line_transport;
mod temperature_excursions;
mod temperature_report;
mod temperature_line_report;
use crate::outcome::Result;
use crate::temperature_line::Batch;
use crate::temperature_line::parse_line;
use crate::temperature_line_transport::unpack_line_words;
use crate::temperature_excursions::status;
use crate::temperature_line_report::LineReport;
use crate::temperature_line_report::format_line_status;

#[verified]
#[total]
fn report_parsed(src:[u8;16], used:u64) -> LineReport
    ensures { result.known }
    ensures { result.used > 0 && result.used <= 16 }
    ensures { result.bytes[result.used-1] == 10 }
    ensures { forall k:u64 in 0..16 { k < result.used || result.bytes[k] == 0 } }
    ensures { used <= 16 || (result.used == 14 && result.bytes[0] == 108) }
{
    let parsed = parse_line(src,used);
    match parsed {
        Result::<Batch,u8>::Ok(batch) => {
            return format_line_status(status(batch.readings,batch.used,20,80));
        },
        Result::<Batch,u8>::Err(error) => {
            return format_line_status(40000+cast::<u64>(error));
        },
    }
}

#[verified]
#[total]
fn main() -> u64
    ensures { result > 0 && result <= 16 }
{
    // One supplied line ("91 92"), not a new I/O entry point.
    let report = report_parsed([57,49,32,57,50,0,0,0,0,0,0,0,0,0,0,0],5);
    assert(report.known && report.bytes[report.used-1] == 10);
    // Protocol-only distinctions are proved independently of parser output.
    let empty = format_line_status(50001);
    let error = format_line_status(50002);
    assert(empty.known && error.known && empty.bytes[0] == 101 && error.bytes[0] == 114);
    return report.used;
}

// Native checked scalar ABI probe for the actual parser -> pure presentation.
#[verified]
#[total]
fn exercise_parsed(lo:u64, hi:u64, used:u64, field:u64) -> u64 {
    let report = report_parsed(unpack_line_words(lo,hi),used);
    if field < 16 { return cast::<u64>(report.bytes[field]); }
    if field == 16 { return report.used; }
    if report.known { return 1; }
    return 0;
}

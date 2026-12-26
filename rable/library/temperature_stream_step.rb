// A completed line is supplied data, not a read or a write. The stateful
// client reports NEW alarm openings, including a streak spanning two lines.
// A malformed complete line resets continuity; a terminal read failure or
// overlong prefix is never treated as another complete line.
use crate::outcome::Result;
use crate::outcome::Option;
use crate::temperature_tracker::Tracker;
use crate::temperature_tracker::start;
use crate::temperature_batch_tracker::BatchTransition;
use crate::temperature_batch_tracker::RejectedBatch;
use crate::temperature_batch_tracker::apply_completed;
use crate::line_accumulator::LineState;
use crate::temperature_line_transport::unpack_line_words;
use crate::temperature_line_presentation::present_line_code;

pub struct ReportWords { lo:u64, hi:u64, used:u64 }
pub struct StreamStep { next:Tracker, report:ReportWords, status:u8, stop:bool }

// A separate code space from the old pair-start report: 1..8 identify the
// NEW opening sample (index 0..3, odd below/even above). Error codes retain
// the existing compact report numbering; 80 means EOF with no report.
#[verified]
#[total]
pub fn format_stream_status(status:u8) -> ReportWords
    requires { status <= 8 || (64 <= status && status <= 67) || status == 80 || status == 81 }
    ensures { result.used <= 16 }
    ensures { status != 0 || result.lo == 0x612077656e206f6e && result.hi == 0x0000000a6d72616c && result.used == 13 }
    ensures { status != 1 || result.lo == 0x6c6562206e65706f && result.hi == 0x0000000a3020776f && result.used == 13 }
    ensures { status != 2 || result.lo == 0x6f6261206e65706f && result.hi == 0x0000000a30206576 && result.used == 13 }
    ensures { status != 3 || result.lo == 0x6c6562206e65706f && result.hi == 0x0000000a3120776f && result.used == 13 }
    ensures { status != 4 || result.lo == 0x6f6261206e65706f && result.hi == 0x0000000a31206576 && result.used == 13 }
    ensures { status != 5 || result.lo == 0x6c6562206e65706f && result.hi == 0x0000000a3220776f && result.used == 13 }
    ensures { status != 6 || result.lo == 0x6f6261206e65706f && result.hi == 0x0000000a32206576 && result.used == 13 }
    ensures { status != 7 || result.lo == 0x6c6562206e65706f && result.hi == 0x0000000a3320776f && result.used == 13 }
    ensures { status != 8 || result.lo == 0x6f6261206e65706f && result.hi == 0x0000000a33206576 && result.used == 13 }
    ensures { status != 64 || result.lo == 0x656d726f666c616d && result.hi == 0x0000000000000a64 && result.used == 10 }
    ensures { status != 65 || result.lo == 0x7220666f2074756f && result.hi == 0x0000000a65676e61 && result.used == 13 }
    ensures { status != 66 || result.lo == 0x2064696c61766e69 && result.hi == 0x00000a746e756f63 && result.used == 14 }
    ensures { status != 67 || result.lo == 0x6f6f7420656e696c && result.hi == 0x00000a676e6f6c20 && result.used == 14 }
    ensures { status != 80 || result.lo == 0x0000000000000000 && result.hi == 0x0000000000000000 && result.used == 0 }
    ensures { status != 81 || result.lo == 0x7272652064616572 && result.hi == 0x00000000000a726f && result.used == 11 }
{
    // no new alarm\n
    if status == 0 { return new ReportWords {lo:0x612077656e206f6e,hi:0x0000000a6d72616c,used:13}; }
    // open below 0\n
    if status == 1 { return new ReportWords {lo:0x6c6562206e65706f,hi:0x0000000a3020776f,used:13}; }
    // open above 0\n
    if status == 2 { return new ReportWords {lo:0x6f6261206e65706f,hi:0x0000000a30206576,used:13}; }
    // open below 1\n
    if status == 3 { return new ReportWords {lo:0x6c6562206e65706f,hi:0x0000000a3120776f,used:13}; }
    // open above 1\n
    if status == 4 { return new ReportWords {lo:0x6f6261206e65706f,hi:0x0000000a31206576,used:13}; }
    // open below 2\n
    if status == 5 { return new ReportWords {lo:0x6c6562206e65706f,hi:0x0000000a3220776f,used:13}; }
    // open above 2\n
    if status == 6 { return new ReportWords {lo:0x6f6261206e65706f,hi:0x0000000a32206576,used:13}; }
    // open below 3\n
    if status == 7 { return new ReportWords {lo:0x6c6562206e65706f,hi:0x0000000a3320776f,used:13}; }
    // open above 3\n
    if status == 8 { return new ReportWords {lo:0x6f6261206e65706f,hi:0x0000000a33206576,used:13}; }
    if status == 80 { return new ReportWords {lo:0,hi:0,used:0}; }
    let mut code:u64 = 50002;
    if status <= 67 { code = 40001 + (cast::<u64>(status)-64); }
    let p = present_line_code(code);
    return new ReportWords {lo:p.lo,hi:p.hi,used:p.report.used};
}

#[verified]
#[total]
fn make_step(next:Tracker, status:u8, stop:bool) -> StreamStep
    requires { status <= 8 || (64 <= status && status <= 67) || status == 80 || status == 81 }
    ensures { result.next.low == next.low && result.next.high == next.high && result.next.streak == next.streak }
    ensures { result.status == status && result.stop == stop }
    ensures { result.report.used <= 16 && (result.report.used == 0) == (status == 80) }
    ensures { status != 0 || result.report.lo == 0x612077656e206f6e && result.report.hi == 0x0000000a6d72616c && result.report.used == 13 }
    ensures { status != 1 || result.report.lo == 0x6c6562206e65706f && result.report.hi == 0x0000000a3020776f && result.report.used == 13 }
    ensures { status != 2 || result.report.lo == 0x6f6261206e65706f && result.report.hi == 0x0000000a30206576 && result.report.used == 13 }
    ensures { status != 3 || result.report.lo == 0x6c6562206e65706f && result.report.hi == 0x0000000a3120776f && result.report.used == 13 }
    ensures { status != 4 || result.report.lo == 0x6f6261206e65706f && result.report.hi == 0x0000000a31206576 && result.report.used == 13 }
    ensures { status != 5 || result.report.lo == 0x6c6562206e65706f && result.report.hi == 0x0000000a3220776f && result.report.used == 13 }
    ensures { status != 6 || result.report.lo == 0x6f6261206e65706f && result.report.hi == 0x0000000a32206576 && result.report.used == 13 }
    ensures { status != 7 || result.report.lo == 0x6c6562206e65706f && result.report.hi == 0x0000000a3320776f && result.report.used == 13 }
    ensures { status != 8 || result.report.lo == 0x6f6261206e65706f && result.report.hi == 0x0000000a33206576 && result.report.used == 13 }
    ensures { status != 64 || result.report.lo == 0x656d726f666c616d && result.report.hi == 0x0000000000000a64 && result.report.used == 10 }
    ensures { status != 65 || result.report.lo == 0x7220666f2074756f && result.report.hi == 0x0000000a65676e61 && result.report.used == 13 }
    ensures { status != 66 || result.report.lo == 0x2064696c61766e69 && result.report.hi == 0x00000a746e756f63 && result.report.used == 14 }
    ensures { status != 67 || result.report.lo == 0x6f6f7420656e696c && result.report.hi == 0x00000a676e6f6c20 && result.report.used == 14 }
    ensures { status != 80 || result.report.lo == 0x0000000000000000 && result.report.hi == 0x0000000000000000 && result.report.used == 0 }
    ensures { status != 81 || result.report.lo == 0x7272652064616572 && result.report.hi == 0x00000000000a726f && result.report.used == 11 }
{
    return new StreamStep {next,report:format_stream_status(status),status,stop};
}

// A typed result of a supplied read: Ok(None) is empty EOF; Ok(Some(...))
// is a valid batch transition; Err(1..5) is malformed/range/count/overlong/
// read error, respectively. Neither the empty EOF nor the error carries a
// fictitious measurement. A terminal partial EOF still has a batch or error.
#[verified]
#[total]
pub fn classify_completed(s:Tracker, lo:u64, hi:u64, used:u64, kind:u8) -> Result<Option<BatchTransition>,u8>
    requires { s.low <= s.high && -2 <= s.streak && s.streak <= 2 }
    requires { kind <= 4 && used <= 16 }
    requires { kind != 1 || used > 0 }
    requires { kind != 2 || used == 0 }
    requires { kind != 3 || used == 16 }
    ensures { (is_variant(result,Result::<Option<BatchTransition>,u8>::Ok) &&
        is_variant(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::None)) == (kind == 2) }
    ensures { (is_variant(result,Result::<Option<BatchTransition>,u8>::Err) &&
        payload(result,Result::<Option<BatchTransition>,u8>::Err,0) == 4) == (kind == 3) }
    ensures { (is_variant(result,Result::<Option<BatchTransition>,u8>::Err) &&
        payload(result,Result::<Option<BatchTransition>,u8>::Err,0) == 5) == (kind == 4) }
    ensures { !is_variant(result,Result::<Option<BatchTransition>,u8>::Err) ||
        (1 <= payload(result,Result::<Option<BatchTransition>,u8>::Err,0) && payload(result,Result::<Option<BatchTransition>,u8>::Err,0) <= 5) }
    ensures { !is_variant(result,Result::<Option<BatchTransition>,u8>::Ok) || !is_variant(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some) || kind < 2 }
    ensures { !is_variant(result,Result::<Option<BatchTransition>,u8>::Ok) || !is_variant(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some) || payload(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some,0).next.low == s.low }
    ensures { !is_variant(result,Result::<Option<BatchTransition>,u8>::Ok) || !is_variant(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some) || payload(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some,0).next.high == s.high }
    ensures { !is_variant(result,Result::<Option<BatchTransition>,u8>::Ok) || !is_variant(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some) || -2 <= payload(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some,0).next.streak }
    ensures { !is_variant(result,Result::<Option<BatchTransition>,u8>::Ok) || !is_variant(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some) || payload(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some,0).next.streak <= 2 }
    ensures { !is_variant(result,Result::<Option<BatchTransition>,u8>::Ok) || !is_variant(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some) || payload(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some,0).count <= 4 }
    ensures { !is_variant(result,Result::<Option<BatchTransition>,u8>::Ok) || !is_variant(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some) || payload(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some,0).first <= payload(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some,0).count }
    ensures { !is_variant(result,Result::<Option<BatchTransition>,u8>::Ok) || !is_variant(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some) || payload(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some,0).opened == (payload(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some,0).first < payload(payload(result,Result::<Option<BatchTransition>,u8>::Ok,0),Option::<BatchTransition>::Some,0).count) }
{
    if kind == 2 { return Result::<Option<BatchTransition>,u8>::Ok(Option::<BatchTransition>::None); }
    if kind == 4 { return Result::<Option<BatchTransition>,u8>::Err(5); }
    let line = new LineState {bytes:unpack_line_words(lo,hi),used,overlong:kind==3,ready:true};
    let r = apply_completed(s,line);
    match r {
        Result::<BatchTransition,RejectedBatch>::Ok(t) => {
            return Result::<Option<BatchTransition>,u8>::Ok(Option::<BatchTransition>::Some(t));
        },
        Result::<BatchTransition,RejectedBatch>::Err(e) => {
            return Result::<Option<BatchTransition>,u8>::Err(e.error);
        },
    }
}
// Kind 0: LF; 1: nonempty partial EOF; 2: empty EOF; 3: overlong
// (17th non-LF byte consumed, suffix not drained); 4: read error.
#[verified]
#[total]
pub fn advance_line(s:Tracker, lo:u64, hi:u64, used:u64, kind:u8) -> StreamStep
    requires { s.low <= s.high && -2 <= s.streak && s.streak <= 2 }
    requires { kind <= 4 && used <= 16 }
    requires { kind != 1 || used > 0 }
    requires { kind != 2 || used == 0 }
    requires { kind != 3 || used == 16 }
    ensures { result.next.low == s.low && result.next.high == s.high }
    ensures { -2 <= result.next.streak && result.next.streak <= 2 }
    ensures { result.status <= 8 || (64 <= result.status && result.status <= 67) || result.status == 80 || result.status == 81 }
    ensures { result.stop == (kind != 0) }
    ensures { (result.status == 80) == (kind == 2) }
    ensures { (result.status == 67) == (kind == 3) }
    ensures { (result.status == 81) == (kind == 4) }
    ensures { kind < 2 || result.next.streak == s.streak }
    ensures { result.status < 64 || result.status > 66 || result.next.streak == 0 }
    ensures { result.report.used <= 16 && (result.report.used == 0) == (kind == 2) }
    ensures { result.status != 0 || result.report.lo == 0x612077656e206f6e && result.report.hi == 0x0000000a6d72616c && result.report.used == 13 }
    ensures { result.status != 1 || result.report.lo == 0x6c6562206e65706f && result.report.hi == 0x0000000a3020776f && result.report.used == 13 }
    ensures { result.status != 2 || result.report.lo == 0x6f6261206e65706f && result.report.hi == 0x0000000a30206576 && result.report.used == 13 }
    ensures { result.status != 3 || result.report.lo == 0x6c6562206e65706f && result.report.hi == 0x0000000a3120776f && result.report.used == 13 }
    ensures { result.status != 4 || result.report.lo == 0x6f6261206e65706f && result.report.hi == 0x0000000a31206576 && result.report.used == 13 }
    ensures { result.status != 5 || result.report.lo == 0x6c6562206e65706f && result.report.hi == 0x0000000a3220776f && result.report.used == 13 }
    ensures { result.status != 6 || result.report.lo == 0x6f6261206e65706f && result.report.hi == 0x0000000a32206576 && result.report.used == 13 }
    ensures { result.status != 7 || result.report.lo == 0x6c6562206e65706f && result.report.hi == 0x0000000a3320776f && result.report.used == 13 }
    ensures { result.status != 8 || result.report.lo == 0x6f6261206e65706f && result.report.hi == 0x0000000a33206576 && result.report.used == 13 }
    ensures { result.status != 64 || result.report.lo == 0x656d726f666c616d && result.report.hi == 0x0000000000000a64 && result.report.used == 10 }
    ensures { result.status != 65 || result.report.lo == 0x7220666f2074756f && result.report.hi == 0x0000000a65676e61 && result.report.used == 13 }
    ensures { result.status != 66 || result.report.lo == 0x2064696c61766e69 && result.report.hi == 0x00000a746e756f63 && result.report.used == 14 }
    ensures { result.status != 67 || result.report.lo == 0x6f6f7420656e696c && result.report.hi == 0x00000a676e6f6c20 && result.report.used == 14 }
    ensures { result.status != 80 || result.report.lo == 0x0000000000000000 && result.report.hi == 0x0000000000000000 && result.report.used == 0 }
    ensures { result.status != 81 || result.report.lo == 0x7272652064616572 && result.report.hi == 0x00000000000a726f && result.report.used == 11 }
{
    let r = classify_completed(s,lo,hi,used,kind);
    match r {
        Result::<Option<BatchTransition>,u8>::Ok(value) => {
            match value {
                Option::<BatchTransition>::None => { return make_step(s,80,true); },
                Option::<BatchTransition>::Some(t) => {
                    let mut status:u8 = 0;
                    if t.opened {
                        // The opening sample is at index 0..3, not the start of
                        // an adjacent pair. The predecessor may be on another line.
                        let code = 1+2*t.first;
                        status = cast::<u8>(code);
                        if t.above { status = status+1; }
                    }
                    assert((status != 0) == t.opened);
                    assert(!t.opened || t.above || cast::<u64>(status) == 1+2*t.first);
                    assert(!t.opened || !t.above || cast::<u64>(status) == 2+2*t.first);
                    return make_step(t.next,status,kind!=0);
                },
            }
        },
        Result::<Option<BatchTransition>,u8>::Err(error) => {
            if error == 4 { return make_step(s,67,true); }
            if error == 5 { return make_step(s,81,true); }
            // Rejected complete lines break physical sample continuity.
            // The reusable tracker itself is transactional; this reset is
            // deliberate client policy, and preserves the calibration.
            return make_step(start(s.low,s.high),63+error,kind!=0);
        },
    }
}

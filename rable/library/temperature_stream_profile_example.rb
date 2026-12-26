// A pure root pair for a future generic bounded stream proof profile.
// This source itself reads no stdin and writes no stdout.
mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_line_transport;
mod line_accumulator;
mod temperature_line_event;
mod temperature_tracker;
mod temperature_batch_tracker;
mod temperature_report;
mod temperature_line_report;
mod temperature_line_compact;
mod temperature_line_presentation;
mod temperature_stream_step;
use crate::temperature_tracker::Tracker;
use crate::temperature_tracker::start;
use crate::temperature_stream_step::StreamStep;
use crate::temperature_stream_step::advance_line;

// State is the existing flat Copy record {low:i16, high:i16, streak:i8}.
#[verified]
#[total]
pub fn stream_init() -> Tracker
    ensures { result.low == 20 && result.high == 80 }
    ensures { -2 <= result.streak && result.streak <= 2 }
    ensures { result.streak == 0 }
{
    return start(20,80);
}

// The first two preconditions are the persistent state invariant. All
// remaining preconditions concern only the supplied complete read domain.
// Empty EOF (kind 2) is not another step; a future stream driver bypasses it.
#[verified]
#[total]
pub fn stream_step(s:Tracker,lo:u64,hi:u64,used:u64,kind:u8) -> StreamStep
    requires { s.low == 20 && s.high == 80 }
    requires { -2 <= s.streak && s.streak <= 2 }
    requires { kind == 0 || kind == 1 || kind == 3 || kind == 4 }
    requires { used <= 16 }
    requires { kind != 1 || used > 0 }
    requires { kind != 3 || used == 16 }
    ensures { result.next.low == 20 && result.next.high == 80 }
    ensures { -2 <= result.next.streak && result.next.streak <= 2 }
    ensures { result.status <= 8 || (64 <= result.status && result.status <= 67) || result.status == 81 }
    ensures { result.stop == (kind != 0) }
    ensures { (result.status == 67) == (kind == 3) }
    ensures { (result.status == 81) == (kind == 4) }
    ensures { kind < 3 || result.next.streak == s.streak }
    ensures { result.status < 64 || result.status > 66 || result.next.streak == 0 }
    ensures { result.report.used > 0 && result.report.used <= 16 }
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
    ensures { result.status != 81 || result.report.lo == 0x7272652064616572 && result.report.hi == 0x00000000000a726f && result.report.used == 11 }
{
    return advance_line(s,lo,hi,used,kind);
}

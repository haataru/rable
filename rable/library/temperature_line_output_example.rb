// Pure line-output projection after the existing modeled read. No stdout
// operation or executable build is admitted by this profile.
mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_line_transport;
mod temperature_excursions;
mod temperature_line_compact;
mod temperature_line_classification;
mod temperature_report;
mod temperature_line_report;
mod temperature_line_presentation;
use crate::temperature_line_classification::measurement_line_code;
use crate::temperature_line_presentation::present_line_code;

struct Output {lo:u64, hi:u64, used:u64, status:u8}

#[verified]
fn main() -> Output effects [Io]
    ensures { result.used > 0 && result.used <= 16 }
    ensures { result.status <= 6 || (result.status >= 64 && result.status <= 67) || result.status == 80 || result.status == 81 }
{
    let mut lo:u64=0;
    let mut hi:u64=0;
    let mut used:u64=0;
    let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);
    let code = measurement_line_code(lo,hi,used,kind);
    let p = present_line_code(code);
    assert(p.report.known);
    return new Output {lo:p.lo,hi:p.hi,used:p.report.used,status:p.compact};
}

// Pure bounded stream source. Echo the active prefix; a complete line X
// requests application stop. Status 255 is ordinary source data, not a
// process status. State lanes alternate at their exact representable edges.
mod support;
use crate::support::advance_count;

struct State {count:u8, signed:i8, small:i16, medium:i32, mark:u16, top:u64, flag:bool}
struct Report {lo:u64, hi:u64, used:u64}
struct Step {next:State, report:Report, status:u8, stop:bool}

#[verified]
#[total]
fn stream_init() -> State
    ensures { result.count == 0 }
{
    return new State {count:0, signed:-128, small:-32768, medium:-2147483648, mark:65535, top:18446744073709551615, flag:false};
}

#[verified]
#[total]
fn stream_step(s:State, lo:u64, hi:u64, used:u64, kind:u8) -> Step
    requires { s.count <= 32 }
    requires { used <= 16 && kind <= 4 }
    ensures { result.next.count <= 32 }
    ensures { result.report.lo == lo && result.report.hi == hi && result.report.used == used }
    ensures { result.status == 255 }
    ensures { result.stop == (kind == 0 && used == 1 && lo == 88) }
{
    let mut next = s;
    next.count = advance_count(s.count);
    if next.count % 2 == 1 {
        next.signed = 127;
        next.small = 32767;
        next.medium = 2147483647;
        next.mark = 0;
        next.top = 0;
        next.flag = true;
    } else {
        next.signed = -128;
        next.small = -32768;
        next.medium = -2147483648;
        next.mark = 65535;
        next.top = 18446744073709551615;
        next.flag = false;
    }
    return new Step {next, report:new Report {lo,hi,used}, status:255,
                     stop:kind==0 && used==1 && lo==88};
}

enum State16 { V0, V1, V2, V3, V4, V5, V6, V7, V8, V9, V10, V11, V12, V13, V14, V15 }

#[verified]
#[total]
fn value(s: State16) -> i64
    ensures { s != State16::V15 || result == 15 }
{
    match s {
        State16::V0 => { return 0; },
        State16::V1 => { return 1; },
        State16::V2 => { return 2; },
        State16::V3 => { return 3; },
        State16::V4 => { return 4; },
        State16::V5 => { return 5; },
        State16::V6 => { return 6; },
        State16::V7 => { return 7; },
        State16::V8 => { return 8; },
        State16::V9 => { return 9; },
        State16::V10 => { return 10; },
        State16::V11 => { return 11; },
        State16::V12 => { return 12; },
        State16::V13 => { return 13; },
        State16::V14 => { return 14; },
        State16::V15 => { return 15; },
    }
}

#[verified]
fn main() -> i64 ensures { result == 15 } {
    return value(State16::V15);
}

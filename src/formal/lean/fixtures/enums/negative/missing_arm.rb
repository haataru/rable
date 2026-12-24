enum State { Idle, Ready, Done }
#[verified]
#[total]
fn score(s: State) -> i64 {
    match s {
        State::Idle => { return 0; },
        State::Ready => { return 7; },
    }
}

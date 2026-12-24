enum State { Idle, Ready, Done }
#[verified]
#[total]
fn step(s: State) -> State ensures { result == old(s) } {
    match s {
        State::Idle => { return State::Ready; },
        State::Ready => { return State::Done; },
        State::Done => { return State::Done; },
    }
}

enum State { Idle, Ready, Done }

#[verified]
#[total]
fn advance(state: State) -> State
    ensures { old(state) != State::Idle || result == State::Ready }
    ensures { old(state) != State::Ready || result == State::Done }
    ensures { old(state) != State::Done || result == State::Idle }
{
    match state {
        State::Idle => { return State::Ready; },
        State::Ready => { return State::Done; },
        State::Done => { return State::Idle; },
    }
}

#[verified]
fn main() -> i64
    ensures { result == 42 }
{
    // Match a verified call result directly.
    match advance(State::Ready) {
        State::Done => { return 42; },
        State::Ready => { return 2; },
        State::Idle => { return 1; },
    }
}

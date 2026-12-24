enum State { Idle, Ready, Done }
#[verified]
#[total]
fn step(s: State) -> State
    ensures { (old(s) == State::Idle && result == State::Ready) || (old(s) == State::Ready && result == State::Done) || (old(s) == State::Done && result == State::Done) }
{
    match s {
        State::Idle => { return State::Ready; },
        State::Ready => { return State::Done; },
        State::Done => { return State::Done; },
    }
}
#[verified]
#[total]
fn score(s: State) -> i64
    ensures { (old(s) == State::Idle && result == 0) || (old(s) == State::Ready && result == 7) || (old(s) == State::Done && result == 42) }
{
    match s {
        State::Done => { return 42; },
        State::Idle => { return 0; },
        State::Ready => { return 7; },
    }
}
#[verified]
#[total]
fn main() -> i64 ensures { result == 42 } {
    return score(step(step(State::Idle)));
}

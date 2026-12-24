enum State { Idle, Ready }
fn main() -> i64 {
    match State::Idle {
        State::Idle => { return 1; },
        State::Ready => { return 2; },
        State::Unknown => { return 3; },
    }
}

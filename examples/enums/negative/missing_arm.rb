enum State { Idle, Ready }
fn main() -> i64 {
    match State::Idle {
        State::Idle => { return 1; },
    }
}

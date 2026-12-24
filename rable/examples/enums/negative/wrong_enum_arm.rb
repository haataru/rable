enum State { Idle, Ready }
enum Other { Idle, Ready }
fn main() -> i64 {
    match State::Idle {
        State::Idle => { return 1; },
        Other::Ready => { return 2; },
    }
}

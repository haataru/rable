enum State { Idle, Ready }
fn main() -> i64 {
    match State::Idle {
        _ => { return 1; },
    }
}

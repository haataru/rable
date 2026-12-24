enum State { Idle, Ready }
enum Other { Idle, Ready }
fn main() -> bool {
    return State::Idle == Other::Idle;
}

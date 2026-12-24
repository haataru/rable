enum State { Idle, Ready, Done }
#[verified]
#[total]
fn broken(state: State) -> State
    requires { state == State::Ready }
    ensures { result == State::Done }
{
    return State::Idle;
}
fn main() -> i64 { return 0; }

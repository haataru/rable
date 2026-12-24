enum State { Idle, Ready, Done }

#[verified]
#[total]
fn identity(state: State) -> State
    ensures { result == old(state) }
{
    return state;
}

#[verified]
#[total]
fn weight(state: State) -> i8
    ensures { state != State::Idle || result == 1 }
    ensures { state != State::Ready || result == 2 }
    ensures { state != State::Done || result == 4 }
{
    let mut tag_weight: i8 = 0;
    match state {
        State::Done => { tag_weight = 4; },
        State::Idle => { tag_weight = 1; },
        State::Ready => { tag_weight = 2; },
    }
    return tag_weight;
}

#[verified]
fn main() -> i8
    ensures { result == 7 }
{
    let original: State = State::Idle;
    let mut copy: State = identity(original);
    copy = State::Ready;
    // All three variants execute, and updating the copied value leaves
    // the original unchanged.
    return weight(original) + weight(copy) + weight(State::Done);
}

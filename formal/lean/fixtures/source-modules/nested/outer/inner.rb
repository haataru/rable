pub struct Box<T> { value:T }
pub enum State { Ready, Waiting }
#[total]
pub fn pack<T>(x:T)->Box<T> ensures { result.value==old(x) } {
    return new Box<T> { value:x };
}
#[total]
pub fn ready()->State ensures { result==State::Ready } {
    return State::Ready;
}

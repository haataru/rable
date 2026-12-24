struct Inner{data:[u16;2]}
struct State{inner:Inner,flag:bool}
#[verified]
fn main()->u16 ensures {result==42} {
    let mut state:State=new State{inner:new Inner{data:[1,2]},flag:true};
    let before=state;
    state.inner.data=[30,12];
    assert(before.inner.data[0]==1 && state.flag);
    return state.inner.data[0]+state.inner.data[1];
}

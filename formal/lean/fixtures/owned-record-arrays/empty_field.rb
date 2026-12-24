struct State{data:[u16;0],flag:bool}
#[verified]
fn main()->u64 ensures {result==0} {
    let mut state:State=new State{data:[],flag:true};
    let saved:[u16;0]=state.data;
    state.data=[];
    assert(state.flag && saved.len()==0);
    return state.data.len();
}

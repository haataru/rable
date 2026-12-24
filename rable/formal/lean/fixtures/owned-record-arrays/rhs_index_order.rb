struct Inner{data:[i64;2]}
struct State{inner:Inner,stamp:i64}

#[verified] #[total]
fn rhs(r:&mut [i64;1])->i64
    ensures {result==old(*r)[0] && (*r)[0]==9}
{
    let value=(*r)[0];
    (*r)[0]=9;
    return value;
}

#[verified] #[total]
fn index(r:&mut [i64;1])->u64
    requires {(*r)[0]==9}
    ensures {result==1 && (*r)[0]==10}
{
    (*r)[0]=10;
    return 1;
}

#[verified]
fn main()->i64 ensures {result==30} {
    let mut state:State=new State{inner:new Inner{data:[5,6]},stamp:7};
    let mut aux:[i64;1]=[2];
    state.inner.data[index(&mut aux)]=rhs(&mut aux);
    assert(state.inner.data[0]==5 && state.stamp==7);
    return state.inner.data[1]*10+aux[0];
}

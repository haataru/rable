struct Cursor {head:i64, limit:i64}
struct State {stamp:i64, cursor:Cursor}

#[verified] #[total]
fn replace_from(r:&mut [i64;1])->Cursor
    ensures {result.head==old(*r)[0]}
    ensures {result.limit==10}
    ensures {(*r)[0]==9}
{
    let saved=(*r)[0];
    (*r)[0]=9;
    return new Cursor{head:saved,limit:10};
}

#[verified]
fn main()->i64 ensures {result==22} {
    let mut state:State=new State{stamp:7,cursor:new Cursor{head:2,limit:10}};
    let old_state:State=state;
    let mut source:[i64;1]=[5];
    state.cursor=replace_from(&mut source);
    assert(source[0]==9 && old_state.cursor.head==2 && old_state.stamp==7);
    assert(state.cursor.limit==10);
    return state.stamp+state.cursor.head+state.cursor.limit;
}

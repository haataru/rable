struct Cursor {head:u64, limit:u64}
struct State {stamp:i64, cursor:Cursor}

#[verified] #[total]
fn advance_three(s:State)->State
    requires {s.cursor.head==0}
    ensures {result.cursor.head==3}
    ensures {result.cursor.limit==old(s).cursor.limit}
    ensures {result.stamp==old(s).stamp}
{
    let mut state:State=s;
    let mut i:u64=0;
    while i<3
        invariant {i<=3 && state.cursor.head==i}
        invariant {state.cursor.limit==s.cursor.limit && state.stamp==s.stamp}
        decreases {3-i}
    {
        state.cursor.head=state.cursor.head+1;
        i=i+1;
    }
    return state;
}

#[verified]
fn main()->i64 ensures {result==20} {
    let state:State=new State{stamp:7,cursor:new Cursor{head:0,limit:10}};
    let result_state=advance_three(state);
    return result_state.stamp+cast::<i64>(result_state.cursor.head)+cast::<i64>(result_state.cursor.limit);
}

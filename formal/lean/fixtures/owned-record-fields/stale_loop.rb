struct Cursor{head:u64}
struct State{cursor:Cursor}
#[verified] #[total]
fn wrong(s:State)->State
    requires {s.cursor.head==0}
{
    let mut state:State=s;
    let mut i:u64=0;
    while i<2
        invariant {i<=2 && state.cursor.head==0}
        decreases {2-i}
    {
        state.cursor.head=1;
        i=i+1;
    }
    return state;
}
fn main()->i64 {return 0;}

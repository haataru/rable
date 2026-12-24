struct Cursor{head:u64}
struct State{cursor:Cursor}
#[verified] #[total]
fn wrong(input:State)->State
    requires {input.cursor.head==1}
    ensures {result.cursor.head==old(input).cursor.head}
{
    let mut s:State=input;
    s.cursor.head=2;
    return s;
}
fn main()->i64 {return 0;}

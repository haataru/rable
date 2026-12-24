use crate::state::State;

#[verified] #[total]
pub fn advance(s:State)->State
    requires {s.cursor.head < s.cursor.limit}
    ensures {result.cursor.head==old(s).cursor.head+1}
    ensures {result.cursor.limit==old(s).cursor.limit}
    ensures {result.stamp==old(s).stamp}
{
    let mut next:State=s;
    next.cursor.head=next.cursor.head+1;
    return next;
}

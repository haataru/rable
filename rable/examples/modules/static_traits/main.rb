mod values;
use crate::values::Magnitude as Mag;
use crate::values::Choose;
use crate::values::Distance;

#[verified]
#[total]
fn main() -> u64
    ensures { result == 298 }
{
    let a:Distance = new Distance{value:35};
    let mut b:Distance = new Distance{value:42};
    let saved:Distance = <Distance as Choose>::choose(a,b);
    b.value = 0;
    if <bool as Choose>::choose(true, false) {
        return <Distance as Mag>::magnitude(saved) + <u64 as Mag>::magnitude(256);
    }
    return 0;
}

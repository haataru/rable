use crate::state::CAP;
use crate::state::Slot;
use crate::state::Table;

#[verified] #[total]
pub fn claim(input:Table,i:u64,value:u16)->Table
    requires {i<CAP}
    ensures {result.marker==old(input).marker}
    ensures {result.accepted==(!old(input).slots[i].occupied && old(input).slots[i].generation<255)}
    ensures {!result.accepted || (result.slots[i].occupied && result.slots[i].generation==old(input).slots[i].generation+1 && result.slots[i].payload==value)}
    ensures {result.accepted || (result.slots[i].occupied==old(input).slots[i].occupied && result.slots[i].generation==old(input).slots[i].generation && result.slots[i].payload==old(input).slots[i].payload)}
    ensures {forall k:u64 in 0..CAP {
        k==i || (result.slots[k].occupied==old(input).slots[k].occupied &&
                 result.slots[k].generation==old(input).slots[k].generation &&
                 result.slots[k].payload==old(input).slots[k].payload)
    }}
{
    let mut t:Table=input;
    let prior:Slot=t.slots[i];
    if !prior.occupied && prior.generation<255 {
        t.slots[i]=new Slot{occupied:true,generation:prior.generation+1,payload:value};
        t.accepted=true;
    } else {
        t.accepted=false;
    }
    return t;
}

#[verified] #[total]
pub fn release(input:Table,i:u64,generation:u8)->Table
    requires {i<CAP}
    ensures {result.marker==old(input).marker}
    ensures {result.accepted==(old(input).slots[i].occupied && old(input).slots[i].generation==generation)}
    ensures {result.slots[i].generation==old(input).slots[i].generation}
    ensures {!result.accepted || (!result.slots[i].occupied && result.slots[i].payload==0)}
    ensures {result.accepted || (result.slots[i].occupied==old(input).slots[i].occupied && result.slots[i].payload==old(input).slots[i].payload)}
    ensures {forall k:u64 in 0..CAP {
        k==i || (result.slots[k].occupied==old(input).slots[k].occupied &&
                 result.slots[k].generation==old(input).slots[k].generation &&
                 result.slots[k].payload==old(input).slots[k].payload)
    }}
{
    let mut t:Table=input;
    let prior:Slot=t.slots[i];
    if prior.occupied && prior.generation==generation {
        t.slots[i]=new Slot{occupied:false,generation:prior.generation,payload:0};
        t.accepted=true;
    } else {
        t.accepted=false;
    }
    return t;
}

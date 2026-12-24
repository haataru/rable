struct Slot{generation:u8,occupied:bool}
struct State{marker:u64,empty:[Slot;0],slot:[Slot;1]}
#[verified] #[total]
fn claim(oldState:State)->State
    ensures {result.marker==old(oldState).marker}
    ensures {result.empty.len()==0}
    ensures {old(oldState).slot[0].generation==255 || old(oldState).slot[0].occupied ||
             (result.slot[0].occupied && result.slot[0].generation==old(oldState).slot[0].generation+1)}
    ensures {(!old(oldState).slot[0].occupied && old(oldState).slot[0].generation<255) ||
             (result.slot[0].occupied==old(oldState).slot[0].occupied &&
              result.slot[0].generation==old(oldState).slot[0].generation)}
{
    let mut updated=oldState;
    let prior=updated.slot[0];
    if !prior.occupied && prior.generation<255 {
        updated.slot[0]=new Slot{generation:prior.generation+1,occupied:true};
    }
    return updated;
}
#[verified]
fn main()->u64 ensures {result==42} {
    let s:State=new State{marker:42,empty:[],slot:[new Slot{generation:255,occupied:false}]};
    let out=claim(s);
    assert(out.slot[0].generation==255 && !out.slot[0].occupied);
    return out.marker;
}

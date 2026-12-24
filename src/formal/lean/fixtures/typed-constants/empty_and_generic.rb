const EMPTY:u64=0;
const N:u64=2;
#[total]
fn identity<T>(value:T)->T ensures {result==old(value)} {
    let witness:[u64;N]=[1,2];
    assert(witness.len()==N);
    return value;
}
#[verified]
fn main()->u64 ensures {result==42} {
    let empty:[bool;EMPTY]=[];
    let values:[u64;N]=[11,31];
    assert(empty.len()==0);
    return identity::<u64>(values[0])+identity::<u64>(values[1]);
}

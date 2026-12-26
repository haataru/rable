// Generic helpers accept elements of a known bounded measurement batch.
const CAP:u64=3;
struct Batch{readings:[i16;CAP]}
#[verified] #[total]
fn identity<T>(value:T)->T ensures{result==old(value)}{return value;}
#[verified] #[total]
fn selected(batch:Batch,i:u64)->i16
    requires{i<CAP}
    ensures{result==old(batch).readings[i]}
{return identity(batch.readings[i]);}
#[verified] #[total]
fn main()->i16 ensures{result==42}{
    let batch=new Batch{readings:[19,23,0]};
    let first=batch.readings[0];
    return identity(first)+selected(batch,1);
}

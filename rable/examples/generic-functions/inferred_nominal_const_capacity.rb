// Both the nominal type and its exact dimensions are already known.
struct SensorBank<const N:u64>{active:u64}
struct Buffer<T,const N:u64>{data:[T;N]}
const CAP:u64=3;

#[verified]
#[total]
fn free<const N:u64>(bank:SensorBank<const N>)->u64
    requires{bank.active<=N}
    ensures{result==N-old(bank).active}
{return N-bank.active;}

#[verified]
#[total]
fn first<T,const N:u64>(buffer:Buffer<T,const N>)->T
    requires{N>0}
    ensures{result==old(buffer).data[0]}
{return buffer.data[0];}

#[verified]
#[total]
fn main()->u64 ensures{result==42} {
    let bank=new SensorBank<const CAP>{active:1};
    let sample:Buffer<u64,const 2>=new Buffer<u64,const 2>{data:[40,30]};
    return free(bank)+first(sample);
}

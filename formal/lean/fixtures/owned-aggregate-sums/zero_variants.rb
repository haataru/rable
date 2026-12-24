struct Slot{value:u64}
enum Reply{Empty,RecordArray([Slot;0]),ByteArray([u8;0])}
#[verified] #[total]
fn inspect(r:Reply)->u64
    ensures {result==42}
{
    match r {
        Reply::Empty=>{return 42;},
        Reply::RecordArray(a)=>{return 42+a.len();},
        Reply::ByteArray(b)=>{return 42+b.len();},
    }
}
#[verified]
fn main()->u64 ensures {result==42} {
    let r:Reply=Reply::RecordArray([]);
    assert(is_variant(r,Reply::RecordArray));
    assert(!is_variant(r,Reply::ByteArray));
    return inspect(r);
}

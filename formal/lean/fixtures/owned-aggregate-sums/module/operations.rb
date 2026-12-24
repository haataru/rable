use crate::types::Table;
use crate::types::Response;
use crate::types::Slot;

#[verified] #[total]
pub fn ready(t:Table)->Response
    ensures {is_variant(result,Response::Ready)}
    ensures {payload(result,Response::Ready,0).tag==old(t).tag}
    ensures {payload(result,Response::Ready,0).cells[1].value==old(t).cells[1].value}
{
    return Response::Ready(t);
}

#[verified] #[total]
pub fn batch(r:Response)->u64
    requires {is_variant(r,Response::Batch)}
    ensures {result==payload(old(r),Response::Batch,0)[0].value}
{
    let mut list=payload(r,Response::Batch,0);
    let saved=list[0];
    list[0]=new Slot<u64>{value:0,occupied:false};
    return saved.value;
}

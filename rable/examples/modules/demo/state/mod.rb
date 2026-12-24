pub enum Status { Idle, Ready(i64) }

#[verified]
#[total]
pub fn ready(x: i64) -> Status
    ensures { is_variant(result, Status::Ready) && payload(result, Status::Ready, 0) == x }
{
    return Status::Ready(x);
}

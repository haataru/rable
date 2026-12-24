use crate::types::Page;
use crate::types::Point;

#[verified] #[total]
pub fn identity(p:Page)->Page
    ensures {result.point.x == old(p).point.x}
    ensures {result.point.y == old(p).point.y}
    ensures {result.tag.value == old(p).tag.value}
    ensures {result.length == old(p).length}
{
    return p;
}

#[verified] #[total]
pub fn child(p:Page)->Point
    ensures {result.x == old(p).point.x}
    ensures {result.y == old(p).point.y}
{
    return p.point;
}

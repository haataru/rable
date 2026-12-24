mod generic;
use crate::types::generic::Box;
pub struct Point { x:i64, y:i64 }
pub struct Page { point:Point, tag:Box<u16>, length:i64 }

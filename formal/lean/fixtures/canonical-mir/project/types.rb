pub struct Box<T>{value:T}
pub struct Segment{data:[u16;2]}
pub struct Page{cells:Segment, tag:Box<u16>}

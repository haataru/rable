enum State { None, Some(i64) }
struct Child { s:State }
struct Outer { child:Child }
fn main()->i64 {return 0;}

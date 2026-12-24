struct T{value:u64}
enum Reply{Ready([T;0]),Empty}
fn test(a:Reply,b:Reply)->bool {return a==b;}
fn main()->u64 {return 0;}

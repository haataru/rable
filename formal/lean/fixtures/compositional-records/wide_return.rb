struct Pair { x:i64, y:i64 }
struct Four { a:Pair, b:Pair }
struct Eight { c:Four, d:Four }

#[verified] #[total]
fn echo(v:Eight)->Eight ensures {result.d.b.y==old(v).d.b.y} {
    return v;
}

#[verified]
fn main()->i64 ensures {result==8} {
    let v:Eight = new Eight{
        c:new Four{a:new Pair{x:1,y:2}, b:new Pair{x:3,y:4}},
        d:new Four{a:new Pair{x:5,y:6}, b:new Pair{x:7,y:8}},
    };
    return echo(v).d.b.y;
}

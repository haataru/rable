struct SevenWords { a: i64, b: i64, c: i64, d: i64, e: bool, f: i64, g: i64 }
#[verified]
#[total]
fn mixed_sum(p: SevenWords) -> i64
    requires { p.e }
    requires { p.a >= 0 && p.a <= 100 }
    requires { p.b >= 0 && p.b <= 100 }
    requires { p.c >= 0 && p.c <= 100 }
    requires { p.d >= 0 && p.d <= 100 }
    requires { p.f >= 0 && p.f <= 100 }
    requires { p.g >= 0 && p.g <= 100 }
    ensures { result == old(p).a + old(p).b + old(p).c + old(p).d + old(p).f + old(p).g }
{
    return p.a + p.b + p.c + p.d + p.f + p.g;
}
#[verified]
#[total]
fn main() -> i64 ensures { result == 21 } {
    let p: SevenWords = new SevenWords { a:1,b:2,c:3,d:4,e:true,f:5,g:6 };
    return mixed_sum(p);
}

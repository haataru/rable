// Eight source parameters and a hidden result slot cross the register/stack
// ABI boundary. The two calls must not share or overwrite the first result.
#[verified] #[total]
fn collect8(a:i64,b:i64,c:i64,d:i64,e:i64,f:i64,g:i64,h:i64)->[i64;8]
    ensures {result[0] == a}
    ensures {result[1] == b}
    ensures {result[2] == c}
    ensures {result[3] == d}
    ensures {result[4] == e}
    ensures {result[5] == f}
    ensures {result[6] == g}
    ensures {result[7] == h}
{
    return [a,b,c,d,e,f,g,h];
}

#[verified]
fn main()->i64 ensures {result == 78} {
    let first = collect8(1,2,3,4,5,6,7,8);
    let second = collect8(10,20,30,40,50,60,70,80);
    return first[7] + second[6];
}

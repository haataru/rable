const A:i8=-128;
const B:i16=-32768;
const C:i32=-2147483648;
const D:i64=-9223372036854775808;
const E:u8=255;
const F:u16=65535;
const G:u32=4294967295;
const H:u64=18446744073709551615;
const TRUNC:i16=-17/3;
const REM:i16=-17%3;
const HIGH:u64=1<<63;
const LOW:u8=129<<1;
const SIGN:i8=A>>7;
const CARRY:u64=cast::<u64>(E);
const ENABLED:bool=E==255 && A<0;
const SAFE_AND:bool=false && (cast::<i64>(1)/0==0);
const SAFE_OR:bool=true || (cast::<i64>(1)/0==0);

#[verified]
fn main()->u64 ensures {result==9223372036854775808} {
    assert(A==-128 && B==-32768 && C==-2147483648 && D==-9223372036854775808);
    assert(E==255 && F==65535 && G==4294967295 && H==18446744073709551615);
    assert(TRUNC==-5 && REM==-2 && LOW==2 && SIGN==-1 && CARRY==255);
    assert(ENABLED && !SAFE_AND && SAFE_OR);
    return HIGH;
}

mod outcome;
mod temperature_token;
use crate::outcome::Result;
use crate::temperature_token::parse_tenths;
#[verified] #[total]
fn main()->i16 ensures{result == -32768} {
    let r = parse_tenths([45,51,50,55,54,56],6);
    match r {
        Result::<i16,u8>::Ok(v) => {return v;},
        Result::<i16,u8>::Err(e) => {return 0;},
    }
}

/* The scalar bridge is only for independent native observations. */
#[verified] #[total]
fn exercise(a:u8,b:u8,c:u8,d:u8,e:u8,f:u8,used:u64)->i64
    ensures { (result >= -32768 && result <= 32767) || result == 40001 || result == 40002 }
{
    let r = parse_tenths([a,b,c,d,e,f],used);
    match r {
        Result::<i16,u8>::Ok(v) => {return cast::<i64>(v);},
        Result::<i16,u8>::Err(err) => {return 40000 + cast::<i64>(err);},
    }
}

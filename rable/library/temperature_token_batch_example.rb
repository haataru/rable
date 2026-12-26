mod outcome;
mod temperature_token;
mod temperature_excursions;
use crate::outcome::Result;
use crate::temperature_token::parse_tenths;
use crate::temperature_excursions::status;

// Already-framed byte tokens, with deliberately irrelevant suffix cells.
#[verified] #[total]
fn main() -> u64 ensures { result == 4 } {
    let a = parse_tenths([45,50,50,255,255,255],3);
    let b = parse_tenths([57,49,255,255,255,255],2);
    let c = parse_tenths([43,57,50,255,255,255],3);
    let d = parse_tenths([55,48,255,255,255,255],2);
    let mut x:i16 = 0;
    let mut y:i16 = 0;
    let mut z:i16 = 0;
    let mut w:i16 = 0;
    match a {
        Result::<i16,u8>::Ok(v) => {x=v;},
        Result::<i16,u8>::Err(e) => {return 9;},
    }
    match b {
        Result::<i16,u8>::Ok(v) => {y=v;},
        Result::<i16,u8>::Err(e) => {return 9;},
    }
    match c {
        Result::<i16,u8>::Ok(v) => {z=v;},
        Result::<i16,u8>::Err(e) => {return 9;},
    }
    match d {
        Result::<i16,u8>::Ok(v) => {w=v;},
        Result::<i16,u8>::Err(e) => {return 9;},
    }
    return status([x,y,z,w],4,20,80);
}

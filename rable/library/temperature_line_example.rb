mod outcome;
mod temperature_token;
mod temperature_line;
mod temperature_excursions;
use crate::outcome::Result;
use crate::temperature_line::Batch;
use crate::temperature_line::parse_line;
use crate::temperature_excursions::status;
#[verified] #[total]
fn main()->u64 ensures {result <= 8 || result == 9} {
    let decoded = parse_line([45,50,50,32,57,49,32,57,50,32,55,48,255,255,255,255],12);
    match decoded {
        Result::<Batch,u8>::Ok(b) => {return status(b.readings,b.used,20,80);},
        Result::<Batch,u8>::Err(e) => {return 9;},
    }
}

// Independent scalar ABI observation of a parsed batch; not an app input path.
#[verified] #[total]
fn exercise(lo:u64,hi:u64,used:u64,field:u64) -> i64 {
    let lo0:u8 = cast::<u8>(lo%256);
    let lo1:u8 = cast::<u8>((lo/256)%256);
    let lo2:u8 = cast::<u8>((lo/65536)%256);
    let lo3:u8 = cast::<u8>((lo/16777216)%256);
    let lo4:u8 = cast::<u8>((lo/4294967296)%256);
    let lo5:u8 = cast::<u8>((lo/1099511627776)%256);
    let lo6:u8 = cast::<u8>((lo/281474976710656)%256);
    let lo7:u8 = cast::<u8>((lo/72057594037927936)%256);
    let hi0:u8 = cast::<u8>(hi%256);
    let hi1:u8 = cast::<u8>((hi/256)%256);
    let hi2:u8 = cast::<u8>((hi/65536)%256);
    let hi3:u8 = cast::<u8>((hi/16777216)%256);
    let hi4:u8 = cast::<u8>((hi/4294967296)%256);
    let hi5:u8 = cast::<u8>((hi/1099511627776)%256);
    let hi6:u8 = cast::<u8>((hi/281474976710656)%256);
    let hi7:u8 = cast::<u8>((hi/72057594037927936)%256);
    let src:[u8;16] = [lo0,lo1,lo2,lo3,lo4,lo5,lo6,lo7,hi0,hi1,hi2,hi3,hi4,hi5,hi6,hi7];
    let decoded = parse_line(src,used);
    match decoded {
        Result::<Batch,u8>::Ok(b) => {
            if field == 0 {return cast::<i64>(b.used);}
            if field <= 4 {return cast::<i64>(b.readings[field-1]);}
            return cast::<i64>(status(b.readings,b.used,20,80));
        },
        Result::<Batch,u8>::Err(e) => {return 40000+cast::<i64>(e);},
    }
}

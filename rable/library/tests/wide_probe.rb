mod outcome;
mod text;
mod wide_decimal;
use crate::outcome::Result;
use crate::wide_decimal::FormattedDecimal;
use crate::wide_decimal::parse_u64;
use crate::wide_decimal::format_u64;

struct Packed { bytes:[u8;24] }
#[verified]
#[total]
fn unpack(a:u64,b:u64,c:u64) -> Packed
{
    let v0:u8 = cast::<u8>((a / 1) % 256);
    let v1:u8 = cast::<u8>((a / 256) % 256);
    let v2:u8 = cast::<u8>((a / 65536) % 256);
    let v3:u8 = cast::<u8>((a / 16777216) % 256);
    let v4:u8 = cast::<u8>((a / 4294967296) % 256);
    let v5:u8 = cast::<u8>((a / 1099511627776) % 256);
    let v6:u8 = cast::<u8>((a / 281474976710656) % 256);
    let v7:u8 = cast::<u8>((a / 72057594037927936) % 256);
    let v8:u8 = cast::<u8>((b / 1) % 256);
    let v9:u8 = cast::<u8>((b / 256) % 256);
    let v10:u8 = cast::<u8>((b / 65536) % 256);
    let v11:u8 = cast::<u8>((b / 16777216) % 256);
    let v12:u8 = cast::<u8>((b / 4294967296) % 256);
    let v13:u8 = cast::<u8>((b / 1099511627776) % 256);
    let v14:u8 = cast::<u8>((b / 281474976710656) % 256);
    let v15:u8 = cast::<u8>((b / 72057594037927936) % 256);
    let v16:u8 = cast::<u8>((c / 1) % 256);
    let v17:u8 = cast::<u8>((c / 256) % 256);
    let v18:u8 = cast::<u8>((c / 65536) % 256);
    let v19:u8 = cast::<u8>((c / 16777216) % 256);
    let v20:u8 = cast::<u8>((c / 4294967296) % 256);
    let v21:u8 = cast::<u8>((c / 1099511627776) % 256);
    let v22:u8 = cast::<u8>((c / 281474976710656) % 256);
    let v23:u8 = cast::<u8>((c / 72057594037927936) % 256);
    return new Packed { bytes:[v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11,v12,v13,v14,v15,v16,v17,v18,v19,v20,v21,v22,v23] };
}

#[verified]
#[total]
fn parse_probe(a:u64, b:u64, c:u64, n:u64, error_only:bool) -> u64
{
    if n > 24 { return 0; }
    let data:Packed = unpack(a,b,c);
    let bytes:[u8;24] = data.bytes;
    let result_pair:Result<u64,u8> = parse_u64(&bytes[0..n]);
    match result_pair {
        Result::<u64,u8>::Ok(v) => { if error_only { return 0; } return v; },
        Result::<u64,u8>::Err(e) => { if error_only { return cast::<u64>(e); } return 0; },
    }
}

#[verified]
#[total]
fn format_probe(x:u64, i:u64) -> u8
{
    if i >= 20 { return 0; }
    let bytes:FormattedDecimal = format_u64(x);
    return bytes.digits[i];
}

#[verified]
#[total]
fn main() -> u64 { return 0; }

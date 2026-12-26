// Canonical, left-aligned signed integer representation. Only bytes[0..used]
// are characters; the remaining slots contain zero bytes, not ASCII zeroes.
pub struct FormattedI16 { bytes:[u8;6], used:u64 }

#[verified]
#[total]
pub fn format_i16(x:i16) -> FormattedI16
    ensures { result.used >= 1 && result.used <= 6 }
    ensures { (result.bytes[0] == 45) == (x < 0) }
    ensures { x >= 0 || result.used >= 2 }
    ensures { x < 0 || result.used <= 5 }
    ensures { forall k:u64 in 0..6 { k < result.used || result.bytes[k] == 0 } }
    ensures { forall k:u64 in 0..6 { k >= result.used || (x < 0 && k == 0) ||
        (result.bytes[k] >= 48 && result.bytes[k] <= 57) } }
    ensures { x < 0 || result.used == 1 || result.bytes[0] > 48 }
    ensures { x >= 0 || result.bytes[1] > 48 }
    ensures { x < 0 || result.used != 1 ||
              cast::<i32>(x) == (cast::<i32>(result.bytes[0]) - 48) }
    ensures { x < 0 || result.used != 2 ||
              cast::<i32>(x) == (cast::<i32>(result.bytes[0]) - 48) * 10 + (cast::<i32>(result.bytes[1]) - 48) }
    ensures { x < 0 || result.used != 3 ||
              cast::<i32>(x) == (cast::<i32>(result.bytes[0]) - 48) * 100 +
              (cast::<i32>(result.bytes[1]) - 48) * 10 +
              (cast::<i32>(result.bytes[2]) - 48) }
    ensures { x < 0 || result.used != 4 ||
              cast::<i32>(x) == (cast::<i32>(result.bytes[0]) - 48) * 1000 +
              (cast::<i32>(result.bytes[1]) - 48) * 100 +
              (cast::<i32>(result.bytes[2]) - 48) * 10 +
              (cast::<i32>(result.bytes[3]) - 48) }
    ensures { x < 0 || result.used != 5 ||
              cast::<i32>(x) == (cast::<i32>(result.bytes[0]) - 48) * 10000 +
              (cast::<i32>(result.bytes[1]) - 48) * 1000 +
              (cast::<i32>(result.bytes[2]) - 48) * 100 +
              (cast::<i32>(result.bytes[3]) - 48) * 10 +
              (cast::<i32>(result.bytes[4]) - 48) }
    ensures { x >= 0 || result.used != 2 ||
              -cast::<i32>(x) == (cast::<i32>(result.bytes[1]) - 48) }
    ensures { x >= 0 || result.used != 3 ||
              -cast::<i32>(x) == (cast::<i32>(result.bytes[1]) - 48) * 10 + (cast::<i32>(result.bytes[2]) - 48) }
    ensures { x >= 0 || result.used != 4 ||
              -cast::<i32>(x) == (cast::<i32>(result.bytes[1]) - 48) * 100 +
              (cast::<i32>(result.bytes[2]) - 48) * 10 +
              (cast::<i32>(result.bytes[3]) - 48) }
    ensures { x >= 0 || result.used != 5 ||
              -cast::<i32>(x) == (cast::<i32>(result.bytes[1]) - 48) * 1000 +
              (cast::<i32>(result.bytes[2]) - 48) * 100 +
              (cast::<i32>(result.bytes[3]) - 48) * 10 +
              (cast::<i32>(result.bytes[4]) - 48) }
    ensures { x >= 0 || result.used != 6 ||
              -cast::<i32>(x) == (cast::<i32>(result.bytes[1]) - 48) * 10000 +
              (cast::<i32>(result.bytes[2]) - 48) * 1000 +
              (cast::<i32>(result.bytes[3]) - 48) * 100 +
              (cast::<i32>(result.bytes[4]) - 48) * 10 +
              (cast::<i32>(result.bytes[5]) - 48) }
{
    // Widen before taking the magnitude: -i16::MIN is not an i16.
    let mut m:i32 = cast::<i32>(x);
    if m < 0 { m = -m; }
    let d4:u8 = cast::<u8>(m / 10000) + 48;
    let d3:u8 = cast::<u8>((m / 1000) % 10) + 48;
    let d2:u8 = cast::<u8>((m / 100) % 10) + 48;
    let d1:u8 = cast::<u8>((m / 10) % 10) + 48;
    let d0:u8 = cast::<u8>(m % 10) + 48;
    if x < 0 {
        if m >= 10000 { return new FormattedI16 { bytes:[45,d4,d3,d2,d1,d0], used:6 }; }
        if m >= 1000 { return new FormattedI16 { bytes:[45,d3,d2,d1,d0,0], used:5 }; }
        if m >= 100 { return new FormattedI16 { bytes:[45,d2,d1,d0,0,0], used:4 }; }
        if m >= 10 { return new FormattedI16 { bytes:[45,d1,d0,0,0,0], used:3 }; }
        return new FormattedI16 { bytes:[45,d0,0,0,0,0], used:2 };
    }
    if m >= 10000 { return new FormattedI16 { bytes:[d4,d3,d2,d1,d0,0], used:5 }; }
    if m >= 1000 { return new FormattedI16 { bytes:[d3,d2,d1,d0,0,0], used:4 }; }
    if m >= 100 { return new FormattedI16 { bytes:[d2,d1,d0,0,0,0], used:3 }; }
    if m >= 10 { return new FormattedI16 { bytes:[d1,d0,0,0,0,0], used:2 }; }
    return new FormattedI16 { bytes:[d0,0,0,0,0,0], used:1 };
}

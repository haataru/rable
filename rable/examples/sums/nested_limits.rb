enum Level1 { Empty, Next(Level2) }
enum Level2 { Empty, Next(Level3) }
enum Level3 { Empty, Next(Level4) }
enum Level4 { Empty, Next(Level5) }
enum Level5 { Empty, Next(Level6) }
enum Level6 { Empty, Next(Level7) }
enum Level7 { Empty, Next(Level8) }
enum Level8 { Empty, Value(u8) }
// 1 outer tag + (1 inner tag + 15 u8 elements) + 15 u8 elements = 32.
enum Wide { Wrapped(Inner), Other([u8;15]) }
enum Inner { Empty, Bytes([u8;15]) }

#[verified]
#[total]
fn inspect(x:Wide) -> u8
    ensures { !is_variant(x, Wide::Other) || result == payload(x, Wide::Other, 0)[14] }
    ensures { !is_variant(x, Wide::Wrapped) ||
               !is_variant(payload(x, Wide::Wrapped, 0), Inner::Empty) || result == 0 }
    ensures { !is_variant(x, Wide::Wrapped) ||
               !is_variant(payload(x, Wide::Wrapped, 0), Inner::Bytes) ||
               result == payload(payload(x, Wide::Wrapped, 0), Inner::Bytes, 0)[14] }
{
    match x {
        Wide::Wrapped(inner) => {
            match inner {
                Inner::Empty => { return 0; },
                Inner::Bytes(items) => { return items[14]; },
            }
        },
        Wide::Other(items) => { return items[14]; },
    }
}

#[verified]
#[total]
fn main() -> u8
    ensures { result == 42 }
{
    let deep:Level1 = Level1::Next(Level2::Next(Level3::Next(Level4::Next(Level5::Next(Level6::Next(Level7::Next(Level8::Value(42))))))));
    // Each successive access is guarded by the known constructed tag.
    let level2:Level2 = payload(deep, Level1::Next, 0);
    let level3:Level3 = payload(level2, Level2::Next, 0);
    let level4:Level4 = payload(level3, Level3::Next, 0);
    let level5:Level5 = payload(level4, Level4::Next, 0);
    let level6:Level6 = payload(level5, Level5::Next, 0);
    let level7:Level7 = payload(level6, Level6::Next, 0);
    let level8:Level8 = payload(level7, Level7::Next, 0);
    let v = payload(level8, Level8::Value, 0);
    let items:[u8;15] = [0,0,0,0,0,0,0,0,0,0,0,0,0,0,v];
    if inspect(Wide::Wrapped(Inner::Bytes(items))) == 42 &&
       inspect(Wide::Other(items)) == 42 && inspect(Wide::Wrapped(Inner::Empty)) == 0 {
        return 42;
    }
    return 0;
}

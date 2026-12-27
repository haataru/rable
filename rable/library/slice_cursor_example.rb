mod outcome;
mod slice_cursor;
use crate::outcome::Option;
use crate::slice_cursor::SliceItem;
use crate::slice_cursor::next;

#[verified]
#[total]
fn main()->u64 ensures {result==42}
{
    let input:[i16;5]=[-32768,-9,42,32767,11];
    let view=&input[1..4];
    let first=next::<i16>(view,0);
    assert(is_variant(first,Option::<SliceItem<i16>>::Some));
    let a=payload(first,Option::<SliceItem<i16>>::Some,0);
    assert(a.value==-9 && a.next==1);
    let second=next::<i16>(view,a.next);
    assert(is_variant(second,Option::<SliceItem<i16>>::Some));
    let b=payload(second,Option::<SliceItem<i16>>::Some,0);
    assert(b.value==42 && b.next==2);
    let last=next::<i16>(view,b.next);
    assert(is_variant(last,Option::<SliceItem<i16>>::Some));
    let c=payload(last,Option::<SliceItem<i16>>::Some,0);
    assert(c.value==32767 && c.next==3);
    assert(is_variant(next::<i16>(view,c.next),Option::<SliceItem<i16>>::None));
    assert(is_variant(next::<i16>(view,18446744073709551615),Option::<SliceItem<i16>>::None));
    let flags:[bool;2]=[false,true];
    let flag=next::<bool>(&flags[0..2],0);
    assert(is_variant(flag,Option::<SliceItem<bool>>::Some));
    assert(!payload(flag,Option::<SliceItem<bool>>::Some,0).value);
    let empty:[u64;0]=[];
    assert(is_variant(next::<u64>(&empty[0..0],0),Option::<SliceItem<u64>>::None));
    return cast::<u64>(b.value);
}

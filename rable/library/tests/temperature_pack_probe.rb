mod temperature_line_transport;
use crate::temperature_line_transport::pack_line_prefix;
use crate::temperature_line_transport::unpack_line_words;

#[verified]
#[total]
fn exercise(lo:u64, hi:u64, used:u64, field:u64) -> u64 {
    let source = unpack_line_words(lo,hi);
    let p = pack_line_prefix(source,used);
    if field == 0 { return p.lo; }
    if field == 1 { return p.hi; }
    if field == 2 { return p.used; }
    if field == 3 {
        if p.too_long { return 1; }
        return 0;
    }
    let bytes = unpack_line_words(p.lo,p.hi);
    if field < 20 { return cast::<u64>(bytes[field-4]); }
    return 1024;
}

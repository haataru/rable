// Generic bounded line transport: no application-specific formatting.
// A single record is published to stdout without adding a delimiter.
struct Reply {lo:u64, hi:u64, used:u64, status:u8}

#[verified]
fn main() -> Reply effects [Io]
    ensures { result.used <= 16 }
    ensures { result.status <= 4 }
{
    let mut lo:u64=0;
    let mut hi:u64=0;
    let mut used:u64=0;
    let kind:u8=io_read_line16(&mut lo,&mut hi,&mut used);
    return new Reply {lo,hi,used,status:kind};
}

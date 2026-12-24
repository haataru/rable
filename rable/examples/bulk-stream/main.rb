#[verified]
fn main() -> u64 effects [Alloc, Io]
    ensures { result == proof_read_byte_count() }
    ensures { proof_read_count() <= 4096 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 4096);
    if reserved {
        let mut total: u64 = 0;
        let mut actual: u64 = 0;
        while total < 4096
            invariant { total <= 4096 }
            invariant { total == proof_read_byte_count() }
            invariant { proof_read_count() <= total }
            invariant { total == proof_len(&v) }
            invariant { proof_cap(&v) == 4096 }
            invariant { proof_matches_successful_reads(&v) }
            invariant { !proof_read_ended() }
            decreases { 4096 - total }
        {
            let requested: u64 = 4096 - total;
            let status: u8 = io_read_into(&mut v, requested, &mut actual);
            let good: bool = status == 0;
            if good {
                total = total + actual;
            } else {
                break;
            }
        }
        let length: u64 = vec_len(&v);
        vec_drop(v);
        return length;
    }
    vec_drop(v);
    return 0;
}

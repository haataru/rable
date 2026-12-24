// First bounded effect loop: one pre-reserved byte owner, no output,
// at most 64 input requests. Returning the accepted-byte count does not
// assert EOF when exactly 64 bytes arrive.
#[verified]
fn main() -> u64 effects [Alloc, Io]
    ensures { result == proof_read_ok_count() }
    ensures { proof_read_count() <= 64 }
{
    let mut v: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut v, 64);
    if reserved {
        let mut attempts: u64 = 0;
        let mut byte: u8 = 0;
        while attempts < 64
            invariant { attempts <= 64 }
            invariant { attempts == proof_read_count() }
            invariant { attempts == proof_read_ok_count() }
            invariant { attempts == proof_len(&v) }
            invariant { proof_cap(&v) == 64 }
            invariant { proof_matches_successful_reads(&v) }
            invariant { !proof_read_ended() }
            decreases { 64 - attempts }
        {
            let status: u8 = io_read_byte(&mut byte);
            attempts = attempts + 1;
            let good: bool = status == 0;
            if good {
                let pushed: bool = vec_try_push(&mut v, byte);
                if pushed {
                    // The invariant is preserved on the only back edge.
                } else {
                    // This ordinary path must be shown infeasible:
                    // a successful read was taken while len < cap.
                    vec_drop(v);
                    return 0;
                }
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

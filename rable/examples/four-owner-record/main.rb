// Stage four independently owned record fields. The payload workspace is
// grown only after all four initialized prefixes have been constructed.
// Returns 42 after successful growth, 20 after denied growth with intact
// record, 10..13 on the first failed field preparation. 99 is an excluded
// internal frame-mismatch sentinel.
#[verified]
fn main() -> u8 effects [Alloc]
    ensures { result == 42 || result == 20 || result == 10 ||
              result == 11 || result == 12 || result == 13 }
{
    let mut header: Vec<u8> = vec_empty::<u8>();
    let mut metadata: Vec<u8> = vec_empty::<u8>();
    let mut payload_buffer: Vec<u8> = vec_empty::<u8>();
    let mut footer: Vec<u8> = vec_empty::<u8>();

    // Reserve all four separately; any combination of denial is possible.
    let header_reserve: bool = vec_try_reserve(&mut header, 1);
    let metadata_reserve: bool = vec_try_reserve(&mut metadata, 1);
    let payload_reserve: bool = vec_try_reserve(&mut payload_buffer, 2);
    let footer_reserve: bool = vec_try_reserve(&mut footer, 1);
    let header_ready: bool = vec_try_push(&mut header, 1);
    let metadata_ready: bool = vec_try_push(&mut metadata, 2);
    let payload_tag: bool = vec_try_push(&mut payload_buffer, 7);
    let payload_ready: bool = vec_try_push(&mut payload_buffer, 42);
    let footer_ready: bool = vec_try_push(&mut footer, 255);

    // Transfer the only usable payload binding; no fifth allocation/slot.
    let mut work: Vec<u8> = payload_buffer;
    let mut outcome: u8 = 10;
    if header_ready {
        outcome = 11;
        if metadata_ready {
            outcome = 12;
            if payload_tag {
                if payload_ready {
                    outcome = 13;
                    if footer_ready {
                        let grown: bool = vec_try_reserve(&mut work, 1048576);
                        // On either growth outcome check every independent
                        // owner, including the two-byte initialized payload.
                        // A failed observation leaves the disallowed sentinel.
                        outcome = 99;
                        let h: u8 = vec_at(&header, 0);
                        let m: u8 = vec_at(&metadata, 0);
                        let p0: u8 = vec_at(&work, 0);
                        let p1: u8 = vec_at(&work, 1);
                        let f: u8 = vec_at(&footer, 0);
                        let h_ok: bool = h == 1;
                        let m_ok: bool = m == 2;
                        let p0_ok: bool = p0 == 7;
                        let p1_ok: bool = p1 == 42;
                        let f_ok: bool = f == 255;
                        let h_len: u64 = vec_len(&header);
                        let m_len: u64 = vec_len(&metadata);
                        let p_len: u64 = vec_len(&work);
                        let f_len: u64 = vec_len(&footer);
                        let h_len_ok: bool = h_len == 1;
                        let m_len_ok: bool = m_len == 1;
                        let p_len_ok: bool = p_len == 2;
                        let f_len_ok: bool = f_len == 1;
                        if h_ok {
                            if m_ok {
                                if p0_ok {
                                    if p1_ok {
                                        if f_ok {
                                            if h_len_ok {
                                                if m_len_ok {
                                                    if p_len_ok {
                                                        if f_len_ok {
                                                            if grown { outcome = p1; }
                                                            else { outcome = 20; }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    // One cleanup block releases every live owner on every partial-success
    // path, including empty sentinels. The moved binding is the payload owner.
    vec_drop(footer);
    vec_drop(work);
    vec_drop(metadata);
    vec_drop(header);
    return outcome;
}

// Validate two independently owned dynamic byte sequences. The valid text
// contains ASCII and legal 2-, 3- and 4-byte scalars (including U+10FFFF).
// The second buffer contains an invalid surrogate encoding. Both owners
// retain their exact initialized prefixes, including capacity slack.
// 42 = expected results and intact frame, 20 = reservation denied.
// 99 is an excluded internal consistency-failure sentinel.
#[verified]
fn main() -> u8 effects [Alloc]
    ensures { result == 42 || result == 20 }
{
    let mut text_buffer: Vec<u8> = vec_empty::<u8>();
    let mut malformed_buffer: Vec<u8> = vec_empty::<u8>();
    let empty_text: bool = vec_utf8_valid(&text_buffer);
    let empty_malformed: bool = vec_utf8_valid(&malformed_buffer);
    let mut outcome: u8 = 99;
    if empty_text {
        if empty_malformed {
            let text_reserved: bool = vec_try_reserve(&mut text_buffer, 1048576);
            let malformed_reserved: bool = vec_try_reserve(&mut malformed_buffer, 16);
            outcome = 20;
            if text_reserved {
                if malformed_reserved {
                    outcome = 99;
                    let slack_text: bool = vec_utf8_valid(&text_buffer);
                    let slack_malformed: bool = vec_utf8_valid(&malformed_buffer);
                    if slack_text {
                        if slack_malformed {
                            // Reservation guarantees capacity for every push;
                            // checked reads and exact lengths below verify the
                            // actual initialized data, not allocation slack.
                            let _good0: bool = vec_try_push(&mut text_buffer, 65);
                            let _good1: bool = vec_try_push(&mut text_buffer, 194);
                            let _good2: bool = vec_try_push(&mut text_buffer, 128);
                            let _good3: bool = vec_try_push(&mut text_buffer, 224);
                            let _good4: bool = vec_try_push(&mut text_buffer, 160);
                            let _good5: bool = vec_try_push(&mut text_buffer, 128);
                            let _good6: bool = vec_try_push(&mut text_buffer, 244);
                            let _good7: bool = vec_try_push(&mut text_buffer, 143);
                            let _good8: bool = vec_try_push(&mut text_buffer, 191);
                            let _good9: bool = vec_try_push(&mut text_buffer, 191);
                            let _bad0: bool = vec_try_push(&mut malformed_buffer, 237);
                            let _bad1: bool = vec_try_push(&mut malformed_buffer, 160);
                            let _bad2: bool = vec_try_push(&mut malformed_buffer, 128);
                            let valid: bool = vec_utf8_valid(&text_buffer);
                            let malformed: bool = vec_utf8_valid(&malformed_buffer);
                            let invalid: bool = malformed == false;
                            let text_len: u64 = vec_len(&text_buffer);
                            let malformed_len: u64 = vec_len(&malformed_buffer);
                            let text_size_ok: bool = text_len == 10;
                            let malformed_size_ok: bool = malformed_len == 3;
                            let mut frame_ok: bool = true;
                            let t0: u8 = vec_at(&text_buffer, 0);
                            let t0_ok: bool = t0 == 65;
                            if t0_ok { } else { frame_ok = false; }
                            let t1: u8 = vec_at(&text_buffer, 1);
                            let t1_ok: bool = t1 == 194;
                            if t1_ok { } else { frame_ok = false; }
                            let t2: u8 = vec_at(&text_buffer, 2);
                            let t2_ok: bool = t2 == 128;
                            if t2_ok { } else { frame_ok = false; }
                            let t3: u8 = vec_at(&text_buffer, 3);
                            let t3_ok: bool = t3 == 224;
                            if t3_ok { } else { frame_ok = false; }
                            let t4: u8 = vec_at(&text_buffer, 4);
                            let t4_ok: bool = t4 == 160;
                            if t4_ok { } else { frame_ok = false; }
                            let t5: u8 = vec_at(&text_buffer, 5);
                            let t5_ok: bool = t5 == 128;
                            if t5_ok { } else { frame_ok = false; }
                            let t6: u8 = vec_at(&text_buffer, 6);
                            let t6_ok: bool = t6 == 244;
                            if t6_ok { } else { frame_ok = false; }
                            let t7: u8 = vec_at(&text_buffer, 7);
                            let t7_ok: bool = t7 == 143;
                            if t7_ok { } else { frame_ok = false; }
                            let t8: u8 = vec_at(&text_buffer, 8);
                            let t8_ok: bool = t8 == 191;
                            if t8_ok { } else { frame_ok = false; }
                            let t9: u8 = vec_at(&text_buffer, 9);
                            let t9_ok: bool = t9 == 191;
                            if t9_ok { } else { frame_ok = false; }
                            let m0: u8 = vec_at(&malformed_buffer, 0);
                            let m0_ok: bool = m0 == 237;
                            if m0_ok { } else { frame_ok = false; }
                            let m1: u8 = vec_at(&malformed_buffer, 1);
                            let m1_ok: bool = m1 == 160;
                            if m1_ok { } else { frame_ok = false; }
                            let m2: u8 = vec_at(&malformed_buffer, 2);
                            let m2_ok: bool = m2 == 128;
                            if m2_ok { } else { frame_ok = false; }
                            if valid {
                                if invalid {
                                    if text_size_ok {
                                        if malformed_size_ok {
                                            if frame_ok { outcome = 42; }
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
    vec_drop(malformed_buffer);
    vec_drop(text_buffer);
    return outcome;
}

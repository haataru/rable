// Build an owned UTF-8 string by consuming an initialized byte buffer.
// The immutable text owner reads a checked byte view, then transfers its
// storage back to Vec<u8>. Only the byte owner may append malformed UTF-8.
// Returns 42 if the checks pass; 20 on allocation denial. Internal
// consistency failure (99) is intentionally excluded by the contract.
#[verified]
fn main() -> u8 effects [Alloc]
    ensures { result == 42 || result == 20 }
{
    let mut empty: Vec<u8> = vec_empty::<u8>();
    let empty_text: String = string_from_verified_utf8(empty);
    let empty_len: u64 = string_byte_len(&empty_text);
    let empty_ok: bool = empty_len == 0;
    string_drop(empty_text);
    if empty_ok { } else { return 99; }

    let mut bytes: Vec<u8> = vec_empty::<u8>();
    let reserved: bool = vec_try_reserve(&mut bytes, 1048576);
    if reserved {
        // ASCII, cent sign, euro sign, and U+1F600.
        let _push0: bool = vec_try_push(&mut bytes, 65);
        let _push1: bool = vec_try_push(&mut bytes, 194);
        let _push2: bool = vec_try_push(&mut bytes, 162);
        let _push3: bool = vec_try_push(&mut bytes, 226);
        let _push4: bool = vec_try_push(&mut bytes, 130);
        let _push5: bool = vec_try_push(&mut bytes, 172);
        let _push6: bool = vec_try_push(&mut bytes, 240);
        let _push7: bool = vec_try_push(&mut bytes, 159);
        let _push8: bool = vec_try_push(&mut bytes, 152);
        let _push9: bool = vec_try_push(&mut bytes, 128);
        // The entire initialized prefix must be proved valid before consuming
        // the byte owner. Its old lexical binding can no longer be used.
        let text: String = string_from_verified_utf8(bytes);
        let text_len: u64 = string_byte_len(&text);
        let size_ok: bool = text_len == 10;
        let mut frame_ok: bool = true;
        let t0: u8 = string_byte_at(&text, 0);
        let t0_ok: bool = t0 == 65;
        if t0_ok { } else { frame_ok = false; }
        let t1: u8 = string_byte_at(&text, 1);
        let t1_ok: bool = t1 == 194;
        if t1_ok { } else { frame_ok = false; }
        let t2: u8 = string_byte_at(&text, 2);
        let t2_ok: bool = t2 == 162;
        if t2_ok { } else { frame_ok = false; }
        let t3: u8 = string_byte_at(&text, 3);
        let t3_ok: bool = t3 == 226;
        if t3_ok { } else { frame_ok = false; }
        let t4: u8 = string_byte_at(&text, 4);
        let t4_ok: bool = t4 == 130;
        if t4_ok { } else { frame_ok = false; }
        let t5: u8 = string_byte_at(&text, 5);
        let t5_ok: bool = t5 == 172;
        if t5_ok { } else { frame_ok = false; }
        let t6: u8 = string_byte_at(&text, 6);
        let t6_ok: bool = t6 == 240;
        if t6_ok { } else { frame_ok = false; }
        let t7: u8 = string_byte_at(&text, 7);
        let t7_ok: bool = t7 == 159;
        if t7_ok { } else { frame_ok = false; }
        let t8: u8 = string_byte_at(&text, 8);
        let t8_ok: bool = t8 == 152;
        if t8_ok { } else { frame_ok = false; }
        let t9: u8 = string_byte_at(&text, 9);
        let t9_ok: bool = t9 == 128;
        if t9_ok { } else { frame_ok = false; }
        // Transfer the same storage back to a byte owner. It no longer
        // claims UTF-8 validity; appending an illegal octet is permitted.
        let mut raw: Vec<u8> = string_into_bytes(text);
        let appended: bool = vec_try_push(&mut raw, 255);
        let raw_len: u64 = vec_len(&raw);
        let raw_size_ok: bool = raw_len == 11;
        let last: u8 = vec_at(&raw, 10);
        let last_ok: bool = last == 255;
        let valid_after_mutation: bool = vec_utf8_valid(&raw);
        let now_invalid: bool = valid_after_mutation == false;
        let b0: u8 = vec_at(&raw, 0);
        let b0_ok: bool = b0 == 65;
        if b0_ok { } else { frame_ok = false; }
        let b1: u8 = vec_at(&raw, 1);
        let b1_ok: bool = b1 == 194;
        if b1_ok { } else { frame_ok = false; }
        let b2: u8 = vec_at(&raw, 2);
        let b2_ok: bool = b2 == 162;
        if b2_ok { } else { frame_ok = false; }
        let b3: u8 = vec_at(&raw, 3);
        let b3_ok: bool = b3 == 226;
        if b3_ok { } else { frame_ok = false; }
        let b4: u8 = vec_at(&raw, 4);
        let b4_ok: bool = b4 == 130;
        if b4_ok { } else { frame_ok = false; }
        let b5: u8 = vec_at(&raw, 5);
        let b5_ok: bool = b5 == 172;
        if b5_ok { } else { frame_ok = false; }
        let b6: u8 = vec_at(&raw, 6);
        let b6_ok: bool = b6 == 240;
        if b6_ok { } else { frame_ok = false; }
        let b7: u8 = vec_at(&raw, 7);
        let b7_ok: bool = b7 == 159;
        if b7_ok { } else { frame_ok = false; }
        let b8: u8 = vec_at(&raw, 8);
        let b8_ok: bool = b8 == 152;
        if b8_ok { } else { frame_ok = false; }
        let b9: u8 = vec_at(&raw, 9);
        let b9_ok: bool = b9 == 128;
        if b9_ok { } else { frame_ok = false; }
        vec_drop(raw);
        if size_ok {
            if appended {
                if raw_size_ok {
                    if last_ok {
                        if now_invalid {
                            if frame_ok { return 42; }
                        }
                    }
                }
            }
        }
        return 99;
    }
    vec_drop(bytes);
    return 20;
}

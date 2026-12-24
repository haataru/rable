// Concatenate two UTF-8 owners and extend two raw byte owners.
// Initial reservations are independent. In both append operations the
// initialized destination is nonempty and has insufficient old capacity.
// 42 both appended, 20 preparation denied, 21 text append denied,
// 22 raw append denied, 23 both denied. 99 excludes frame corruption.
#[verified]
fn main() -> u8 effects [Alloc]
    ensures { result == 42 || result == 20 || result == 21 ||
              result == 22 || result == 23 }
{
    let mut left_bytes: Vec<u8> = vec_empty::<u8>();
    let mut right_bytes: Vec<u8> = vec_empty::<u8>();
    let mut raw_output: Vec<u8> = vec_empty::<u8>();
    let mut raw_input: Vec<u8> = vec_empty::<u8>();

    let left_ready: bool = vec_try_reserve(&mut left_bytes, 1);
    // Probe the bounded workspace capacity; only three bytes are initialized.
    let right_ready: bool = vec_try_reserve(&mut right_bytes, 1048576);
    let output_ready: bool = vec_try_reserve(&mut raw_output, 1);
    let input_ready: bool = vec_try_reserve(&mut raw_input, 2);
    let mut ready: bool = true;
    if left_ready { } else { ready = false; }
    if right_ready { } else { ready = false; }
    if output_ready { } else { ready = false; }
    if input_ready { } else { ready = false; }

    if ready {
        // A + U+20AC (euro sign). The two raw owners need not be UTF-8.
        let _left: bool = vec_try_push(&mut left_bytes, 65);
        let _right0: bool = vec_try_push(&mut right_bytes, 226);
        let _right1: bool = vec_try_push(&mut right_bytes, 130);
        let _right2: bool = vec_try_push(&mut right_bytes, 172);
        let _out: bool = vec_try_push(&mut raw_output, 7);
        let _in0: bool = vec_try_push(&mut raw_input, 255);
        let _in1: bool = vec_try_push(&mut raw_input, 0);

        let mut text_output: String = string_from_verified_utf8(left_bytes);
        let text_input: String = string_from_verified_utf8(right_bytes);
        let text_ok: bool = string_try_append(&mut text_output, &text_input);
        let raw_ok: bool = vec_try_extend(&mut raw_output, &raw_input);

        // Both sources retain their initialized bytes and lengths regardless
        // of the other owners' independent growth responses.
        let mut frame_ok: bool = true;
        let text_input_len: u64 = string_byte_len(&text_input);
        let text_input_size_ok: bool = text_input_len == 3;
        let raw_input_len: u64 = vec_len(&raw_input);
        let raw_input_size_ok: bool = raw_input_len == 2;
        if text_input_size_ok { } else { frame_ok = false; }
        if raw_input_size_ok { } else { frame_ok = false; }
        let ti0: u8 = string_byte_at(&text_input, 0);
        let ti0_ok: bool = ti0 == 226;
        if ti0_ok { } else { frame_ok = false; }
        let ti1: u8 = string_byte_at(&text_input, 1);
        let ti1_ok: bool = ti1 == 130;
        if ti1_ok { } else { frame_ok = false; }
        let ti2: u8 = string_byte_at(&text_input, 2);
        let ti2_ok: bool = ti2 == 172;
        if ti2_ok { } else { frame_ok = false; }
        let ri0: u8 = vec_at(&raw_input, 0);
        let ri0_ok: bool = ri0 == 255;
        if ri0_ok { } else { frame_ok = false; }
        let ri1: u8 = vec_at(&raw_input, 1);
        let ri1_ok: bool = ri1 == 0;
        if ri1_ok { } else { frame_ok = false; }

        // Both old destination prefixes are retained even on growth denial.
        let to0: u8 = string_byte_at(&text_output, 0);
        let to0_ok: bool = to0 == 65;
        if to0_ok { } else { frame_ok = false; }
        let ro0: u8 = vec_at(&raw_output, 0);
        let ro0_ok: bool = ro0 == 7;
        if ro0_ok { } else { frame_ok = false; }
        let text_len: u64 = string_byte_len(&text_output);
        let raw_len: u64 = vec_len(&raw_output);
        if text_ok {
            let text_size_ok: bool = text_len == 4;
            if text_size_ok { } else { frame_ok = false; }
            let to1: u8 = string_byte_at(&text_output, 1);
            let to1_ok: bool = to1 == 226;
            if to1_ok { } else { frame_ok = false; }
            let to2: u8 = string_byte_at(&text_output, 2);
            let to2_ok: bool = to2 == 130;
            if to2_ok { } else { frame_ok = false; }
            let to3: u8 = string_byte_at(&text_output, 3);
            let to3_ok: bool = to3 == 172;
            if to3_ok { } else { frame_ok = false; }
        } else {
            let text_size_ok: bool = text_len == 1;
            if text_size_ok { } else { frame_ok = false; }
        }
        if raw_ok {
            let raw_size_ok: bool = raw_len == 3;
            if raw_size_ok { } else { frame_ok = false; }
            let ro1: u8 = vec_at(&raw_output, 1);
            let ro1_ok: bool = ro1 == 255;
            if ro1_ok { } else { frame_ok = false; }
            let ro2: u8 = vec_at(&raw_output, 2);
            let ro2_ok: bool = ro2 == 0;
            if ro2_ok { } else { frame_ok = false; }
        } else {
            let raw_size_ok: bool = raw_len == 1;
            if raw_size_ok { } else { frame_ok = false; }
        }

        string_drop(text_input);
        string_drop(text_output);
        vec_drop(raw_input);
        vec_drop(raw_output);
        if frame_ok {
            if text_ok {
                if raw_ok { return 42; }
                return 22;
            }
            if raw_ok { return 21; }
            return 23;
        }
        return 99;
    }
    vec_drop(raw_input);
    vec_drop(raw_output);
    vec_drop(right_bytes);
    vec_drop(left_bytes);
    return 20;
}

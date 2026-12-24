// Empty append cases for both typed and raw owners. Initially both operands
// are empty; then an empty destination receives a nonempty source. An
// additional empty text source must not modify the receiving text.
#[verified]
fn main() -> u8 effects [Alloc]
    ensures { result == 42 || result == 20 || result == 21 ||
              result == 22 || result == 23 }
{
    let mut empty_bytes: Vec<u8> = vec_empty::<u8>();
    let mut seed_bytes: Vec<u8> = vec_empty::<u8>();
    let mut raw_output: Vec<u8> = vec_empty::<u8>();
    let mut raw_input: Vec<u8> = vec_empty::<u8>();

    let mut text_output: String = string_from_verified_utf8(empty_bytes);
    let seed_empty: String = string_from_verified_utf8(seed_bytes);
    let text_empty_ok: bool = string_try_append(&mut text_output, &seed_empty);
    let raw_empty_ok: bool = vec_try_extend(&mut raw_output, &raw_input);
    let tl: u64 = string_byte_len(&text_output);
    let rl: u64 = vec_len(&raw_output);
    let sl: u64 = string_byte_len(&seed_empty);
    let il: u64 = vec_len(&raw_input);
    let tl_ok: bool = tl == 0;
    let rl_ok: bool = rl == 0;
    let sl_ok: bool = sl == 0;
    let il_ok: bool = il == 0;
    let mut frame_ok: bool = true;
    if text_empty_ok { } else { frame_ok = false; }
    if raw_empty_ok { } else { frame_ok = false; }
    if tl_ok { } else { frame_ok = false; }
    if rl_ok { } else { frame_ok = false; }
    if sl_ok { } else { frame_ok = false; }
    if il_ok { } else { frame_ok = false; }

    let mut seed: Vec<u8> = string_into_bytes(seed_empty);
    let prepared_text: bool = vec_try_reserve(&mut seed, 1048576);
    let prepared_raw: bool = vec_try_reserve(&mut raw_input, 1);
    let mut ready: bool = true;
    if prepared_text { } else { ready = false; }
    if prepared_raw { } else { ready = false; }
    if ready {
        let _t: bool = vec_try_push(&mut seed, 65);
        let _r: bool = vec_try_push(&mut raw_input, 255);
        let text_input: String = string_from_verified_utf8(seed);
        let text_ok: bool = string_try_append(&mut text_output, &text_input);

        // A third physical owner temporarily has the empty text type. An
        // empty source must never need growth or change the destination.
        let empty_source: String = string_from_verified_utf8(raw_output);
        let empty_ok: bool = string_try_append(&mut text_output, &empty_source);
        let empty_len: u64 = string_byte_len(&empty_source);
        let source_size_ok: bool = empty_len == 0;
        if empty_ok { } else { frame_ok = false; }
        if source_size_ok { } else { frame_ok = false; }
        let mut output: Vec<u8> = string_into_bytes(empty_source);
        let raw_ok: bool = vec_try_extend(&mut output, &raw_input);
        let text_len: u64 = string_byte_len(&text_output);
        let raw_len: u64 = vec_len(&output);
        let t_seed_len: u64 = string_byte_len(&text_input);
        let r_seed_len: u64 = vec_len(&raw_input);
        let t_seed_len_ok: bool = t_seed_len == 1;
        let r_seed_len_ok: bool = r_seed_len == 1;
        let t_seed: u8 = string_byte_at(&text_input, 0);
        let r_seed: u8 = vec_at(&raw_input, 0);
        let t_seed_ok: bool = t_seed == 65;
        let r_seed_ok: bool = r_seed == 255;
        if t_seed_len_ok { } else { frame_ok = false; }
        if r_seed_len_ok { } else { frame_ok = false; }
        if t_seed_ok { } else { frame_ok = false; }
        if r_seed_ok { } else { frame_ok = false; }
        if text_ok {
            let size_ok: bool = text_len == 1;
            let value: u8 = string_byte_at(&text_output, 0);
            let value_ok: bool = value == 65;
            if size_ok { } else { frame_ok = false; }
            if value_ok { } else { frame_ok = false; }
        } else {
            let size_ok: bool = text_len == 0;
            if size_ok { } else { frame_ok = false; }
        }
        if raw_ok {
            let size_ok: bool = raw_len == 1;
            let value: u8 = vec_at(&output, 0);
            let value_ok: bool = value == 255;
            if size_ok { } else { frame_ok = false; }
            if value_ok { } else { frame_ok = false; }
        } else {
            let size_ok: bool = raw_len == 0;
            if size_ok { } else { frame_ok = false; }
        }
        string_drop(text_input);
        string_drop(text_output);
        vec_drop(raw_input);
        vec_drop(output);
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
    string_drop(text_output);
    vec_drop(seed);
    vec_drop(raw_input);
    vec_drop(raw_output);
    if frame_ok { return 20; }
    return 99;
}

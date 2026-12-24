// Staged typed-source fixture, not a proof or native admission.
// Expected application semantics: file-validator-profile.md and
// file-capability-language.md. No source-level File API claim.
#[verified]
fn main() -> u8 effects [Alloc, Io]
    // Ghost relation: exact primary classification, close
    // precedence, and all resources closed on every ordinary return.
    ensures { result == proof_file_validator_exit() }
    ensures { proof_file_all_resources_closed() }
{
    // Embedded relative path for a controlled native acceptance fixture.
    // The test runner creates input.txt inside a fresh working directory.
    // General user-selected argv paths need a separate startup interface.
    let mut path: Vec<u8> = vec_empty::<u8>();
    let path_reserved: bool = vec_try_reserve(&mut path, 9);
    if path_reserved { } else { vec_drop(path); return 5; }
    let p0: bool = vec_try_push(&mut path, 105);
    if p0 { } else { vec_drop(path); return 5; }
    let p1: bool = vec_try_push(&mut path, 110);
    if p1 { } else { vec_drop(path); return 5; }
    let p2: bool = vec_try_push(&mut path, 112);
    if p2 { } else { vec_drop(path); return 5; }
    let p3: bool = vec_try_push(&mut path, 117);
    if p3 { } else { vec_drop(path); return 5; }
    let p4: bool = vec_try_push(&mut path, 116);
    if p4 { } else { vec_drop(path); return 5; }
    let p5: bool = vec_try_push(&mut path, 46);
    if p5 { } else { vec_drop(path); return 5; }
    let p6: bool = vec_try_push(&mut path, 116);
    if p6 { } else { vec_drop(path); return 5; }
    let p7: bool = vec_try_push(&mut path, 120);
    if p7 { } else { vec_drop(path); return 5; }
    let p8: bool = vec_try_push(&mut path, 116);
    if p8 { } else { vec_drop(path); return 5; }

    let path_ok: bool = file_path_valid(&path);
    if path_ok { } else { vec_drop(path); return 6; }
    let opened: Result<File, u8> = file_open_readonly(&path);
    match opened {
        Result::<File, u8>::Ok(f) => {
            // Path is independently owned and not retained by the file.
            vec_drop(path);
            let mut reader: File = f;
            let mut main_bytes: Vec<u8> = vec_empty::<u8>();
            let main_reserved: bool = vec_try_reserve(&mut main_bytes, 4096);
            if main_reserved {
                let mut probe: Vec<u8> = vec_empty::<u8>();
                let probe_reserved: bool = vec_try_reserve(&mut probe, 1);
                let mut primary: u8 = 5;
                if probe_reserved {
                    primary = 2;
                    let mut complete: bool = false;
                    let mut total: u64 = 0;
                    let mut actual: u64 = 0;
                    // Exact typed ghost clauses still require the separate theorem.
                    while total < 4096
                        invariant { total <= 4096 }
                        invariant { total == proof_len(&main_bytes) }
                        invariant { proof_cap(&main_bytes) == 4096 }
                        invariant { proof_file_read_bytes(&reader) == total }
                        invariant { proof_file_read_attempts(&reader) <= total }
                        invariant { proof_file_matches_main_prefix(&reader, &main_bytes) }
                        invariant { proof_file_live_readonly(&reader) }
                        invariant { !proof_file_read_ended(&reader) }
                        invariant { proof_len(&probe) == 0 }
                        invariant { proof_cap(&probe) == 1 }
                        invariant { !complete }
                        invariant { primary == 2 }
                        decreases { 4096 - total }
                    {
                        let requested: u64 = 4096 - total;
                        let status: u8 = file_read_into(&mut reader, &mut main_bytes,
                                                        requested, &mut actual);
                        let got_data: bool = status == 0;
                        if got_data {
                            total = total + actual;
                        } else {
                            let main_eof: bool = status == 1;
                            if main_eof { complete = true; }
                            break;
                        }
                    }

                    let full: bool = total == 4096;
                    if full {
                        // Positive probe only. Its owner is disjoint from
                        // main, so oversize does not append to main.
                        let probe_status: u8 = file_read_into(&mut reader, &mut probe,
                                                              1, &mut actual);
                        let probe_data: bool = probe_status == 0;
                        if probe_data {
                            primary = 4;
                        } else {
                            let probe_eof: bool = probe_status == 1;
                            if probe_eof { complete = true; }
                        }
                    }
                    if complete {
                        let valid: bool = vec_utf8_valid(&main_bytes);
                        if valid { primary = 0; } else { primary = 1; }
                    }
                }
                let closed: bool = file_close(reader);
                vec_drop(probe);
                vec_drop(main_bytes);
                if closed { return primary; }
                return 7;
            }
            let denied_closed: bool = file_close(reader);
            vec_drop(main_bytes);
            if denied_closed { return 5; }
            return 7;
        },
        Result::<File, u8>::Err(code) => {
            vec_drop(path);
            return 3;
        }
    }
}

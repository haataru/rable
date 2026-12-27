// Explicit file-prefix profile: fixed relative input.txt, read-only, at most 16 bytes.
// The ordinary helper compares two Copy words only after completed acquisition and cleanup.
struct FilePrefix {
    lo: u64,
    hi: u64,
    used: u64,
}

#[verified]
fn acquire_prefix() -> Result<FilePrefix,u8> effects [Alloc, Io]
    ensures { proof_file_prefix_outcome(result) }
    ensures { proof_file_all_resources_closed() }
{
    let mut path: Vec<u8> = vec_empty::<u8>();
    let path_reserved: bool = vec_try_reserve(&mut path, 9);
    if path_reserved { } else {
        vec_drop(path); return Result::<FilePrefix,u8>::Err(5);
    }
    let p0: bool = vec_try_push(&mut path, 105);
    if p0 { } else { vec_drop(path); return Result::<FilePrefix,u8>::Err(5); }
    let p1: bool = vec_try_push(&mut path, 110);
    if p1 { } else { vec_drop(path); return Result::<FilePrefix,u8>::Err(5); }
    let p2: bool = vec_try_push(&mut path, 112);
    if p2 { } else { vec_drop(path); return Result::<FilePrefix,u8>::Err(5); }
    let p3: bool = vec_try_push(&mut path, 117);
    if p3 { } else { vec_drop(path); return Result::<FilePrefix,u8>::Err(5); }
    let p4: bool = vec_try_push(&mut path, 116);
    if p4 { } else { vec_drop(path); return Result::<FilePrefix,u8>::Err(5); }
    let p5: bool = vec_try_push(&mut path, 46);
    if p5 { } else { vec_drop(path); return Result::<FilePrefix,u8>::Err(5); }
    let p6: bool = vec_try_push(&mut path, 116);
    if p6 { } else { vec_drop(path); return Result::<FilePrefix,u8>::Err(5); }
    let p7: bool = vec_try_push(&mut path, 120);
    if p7 { } else { vec_drop(path); return Result::<FilePrefix,u8>::Err(5); }
    let p8: bool = vec_try_push(&mut path, 116);
    if p8 { } else { vec_drop(path); return Result::<FilePrefix,u8>::Err(5); }

    let path_ok: bool = file_path_valid(&path);
    if path_ok { } else { vec_drop(path); return Result::<FilePrefix,u8>::Err(6); }
    let opened: Result<File,u8> = file_open_readonly(&path);
    match opened {
        Result::<File,u8>::Ok(f) => {
            vec_drop(path);
            let mut reader: File = f;
            let mut main_bytes: Vec<u8> = vec_empty::<u8>();
            let main_reserved: bool = vec_try_reserve(&mut main_bytes, 16);
            if main_reserved {
                let mut probe: Vec<u8> = vec_empty::<u8>();
                let probe_reserved: bool = vec_try_reserve(&mut probe, 1);
                let mut primary: u8 = 5;
                let mut snapshot: FilePrefix = new FilePrefix {lo:0, hi:0, used:0};
                if probe_reserved {
                    primary = 2;
                    let mut complete: bool = false;
                    let mut total: u64 = 0;
                    let mut actual: u64 = 0;
                    while total < 16
                        invariant { total <= 16 }
                        invariant { total == proof_len(&main_bytes) }
                        invariant { proof_cap(&main_bytes) == 16 }
                        invariant { proof_file_read_bytes(&reader) == total }
                        invariant { proof_file_read_attempts(&reader) <= total }
                        invariant { proof_file_matches_main_prefix(&reader, &main_bytes) }
                        invariant { proof_file_live_readonly(&reader) }
                        invariant { !proof_file_read_ended(&reader) }
                        invariant { proof_len(&probe) == 0 }
                        invariant { proof_cap(&probe) == 1 }
                        invariant { !complete }
                        invariant { primary == 2 }
                        decreases { 16 - total }
                    {
                        let requested: u64 = 16 - total;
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

                    let full: bool = total == 16;
                    if full {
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
                        // Conceptual staged intrinsic: independent packed Copy
                        // prefix, exact initialized length, zero inactive bytes.
                        snapshot = file_prefix_snapshot(&main_bytes);
                        primary = 0;
                    }
                }
                let closed: bool = file_close(reader);
                vec_drop(probe);
                vec_drop(main_bytes);
                if closed {
                    let ready: bool = primary == 0;
                    if ready {
                        return Result::<FilePrefix,u8>::Ok(snapshot);
                    } else {
                        return Result::<FilePrefix,u8>::Err(primary);
                    }
                }
                return Result::<FilePrefix,u8>::Err(7);
            }
            let denied_closed: bool = file_close(reader);
            vec_drop(main_bytes);
            if denied_closed { return Result::<FilePrefix,u8>::Err(5); }
            return Result::<FilePrefix,u8>::Err(7);
        },
        Result::<File,u8>::Err(open_error) => {
            vec_drop(path);
            return Result::<FilePrefix,u8>::Err(3);
        },
    }
}

#[verified] #[total]
fn analyze(lo:u64, hi:u64, used:u64) -> u8
    requires { used <= 16 }
    ensures { result <= 3 }
{
    if used == 0 { return 0; }
    if lo == hi { return 1; }
    if lo < hi { return 2; }
    return 3;
}

#[verified]
fn main() -> u8 effects [Alloc, Io]
    ensures { proof_file_composite_outcome(result) }
    ensures { proof_file_all_resources_closed() }
{
    let acquired: Result<FilePrefix,u8> = acquire_prefix();
    match acquired {
        Result::<FilePrefix,u8>::Ok(prefix) => {
            return analyze(prefix.lo, prefix.hi, prefix.used);
        },
        Result::<FilePrefix,u8>::Err(code) => {
            return 128 + code;
        },
    }
}

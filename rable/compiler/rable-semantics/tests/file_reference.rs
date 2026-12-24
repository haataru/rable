use rable_semantics::{
    byte_vec::{OwnerKind, ReleaseOutcome, ReserveOutcome, Value, VecOp},
    file_reference::{
        CloseResponse, CloseStatus, Fault, FileFrame, FilePlace, FileRef, Inconclusive,
        MAX_LIVE_FILES, MAX_PATH_BYTES, OpenResponse, OpenResult, ReadResponse, ReadStatus, Stop,
    },
    memory_model::{Cell, Place},
};

const PATH: Place = Place(2);
const MAIN: Place = Place(9);
const PEER: Place = Place(14);
const F: FilePlace = FilePlace(4);
const G: FilePlace = FilePlace(8);

fn frame() -> FileFrame {
    FileFrame::new(&[PATH, MAIN, PEER], &[F, G]).unwrap()
}

fn buffer(frame: &mut FileFrame, place: Place, cap: u64, bytes: &[u8]) {
    frame.buffer_step(VecOp::Empty(place)).unwrap();
    assert_eq!(
        frame.buffer_step(VecOp::ReserveTo(place, cap, ReserveOutcome::Available)),
        Ok(Value::Bool(true))
    );
    for &byte in bytes {
        assert_eq!(
            frame.buffer_step(VecOp::Push(place, byte)),
            Ok(Value::Bool(true))
        );
    }
}

fn open(frame: &mut FileFrame, place: FilePlace) -> FileRef {
    let OpenResult::Opened(handle) = frame.open(place, PATH, OpenResponse::Opened).unwrap() else {
        panic!("expected successful open")
    };
    handle
}

#[test]
fn raw_initialized_path_only_is_observed_and_open_failures_frame_all_resources() {
    let mut m = frame();
    // Raw ABI accepts non-UTF8 pathname bytes. Uninitialized capacity slack
    // is not checked as part of the name.
    buffer(&mut m, PATH, 4096, &[b'a', 0xff, b'z']);
    buffer(&mut m, MAIN, 9, &[7]);
    let before = m.clone();
    assert_eq!(
        m.open(F, PATH, OpenResponse::Denied),
        Ok(OpenResult::Denied)
    );
    assert_eq!(m, before);
    assert_eq!(
        m.open(F, PATH, OpenResponse::Unknown),
        Err(Stop::Inconclusive(Inconclusive::OpenResponse))
    );
    assert_eq!(m, before);
    assert_eq!(
        m.open(F, PEER, OpenResponse::Opened),
        Err(Stop::Fault(Fault::InvalidBuffer))
    );
    assert_eq!(m, before);
    assert_eq!(
        m.open(FilePlace(99), PATH, OpenResponse::Opened),
        Err(Stop::Fault(Fault::UnknownPlace))
    );
    assert_eq!(m, before);
    let handle = open(&mut m, F);
    assert_eq!(m.observe_file(&handle).unwrap().path, &[b'a', 0xff, b'z']);
    assert_eq!(m.observe_file(&handle).unwrap().offset, Some(0));
    assert_eq!(m.observe_buffer(PATH), before.observe_buffer(PATH));
    assert_eq!(m.observe_buffer(MAIN), before.observe_buffer(MAIN));
    let before = m.clone();
    assert_eq!(
        m.open(F, PATH, OpenResponse::Opened),
        Err(Stop::Fault(Fault::Occupied))
    );
    assert_eq!(m, before);
    // File capability retains no loan of the path owner.
    m.buffer_step(VecOp::Drop(PATH, ReleaseOutcome::Released))
        .unwrap();
    assert_eq!(m.observe_file(&handle).unwrap().path, &[b'a', 0xff, b'z']);
    m.close(&handle, CloseResponse::Closed).unwrap();
    m.buffer_step(VecOp::Drop(MAIN, ReleaseOutcome::Released))
        .unwrap();
    m.finish().unwrap();
}

#[test]
fn empty_nul_and_overlong_path_are_determinate_failures_without_host_response() {
    for invalid in [
        vec![],
        vec![0],
        vec![b'a', 0, b'b'],
        vec![b'x'; MAX_PATH_BYTES + 1],
    ] {
        let mut m = frame();
        let cap = invalid.len() as u64;
        buffer(&mut m, PATH, cap, &invalid);
        let before = m.clone();
        assert_eq!(
            m.open(F, PATH, OpenResponse::Unknown),
            Ok(OpenResult::InvalidPath)
        );
        assert_eq!(m, before);
    }
    let mut m = frame();
    let path = vec![b'x'; MAX_PATH_BYTES];
    buffer(&mut m, PATH, MAX_PATH_BYTES as u64 + 1, &path);
    m.buffer_step(VecOp::IntoText(PATH)).unwrap();
    let handle = open(&mut m, F);
    assert_eq!(m.observe_file(&handle).unwrap().path, path);
    assert_eq!(m.buffer_kind(PATH), Some(OwnerKind::Text));
}

#[test]
fn independent_file_offsets_short_reads_error_unknown_and_exact_buffer_frames() {
    let mut m = frame();
    buffer(&mut m, PATH, 32, b"local-input");
    buffer(&mut m, MAIN, 8, &[10]);
    buffer(&mut m, PEER, 5, &[20, 21]);
    let first = open(&mut m, F);
    let second = open(&mut m, G);
    assert_ne!(first, second);
    let before = m.clone();
    let short = m
        .read_into(&first, MAIN, 7, ReadResponse::Data(&[11, 12]))
        .unwrap();
    assert_eq!(short.file, first);
    assert_eq!(short.destination, MAIN);
    assert_eq!(
        (short.requested, short.actual, short.status),
        (7, 2, ReadStatus::Data)
    );
    assert_eq!(short.bytes, &[11, 12]);
    let buffer = m.observe_buffer(MAIN).unwrap();
    assert_eq!(buffer.capacity, 8);
    assert_eq!(buffer.id, before.observe_buffer(MAIN).unwrap().id);
    assert_eq!(
        buffer.initialized,
        &[Cell::Byte(10), Cell::Byte(11), Cell::Byte(12)]
    );
    assert_eq!(m.observe_buffer(PATH), before.observe_buffer(PATH));
    assert_eq!(m.observe_buffer(PEER), before.observe_buffer(PEER));
    assert_eq!(m.observe_file(&second), before.observe_file(&second));
    assert_eq!(m.observe_file(&first).unwrap().offset, Some(2));

    let old_prefix = m.observe_buffer(MAIN).unwrap().initialized.to_vec();
    let eof = m.read_into(&first, MAIN, 5, ReadResponse::Eof).unwrap();
    assert_eq!((eof.actual, eof.status), (0, ReadStatus::Eof));
    assert_eq!(m.observe_file(&first).unwrap().offset, Some(2));
    assert_eq!(m.observe_buffer(MAIN).unwrap().initialized, old_prefix);
    let before = m.clone();
    let empty = m.read_into(&first, MAIN, 0, ReadResponse::Unknown).unwrap();
    assert_eq!(empty.status, ReadStatus::EmptyRequest);
    assert_eq!(m, before); // not EOF; does not consume any request
    let error = m.read_into(&first, MAIN, 5, ReadResponse::Error).unwrap();
    assert_eq!((error.actual, error.status), (0, ReadStatus::Error));
    assert_eq!(m.observe_buffer(MAIN), before.observe_buffer(MAIN));
    assert_eq!(m.observe_file(&first).unwrap().offset, None);
    assert_eq!(m.observe_file(&first).unwrap().positive_requests, 3);

    m.read_into(&second, PEER, 3, ReadResponse::Data(&[22]))
        .unwrap();
    assert_eq!(m.observe_file(&second).unwrap().offset, Some(1));
    // Nothing says EOF is permanent or that the file cannot externally change.
    m.read_into(&first, MAIN, 5, ReadResponse::Data(&[13]))
        .unwrap();
    assert_eq!(m.observe_file(&first).unwrap().offset, None);
    assert_eq!(m.observe_file(&first).unwrap().positive_requests, 4);
    assert_eq!(
        m.observe_buffer(MAIN).unwrap().initialized,
        &[
            Cell::Byte(10),
            Cell::Byte(11),
            Cell::Byte(12),
            Cell::Byte(13)
        ]
    );
    assert_eq!(
        m.observe_buffer(PEER).unwrap().initialized,
        &[Cell::Byte(20), Cell::Byte(21), Cell::Byte(22)]
    );
}

#[test]
fn malformed_response_or_wrong_owner_or_spare_never_mutates_any_state() {
    let mut m = frame();
    buffer(&mut m, PATH, 8, b"input");
    buffer(&mut m, MAIN, 3, &[1, 2]);
    buffer(&mut m, PEER, 4, b"a");
    m.buffer_step(VecOp::IntoText(PEER)).unwrap();
    let file = open(&mut m, F);
    for (place, requested, response, error) in [
        (
            MAIN,
            2,
            ReadResponse::Data(&[3]),
            Stop::Fault(Fault::InsufficientSpare),
        ),
        (
            MAIN,
            1,
            ReadResponse::Data(&[]),
            Stop::Fault(Fault::MalformedResponse),
        ),
        (
            MAIN,
            1,
            ReadResponse::Data(&[3, 4]),
            Stop::Fault(Fault::MalformedResponse),
        ),
        (
            MAIN,
            1,
            ReadResponse::Unknown,
            Stop::Inconclusive(Inconclusive::ReadResponse),
        ),
        (
            PEER,
            0,
            ReadResponse::Unknown,
            Stop::Fault(Fault::WrongBufferKind),
        ),
        (
            Place(99),
            0,
            ReadResponse::Unknown,
            Stop::Fault(Fault::InvalidBuffer),
        ),
    ] {
        let before = m.clone();
        assert_eq!(m.read_into(&file, place, requested, response), Err(error));
        assert_eq!(m, before);
    }
}

#[test]
fn ordinary_close_error_consumes_file_and_stale_or_foreign_handles_fail() {
    let mut m = frame();
    let mut peer = frame();
    for frame in [&mut m, &mut peer] {
        buffer(frame, PATH, 4, b"same");
        buffer(frame, MAIN, 4, &[]);
    }
    let old = open(&mut m, F);
    let peer_handle = open(&mut peer, F);
    assert_ne!(old, peer_handle);
    let before = m.clone();
    assert_eq!(
        m.close(&peer_handle, CloseResponse::Closed),
        Err(Stop::Fault(Fault::InvalidCapability))
    );
    assert_eq!(
        m.read_into(&peer_handle, MAIN, 1, ReadResponse::Eof),
        Err(Stop::Fault(Fault::InvalidCapability))
    );
    assert_eq!(
        m.close(&old, CloseResponse::Unknown),
        Err(Stop::Inconclusive(Inconclusive::CloseResponse))
    );
    assert_eq!(m, before);
    assert_eq!(m.finish(), Err(Stop::Fault(Fault::MissingClose)));
    assert_eq!(m.close(&old, CloseResponse::Error), Ok(CloseStatus::Error));
    assert_eq!(m.live_files(), 0);
    let replacement = open(&mut m, F);
    assert_ne!(old, replacement);
    let now = m.clone();
    assert_eq!(
        m.close(&old, CloseResponse::Closed),
        Err(Stop::Fault(Fault::InvalidCapability))
    );
    assert_eq!(
        m.read_into(&old, MAIN, 1, ReadResponse::Data(&[9])),
        Err(Stop::Fault(Fault::InvalidCapability))
    );
    assert_eq!(m, now);
    assert_eq!(
        m.close(&replacement, CloseResponse::Closed),
        Ok(CloseStatus::Closed)
    );
    assert!(matches!(m.finish(), Err(Stop::Buffer(_))));
    for place in [PATH, MAIN] {
        m.buffer_step(VecOp::Drop(place, ReleaseOutcome::Released))
            .unwrap();
    }
    m.finish().unwrap();
}

#[test]
fn slot_exhaustion_without_forging_outcomes_and_reuse_with_new_identity() {
    let places: Vec<_> = (0..=MAX_LIVE_FILES).map(|p| FilePlace(p as u32)).collect();
    let mut m = FileFrame::new(&[PATH], &places).unwrap();
    buffer(&mut m, PATH, 1, b"x");
    let handles: Vec<_> = places[..MAX_LIVE_FILES]
        .iter()
        .map(|&p| open(&mut m, p))
        .collect();
    assert_eq!(m.live_files(), MAX_LIVE_FILES);
    let before = m.clone();
    assert_eq!(
        m.open(places[MAX_LIVE_FILES], PATH, OpenResponse::Unknown),
        Ok(OpenResult::SlotExhausted)
    );
    assert_eq!(m, before);
    m.close(&handles[0], CloseResponse::Error).unwrap();
    let fresh = open(&mut m, places[MAX_LIVE_FILES]);
    assert!(handles.iter().all(|h| h != &fresh));
    assert_eq!(m.live_files(), MAX_LIVE_FILES);
    assert_eq!(
        m.close(&handles[0], CloseResponse::Closed),
        Err(Stop::Fault(Fault::InvalidCapability))
    );
    for handle in &handles[1..] {
        m.close(handle, CloseResponse::Closed).unwrap();
    }
    m.close(&fresh, CloseResponse::Closed).unwrap();
    m.buffer_step(VecOp::Drop(PATH, ReleaseOutcome::Released))
        .unwrap();
    m.finish().unwrap();
}

#[test]
fn all_small_transfer_pairs_match_independent_concatenation_and_count() {
    for request in 1..=4 {
        for first_count in 1..=request {
            for second_count in 0..=4 {
                let mut m = frame();
                buffer(&mut m, PATH, 2, b"x");
                buffer(&mut m, MAIN, 8, &[0]);
                let handle = open(&mut m, F);
                let a = vec![0x80; first_count];
                let b = vec![0x7f; second_count];
                let first = m
                    .read_into(&handle, MAIN, request as u64, ReadResponse::Data(&a))
                    .unwrap();
                assert_eq!(first.actual, first_count as u64);
                let response = if second_count == 0 {
                    ReadResponse::Eof
                } else {
                    ReadResponse::Data(&b)
                };
                let remaining = 7 - first_count;
                let before = m.clone();
                let second = m.read_into(&handle, MAIN, remaining as u64, response);
                if second_count > remaining {
                    assert_eq!(second, Err(Stop::Fault(Fault::MalformedResponse)));
                    assert_eq!(m, before);
                    continue;
                }
                assert_eq!(second.unwrap().actual, second_count as u64);
                let expected: Vec<_> = std::iter::once(0)
                    .chain(a)
                    .chain(b)
                    .map(Cell::Byte)
                    .collect();
                assert_eq!(m.observe_buffer(MAIN).unwrap().initialized, expected);
                assert_eq!(
                    m.observe_file(&handle).unwrap().offset,
                    Some((first_count + second_count) as u64)
                );
                assert_eq!(m.observe_file(&handle).unwrap().positive_requests, 2);
            }
        }
    }
}

#[test]
fn maximum_reserved_buffer_read_publishes_all_bytes_and_no_more() {
    use rable_semantics::byte_vec::CAPACITY_LIMIT;
    let mut m = frame();
    buffer(&mut m, PATH, 1, b"x");
    buffer(&mut m, MAIN, CAPACITY_LIMIT, &[]);
    let handle = open(&mut m, F);
    let data: Vec<u8> = (0..CAPACITY_LIMIT).map(|i| (i * 37) as u8).collect();
    let observation = m
        .read_into(&handle, MAIN, CAPACITY_LIMIT, ReadResponse::Data(&data))
        .unwrap();
    assert_eq!(observation.actual, CAPACITY_LIMIT);
    assert_eq!(observation.bytes, data);
    let main = m.observe_buffer(MAIN).unwrap();
    assert_eq!(main.capacity, CAPACITY_LIMIT);
    assert_eq!(main.initialized.len() as u64, CAPACITY_LIMIT);
    assert!(
        main.initialized
            .iter()
            .zip(data)
            .all(|(&cell, byte)| cell == Cell::Byte(byte))
    );
    let before = m.clone();
    assert_eq!(
        m.read_into(&handle, MAIN, 1, ReadResponse::Eof),
        Err(Stop::Fault(Fault::InsufficientSpare))
    );
    assert_eq!(m, before);
}

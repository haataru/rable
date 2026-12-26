//! Literal physically controllable native acceptance cases for the private
//! proved stream candidate. The runner must compare every supplied schedule
//! with the sealed source and decoded model before starting any process.
//! No fixture provides an executable, address, external descriptor, or state.
use rable_semantics::bounded_multi_line_reference::{ReadOutcome, WriteReply};

pub(super) struct NativeCase {
    pub(super) name: &'static str,
    pub(super) profile: &'static str,
    pub(super) data: Vec<u8>,
    pub(super) reads: Vec<ReadOutcome>,
    pub(super) writes: Vec<WriteReply>,
    pub(super) input_error: bool,
    pub(super) output_error: bool,
    pub(super) expected: Vec<u8>,
    pub(super) exit: u8,
    pub(super) consumed: usize,
}

// Internal private candidate stop codes, not application status values.
const EMPTY_EOF: u8 = 0;
const PARTIAL_EOF: u8 = 1;
const OVERFLOW: u8 = 2;
const READ_ERROR: u8 = 3;
const APPLICATION_STOP: u8 = 4;
const LINE_LIMIT: u8 = 5;
const WRITE_FAILURE: u8 = 6;

fn file_reads(data: &[u8]) -> Vec<ReadOutcome> {
    data.iter()
        .copied()
        .map(ReadOutcome::Byte)
        .chain([ReadOutcome::Eof])
        .collect()
}

fn regular(
    name: &'static str,
    profile: &'static str,
    data: &[u8],
    expected: &[u8],
    exit: u8,
    consumed: usize,
) -> NativeCase {
    NativeCase {
        name,
        profile,
        data: data.to_vec(),
        reads: file_reads(data),
        writes: vec![WriteReply::Progress(1); expected.len()],
        input_error: false,
        output_error: false,
        expected: expected.to_vec(),
        exit,
        consumed,
    }
}

fn initial_read_error(name: &'static str, profile: &'static str, expected: &[u8]) -> NativeCase {
    NativeCase {
        name,
        profile,
        data: vec![],
        reads: vec![ReadOutcome::Error],
        writes: vec![WriteReply::Progress(1); expected.len()],
        input_error: true,
        output_error: false,
        expected: expected.to_vec(),
        exit: READ_ERROR,
        consumed: 0,
    }
}

fn initial_write_error(
    name: &'static str,
    profile: &'static str,
    data: &[u8],
    consumed: usize,
) -> NativeCase {
    NativeCase {
        name,
        profile,
        data: data.to_vec(),
        reads: file_reads(data),
        writes: vec![WriteReply::Error],
        input_error: false,
        output_error: true,
        expected: vec![],
        exit: WRITE_FAILURE,
        consumed,
    }
}

pub(super) fn native_cases() -> Vec<NativeCase> {
    // Real benign bytes in a private regular file, including suffixes that
    // must remain unread. Zero progress, incomplete schedules and read or
    // write errors after an accepted prefix remain exclusively model cases.
    let mut cap_data = b"91              \n".repeat(32);
    cap_data.extend_from_slice(b"70\n");
    let mut cap_output = b"no new alarm\nopen above 0\n".to_vec();
    cap_output.extend_from_slice(&b"no new alarm\n".repeat(30));
    assert_eq!(cap_data.len(), 547);
    assert_eq!(cap_output.len(), 416);

    let full = [
        0, 1, 2, 3, 4, 5, 6, 7, 128, 129, 130, 131, 252, 253, 254, 255,
    ];
    let mut full_partial = b"\n".to_vec();
    full_partial.extend_from_slice(&full);
    full_partial.extend_from_slice(b"\nA");
    let mut full_output = full.to_vec();
    full_output.push(b'A');
    let mut overlong = full.to_vec();
    overlong.extend_from_slice(b"Xnext\n");
    let mut full_error = b"\n".to_vec();
    full_error.extend_from_slice(&full);
    full_error.extend_from_slice(b"\nnext\n");

    // Read-only stdout is deliberately unavailable, but the only report
    // has extent zero. The first supplied error remains unused.
    let mut zero_report = regular(
        "generic zero extent needs no writable stdout",
        "one",
        b"\n",
        b"",
        EMPTY_EOF,
        1,
    );
    zero_report.output_error = true;
    zero_report.writes = vec![WriteReply::Error];

    vec![
        regular(
            "cross-line opening and final empty EOF",
            "temperature",
            b"91\n92\n93\n70\n",
            b"no new alarm\nopen above 0\nno new alarm\nno new alarm\n",
            EMPTY_EOF,
            12,
        ),
        regular(
            "malformed resets the physical streak before partial EOF",
            "temperature",
            b"91\nbad\n92\n93",
            b"no new alarm\nmalformed\nno new alarm\nopen above 0\n",
            PARTIAL_EOF,
            12,
        ),
        regular(
            "empty EOF bypasses callback",
            "temperature",
            b"",
            b"",
            EMPTY_EOF,
            0,
        ),
        regular(
            "empty LF is a complete line",
            "temperature",
            b"\n",
            b"no new alarm\n",
            EMPTY_EOF,
            1,
        ),
        regular(
            "below then later opening index three",
            "temperature",
            b"19\n18\n80\n70 70 91 92",
            b"no new alarm\nopen below 0\nno new alarm\nopen above 3\n",
            PARTIAL_EOF,
            20,
        ),
        regular(
            "distinct malformed, range and count",
            "temperature",
            b"bad\n32768\n1 2 3 4 5\n",
            b"malformed\nout of range\ninvalid count\n",
            EMPTY_EOF,
            20,
        ),
        regular(
            "overlong line leaves same-line suffix untouched",
            "temperature",
            b"91\n92               \n93\n",
            b"no new alarm\nline too long\n",
            OVERFLOW,
            20,
        ),
        regular(
            "full 32-line cap leaves 33rd unread",
            "temperature",
            &cap_data,
            &cap_output,
            LINE_LIMIT,
            544,
        ),
        initial_read_error(
            "temperature initial read error diagnostic",
            "temperature",
            b"read error\n",
        ),
        initial_write_error(
            "temperature initial output error",
            "temperature",
            b"91\n92\n",
            3,
        ),
        regular(
            "generic source status255 is not the process stop",
            "one",
            b"X\nY\n",
            b"X",
            APPLICATION_STOP,
            2,
        ),
        zero_report,
        initial_read_error("generic initial read error with empty output", "one", b""),
        regular(
            "eight typed lanes, binary report and partial EOF",
            "eight",
            &full_partial,
            &full_output,
            PARTIAL_EOF,
            19,
        ),
        regular(
            "eight typed lanes, binary overflow leaves unread suffix",
            "eight",
            &overlong,
            &full,
            OVERFLOW,
            17,
        ),
        // Previous empty LF commits a zero-length report without writing.
        // The failed byte is still the first GLOBAL completed write reply.
        initial_write_error(
            "initial write error after committed empty report",
            "eight",
            &full_error,
            18,
        ),
    ]
}

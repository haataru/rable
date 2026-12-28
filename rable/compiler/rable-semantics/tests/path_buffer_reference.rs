use rable_semantics::path_file_report_reference::{
    Close, Completion, CreateNew, OutputCapacity, Read, ReadOpen, Rejected, Schedule, Write,
    observe, observe_with_capacity,
};
fn s(writes: &[Write]) -> Schedule<'_> {
    Schedule {
        input_path: b"src",
        output_path: b"dst",
        open: Some(ReadOpen::Opened),
        reads: &[Read::Eof],
        reader_close: Some(Close::Closed),
        create: Some(CreateNew::Created),
        writes,
        writer_close: Some(Close::Closed),
    }
}
#[test]
fn distinct_capacity_is_explicit_and_never_truncates() {
    for n in [0, 16, 17, 31, 32, 33] {
        let bytes: Vec<_> = (0..n as u8).collect();
        let reply = if n == 0 {
            Vec::new()
        } else {
            vec![Write::Progress(n)]
        };
        let low = observe(64, s(&reply), |_| Ok::<_, ()>((0, bytes.clone()))).unwrap();
        let high = observe_with_capacity(64, OutputCapacity::Buffer32, s(&reply), |_| {
            Ok::<_, ()>((0, bytes.clone()))
        })
        .unwrap();
        for (cap, r) in [(16, low), (32, high)] {
            if n > cap {
                assert_eq!(r.completion, Completion::InvalidOutputExtent(n));
                assert!(!r.created && r.proposed.is_none());
            } else {
                assert_eq!(r.completion, Completion::Returned(0));
                assert_eq!(r.delivered, bytes);
            }
        }
    }
    let replies = vec![Write::Progress(1); 33];
    assert_eq!(
        observe(64, s(&replies), |_| Ok::<_, ()>((0, vec![]))),
        Err(Rejected::WriteScheduleBound)
    );
    assert!(
        observe_with_capacity(64, OutputCapacity::Buffer32, s(&replies), |_| Ok::<_, ()>(
            (0, vec![])
        ))
        .is_ok()
    );
    let replies = vec![Write::Progress(1); 34];
    assert_eq!(
        observe_with_capacity(64, OutputCapacity::Buffer32, s(&replies), |_| Ok::<_, ()>(
            (0, vec![])
        )),
        Err(Rejected::WriteScheduleBound)
    );
}

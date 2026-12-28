use rable_semantics::path_file_report_reference::{
    Close, Completion, CreateNew, OutputCapacity, Owner, Read, ReadOpen, Rejected, Schedule, Stage,
    Transport, Write, observe_with_capacity,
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
fn chunked_output_every_fault_and_missing_position() {
    let bytes: Vec<_> = (0..312).map(|i| (i * 17 + 3) as u8).collect();
    let run = |schedule: Schedule<'_>| {
        observe_with_capacity(64, OutputCapacity::Image312, schedule, |_| {
            Ok::<_, ()>((0, bytes.clone()))
        })
        .unwrap()
    };
    for pos in 0..312 {
        let prefix = vec![Write::Progress(1); pos];
        for (fault, reason) in [
            (Write::Error, Transport::WriteError),
            (Write::ZeroProgress, Transport::WriteZeroProgress),
        ] {
            let mut writes = prefix.clone();
            writes.push(fault);
            for close in [Close::Closed, Close::Error] {
                let mut schedule = s(&writes);
                schedule.writer_close = Some(close);
                let r = run(schedule);
                assert_eq!(
                    r.completion,
                    Completion::Transport(if close == Close::Error {
                        Transport::WriterCloseError
                    } else {
                        reason
                    })
                );
                assert_eq!(r.delivered, bytes[..pos]);
                assert_eq!(
                    r.writes.last().unwrap().requested,
                    bytes[pos..(pos / 8 + 1) * 8]
                );
                assert_eq!(r.owner, Owner::None);
            }
        }
        let r = run(s(&prefix));
        assert_eq!(r.completion, Completion::Missing(Stage::Write));
        assert_eq!(r.owner, Owner::Writer);
        assert_eq!(r.delivered, bytes[..pos]);
    }
    let writes = vec![Write::Progress(8); 39];
    assert_eq!(run(s(&writes)).delivered, bytes);
    let r = run(s(&[Write::Progress(9)]));
    assert_eq!(
        r.completion,
        Completion::MalformedWrite {
            requested: 8,
            actual: 9
        }
    );
    assert_eq!(r.owner, Owner::Writer);
    let writes = vec![Write::Progress(1); 314];
    assert_eq!(
        observe_with_capacity(64, OutputCapacity::Image312, s(&writes), |_| Ok::<_, ()>((
            0,
            vec![]
        ))),
        Err(Rejected::WriteScheduleBound)
    );
    let r = observe_with_capacity(64, OutputCapacity::Image312, s(&[]), |_| {
        Ok::<_, ()>((0, vec![0; 313]))
    })
    .unwrap();
    assert_eq!(r.completion, Completion::InvalidOutputExtent(313));
    assert!(!r.created);
}

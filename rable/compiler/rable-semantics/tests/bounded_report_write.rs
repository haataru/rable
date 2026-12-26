use rable_semantics::bounded_report_write::{Completion, ReportTooLong, WriteReply, observe};

fn assert_trace(target: &[u8], schedule: &[WriteReply], completed: Completion, expected: usize) {
    let got = observe(target, schedule).unwrap();
    assert_eq!(got.completion, completed);
    assert_eq!(got.delivered, target[..expected]);
    assert!(got.events.len() <= target.len());
    let mut offset = 0;
    for (index, event) in got.events.iter().enumerate() {
        assert_eq!(event.offset, offset);
        assert_eq!(event.requested, &target[offset..]);
        assert_eq!(event.reply, schedule[index]);
        let accepted = match event.reply {
            WriteReply::Progress(n) => n,
            WriteReply::ZeroProgress | WriteReply::Error => 0,
        };
        assert_eq!(event.accepted, &target[offset..offset + accepted]);
        offset += accepted;
    }
    assert_eq!(offset, expected);
    assert_eq!(got.unused, &schedule[got.events.len()..]);
}

#[test]
fn every_positive_partition_and_exact_prefix_failure_for_all_report_lengths() {
    // Any positive partition of n bytes corresponds to a subset of its
    // n-1 interior boundaries. The expected accepted length is determined
    // by these boundaries rather than by re-evaluating the reference loop.
    let bytes = *b"0123456789abcde\n";
    for n in 1..=16 {
        let target = &bytes[..n];
        for cuts in 0..(1usize << (n - 1)) {
            let mut last = 0;
            let mut replies = Vec::new();
            for i in 1..=n {
                if i == n || cuts & (1 << (i - 1)) != 0 {
                    replies.push(WriteReply::Progress(i - last));
                    last = i;
                }
            }
            replies.push(WriteReply::Error); // completion ignores later reply
            assert_trace(target, &replies, Completion::Complete, n);
        }
        for offset in 0..n {
            let prefix = if offset == 0 {
                vec![]
            } else {
                vec![WriteReply::Progress(offset)]
            };
            assert_trace(target, &prefix, Completion::Incomplete, offset);
            for (reply, completed) in [
                (WriteReply::ZeroProgress, Completion::ZeroProgress),
                (WriteReply::Error, Completion::WriteError),
            ] {
                let mut schedule = prefix.clone();
                schedule.extend([reply, WriteReply::Progress(n - offset)]);
                assert_trace(target, &schedule, completed, offset);
            }
            for count in [0, n - offset + 1, usize::MAX] {
                let mut schedule = prefix.clone();
                schedule.push(WriteReply::Progress(count));
                let result = observe(target, &schedule).unwrap();
                assert_eq!(
                    result.completion,
                    Completion::Malformed {
                        requested: n - offset,
                        returned: count
                    }
                );
                assert_eq!(result.delivered, target[..offset]);
                assert_eq!(result.unused, &schedule[prefix.len()..]);
            }
        }
    }
}

#[test]
fn empty_or_oversize_and_every_literal_measurement_report() {
    assert_trace(b"", &[WriteReply::Error], Completion::Complete, 0);
    assert_eq!(observe(&[0; 17], &[]), Err(ReportTooLong));
    for target in [
        &b"clear\n"[..],
        b"below 0\n",
        b"above 0\n",
        b"below 1\n",
        b"above 1\n",
        b"below 2\n",
        b"above 2\n",
        b"malformed\n",
        b"out of range\n",
        b"invalid count\n",
        b"line too long\n",
        b"empty eof\n",
        b"read error\n",
        b"invalid status\n",
    ] {
        let replies = vec![WriteReply::Progress(1); target.len()];
        assert_trace(target, &replies, Completion::Complete, target.len());
        for offset in 0..target.len() {
            let mut fail = replies[..offset].to_vec();
            fail.push(WriteReply::Error);
            let result = observe(target, &fail).unwrap();
            assert_eq!(result.completion, Completion::WriteError);
            assert!(!result.delivered.contains(&b'\n'));
        }
    }
}

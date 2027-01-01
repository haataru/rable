//! Source-bound comparison at an unanswered syscall of the ORIGINAL single
//! line reporter. Missing input and an attempted but unanswered output have
//! different histories. Neither receives a synthetic return or process exit.
use super::super::{
    io_abi::LineAbi, line_callback_plan::Observation, line_exit_linked::incomplete_stdio_site,
};
use super::*;
use rable_semantics::{
    LineReportMissing, ReportHelperCallObservation, bounded_line_reference,
    model_missing_line_report_reply,
};

pub(super) fn model_reads(reads: &[ReadOutcome]) -> Vec<Stdin> {
    reads
        .iter()
        .map(|r| match r {
            ReadOutcome::Byte(n) => Stdin::Byte(*n),
            ReadOutcome::Eof => Stdin::Eof,
            ReadOutcome::Error => Stdin::Error,
        })
        .collect()
}

pub(super) fn check_calls(
    expected: &Observation<'_>,
    abi: &LineAbi<'_>,
    calls: &[ReportHelperCallObservation; 8],
) -> R<()> {
    if expected.calls.len() != calls.len() || abi.calls.len() != calls.len() {
        return Err(err("missing original report field calls"));
    }
    for (i, c) in calls.iter().enumerate() {
        let words = [c.lo, c.hi, c.used, c.kind, c.selector, c.inspect];
        let (want, value) = &expected.calls[i];
        if want.as_slice() != words || c.status != 0 || c.value != *value {
            return Err(err("actual report original field query/value differs"));
        }
        let site = &abi.calls[i];
        site.check_args(&words)?;
        if i % 2 == 0 {
            checked_query(site, c.status, c.value)?;
        } else {
            site.check_result(c.status, c.value)?;
        }
    }
    Ok(())
}

pub(super) fn observe(
    image: &[u8],
    plan: &Plan<'_>,
    abi: &LineAbi<'_>,
    reads: &[ReadOutcome],
    writes: &[ReportWriteReply],
) -> R<LineReportMissing> {
    // At most seventeen input and sixteen output replies can be consumed;
    // permit ignored suffixes, as in the original line schedule corpus.
    if reads.len() > 2049 || writes.len() > 32 {
        return Err(err("missing response fixture outside replay budget"));
    }
    let missing = model_missing_line_report_reply(image, FUEL, &model_reads(reads), writes)?;
    check(image, plan, abi, reads, writes, &missing)?;
    Ok(missing)
}

fn check(
    image: &[u8],
    plan: &Plan<'_>,
    abi: &LineAbi<'_>,
    reads: &[ReadOutcome],
    writes: &[ReportWriteReply],
    missing: &LineReportMissing,
) -> R<()> {
    match (bounded_line_reference::observe(reads), missing) {
        (Err(input), LineReportMissing::Read { ip, reads: actual }) => {
            if usize::from(input.attempts) != reads.len() || *actual != model_reads(reads) {
                return Err(err("incomplete report read prefix differs from source"));
            }
            incomplete_stdio_site(image, "rable_io_read_byte", *ip)
        }
        (
            Ok(input),
            LineReportMissing::Write {
                ip,
                reads: actual,
                helper_entry,
                calls,
                writes: completed,
                attempted,
            },
        ) => {
            let expected = plan.observe(reads)?;
            let responses = write_responses(writes);
            let observed = abstract_write::observe(&expected.target, &responses)
                .map_err(|_| err("incomplete original report extent differs"))?;
            if *helper_entry != crate::native_helper_symbol::helper_entry(image)?
                || expected.input != input
                || *actual != model_reads(&reads[..usize::from(input.attempts)])
                || observed.completion != Completion::Incomplete
                || !observed.unused.is_empty()
                || completed.len() != observed.events.len()
                || expected.target.get(completed.len()) != Some(attempted)
            {
                return Err(err(
                    "incomplete report attempted output or progress differs from source",
                ));
            }
            for (i, (a, e)) in completed.iter().zip(&observed.events).enumerate() {
                if e.offset != i
                    || e.reply != WriteReply::Progress(1)
                    || a.reply != ReportWriteReply::Success
                    || e.accepted != [a.byte]
                {
                    return Err(err(
                        "incomplete report delivered prefix differs from source",
                    ));
                }
            }
            check_calls(&expected, abi, calls)?;
            incomplete_stdio_site(image, "rable_io_write_byte", *ip)
        }
        _ => Err(err(
            "incomplete report read/write phase differs from source",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::super::{bind_combined, tests::proof};
    use super::*;
    use rable_semantics::ReportWriteReply::{Error, Success, ZeroProgress};

    #[test]
    fn original_line_report_binds_unanswered_read_write_and_rejects_replaced_evidence() {
        let p = proof();
        let caller = ReportCaller::build(&p).unwrap();
        let companion = Companion::build(&p).unwrap();
        let runtime = crate::io_link::compile_runtime().unwrap();
        let image = HeldImage::link(caller.object(), companion.object(), &runtime).unwrap();
        let elf = image.model_bytes();
        bind_runtime(elf, &runtime).unwrap();
        bind_combined(&p, &caller, &companion, elf).unwrap();
        let plan = prepare(Source::Report(&p)).unwrap();
        let abi = plan_line(LineProfile::Report(&p)).unwrap();
        let mut line = [0u8; 16];
        for (i, b) in line.iter_mut().enumerate() {
            *b = (i as u8).wrapping_mul(17);
        }
        let mut rows: Vec<_> = line.into_iter().map(ReadOutcome::Byte).collect();
        // Including 16 data bytes: this is not overflow until a 17th
        // reply exists. Arbitrary available writes are never consumed here.
        for len in 0..=16 {
            let got = observe(elf, &plan, &abi, &rows[..len], &[Error]).unwrap();
            let LineReportMissing::Read { reads, .. } = got else {
                panic!("read expected")
            };
            assert_eq!(reads, model_reads(&rows[..len]));
        }
        let mut read = observe(elf, &plan, &abi, &rows[..3], &[]).unwrap();
        if let LineReportMissing::Read { reads, .. } = &mut read {
            reads[0] = Stdin::Byte(99);
        }
        assert!(check(elf, &plan, &abi, &rows[..3], &[], &read).is_err());
        rows.extend([
            ReadOutcome::Byte(10),
            ReadOutcome::Byte(88),
            ReadOutcome::Error,
        ]);
        for offset in 0..16 {
            let replies = vec![Success; offset];
            let got = observe(elf, &plan, &abi, &rows, &replies).unwrap();
            let LineReportMissing::Write {
                reads,
                calls,
                writes,
                attempted,
                ..
            } = got
            else {
                panic!("write expected")
            };
            assert_eq!(reads, model_reads(&rows[..17]));
            assert_eq!(calls[5].value, 16);
            assert_eq!(
                writes.iter().map(|w| w.byte).collect::<Vec<_>>(),
                line[..offset]
            );
            assert_eq!(attempted, line[offset]);
        }
        let replies = [Success; 9];
        let good = observe(elf, &plan, &abi, &rows, &replies).unwrap();
        for change in 0..8 {
            let mut bad = good.clone();
            let LineReportMissing::Write {
                ip,
                reads,
                helper_entry,
                calls,
                writes,
                attempted,
            } = &mut bad
            else {
                panic!()
            };
            match change {
                0 => *ip ^= 1,
                1 => {
                    reads.pop();
                }
                2 => calls[1].value ^= 1,
                3 => writes[0].byte ^= 1,
                4 => writes[8].reply = ZeroProgress,
                5 => *attempted ^= 1,
                6 => {
                    writes.pop();
                }
                _ => *helper_entry ^= 1,
            }
            assert!(check(elf, &plan, &abi, &rows, &replies, &bad).is_err());
        }
        assert!(check(elf, &plan, &abi, &rows[..3], &[], &good).is_err());
        for terminal in [vec![Success; 16], vec![Success, ZeroProgress], vec![Error]] {
            assert!(observe(elf, &plan, &abi, &rows, &terminal).is_err());
        }
        assert!(model_missing_line_report_reply(elf, 1, &[], &[]).is_err());
        assert!(model_missing_line_report_reply(&elf[..16], FUEL, &[], &[]).is_err());
        image.check().unwrap();
    }
}

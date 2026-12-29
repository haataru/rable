//! Preserve the original corpus regression namespace.
#[cfg(test)]
mod tests {
    use crate::file_prefix_corpus::{
        MAX_COMPLETE, NEGATIVE_CASES, Reply, complete, for_scratch, k, negatives, physical,
    };
    use rable_logic::file_prefix_rule::{CloseOutcome, Reason};
    use rable_semantics::FileValidatorRead;
    #[test]
    fn bounded_corpus_has_every_symbolic_family_and_input_extent() {
        for n in 0..=16 {
            let rows = complete(n).unwrap();
            let mut observed = Vec::new();
            for c in &rows {
                let reads = c.reads();
                let p = c.policy(&reads);
                assert_eq!(p.max_bytes, n);
                assert!(p.reads.len() <= 17 && p.allocations.len() <= k(n));
                assert!(
                    p.reads
                        .iter()
                        .map(|r| if let FileValidatorRead::Data(data) = r {
                            data.len()
                        } else {
                            0
                        })
                        .sum::<usize>()
                        <= 17
                );
                if !observed.contains(&(c.reason, c.close)) {
                    observed.push((c.reason, c.close));
                }
            }
            assert_eq!(observed.len(), if n == 0 { 10 } else { 16 });
            for len in 0..=n {
                assert!(rows.iter().any(|c| {
                    matches!(c.reason, Reason::MainEof | Reason::ProbeEof)
                        && c.close == Some(CloseOutcome::Closed)
                        && c.reads
                            .iter()
                            .filter_map(|r| match r {
                                Reply::Data(data) => Some(data.len() as u64),
                                _ => None,
                            })
                            .sum::<u64>()
                            == len
                }));
            }
            let physical = physical(n).unwrap();
            assert!(physical.len() <= 6);
            let repeated: usize = physical
                .iter()
                .map(|p| for_scratch(n, p.as_deref()).unwrap().len())
                .sum();
            assert!(rows.len() + repeated <= MAX_COMPLETE);
            assert_eq!(negatives(n).unwrap().len(), NEGATIVE_CASES);
        }
        assert_eq!(complete(0).unwrap().len(), 28);
        assert_eq!(complete(16).unwrap().len(), 72);
        assert!(complete(17).is_err());
    }
}

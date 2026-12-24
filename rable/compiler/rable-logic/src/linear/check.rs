//! Independent multiplier checker. This module does not run search,
//! an SMT solver, or heuristic simplification.
//!
//! Every satisfying assignment of a branch satisfies each original row
//! a_i*x <= b_i. Multiplying by strictly positive integer weights and
//! adding preserves the inequalities. If the combined coefficient vector
//! is zero and the combined right side is strictly negative, such an
//! assignment cannot exist. Checking every DNF branch establishes UNSAT
//! conditional on exact normalization of the original formula.
use super::{Certificate, LResult, LinearError, MAX_BRANCHES, MAX_ROWS, MAX_VARIABLES, Row};
use std::collections::{BTreeMap, BTreeSet};

/// Count inspected rows, multiplier entries, coefficient entries and bytes
/// of identifier keys. The bounded variable map/set adds bounded logarithmic
/// lookup overhead per charged operation. The cap applies to the whole
/// certificate, not each branch separately.
const MAX_CHECK_WORK: usize = 8_000_000;

fn invalid(message: impl Into<String>) -> LinearError {
    LinearError::InvalidCertificate(message.into())
}

fn exhausted(message: impl Into<String>) -> LinearError {
    LinearError::ResourceLimit(message.into())
}

struct Work {
    remaining: usize,
}

impl Work {
    fn new() -> Self {
        Self {
            remaining: MAX_CHECK_WORK,
        }
    }

    fn charge(&mut self, amount: usize) -> LResult<()> {
        self.remaining = self
            .remaining
            .checked_sub(amount)
            .ok_or_else(|| exhausted("certificate checking work budget"))?;
        Ok(())
    }

    fn key(&mut self, name: &str) -> LResult<()> {
        self.charge(1)?;
        self.charge(name.len())
    }
}

/// Check the exact canonical rows, including unreferenced rows, rather than
/// trusting a malformed input merely because one useful row could establish
/// a contradiction. Variable spellings are borrowed, not copied per row.
fn validate_rows(branches: &[Vec<Row>], work: &mut Work) -> LResult<()> {
    if branches.len() > MAX_BRANCHES {
        return Err(exhausted("certificate branch limit"));
    }
    let mut variables = BTreeSet::new();
    for branch in branches {
        work.charge(1)?;
        if branch.len() > MAX_ROWS {
            return Err(exhausted("certificate rows per branch limit"));
        }
        for row in branch {
            work.charge(1)?;
            if row.coefficients.len() > MAX_VARIABLES {
                return Err(exhausted("certificate row variable limit"));
            }
            for (name, coefficient) in &row.coefficients {
                work.key(name)?;
                if *coefficient == 0 {
                    return Err(invalid("noncanonical zero row coefficient"));
                }
                let mut bytes = name.bytes();
                if !bytes
                    .next()
                    .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
                    || !bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
                {
                    return Err(invalid("noncanonical row variable name"));
                }
                variables.insert(name.as_str());
                if variables.len() > MAX_VARIABLES {
                    return Err(exhausted("certificate variable limit"));
                }
            }
        }
    }
    Ok(())
}

pub(crate) fn check(branches: &[Vec<Row>], certificate: &Certificate) -> LResult<()> {
    if certificate.branches.len() > MAX_BRANCHES || branches.len() > MAX_BRANCHES {
        return Err(exhausted("certificate branch limit"));
    }
    if certificate.branches.len() != branches.len() {
        return Err(invalid(
            "certificate must contain exactly one witness per branch",
        ));
    }

    let mut work = Work::new();
    validate_rows(branches, &mut work)?;
    // Zero branches represent Boolean false, requiring exactly zero
    // branch witnesses. A single empty branch represents true, not false.
    for (branch_index, (rows, witness)) in branches.iter().zip(&certificate.branches).enumerate() {
        work.charge(1)?;
        if witness.multipliers.is_empty() || witness.multipliers.len() > rows.len() {
            return Err(invalid(format!(
                "branch {branch_index}: expected a nonempty distinct row selection"
            )));
        }
        let mut previous = None;
        let mut coefficients: BTreeMap<&str, i128> = BTreeMap::new();
        let mut rhs = 0i128;

        for &(index, weight) in &witness.multipliers {
            work.charge(1)?;
            if previous.is_some_and(|old| index <= old) {
                return Err(invalid(format!(
                    "branch {branch_index}: row indices must be strictly increasing"
                )));
            }
            previous = Some(index);
            if weight <= 0 {
                return Err(invalid(format!(
                    "branch {branch_index}: multipliers must be strictly positive"
                )));
            }
            let row = rows.get(index).ok_or_else(|| {
                invalid(format!(
                    "branch {branch_index}: row index outside canonical branch"
                ))
            })?;

            let product = row
                .rhs
                .checked_mul(weight)
                .ok_or_else(|| exhausted("certificate RHS product overflow"))?;
            rhs = rhs
                .checked_add(product)
                .ok_or_else(|| exhausted("certificate RHS sum overflow"))?;

            for (name, coefficient) in &row.coefficients {
                work.key(name)?;
                let product = coefficient
                    .checked_mul(weight)
                    .ok_or_else(|| exhausted("certificate coefficient product overflow"))?;
                let sum = coefficients.entry(name.as_str()).or_insert(0);
                *sum = sum
                    .checked_add(product)
                    .ok_or_else(|| exhausted("certificate coefficient sum overflow"))?;
            }
        }

        for (name, sum) in coefficients {
            work.key(name)?;
            if sum != 0 {
                return Err(invalid(format!(
                    "branch {branch_index}: nonzero combined coefficient"
                )));
            }
        }
        if rhs >= 0 {
            return Err(invalid(format!(
                "branch {branch_index}: combined RHS is not strictly negative"
            )));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::linear::BranchCertificate;

    fn row(coefficients: &[(&str, i128)], rhs: i128) -> Row {
        Row {
            coefficients: coefficients
                .iter()
                .map(|(name, n)| ((*name).into(), *n))
                .collect(),
            rhs,
        }
    }

    fn certificate(branches: &[&[(usize, i128)]]) -> Certificate {
        Certificate {
            branches: branches
                .iter()
                .map(|m| BranchCertificate {
                    multipliers: m.to_vec(),
                })
                .collect(),
        }
    }

    fn invalid_proof(rows: &[Vec<Row>], cert: &Certificate) {
        assert!(
            matches!(check(rows, cert), Err(LinearError::InvalidCertificate(_))),
            "expected malformed proof rejection, got {:?}",
            check(rows, cert)
        );
    }

    fn limit(rows: &[Vec<Row>], cert: &Certificate) {
        assert!(
            matches!(check(rows, cert), Err(LinearError::ResourceLimit(_))),
            "expected resource refusal, got {:?}",
            check(rows, cert)
        );
    }

    #[test]
    fn exact_multiplier_contradictions_and_dnf_branch_identity() {
        // 2*x + y <= 5, -x <= -3, -y <= 0.
        let first = vec![
            row(&[("x", 2), ("y", 1)], 5),
            row(&[("x", -1)], -3),
            row(&[("y", -1)], 0),
        ];
        // A separate branch contradicts via one constant row.
        let second = vec![row(&[], 0), row(&[], -1)];
        let branches = vec![first, second];
        check(
            &branches,
            &certificate(&[&[(0, 1), (1, 2), (2, 1)], &[(1, 1)]]),
        )
        .unwrap();
        invalid_proof(
            &branches,
            &certificate(&[&[(1, 1)], &[(0, 1), (1, 2), (2, 1)]]),
        );
        invalid_proof(&branches, &certificate(&[&[(0, 1), (1, 2), (2, 1)]]));
        invalid_proof(
            &branches,
            &certificate(&[&[(0, 1), (1, 2), (2, 1)], &[(1, 1)], &[]]),
        );
    }

    #[test]
    fn false_and_true_empty_forms_remain_distinct() {
        check(&[], &certificate(&[])).unwrap();
        invalid_proof(&[], &certificate(&[&[]]));
        invalid_proof(&[vec![]], &certificate(&[]));
        invalid_proof(&[vec![]], &certificate(&[&[]]));
        invalid_proof(&[vec![]], &certificate(&[&[(0, 1)]]));
        check(&[vec![row(&[], -1)]], &certificate(&[&[(0, 1)]])).unwrap();
        invalid_proof(&[vec![row(&[], 0)]], &certificate(&[&[(0, 1)]]));
        invalid_proof(&[vec![row(&[], 1)]], &certificate(&[&[(0, 1)]]));
    }

    #[test]
    fn tampered_indices_weights_and_noncontradictions_do_not_check() {
        let rows = vec![vec![
            row(&[("x", 1)], 0),
            row(&[("x", -1)], -1),
            row(&[("y", 1)], 5),
        ]];
        check(&rows, &certificate(&[&[(0, 1), (1, 1)]])).unwrap();
        for bad in [
            vec![],
            vec![(0, 1)],
            vec![(0, 2), (1, 1)],
            vec![(0, 1), (1, 1), (2, 1)],
            vec![(1, 1), (0, 1)],
            vec![(0, 1), (0, 1)],
            vec![(0, 1), (1, 0)],
            vec![(0, 1), (1, -1)],
            vec![(0, 1), (usize::MAX, 1)],
            vec![(0, 1), (3, 1)],
        ] {
            invalid_proof(&rows, &certificate(&[&bad]));
        }
        invalid_proof(
            &[vec![row(&[("x", 1)], 0), row(&[("x", -1)], 0)]],
            &certificate(&[&[(0, 1), (1, 1)]]),
        );
    }

    #[test]
    fn products_and_sums_must_be_exact_checked_arithmetic() {
        let max = i128::MAX;
        let min = i128::MIN;
        // A representable product/sum at the exact boundary is fine.
        check(
            &[vec![row(&[("x", max)], 0), row(&[("x", -max)], -1)]],
            &certificate(&[&[(0, 1), (1, 1)]]),
        )
        .unwrap();
        check(&[vec![row(&[], min)]], &certificate(&[&[(0, 1)]])).unwrap();
        for (rows, weights) in [
            (vec![row(&[], min)], vec![(0, 2)]),
            (vec![row(&[], max), row(&[], 1)], vec![(0, 1), (1, 1)]),
            (vec![row(&[], min), row(&[], -1)], vec![(0, 1), (1, 1)]),
            (
                vec![row(&[("x", max)], 0), row(&[("x", -max)], -1)],
                vec![(0, 2), (1, 2)],
            ),
            (
                vec![
                    row(&[("x", max)], 0),
                    row(&[("x", 1)], 0),
                    row(&[("x", min)], -1),
                ],
                vec![(0, 1), (1, 1), (2, 1)],
            ),
            (
                vec![row(&[("x", min)], 0), row(&[("x", -1)], 0)],
                vec![(0, 1), (1, 1)],
            ),
        ] {
            limit(&[rows], &certificate(&[&weights]));
        }
    }

    #[test]
    fn all_rows_are_canonical_even_if_not_selected() {
        for malformed in [
            row(&[("x", 0)], 0),
            row(&[("", 1)], 0),
            row(&[("1x", 1)], 0),
            row(&[("bad-name", 1)], 0),
            row(&[("é", 1)], 0),
        ] {
            invalid_proof(&[vec![row(&[], -1), malformed]], &certificate(&[&[(0, 1)]]));
        }
    }

    #[test]
    fn count_limits_are_checked_before_witness_replay() {
        let too_many_branches = vec![vec![row(&[], -1)]; MAX_BRANCHES + 1];
        limit(&too_many_branches, &certificate(&[]));
        let too_many_rows = vec![row(&[], -1); MAX_ROWS + 1];
        limit(&[too_many_rows], &certificate(&[&[(0, 1)]]));
        let coefficients = (0..=MAX_VARIABLES).map(|i| (format!("x{i}"), 1)).collect();
        limit(
            &[vec![
                row(&[], -1),
                Row {
                    coefficients,
                    rhs: 0,
                },
            ]],
            &certificate(&[&[(0, 1)]]),
        );
        let mut many_distinct = vec![row(&[], -1)];
        many_distinct.extend((0..=MAX_VARIABLES).map(|i| Row {
            coefficients: BTreeMap::from([(format!("x{i}"), 1)]),
            rhs: 0,
        }));
        limit(&[many_distinct], &certificate(&[&[(0, 1)]]));
        let mut work = Work { remaining: 2 };
        work.key("x").unwrap();
        assert!(matches!(work.charge(1), Err(LinearError::ResourceLimit(_))));
    }
}

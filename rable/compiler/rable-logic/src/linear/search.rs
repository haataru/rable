//! Bounded deterministic Fourier-Motzkin search, with exact positive
//! provenance. A candidate has no authority until replayed by the independent
//! certificate checker. The search is deliberately incomplete over integers.
use super::{
    BranchCertificate, Certificate, LResult, LinearError, MAX_BRANCHES, MAX_ROWS, MAX_VARIABLES,
    Row,
};
use std::collections::{BTreeMap, BTreeSet};

/// Charge scanning, variable selection, row arithmetic, and weight arithmetic
/// to one work budget across *all* branches. A cap failure is inconclusive.
const MAX_WORK: usize = 4_000_000;
type Weights = BTreeMap<usize, i128>;

fn limit(message: &str) -> LinearError {
    LinearError::ResourceLimit(message.to_owned())
}
struct Work(usize);
impl Work {
    fn charge(&mut self, n: usize) -> LResult<()> {
        self.0 = self
            .0
            .checked_sub(n)
            .ok_or_else(|| limit("Fourier-Motzkin work budget"))?;
        Ok(())
    }
}

fn charge_keys(map: &BTreeMap<String, i128>, work: &mut Work) -> LResult<()> {
    work.charge(map.len())?;
    for name in map.keys() {
        work.charge(name.len())?;
    }
    Ok(())
}
fn overflow() -> LinearError {
    limit("i128 linear elimination arithmetic overflow")
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    // Inputs are checked strictly positive magnitudes, so remainder is safe.
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Add a positive multiple of a row's coefficient map to the accumulator.
/// Canonicalize every exact zero immediately so canceled variables disappear.
fn add_scaled<K: Ord + Clone>(
    dest: &mut BTreeMap<K, i128>,
    src: &BTreeMap<K, i128>,
    scale: i128,
    work: &mut Work,
) -> LResult<()> {
    debug_assert!(scale > 0);
    work.charge(src.len())?;
    for (k, v) in src {
        let term = v.checked_mul(scale).ok_or_else(overflow)?;
        let sum = dest
            .get(k)
            .copied()
            .unwrap_or(0)
            .checked_add(term)
            .ok_or_else(overflow)?;
        if sum == 0 {
            dest.remove(k);
        } else {
            dest.insert(k.clone(), sum);
        }
    }
    Ok(())
}

#[derive(Clone, Debug)]
struct Derived {
    row: Row,
    weights: Weights,
}

impl Derived {
    fn original(row: &Row, index: usize) -> Self {
        let mut row = row.clone();
        row.coefficients.retain(|_, c| *c != 0);
        Self {
            row,
            weights: BTreeMap::from([(index, 1)]),
        }
    }
    fn combine(positive: &Self, negative: &Self, variable: &str, work: &mut Work) -> LResult<Self> {
        work.charge(1)?;
        let p = *positive
            .row
            .coefficients
            .get(variable)
            .ok_or_else(|| limit("missing positive elimination coefficient"))?;
        let n = negative
            .row
            .coefficients
            .get(variable)
            .copied()
            .ok_or_else(|| limit("missing negative elimination coefficient"))?
            .checked_neg()
            .ok_or_else(overflow)?;
        if p <= 0 || n <= 0 {
            return Err(limit("invalid elimination sign"));
        }
        // Minimal positive integer scales; avoid inflating provenance when
        // coefficients share a common factor. Cancellation is exact.
        let divisor = gcd(p, n);
        let (ps, ns) = (n / divisor, p / divisor);
        charge_keys(&positive.row.coefficients, work)?;
        charge_keys(&negative.row.coefficients, work)?;
        let mut coefficients = BTreeMap::new();
        add_scaled(&mut coefficients, &positive.row.coefficients, ps, work)?;
        add_scaled(&mut coefficients, &negative.row.coefficients, ns, work)?;
        let rhs = positive
            .row
            .rhs
            .checked_mul(ps)
            .and_then(|a| {
                negative
                    .row
                    .rhs
                    .checked_mul(ns)
                    .and_then(|b| a.checked_add(b))
            })
            .ok_or_else(overflow)?;
        let mut weights = BTreeMap::new();
        add_scaled(&mut weights, &positive.weights, ps, work)?;
        add_scaled(&mut weights, &negative.weights, ns, work)?;
        if coefficients.contains_key(variable) {
            return Err(limit("noncanonical elimination result"));
        }
        if weights.is_empty() || weights.len() > MAX_ROWS || weights.values().any(|w| *w <= 0) {
            return Err(limit("invalid elimination multiplier"));
        }
        Ok(Self {
            row: Row { coefficients, rhs },
            weights,
        })
    }
    fn contradiction(&self) -> Option<BranchCertificate> {
        (self.row.coefficients.is_empty() && self.row.rhs < 0).then(|| BranchCertificate {
            multipliers: self.weights.iter().map(|(i, w)| (*i, *w)).collect(),
        })
    }
}

/// Keep each distinct canonical inequality once. With the same coefficient
/// map, a smaller rhs is always stronger; retaining its own provenance
/// discards weaker duplicates without inventing a linear combination.
type RowSet = BTreeMap<BTreeMap<String, i128>, Derived>;
fn insert(set: &mut RowSet, row: Derived, work: &mut Work) -> LResult<Option<BranchCertificate>> {
    work.charge(1)?;
    charge_keys(&row.row.coefficients, work)?;
    if let Some(cert) = row.contradiction() {
        return Ok(Some(cert));
    }
    if row.row.coefficients.is_empty() {
        return Ok(None);
    } // nonnegative constant tautology
    match set.get(&row.row.coefficients) {
        Some(old) if old.row.rhs <= row.row.rhs => {}
        Some(_) => {
            set.insert(row.row.coefficients.clone(), row);
        }
        None => {
            if set.len() >= MAX_ROWS {
                return Err(limit("Fourier-Motzkin intermediate row limit"));
            }
            set.insert(row.row.coefficients.clone(), row);
        }
    }
    Ok(None)
}

/// Select a variable with the lowest number of opposite-sign row pairs to
/// limit combinatorial growth. BTreeMap iteration makes ties deterministic.
fn choose_variable(rows: &RowSet, work: &mut Work) -> LResult<Option<String>> {
    let mut signs = BTreeMap::<&str, (usize, usize)>::new();
    for row in rows.values() {
        work.charge(1)?;
        charge_keys(&row.row.coefficients, work)?;
        for (v, c) in &row.row.coefficients {
            let counts = signs.entry(v).or_default();
            if *c > 0 {
                counts.0 += 1;
            } else if *c < 0 {
                counts.1 += 1;
            }
        }
    }
    Ok(signs
        .into_iter()
        .min_by_key(|(_, (p, n))| p * n)
        .map(|(v, _)| v.to_owned()))
}

fn validate(branches: &[Vec<Row>], work: &mut Work) -> LResult<()> {
    if branches.len() > MAX_BRANCHES {
        return Err(limit("certificate branch limit"));
    }
    for rows in branches {
        if rows.len() > MAX_ROWS {
            return Err(limit("certificate input row limit"));
        }
        work.charge(1 + rows.len())?;
        let mut variables = BTreeSet::new();
        for row in rows {
            if row.coefficients.len() > MAX_VARIABLES {
                return Err(limit("row variable limit"));
            }
            charge_keys(&row.coefficients, work)?;
            if row.coefficients.values().any(|c| *c == 0) {
                return Err(LinearError::Unsupported(
                    "input row is not canonical (zero coefficient)".into(),
                ));
            }
            variables.extend(row.coefficients.keys());
            if variables.len() > MAX_VARIABLES {
                return Err(limit("branch variable limit"));
            }
        }
    }
    Ok(())
}

fn branch(rows: &[Row], work: &mut Work) -> LResult<BranchCertificate> {
    let mut active = RowSet::new();
    for (index, row) in rows.iter().enumerate() {
        charge_keys(&row.coefficients, work)?;
        if let Some(cert) = insert(&mut active, Derived::original(row, index), work)? {
            return Ok(cert);
        }
    }
    // A one-sided inequality imposes no obstruction over the eliminated
    // unbounded variable. For mixed signs, pairing gives constraints on the
    // remaining variables. Fourier-Motzkin is sound but not integer complete.
    while let Some(var) = choose_variable(&active, work)? {
        let mut positive = vec![];
        let mut negative = vec![];
        let mut next = RowSet::new();
        for row in active.into_values() {
            work.charge(1)?;
            match row
                .row
                .coefficients
                .get(&var)
                .copied()
                .unwrap_or(0)
                .signum()
            {
                1 => positive.push(row),
                -1 => negative.push(row),
                _ => {
                    if let Some(cert) = insert(&mut next, row, work)? {
                        return Ok(cert);
                    }
                }
            }
        }
        for p in &positive {
            for n in &negative {
                let row = Derived::combine(p, n, &var, work)?;
                if let Some(cert) = insert(&mut next, row, work)? {
                    return Ok(cert);
                }
            }
        }
        active = next;
    }
    Err(LinearError::NotCertified(
        "Fourier-Motzkin did not derive a contradiction".into(),
    ))
}

pub(crate) fn generate(branches: &[Vec<Row>]) -> LResult<Certificate> {
    let mut work = Work(MAX_WORK);
    validate(branches, &mut work)?;
    let mut certificates = Vec::with_capacity(branches.len());
    for rows in branches {
        certificates.push(branch(rows, &mut work)?);
    }
    Ok(Certificate {
        branches: certificates,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn row(coeff: &[(&str, i128)], rhs: i128) -> Row {
        Row {
            coefficients: coeff.iter().map(|(v, c)| (v.to_string(), *c)).collect(),
            rhs,
        }
    }
    // Check generated certificates against the independently implemented
    // replay checker (not the arithmetic used by search).
    fn certified(rows: &[Vec<Row>]) -> Certificate {
        let c = generate(rows).unwrap();
        super::super::check::check(rows, &c).unwrap();
        c
    }
    #[test]
    fn zero_branches_and_constant_contradiction() {
        assert_eq!(certified(&[]).branches.len(), 0);
        let c = certified(&[vec![row(&[], -1)]]);
        assert_eq!(c.branches[0].multipliers, vec![(0, 1)]);
    }
    #[test]
    fn simple_and_scaled_conflicts_have_positive_sorted_weights() {
        let rows = vec![row(&[("x", 2)], 3), row(&[("x", -4)], -7)];
        let c = certified(&[rows]);
        assert_eq!(c.branches[0].multipliers, vec![(0, 2), (1, 1)]);
    }
    #[test]
    fn multi_step_conflict_and_multiple_branches() {
        // x <= y, y <= z, z < x.
        let a = vec![
            row(&[("x", 1), ("y", -1)], 0),
            row(&[("y", 1), ("z", -1)], 0),
            row(&[("z", 1), ("x", -1)], -1),
        ];
        let b = vec![row(&[("a", 1)], 3), row(&[("a", -1)], -4)];
        let cert = certified(&[a.clone(), b.clone()]);
        assert_eq!(cert.branches[0].multipliers, vec![(0, 1), (1, 1), (2, 1)]);
        assert_eq!(cert, certified(&[a, b]));
    }
    #[test]
    fn dedup_keeps_the_stricter_row_with_its_actual_provenance() {
        let rows = vec![
            row(&[("x", 1)], 5),
            row(&[("x", 1)], 2),
            row(&[("x", -1)], -3),
        ];
        let c = certified(&[rows]);
        assert_eq!(c.branches[0].multipliers, vec![(1, 1), (2, 1)]);
    }
    #[test]
    fn satisfiable_and_integer_only_conflict_not_certified() {
        let sat = vec![row(&[("x", 1)], 3), row(&[("x", -1)], -2)];
        let integer_only = vec![row(&[("x", 2)], 1), row(&[("x", -2)], -1)]; // x=1/2
        for rows in [vec![], sat, integer_only] {
            assert!(matches!(
                generate(&[rows]),
                Err(LinearError::NotCertified(_))
            ));
        }
    }
    #[test]
    fn any_satisfiable_branch_prevents_certificate() {
        assert!(matches!(
            generate(&[vec![row(&[], -1)], vec![row(&[("x", 1)], 0)]]),
            Err(LinearError::NotCertified(_))
        ));
    }
    #[test]
    fn signed_magnitude_and_arithmetic_overflow_are_inconclusive() {
        let rows = vec![row(&[("x", 1)], 0), row(&[("x", i128::MIN)], -1)];
        assert!(matches!(
            generate(&[rows]),
            Err(LinearError::ResourceLimit(_))
        ));
        let rows = vec![row(&[("x", 1)], i128::MAX), row(&[("x", -2)], i128::MAX)];
        assert!(matches!(
            generate(&[rows]),
            Err(LinearError::ResourceLimit(_))
        ));
    }
    #[test]
    fn resource_caps_checked_before_search() {
        assert!(matches!(
            generate(&vec![vec![]; MAX_BRANCHES + 1]),
            Err(LinearError::ResourceLimit(_))
        ));
        assert!(matches!(
            generate(&[vec![row(&[], -1); MAX_ROWS + 1]]),
            Err(LinearError::ResourceLimit(_))
        ));
        let too_many = (0..=MAX_VARIABLES).map(|i| (format!("v{i}"), 1)).collect();
        assert!(matches!(
            generate(&[vec![Row {
                coefficients: too_many,
                rhs: 0
            }]]),
            Err(LinearError::ResourceLimit(_))
        ));
        let mut budget = Work(0);
        assert!(matches!(
            branch(&[row(&[], -1)], &mut budget),
            Err(LinearError::ResourceLimit(_))
        ));
    }
    #[test]
    fn malformed_noncanonical_input_does_not_get_a_certificate() {
        assert!(matches!(
            generate(&[vec![row(&[("x", 0)], -1)]]),
            Err(LinearError::Unsupported(_))
        ));
    }
    #[test]
    fn cancellation_canonicalizes_zero_coefficients_in_derived_rows() {
        let a = Derived::original(&row(&[("x", 3), ("y", 1)], 3), 0);
        let b = Derived::original(&row(&[("x", -3), ("y", -1)], -4), 1);
        let c = Derived::combine(&a, &b, "x", &mut Work(MAX_WORK)).unwrap();
        assert!(c.row.coefficients.is_empty());
        assert_eq!(c.contradiction().unwrap().multipliers, vec![(0, 1), (1, 1)]);
    }
}

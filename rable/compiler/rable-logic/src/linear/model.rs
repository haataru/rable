//! Independent SAT witness checker. No search and no solver process.
//! The complete base SMT script is structurally parsed and normalized;
//! a witness is accepted only when every inequality in a DNF branch
//! holds under a complete, exactly typed assignment.
use super::{LResult, LinearError, Row, Script, Sort, normalize, parse};
use std::collections::BTreeMap;

// Includes variable name bytes, input value bytes, branch/row/term
// visits. BTreeMap overhead is bounded by the parser's 512 variables.
// The shared parser and normalizer have their own distinct work caps.
const MAX_MODEL_WORK: usize = 8_000_000;
const MAX_INT_BYTES: usize = 40; // '-' + 39 decimal digits for i128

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
            remaining: MAX_MODEL_WORK,
        }
    }

    fn charge(&mut self, amount: usize) -> LResult<()> {
        self.remaining = self
            .remaining
            .checked_sub(amount)
            .ok_or_else(|| exhausted("SAT model checking work budget"))?;
        Ok(())
    }

    fn key(&mut self, name: &str) -> LResult<()> {
        self.charge(1)?;
        self.charge(name.len())
    }
}

/// Witness transport uses canonical signed decimal, not an SMT term
/// (e.g. "-17", never "(- 17)", "-0", "+17" or padded numerals).
fn typed_value(sort: Sort, text: &str) -> LResult<i128> {
    match sort {
        Sort::Bool => match text {
            "false" => Ok(0),
            "true" => Ok(1),
            _ => Err(invalid("Boolean witness must be exactly true or false")),
        },
        Sort::Int => {
            if text.len() > MAX_INT_BYTES {
                return Err(exhausted("integer witness exceeds i128 decimal length"));
            }
            let magnitude = text.strip_prefix('-').unwrap_or(text);
            if magnitude.is_empty()
                || !magnitude.bytes().all(|b| b.is_ascii_digit())
                || (magnitude.starts_with('0') && magnitude.len() > 1)
                || text == "-0"
            {
                return Err(invalid("integer witness must be canonical signed decimal"));
            }
            text.parse::<i128>()
                .map_err(|_| exhausted("integer witness outside signed i128 range"))
        }
    }
}

fn environment<'a>(
    script: &Script,
    values: &'a [(String, String)],
    work: &mut Work,
) -> LResult<BTreeMap<&'a str, i128>> {
    if values.len() != script.variables.len() {
        return Err(invalid(
            "SAT model must contain exactly one value for each declaration",
        ));
    }
    let mut env = BTreeMap::new();
    for (name, value) in values {
        work.key(name)?;
        work.charge(value.len())?;
        let sort = script
            .variables
            .get(name.as_str())
            .ok_or_else(|| invalid("SAT model contains undeclared variable"))?;
        let n = typed_value(*sort, value)?;
        if env.insert(name.as_str(), n).is_some() {
            return Err(invalid("duplicate SAT model variable"));
        }
    }
    // Length equality plus uniqueness and declaration membership implies
    // completeness, including declarations unused in any assertion.
    Ok(env)
}

/// Evaluate one normalized branch. The caller treats an arithmetic
/// overflow as an inconclusive branch, not false or true. Work-budget
/// exhaustion propagates even when another branch might be cheap.
fn branch_holds(
    rows: &[Row],
    env: &BTreeMap<&str, i128>,
    work: &mut Work,
) -> LResult<Option<bool>> {
    work.charge(1)?;
    let mut uncertain = false;
    for row in rows {
        work.charge(1)?;
        let mut sum = Some(0i128);
        for (name, coefficient) in &row.coefficients {
            work.key(name)?;
            let n = *env
                .get(name.as_str())
                .ok_or_else(|| invalid("normalized row refers to undeclared model variable"))?;
            // No wrapping or saturating arithmetic. A later cancelling
            // coefficient cannot rescue an unrepresentable intermediate.
            sum = sum.and_then(|s| coefficient.checked_mul(n).and_then(|p| s.checked_add(p)));
        }
        match sum {
            Some(s) if s > row.rhs => return Ok(Some(false)),
            Some(_) => (),
            None => uncertain = true,
        }
    }
    Ok(if uncertain { None } else { Some(true) })
}

/// Check a concrete SAT witness for the exact base script using only the
/// independent strict linear parser/normalizer and checked arithmetic.
///
/// Every declared Int/Bool variable must be present exactly once; Int
/// strings use canonical signed decimal within i128, Bool strings are
/// exactly true/false, and assignment order does not matter. All query
/// formulas are validated before evaluation, even on false/unused paths.
/// A SAT return establishes that some entire normal-form branch is true
/// under this assignment (within the documented exact linear fragment).
/// Arithmetic/resource refusal is inconclusive; this is not SMT solving,
/// verification of a Rable program or authorization for native codegen.
pub fn check_query_model(query: &str, values: &[(String, String)]) -> LResult<()> {
    let script = parse::parse_script(query)?;
    let branches = normalize::normalize(&script)?;
    let mut work = Work::new();
    let env = environment(&script, values, &mut work)?;
    let mut uncertain = false;
    for rows in &branches {
        match branch_holds(rows, &env, &mut work)? {
            Some(true) => return Ok(()),
            Some(false) => (),
            None => uncertain = true,
        }
    }
    if uncertain {
        Err(exhausted("SAT model arithmetic overflow"))
    } else {
        Err(invalid("SAT model does not satisfy the query"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn model(items: &[(&str, &str)]) -> Vec<(String, String)> {
        items
            .iter()
            .map(|(name, value)| ((*name).into(), (*value).into()))
            .collect()
    }
    fn bad(query: &str, items: &[(&str, &str)]) {
        assert!(
            matches!(
                check_query_model(query, &model(items)),
                Err(LinearError::InvalidCertificate(_))
            ),
            "expected invalid model for {query:?}, {items:?}, got {:?}",
            check_query_model(query, &model(items))
        );
    }

    #[test]
    fn exact_typed_total_environment_and_empty_normal_forms() {
        let q = "(declare-const x Int) (declare-const b Bool) (declare-const unused Int)
        (assert (and b (= x (- 17)))) (check-sat)";
        let good = [("unused", "0"), ("b", "true"), ("x", "-17")];
        check_query_model(q, &model(&good)).unwrap();
        check_query_model(q, &model(&[("x", "-17"), ("unused", "1"), ("b", "true")])).unwrap();
        for wrong in [
            vec![("x", "-17"), ("b", "true")],
            vec![("x", "-17"), ("b", "true"), ("other", "0")],
            vec![("x", "-17"), ("b", "true"), ("x", "-17")],
            vec![("x", "-17"), ("b", "true"), ("unused", "0"), ("other", "0")],
            vec![("x", "-17"), ("b", "false"), ("unused", "0")],
            vec![("x", "-18"), ("b", "true"), ("unused", "0")],
            vec![("x", "-17"), ("b", "1"), ("unused", "0")],
            vec![("x", "-17"), ("b", "True"), ("unused", "0")],
            vec![("x", "true"), ("b", "true"), ("unused", "0")],
        ] {
            bad(q, &wrong);
        }
        check_query_model("(check-sat)", &[]).unwrap();
        check_query_model("(assert true) (check-sat)", &[]).unwrap();
        bad("(assert false) (check-sat)", &[]);
        bad("(check-sat)", &[("extra", "0")]);
        bad("(declare-const x Int) (assert true) (check-sat)", &[]);
    }

    #[test]
    fn canonical_decimal_and_exact_i128_transport() {
        let q = "(declare-const x Int) (check-sat)";
        for value in [
            "0",
            "-1",
            "1",
            "170141183460469231731687303715884105727",
            "-170141183460469231731687303715884105728",
        ] {
            check_query_model(q, &model(&[("x", value)])).unwrap();
        }
        for value in [
            "", "+1", "-0", "00", "01", "-01", " 1", "1 ", "(- 1)", "1.0", "1_0", "−1", "١",
        ] {
            bad(q, &[("x", value)]);
        }
        for value in [
            "170141183460469231731687303715884105728",
            "-170141183460469231731687303715884105729",
            "10000000000000000000000000000000000000000",
        ] {
            assert!(matches!(
                check_query_model(q, &model(&[("x", value)])),
                Err(LinearError::ResourceLimit(_))
            ));
        }
    }

    #[test]
    fn complete_script_rejects_unsupported_dead_branches_and_trailing_commands() {
        for query in [
            "(declare-const x Int) (assert (or true (= (* x x) 0))) (check-sat)",
            "(assert (or true (= (div 2 1) 2))) (check-sat)",
            "(assert (or true (not 0))) (check-sat)",
            "(assert (and false (= true 0))) (check-sat)",
            "(assert true) (check-sat) (get-value (x))",
            "(assert true) (check-sat) (check-sat)",
        ] {
            assert!(
                matches!(
                    check_query_model(query, &model(&[("x", "0")])),
                    Err(LinearError::Unsupported(_))
                ),
                "{query}"
            );
        }
    }

    #[test]
    fn independent_finite_truth_table_for_linear_and_boolean_conditions() {
        let prefix = "(declare-const x Int) (declare-const y Int) (declare-const b Bool) (declare-const c Bool)";
        type Truth = fn(i128, i128, bool, bool) -> bool;
        let cases: [(&str, Truth); 6] = [
            (
                "(and (< (+ (* 2 x) y) 4) (>= (- x y) (- 2)))",
                |x, y, _, _| 2 * x + y < 4 && x - y >= -2,
            ),
            (
                "(or (and b (= x y)) (and (not b) (distinct x y)))",
                |x, y, b, _| if b { x == y } else { x != y },
            ),
            ("(= (or b (< x y)) (and c (<= y 1)))", |x, y, b, c| {
                (b || x < y) == (c && y <= 1)
            }),
            ("(not (distinct (not b) (= x (- y))))", |x, y, b, _| {
                !b == (x == -y)
            }),
            ("(or (not (= (+ x y) 0)) (and b c))", |x, y, b, c| {
                x + y != 0 || (b && c)
            }),
            (
                "(and (not (> x 0)) (or (= y 0) (and b (not c))))",
                |x, y, b, c| x <= 0 && (y == 0 || (b && !c)),
            ),
        ];
        for (formula, expected) in cases {
            let query = format!("{prefix} (assert {formula}) (check-sat)");
            for x in -3..=3 {
                for y in -3..=3 {
                    for b in [false, true] {
                        for c in [false, true] {
                            let values = vec![
                                ("x".into(), x.to_string()),
                                ("y".into(), y.to_string()),
                                ("b".into(), b.to_string()),
                                ("c".into(), c.to_string()),
                            ];
                            let checked = check_query_model(&query, &values);
                            assert_eq!(
                                checked.is_ok(),
                                expected(x, y, b, c),
                                "{formula} {values:?} {checked:?}"
                            );
                            if !expected(x, y, b, c) {
                                assert!(matches!(checked, Err(LinearError::InvalidCertificate(_))));
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn arithmetic_overflow_never_claims_satisfying_branch_but_other_exact_branch_may_pass() {
        let max = i128::MAX.to_string();
        let min = i128::MIN.to_string();
        for query in [
            "(declare-const x Int) (assert (<= (* 2 x) 0)) (check-sat)",
            "(declare-const x Int) (assert (<= (* (- 1) x) 0)) (check-sat)",
        ] {
            let value = if query.contains("(- 1)") { &min } else { &max };
            assert!(matches!(
                check_query_model(query, &model(&[("x", value)])),
                Err(LinearError::ResourceLimit(_))
            ));
        }
        let query =
            "(declare-const x Int) (declare-const y Int) (assert (<= (+ x y) 0)) (check-sat)";
        assert!(matches!(
            check_query_model(query, &model(&[("x", &max), ("y", "1")])),
            Err(LinearError::ResourceLimit(_))
        ));
        check_query_model(query, &model(&[("x", &max), ("y", "-1")])).unwrap_err(); // exact positive sum is false
        check_query_model(query, &model(&[("x", &max), ("y", &min)])).unwrap();
        let query = "(declare-const x Int) (assert (or (<= (* 2 x) 0) (= x x))) (check-sat)";
        check_query_model(query, &model(&[("x", &max)])).unwrap();
        let query = "(declare-const x Int) (assert (and (<= (* 2 x) 0) false)) (check-sat)";
        bad(query, &[("x", &max)]);
    }

    #[test]
    fn declaration_and_checked_work_limits() {
        let mut query = String::new();
        let mut witness = Vec::new();
        for i in 0..super::super::MAX_VARIABLES {
            query.push_str(&format!("(declare-const v{i} Int) "));
            witness.push((format!("v{i}"), i.to_string()));
        }
        query.push_str("(check-sat)");
        check_query_model(&query, &witness).unwrap();
        witness.pop();
        assert!(matches!(
            check_query_model(&query, &witness),
            Err(LinearError::InvalidCertificate(_))
        ));
        let excess = format!("(declare-const extra Bool) {query}");
        assert!(matches!(
            check_query_model(&excess, &witness),
            Err(LinearError::ResourceLimit(_))
        ));
        let script = parse::parse_script("(declare-const x Int) (check-sat)").unwrap();
        let values = model(&[("x", "0")]);
        assert!(matches!(
            environment(&script, &values, &mut Work { remaining: 2 }),
            Err(LinearError::ResourceLimit(_))
        ));
        let env = BTreeMap::from([("x", 1)]);
        let rows = [Row {
            coefficients: BTreeMap::from([("x".into(), 1)]),
            rhs: 1,
        }];
        assert!(matches!(
            branch_holds(&rows, &env, &mut Work { remaining: 2 }),
            Err(LinearError::ResourceLimit(_))
        ));
    }
}

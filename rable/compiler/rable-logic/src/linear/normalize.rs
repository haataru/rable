//! Exact DNF normalization for the admitted linear integer fragment.
//! Every accepted row translates its source formula without weakening it.
use super::{
    LResult, LinearError, MAX_BRANCHES, MAX_ROWS, MAX_VARIABLES, Row, SExpr, Script, Sort,
};
use std::collections::BTreeMap;

type Dnf = Vec<Vec<Row>>;
const MAX_DEPTH: usize = 128;
// Counts tree visits, branch products, row/coefficient copies and identifier
// bytes. The cap bounds aggregate work and memory even when individual branch
// and row limits would otherwise allow a huge number of coefficients.
const MAX_WORK: usize = 4_000_000;

fn unsupported(s: impl Into<String>) -> LinearError {
    LinearError::Unsupported(s.into())
}
fn limited(s: &str) -> LinearError {
    LinearError::ResourceLimit(s.into())
}
fn overflow() -> LinearError {
    limited("checked i128 linear arithmetic overflow")
}
#[derive(Default)]
struct Affine {
    terms: BTreeMap<String, i128>,
    constant: i128,
}
impl Affine {
    fn number(constant: i128) -> Self {
        Self {
            constant,
            terms: BTreeMap::new(),
        }
    }
}
struct Normalizer<'a> {
    vars: &'a BTreeMap<String, Sort>,
    remaining: usize,
}
impl Normalizer<'_> {
    fn charge(&mut self, n: usize) -> LResult<()> {
        self.remaining = self
            .remaining
            .checked_sub(n)
            .ok_or_else(|| limited("normalization work"))?;
        Ok(())
    }
    fn visit(&mut self, depth: usize) -> LResult<()> {
        if depth > MAX_DEPTH {
            return Err(limited("normalization depth"));
        }
        self.charge(1)
    }
    fn name_cost(&mut self, name: &str) -> LResult<()> {
        self.charge(
            name.len()
                .checked_add(1)
                .ok_or_else(|| limited("identifier size"))?,
        )
    }
    fn merge(
        &mut self,
        map: &mut BTreeMap<String, i128>,
        name: &str,
        n: i128,
        subtract: bool,
    ) -> LResult<()> {
        self.name_cost(name)?;
        let prior = map.get(name).copied().unwrap_or(0);
        let value = if subtract {
            prior.checked_sub(n)
        } else {
            prior.checked_add(n)
        }
        .ok_or_else(overflow)?;
        if value == 0 {
            map.remove(name);
        } else {
            map.insert(name.to_owned(), value);
        }
        Ok(())
    }
    fn add(&mut self, mut a: Affine, b: Affine, sub: bool) -> LResult<Affine> {
        a.constant = if sub {
            a.constant.checked_sub(b.constant)
        } else {
            a.constant.checked_add(b.constant)
        }
        .ok_or_else(overflow)?;
        for (name, n) in b.terms {
            self.merge(&mut a.terms, &name, n, sub)?;
        }
        Ok(a)
    }
    fn scale(&mut self, mut a: Affine, k: i128) -> LResult<Affine> {
        a.constant = a.constant.checked_mul(k).ok_or_else(overflow)?;
        for (name, n) in &mut a.terms {
            self.name_cost(name)?;
            *n = n.checked_mul(k).ok_or_else(overflow)?;
        }
        a.terms.retain(|_, n| *n != 0);
        Ok(a)
    }
    fn sort(&mut self, e: &SExpr) -> LResult<Sort> {
        self.charge(1)?;
        match e {
            SExpr::Atom(n) => {
                self.name_cost(n)?;
                match n.as_str() {
                    "true" | "false" => Ok(Sort::Bool),
                    n if numeral(n) => Ok(Sort::Int),
                    n => self
                        .vars
                        .get(n)
                        .copied()
                        .ok_or_else(|| unsupported(format!("unbound variable '{n}'"))),
                }
            }
            SExpr::List(_) => {
                let (op, _) = list(e)?;
                match op {
                    "+" | "-" | "*" => Ok(Sort::Int),
                    "and" | "or" | "not" | "<=" | "<" | ">=" | ">" | "=" | "distinct" => {
                        Ok(Sort::Bool)
                    }
                    _ => Err(unsupported(format!("operator '{op}'"))),
                }
            }
        }
    }
    fn affine(&mut self, e: &SExpr, depth: usize) -> LResult<Affine> {
        self.visit(depth)?;
        if let SExpr::Atom(n) = e {
            self.name_cost(n)?;
            if numeral(n) {
                return Ok(Affine::number(n.parse::<i128>().map_err(|_| overflow())?));
            }
            return match self.vars.get(n) {
                Some(Sort::Int) => Ok(Affine {
                    terms: BTreeMap::from([(n.clone(), 1)]),
                    constant: 0,
                }),
                Some(Sort::Bool) => {
                    Err(unsupported(format!("Boolean '{n}' in integer expression")))
                }
                None => Err(unsupported(format!(
                    "expected declared integer or numeral, found '{n}'"
                ))),
            };
        }
        let (op, args) = list(e)?;
        match op {
            "+" | "-" => {
                let min = if op == "+" { 2 } else { 1 };
                if args.len() < min {
                    return Err(unsupported(format!(
                        "'{op}' requires at least {min} operands"
                    )));
                }
                // SMT-LIB negative integer literals are (- numeral), and MIN
                // has a positive magnitude that by itself exceeds i128.
                if op == "-" && args.len() == 1 {
                    if let SExpr::Atom(raw) = &args[0]
                        && numeral(raw)
                        && raw.parse::<u128>().ok() == Some(i128::MIN.unsigned_abs())
                    {
                        self.visit(depth + 1)?;
                        self.name_cost(raw)?;
                        return Ok(Affine::number(i128::MIN));
                    }
                    let a = self.affine(&args[0], depth + 1)?;
                    return self.scale(a, -1);
                }
                let mut a = self.affine(&args[0], depth + 1)?;
                for e in &args[1..] {
                    let b = self.affine(e, depth + 1)?;
                    a = self.add(a, b, op == "-")?;
                }
                Ok(a)
            }
            "*" => {
                if args.len() < 2 {
                    return Err(unsupported("'*' requires at least two operands"));
                }
                let mut product = 1i128;
                let mut factor = None;
                for e in args {
                    let a = self.affine(e, depth + 1)?;
                    if a.terms.is_empty() {
                        product = product.checked_mul(a.constant).ok_or_else(overflow)?;
                    } else if factor.is_some() {
                        return Err(unsupported("nonlinear multiplication"));
                    } else {
                        factor = Some(a);
                    }
                }
                self.scale(factor.unwrap_or_else(|| Affine::number(1)), product)
            }
            _ => Err(unsupported(format!("integer operator '{op}'"))),
        }
    }
    fn row(&mut self, left: &Affine, right: &Affine, strict: bool) -> LResult<Row> {
        let mut coefficients = BTreeMap::new();
        for (n, v) in &left.terms {
            self.merge(&mut coefficients, n, *v, false)?;
        }
        for (n, v) in &right.terms {
            self.merge(&mut coefficients, n, *v, true)?;
        }
        let rhs = right
            .constant
            .checked_sub(left.constant)
            .ok_or_else(overflow)?;
        let rhs = if strict {
            rhs.checked_sub(1).ok_or_else(overflow)?
        } else {
            rhs
        };
        self.charge(1)?;
        Ok(Row { coefficients, rhs })
    }
    fn join(&mut self, a: Dnf, b: Dnf) -> LResult<Dnf> {
        let n = a
            .len()
            .checked_mul(b.len())
            .ok_or_else(|| limited("DNF branches"))?;
        if n > MAX_BRANCHES {
            return Err(limited("DNF branches"));
        }
        self.charge(n)?;
        let mut result = Vec::with_capacity(n);
        for x in &a {
            for y in &b {
                let rows = x
                    .len()
                    .checked_add(y.len())
                    .ok_or_else(|| limited("DNF rows"))?;
                if rows > MAX_ROWS {
                    return Err(limited("DNF rows"));
                }
                self.charge(rows)?;
                for r in x.iter().chain(y) {
                    for key in r.coefficients.keys() {
                        self.name_cost(key)?;
                    }
                }
                let mut branch = Vec::with_capacity(rows);
                branch.extend(x.iter().cloned());
                branch.extend(y.iter().cloned());
                result.push(branch);
            }
        }
        Ok(result)
    }
    fn union(&mut self, mut a: Dnf, b: Dnf) -> LResult<Dnf> {
        let n = a
            .len()
            .checked_add(b.len())
            .ok_or_else(|| limited("DNF branches"))?;
        if n > MAX_BRANCHES {
            return Err(limited("DNF branches"));
        }
        self.charge(n)?;
        a.extend(b);
        Ok(a)
    }
    fn integer_compare(
        &mut self,
        op: &str,
        left: &Affine,
        right: &Affine,
        polarity: bool,
    ) -> LResult<Dnf> {
        let effective = if polarity {
            op
        } else {
            match op {
                "<=" => ">",
                "<" => ">=",
                ">=" => "<",
                ">" => "<=",
                "=" => "distinct",
                "distinct" => "=",
                _ => return Err(unsupported("unknown comparison")),
            }
        };
        Ok(match effective {
            "<=" => vec![vec![self.row(left, right, false)?]],
            "<" => vec![vec![self.row(left, right, true)?]],
            ">=" => vec![vec![self.row(right, left, false)?]],
            ">" => vec![vec![self.row(right, left, true)?]],
            "=" => vec![vec![
                self.row(left, right, false)?,
                self.row(right, left, false)?,
            ]],
            "distinct" => vec![
                vec![self.row(left, right, true)?],
                vec![self.row(right, left, true)?],
            ],
            _ => return Err(unsupported("unknown comparison")),
        })
    }
    fn boolean_atom(&mut self, name: &str, polarity: bool) -> LResult<Dnf> {
        self.name_cost(name)?;
        let lhs = Affine {
            terms: BTreeMap::from([(name.to_owned(), 1)]),
            constant: 0,
        };
        let rhs = Affine::number(i128::from(polarity));
        self.integer_compare("=", &lhs, &rhs, true)
    }
    fn boolean(&mut self, e: &SExpr, p: bool, depth: usize) -> LResult<Dnf> {
        self.visit(depth)?;
        if let SExpr::Atom(n) = e {
            self.name_cost(n)?;
            return match n.as_str() {
                "true" => Ok(if p { vec![vec![]] } else { vec![] }),
                "false" => Ok(if p { vec![] } else { vec![vec![]] }),
                n if self.vars.get(n) == Some(&Sort::Bool) => self.boolean_atom(n, p),
                _ => Err(unsupported(format!(
                    "expected Boolean constant or declared Boolean, found '{n}'"
                ))),
            };
        }
        let (op, args) = list(e)?;
        match op {
            "not" => {
                arity(op, args, 1)?;
                self.boolean(&args[0], !p, depth + 1)
            }
            "and" | "or" => {
                if args.len() < 2 {
                    return Err(unsupported(format!(
                        "'{op}' requires at least two operands"
                    )));
                }
                // De Morgan with polarity, preserving operand order. Every
                // sibling is normalized even after the aggregate is false.
                let conjunctive = (op == "and") == p;
                let mut out = if conjunctive { vec![vec![]] } else { vec![] };
                for child in args {
                    let dnf = self.boolean(child, p, depth + 1)?;
                    out = if conjunctive {
                        self.join(out, dnf)?
                    } else {
                        self.union(out, dnf)?
                    };
                }
                Ok(out)
            }
            "<=" | "<" | ">=" | ">" | "=" | "distinct" => {
                arity(op, args, 2)?;
                if matches!(op, "=" | "distinct") {
                    let left = self.sort(&args[0])?;
                    let right = self.sort(&args[1])?;
                    if left != right {
                        return Err(unsupported("equality operand sort mismatch"));
                    }
                    if left == Sort::Bool {
                        let same = (op == "=") == p;
                        // Equality: (L and R) or (not L and not R).
                        // Distinct: (L and not R) or (not L and R).
                        let l = self.boolean(&args[0], true, depth + 1)?;
                        let r = self.boolean(&args[1], same, depth + 1)?;
                        let first = self.join(l, r)?;
                        let l = self.boolean(&args[0], false, depth + 1)?;
                        let r = self.boolean(&args[1], !same, depth + 1)?;
                        let second = self.join(l, r)?;
                        return self.union(first, second);
                    }
                }
                let left = self.affine(&args[0], depth + 1)?;
                let right = self.affine(&args[1], depth + 1)?;
                self.integer_compare(op, &left, &right, p)
            }
            _ => Err(unsupported(format!("Boolean operator '{op}'"))),
        }
    }
}
fn numeral(n: &str) -> bool {
    !n.is_empty() && n.bytes().all(|c| c.is_ascii_digit())
}
fn list(e: &SExpr) -> LResult<(&str, &[SExpr])> {
    if let SExpr::List(xs) = e
        && let Some((SExpr::Atom(op), args)) = xs.split_first()
    {
        return Ok((op, args));
    }
    Err(unsupported("expected application with an operator atom"))
}
fn arity(op: &str, args: &[SExpr], n: usize) -> LResult<()> {
    if args.len() != n {
        return Err(unsupported(format!("'{op}' requires {n} operands")));
    }
    Ok(())
}
pub(crate) fn normalize(script: &Script) -> LResult<Dnf> {
    if script.variables.len() > MAX_VARIABLES {
        return Err(limited("declared variable count"));
    }
    let mut norm = Normalizer {
        vars: &script.variables,
        remaining: MAX_WORK,
    };
    let mut result = vec![vec![]];
    for assertion in &script.assertions {
        let dnf = norm.boolean(assertion, true, 0)?;
        result = norm.join(result, dnf)?;
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn atom(s: impl Into<String>) -> SExpr {
        SExpr::Atom(s.into())
    }
    fn app(op: &str, args: Vec<SExpr>) -> SExpr {
        let mut v = vec![atom(op)];
        v.extend(args);
        SExpr::List(v)
    }
    fn integer(n: i128) -> SExpr {
        if n < 0 {
            app("-", vec![atom(n.unsigned_abs().to_string())])
        } else {
            atom(n.to_string())
        }
    }
    fn cmp(op: &str, l: SExpr, r: SExpr) -> SExpr {
        app(op, vec![l, r])
    }
    fn script(assertions: Vec<SExpr>) -> Script {
        Script {
            variables: BTreeMap::from([
                ("x".into(), Sort::Int),
                ("y".into(), Sort::Int),
                ("b".into(), Sort::Bool),
                ("c".into(), Sort::Bool),
            ]),
            assertions,
        }
    }
    fn rows_truth(dnf: &Dnf, env: &BTreeMap<&str, i128>) -> bool {
        dnf.iter().any(|branch| {
            branch.iter().all(|row| {
                row.coefficients
                    .iter()
                    .map(|(k, n)| n * env[k.as_str()])
                    .sum::<i128>()
                    <= row.rhs
            })
        })
    }
    #[derive(PartialEq, Eq)]
    enum Val {
        Int(i128),
        Bool(bool),
    }
    fn int_of(v: Val) -> i128 {
        if let Val::Int(n) = v { n } else { panic!() }
    }
    fn bool_of(v: Val) -> bool {
        if let Val::Bool(b) = v { b } else { panic!() }
    }
    fn eval(e: &SExpr, env: &BTreeMap<&str, i128>) -> Val {
        if let SExpr::Atom(s) = e {
            return match s.as_str() {
                "true" => Val::Bool(true),
                "false" => Val::Bool(false),
                "b" | "c" => Val::Bool(env[s.as_str()] != 0),
                "x" | "y" => Val::Int(env[s.as_str()]),
                _ => Val::Int(s.parse().unwrap()),
            };
        }
        let (op, args) = list(e).unwrap();
        let es = || args.iter().map(|e| eval(e, env));
        match op {
            "+" => Val::Int(es().map(int_of).sum()),
            "*" => Val::Int(es().map(int_of).product()),
            "-" => {
                let mut ns = es().map(int_of);
                let first = ns.next().unwrap();
                Val::Int(if args.len() == 1 {
                    -first
                } else {
                    ns.fold(first, |a, b| a - b)
                })
            }
            "and" => Val::Bool(es().all(bool_of)),
            "or" => Val::Bool(es().any(bool_of)),
            "not" => Val::Bool(!bool_of(eval(&args[0], env))),
            "=" => Val::Bool(eval(&args[0], env) == eval(&args[1], env)),
            "distinct" => Val::Bool(eval(&args[0], env) != eval(&args[1], env)),
            "<=" | "<" | ">=" | ">" => {
                let x = int_of(eval(&args[0], env));
                let y = int_of(eval(&args[1], env));
                Val::Bool(match op {
                    "<=" => x <= y,
                    "<" => x < y,
                    ">=" => x >= y,
                    ">" => x > y,
                    _ => unreachable!(),
                })
            }
            _ => panic!(),
        }
    }
    #[test]
    fn exhaustive_small_domain_boolean_and_comparison_equivalence() {
        let x = atom("x");
        let y = atom("y");
        let sum = app(
            "+",
            vec![
                x.clone(),
                app("*", vec![integer(-2), y.clone()]),
                integer(1),
            ],
        );
        let diff = app("-", vec![app("-", vec![x.clone()]), y.clone(), integer(1)]);
        let mut atoms = vec![atom("true"), atom("false"), atom("b"), atom("c")];
        for op in ["<=", "<", ">=", ">", "=", "distinct"] {
            atoms.push(cmp(op, sum.clone(), diff.clone()));
        }
        let mut formulas = atoms.clone();
        for l in &atoms {
            formulas.push(app("not", vec![l.clone()]));
            for r in &atoms {
                for op in ["and", "or", "=", "distinct"] {
                    let inner = app(op, vec![l.clone(), r.clone()]);
                    formulas.push(inner.clone());
                    formulas.push(app("not", vec![inner]));
                }
            }
        }
        for f in formulas {
            let dnf = normalize(&script(vec![f.clone()])).unwrap();
            for x in -2..=2 {
                for y in -2..=2 {
                    for b in 0..=1 {
                        for c in 0..=1 {
                            let env = BTreeMap::from([("x", x), ("y", y), ("b", b), ("c", c)]);
                            assert_eq!(
                                bool_of(eval(&f, &env)),
                                rows_truth(&dnf, &env),
                                "{f:?}: {env:?}, {dnf:?}"
                            );
                        }
                    }
                }
            }
        }
    }
    #[test]
    fn row_normalization_and_order_is_canonical() {
        // (x != y) and b; the two ordered disjoint branches have strict
        // inequalities first, followed by b<=1 and -b<=-1.
        let dnf = normalize(&script(vec![
            cmp("distinct", atom("x"), atom("y")),
            atom("b"),
        ]))
        .unwrap();
        assert_eq!(dnf.len(), 2);
        let row = |entries: &[(&str, i128)], rhs| Row {
            coefficients: entries.iter().map(|(k, v)| (k.to_string(), *v)).collect(),
            rhs,
        };
        assert_eq!(
            dnf,
            vec![
                vec![
                    row(&[("x", 1), ("y", -1)], -1),
                    row(&[("b", 1)], 1),
                    row(&[("b", -1)], -1)
                ],
                vec![
                    row(&[("x", -1), ("y", 1)], -1),
                    row(&[("b", 1)], 1),
                    row(&[("b", -1)], -1)
                ],
            ]
        );
        let affine = app("+", vec![atom("x"), app("-", vec![atom("x")]), integer(2)]);
        let dnf = normalize(&script(vec![cmp("<=", affine, integer(1))])).unwrap();
        assert_eq!(dnf, vec![vec![row(&[], -1)]]);
        assert_eq!(
            normalize(&script(vec![atom("true")])).unwrap(),
            vec![vec![]]
        );
        assert_eq!(normalize(&script(vec![atom("false")])).unwrap(), Dnf::new());
    }
    #[test]
    fn dead_branches_never_hide_unsupported_or_mistyped_expressions() {
        for expr in [
            cmp(
                "<=",
                app("*", vec![atom("x"), atom("y"), integer(0)]),
                integer(0),
            ),
            cmp("<=", app("div", vec![atom("x"), integer(1)]), integer(1)),
            cmp("=", atom("b"), integer(0)),
            cmp("<=", atom("b"), integer(0)),
            cmp("<=", atom("missing"), integer(0)),
            app("not", vec![]),
            app("and", vec![atom("true")]),
            app("ite", vec![atom("true"), atom("true"), atom("false")]),
        ] {
            let dead = app("and", vec![atom("false"), expr.clone()]);
            assert!(
                matches!(
                    normalize(&script(vec![dead])),
                    Err(LinearError::Unsupported(_))
                ),
                "{expr:?}"
            );
            assert!(matches!(
                normalize(&script(vec![atom("false"), expr])),
                Err(LinearError::Unsupported(_))
            ));
        }
    }
    #[test]
    fn checked_arithmetic_and_strict_offsets_fail_closed() {
        for expr in [
            cmp("<", atom("x"), integer(i128::MIN)),
            cmp(
                "<=",
                app("+", vec![integer(i128::MAX), integer(1)]),
                integer(1),
            ),
            cmp("<=", app("-", vec![integer(i128::MIN)]), integer(0)),
            cmp(
                "<=",
                app("*", vec![atom("x"), integer(i128::MAX), integer(2)]),
                integer(1),
            ),
            cmp(">", integer(i128::MAX), integer(-1)),
        ] {
            assert!(
                matches!(
                    normalize(&script(vec![expr.clone()])),
                    Err(LinearError::ResourceLimit(_))
                ),
                "{expr:?}"
            );
        }
        let min = normalize(&script(vec![cmp("<=", atom("x"), integer(i128::MIN))])).unwrap();
        assert_eq!(min[0][0].rhs, i128::MIN);
    }
    #[test]
    fn branch_row_and_shared_work_limits() {
        let disjoint = cmp("distinct", atom("x"), integer(0));
        assert!(normalize(&script(vec![app("and", vec![disjoint.clone(); 8])])).is_ok());
        assert!(matches!(
            normalize(&script(vec![app("and", vec![disjoint; 9])])),
            Err(LinearError::ResourceLimit(_))
        ));
        let equiv = cmp("=", atom("x"), integer(0));
        assert!(matches!(
            normalize(&script(vec![app("and", vec![equiv; 513])])),
            Err(LinearError::ResourceLimit(_))
        ));
        let mut n = Normalizer {
            vars: &script(vec![]).variables,
            remaining: 2,
        };
        assert!(matches!(
            n.boolean(&cmp("=", atom("x"), integer(0)), true, 0),
            Err(LinearError::ResourceLimit(_))
        ));
    }
}

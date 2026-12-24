//! Strict parser for the bounded SMT-LIB fragment emitted by the verifier.
//! This stage validates the complete script before normalization, including
//! unsupported operations in syntactically unreachable Boolean branches.
use super::{LResult, LinearError, MAX_VARIABLES, SExpr, Script, Sort};
use std::collections::BTreeMap;

const MAX_INPUT_BYTES: usize = 2 * 1024 * 1024;
const MAX_DEPTH: usize = 128;
const MAX_NODES: usize = 100_000;
// At most two tokens per tree node and one validation visit per assertion node.
const MAX_WORK: usize = MAX_NODES * 3;

const OPERATORS: &[&str] = &[
    "+", "-", "*", "<=", "<", ">=", ">", "=", "distinct", "and", "or", "not",
];

fn unsupported<T>(at: usize, why: &str) -> LResult<T> {
    Err(LinearError::Unsupported(format!("byte {at}: {why}")))
}

fn exhausted<T>(at: usize, why: &str) -> LResult<T> {
    Err(LinearError::ResourceLimit(format!("byte {at}: {why}")))
}

fn identifier(s: &str) -> bool {
    let mut bytes = s.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

// SMT-LIB unsigned numerals are canonical decimal atoms. Negative integers
// must use the unary-minus form; a string such as -1 is not a numeral atom.
fn numeral(s: &str) -> bool {
    s == "0"
        || (s
            .as_bytes()
            .first()
            .is_some_and(|b| matches!(b, b'1'..=b'9'))
            && s.bytes().all(|b| b.is_ascii_digit()))
}

fn valid_variable(s: &str) -> bool {
    identifier(s)
        && !OPERATORS.contains(&s)
        && !matches!(
            s,
            "true"
                | "false"
                | "Int"
                | "Bool"
                | "Real"
                | "String"
                | "Array"
                | "BitVec"
                | "assert"
                | "let"
                | "forall"
                | "exists"
                | "match"
                | "par"
                | "as"
                | "_"
                | "ite"
                | "xor"
                | "div"
                | "mod"
                | "abs"
                | "to_int"
                | "to_real"
                | "is_int"
                | "select"
                | "store"
        )
}

fn lexical_atom(s: &str) -> bool {
    identifier(s)
        || numeral(s)
        || OPERATORS.contains(&s)
        || matches!(
            s,
            "set-option" | "declare-const" | "check-sat" | ":timeout" | ":rlimit"
        )
}

#[derive(Clone, Copy)]
enum Token<'a> {
    Open,
    Close,
    Atom(&'a str),
}

fn delimiter(b: u8) -> bool {
    b.is_ascii_whitespace() || matches!(b, b'(' | b')')
}

struct Parser<'a> {
    input: &'a str,
    pos: usize,
    nodes: usize,
    work: usize,
}

impl<'a> Parser<'a> {
    fn tick(&mut self, pos: usize) -> LResult<()> {
        if self.work >= MAX_WORK {
            return exhausted(pos, "script work");
        }
        self.work += 1;
        Ok(())
    }

    fn next_token(&mut self) -> LResult<Option<(usize, Token<'a>)>> {
        let bytes = self.input.as_bytes();
        while bytes.get(self.pos).is_some_and(u8::is_ascii_whitespace) {
            self.pos += 1;
        }
        let start = self.pos;
        let Some(&first) = bytes.get(start) else {
            return Ok(None);
        };
        self.tick(start)?;
        self.pos += 1;
        let token = match first {
            b'(' => Token::Open,
            b')' => Token::Close,
            _ => {
                while let Some(&b) = bytes.get(self.pos) {
                    if delimiter(b) {
                        break;
                    }
                    self.pos += 1;
                }
                // Delimiters are ASCII; scanning entire atoms never creates a
                // UTF-8 split and non-ASCII text is rejected by lexical_atom.
                let text = &self.input[start..self.pos];
                if !lexical_atom(text) {
                    return unsupported(
                        start,
                        "invalid SMT atom (ASCII identifier, numeral or explicit operator required)",
                    );
                }
                Token::Atom(text)
            }
        };
        Ok(Some((start, token)))
    }

    fn next_tree(&mut self) -> LResult<Option<(usize, SExpr)>> {
        let Some((start, first)) = self.next_token()? else {
            return Ok(None);
        };
        let mut current = Some((start, first));
        let mut stack: Vec<Vec<SExpr>> = Vec::new();
        loop {
            let Some((pos, token)) = current.take() else {
                return unsupported(self.pos, "unterminated S-expression");
            };
            if !matches!(token, Token::Close) {
                if stack.len() > MAX_DEPTH {
                    return exhausted(pos, "S-expression depth");
                }
                if self.nodes >= MAX_NODES {
                    return exhausted(pos, "S-expression node count");
                }
                self.nodes += 1;
            }
            let completed = match token {
                Token::Open => {
                    stack.push(Vec::new());
                    None
                }
                Token::Atom(text) => Some(SExpr::Atom(text.to_owned())),
                Token::Close => {
                    let Some(children) = stack.pop() else {
                        return unsupported(pos, "unexpected ')'");
                    };
                    Some(SExpr::List(children))
                }
            };
            if let Some(tree) = completed {
                if let Some(parent) = stack.last_mut() {
                    parent.push(tree);
                } else {
                    return Ok(Some((start, tree)));
                }
            }
            current = self.next_token()?;
        }
    }

    /// Check every assertion atom against the declaration set and known head
    /// grammar, without doing semantic type inference or arithmetic. Unknown
    /// heads and unbound names are not deferred to an evaluation path that
    /// might short-circuit them. Normalization still checks sorts/arity/values.
    fn validate_expr(
        &mut self,
        root: &SExpr,
        variables: &BTreeMap<String, Sort>,
        command_pos: usize,
    ) -> LResult<()> {
        let mut stack = vec![root];
        while let Some(node) = stack.pop() {
            self.tick(command_pos)?;
            match node {
                SExpr::Atom(atom) => {
                    if !numeral(atom)
                        && !matches!(atom.as_str(), "true" | "false")
                        && !variables.contains_key(atom)
                    {
                        return unsupported(command_pos, "unbound or unsupported assertion atom");
                    }
                }
                SExpr::List(parts) => {
                    let Some(SExpr::Atom(head)) = parts.first() else {
                        return unsupported(command_pos, "expected assertion operator");
                    };
                    if !OPERATORS.contains(&head.as_str()) {
                        return unsupported(command_pos, "unsupported assertion operator");
                    }
                    stack.extend(parts[1..].iter().rev());
                }
            }
        }
        Ok(())
    }
}

fn atom(expr: &SExpr) -> Option<&str> {
    match expr {
        SExpr::Atom(s) => Some(s),
        _ => None,
    }
}

/// Parse all commands and exactly one final check-sat. Options may appear
/// only at the start; all declarations must precede assertions. Check-sat
/// terminates the script and absolutely no non-whitespace input may follow.
pub(crate) fn parse_script(query: &str) -> LResult<Script> {
    if query.len() > MAX_INPUT_BYTES {
        return exhausted(MAX_INPUT_BYTES, "script byte limit");
    }
    let mut parser = Parser {
        input: query,
        pos: 0,
        nodes: 0,
        work: 0,
    };
    let mut script = Script {
        variables: BTreeMap::new(),
        assertions: Vec::new(),
    };
    let mut timeout = false;
    let mut rlimit = false;
    let mut seen_declaration = false;
    let mut seen_assertion = false;
    while let Some((pos, tree)) = parser.next_tree()? {
        let SExpr::List(mut parts) = tree else {
            return unsupported(pos, "expected parenthesized SMT command");
        };
        let Some(SExpr::Atom(head)) = parts.first() else {
            return unsupported(pos, "missing SMT command");
        };
        match head.as_str() {
            "set-option" => {
                if seen_declaration || seen_assertion || parts.len() != 3 {
                    return unsupported(pos, "invalid option order or arity");
                }
                let slot = match atom(&parts[1]) {
                    Some(":timeout") => &mut timeout,
                    Some(":rlimit") => &mut rlimit,
                    _ => return unsupported(pos, "unsupported solver option"),
                };
                if *slot {
                    return unsupported(pos, "duplicate solver option");
                }
                let Some(value) = atom(&parts[2]) else {
                    return unsupported(pos, "expected decimal solver option");
                };
                if !numeral(value) || value.parse::<u32>().is_err() {
                    return unsupported(
                        pos,
                        "solver option must be a representable unsigned numeral",
                    );
                }
                *slot = true;
            }
            "declare-const" => {
                if seen_assertion || parts.len() != 3 {
                    return unsupported(pos, "invalid declaration order or arity");
                }
                let Some(name) = atom(&parts[1]) else {
                    return unsupported(pos, "expected declaration identifier");
                };
                if !valid_variable(name) {
                    return unsupported(pos, "invalid or reserved declaration identifier");
                }
                let sort = match atom(&parts[2]) {
                    Some("Int") => Sort::Int,
                    Some("Bool") => Sort::Bool,
                    _ => return unsupported(pos, "unsupported declaration sort"),
                };
                if script.variables.contains_key(name) {
                    return unsupported(pos, "duplicate declaration");
                }
                if script.variables.len() >= MAX_VARIABLES {
                    return exhausted(pos, "declared variables");
                }
                script.variables.insert(name.to_owned(), sort);
                seen_declaration = true;
            }
            "assert" => {
                if parts.len() != 2 {
                    return unsupported(pos, "assert requires one formula");
                }
                let formula = parts
                    .pop()
                    .ok_or_else(|| LinearError::Unsupported("missing assertion".into()))?;
                parser.validate_expr(&formula, &script.variables, pos)?;
                script.assertions.push(formula);
                seen_assertion = true;
            }
            "check-sat" => {
                if parts.len() != 1 {
                    return unsupported(pos, "check-sat takes no arguments");
                }
                if let Some((trailing, _)) = parser.next_token()? {
                    return unsupported(trailing, "unexpected input after check-sat");
                }
                return Ok(script);
            }
            _ => return unsupported(pos, "unsupported SMT command"),
        }
    }
    unsupported(query.len(), "script requires a final check-sat")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn a(x: &str) -> SExpr {
        SExpr::Atom(x.into())
    }

    fn l(children: Vec<SExpr>) -> SExpr {
        SExpr::List(children)
    }

    fn bad(query: &str) {
        assert!(
            matches!(parse_script(query), Err(LinearError::Unsupported(_))),
            "unexpected parser outcome for {query:?}",
        );
    }

    fn limit(query: &str, expectation: &str) {
        match parse_script(query) {
            Err(LinearError::ResourceLimit(msg)) => assert!(msg.contains(expectation), "{msg}"),
            result => panic!("expected resource-limit failure, got {result:?}"),
        }
    }

    #[test]
    fn exact_generated_script_and_ordered_assertions() {
        let query = "(set-option :timeout 2500)\n(set-option :rlimit 1500000)\n\
                     (declare-const v0 Int)\n(declare-const v1 Bool)\n\
                     (assert (and (<= (- 128) v0) (<= v0 127)))\n\
                     (assert (or v1 (not (= (+ v0 1) 3))))\n(check-sat)\r\n";
        let script = parse_script(query).unwrap();
        assert_eq!(
            script.variables,
            BTreeMap::from([("v0".into(), Sort::Int), ("v1".into(), Sort::Bool)])
        );
        assert_eq!(
            script.assertions,
            vec![
                l(vec![
                    a("and"),
                    l(vec![a("<="), l(vec![a("-"), a("128")]), a("v0")]),
                    l(vec![a("<="), a("v0"), a("127")])
                ]),
                l(vec![
                    a("or"),
                    a("v1"),
                    l(vec![
                        a("not"),
                        l(vec![a("="), l(vec![a("+"), a("v0"), a("1")]), a("3")])
                    ])
                ]),
            ]
        );
        assert_eq!(
            parse_script("(check-sat)").unwrap(),
            Script {
                variables: BTreeMap::new(),
                assertions: vec![]
            }
        );
        assert!(
            parse_script(
                "(set-option :rlimit 0) (set-option :timeout 1) (assert false) (check-sat)"
            )
            .is_ok()
        );
    }

    #[test]
    fn rejects_invalid_commands_options_declaration_names_and_order() {
        for query in [
            "",
            "()",
            "assert",
            "(assert true)",
            "(assert true) (check-sat) (check-sat)",
            "(check-sat) (assert false)",
            "(check-sat 1)",
            "(check-sat))",
            "(set-logic QF_LIA) (check-sat)",
            "(push 1) (check-sat)",
            "(declare-fun x () Int) (check-sat)",
            "(set-option :timeout 2) (set-option :timeout 3) (check-sat)",
            "(set-option :rlimit 1) (set-option :rlimit 1) (check-sat)",
            "(set-option :timeout true) (check-sat)",
            "(set-option :timeout 4294967296) (check-sat)",
            "(set-option :timeout (- 1)) (check-sat)",
            "(set-option :timeout) (check-sat)",
            "(set-option :foo 1) (check-sat)",
            "(declare-const x Int) (set-option :timeout 1) (check-sat)",
            "(assert true) (set-option :timeout 1) (check-sat)",
            "(assert true) (declare-const x Int) (check-sat)",
            "(declare-const x Int) (declare-const x Bool) (check-sat)",
            "(declare-const 1 Int) (check-sat)",
            "(declare-const a-b Int) (check-sat)",
            "(declare-const true Bool) (check-sat)",
            "(declare-const and Bool) (check-sat)",
            "(declare-const Int Int) (check-sat)",
            "(declare-const x Real) (check-sat)",
            "(declare-const x (Int)) (check-sat)",
            "(declare-const x Int extra) (check-sat)",
            "(declare-const x) (check-sat)",
            "(assert true false) (check-sat)",
            "(assert) (check-sat)",
        ] {
            bad(query);
        }
    }

    #[test]
    fn rejects_unsupported_operators_unbound_names_and_noncanonical_lexemes_even_in_dead_branch() {
        for query in [
            "(assert false) (assert (not missing)) (check-sat)",
            "(assert (or true (not missing))) (check-sat)",
            "(assert (and false (ite true false true))) (check-sat)",
            "(assert (and false (let ((x 1)) (= x x)))) (check-sat)",
            "(assert (or true (= (div 2 1) 2))) (check-sat)",
            "(assert (forall ((x Int)) (= x x))) (check-sat)",
            "(assert (=> true false)) (check-sat)",
            "(assert ()) (check-sat)",
            "(assert ((not true) false)) (check-sat)",
            "(assert (<= 00 1)) (check-sat)",
            "(assert (<= -1 0)) (check-sat)",
            "(assert true) ;comment\n(check-sat)",
            "(declare-const |quoted| Int) (check-sat)",
            "(declare-const ε Int) (check-sat)",
            "(assert \"true\") (check-sat)",
            "(assert true)\u{00a0}(check-sat)",
            "(assert true) (check-sat) \0",
            "(assert true) (check-sat) ; trailing comment",
        ] {
            bad(query);
        }
    }

    #[test]
    fn source_byte_and_depth_caps_are_inclusive() {
        let suffix = "(check-sat)";
        let exact = " ".repeat(MAX_INPUT_BYTES - suffix.len()) + suffix;
        assert!(parse_script(&exact).is_ok());
        limit(&(exact + " "), "script byte limit");
        let nested = |n: usize| {
            format!(
                "(assert {}true{}) (check-sat)",
                "(not ".repeat(n),
                ")".repeat(n)
            )
        };
        assert!(parse_script(&nested(127)).is_ok());
        limit(&nested(128), "S-expression depth");
    }

    #[test]
    fn combined_script_node_and_variable_caps() {
        let wide = |n: usize| format!("(assert (and {})) (check-sat)", "true ".repeat(n));
        assert!(parse_script(&wide(MAX_NODES - 6)).is_ok());
        limit(&wide(MAX_NODES - 5), "S-expression node count");

        let with_vars = |n: usize| {
            let mut query = String::new();
            for i in 0..n {
                query += &format!("(declare-const v{i} Int)\n");
            }
            query + "(check-sat)"
        };
        let script = parse_script(&with_vars(MAX_VARIABLES)).unwrap();
        assert_eq!(script.variables.len(), MAX_VARIABLES);
        limit(&with_vars(MAX_VARIABLES + 1), "declared variables");
    }
}

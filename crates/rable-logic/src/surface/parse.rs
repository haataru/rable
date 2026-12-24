//! Strict, bounded S-expression tree parser for named proof modules.
//! Semantic constructor names, arities and identifiers are checked later.
use crate::kernel::{Budget, KResult, KernelError, Limits};

const MAX_INPUT_BYTES: usize = 8 * 1024 * 1024;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Node {
    pub(crate) offset: usize,
    pub(crate) kind: NodeKind,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum NodeKind {
    Atom(String),
    List(Vec<Node>),
}

fn invalid<T>(pos: usize, why: &str) -> KResult<T> {
    Err(KernelError::Invalid(format!("byte {pos}: {why}")))
}

fn exhausted<T>(pos: usize, why: &str) -> KResult<T> {
    Err(KernelError::ResourceLimit(format!("byte {pos}: {why}")))
}

#[derive(Clone, Copy)]
enum Token<'a> {
    Open,
    Close,
    Atom(&'a str),
}

struct Scanner<'a> {
    source: &'a str,
    pos: usize,
    fuel: usize,
}

fn delimiter(byte: u8) -> bool {
    byte.is_ascii_whitespace() || matches!(byte, b'(' | b')')
}

impl<'a> Scanner<'a> {
    /// Each structural token, including a closing parenthesis, consumes one
    /// unit of parser fuel. Scanning whitespace and atom bytes is independently
    /// bounded by the overall source byte cap.
    fn next(&mut self) -> KResult<Option<(usize, Token<'a>)>> {
        let bytes = self.source.as_bytes();
        while bytes.get(self.pos).is_some_and(u8::is_ascii_whitespace) {
            self.pos += 1;
        }
        let start = self.pos;
        let Some(&first) = bytes.get(start) else {
            return Ok(None);
        };
        if self.fuel == 0 {
            return exhausted(start, "parser fuel exhausted");
        }
        self.fuel -= 1;
        self.pos += 1;
        let token = match first {
            b'(' => Token::Open,
            b')' => Token::Close,
            first if first.is_ascii_alphabetic() || first == b'_' => {
                while let Some(&byte) = bytes.get(self.pos) {
                    if delimiter(byte) {
                        break;
                    }
                    if !(byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-')) {
                        return invalid(self.pos, "invalid byte in ASCII identifier atom");
                    }
                    self.pos += 1;
                }
                Token::Atom(&self.source[start..self.pos])
            }
            first if first.is_ascii_digit() => {
                while let Some(&byte) = bytes.get(self.pos) {
                    if delimiter(byte) {
                        break;
                    }
                    if !byte.is_ascii_digit() {
                        return invalid(self.pos, "invalid byte in decimal atom");
                    }
                    self.pos += 1;
                }
                Token::Atom(&self.source[start..self.pos])
            }
            _ => {
                return invalid(start, "expected '(', ')' or ASCII identifier/decimal atom");
            }
        };
        Ok(Some((start, token)))
    }
}

/// Parse exactly one tree. List and atom nodes count equally toward the
/// allocation budget. The root is at depth zero; an empty list adds no
/// descendants. Tree construction uses an explicit stack and checks the
/// configured depth before constructing each node.
pub(crate) fn parse_module_tree(input: &str, limits: Limits) -> KResult<Node> {
    let _budget = Budget::new(limits)?;
    if input.len() > MAX_INPUT_BYTES {
        return exhausted(MAX_INPUT_BYTES, "source byte limit");
    }
    let mut scanner = Scanner {
        source: input,
        pos: 0,
        fuel: limits.steps,
    };
    let mut stack: Vec<(usize, Vec<Node>)> = Vec::new();
    let mut root = None;
    let mut nodes = 0;
    while let Some((pos, token)) = scanner.next()? {
        if root.is_some() {
            return invalid(pos, "unexpected trailing input");
        }
        if !matches!(token, Token::Close) {
            if stack.len() > limits.max_depth {
                return exhausted(pos, "tree depth");
            }
            if nodes >= limits.max_nodes {
                return exhausted(pos, "tree node count");
            }
            nodes += 1;
        }
        match token {
            Token::Open => stack.push((pos, Vec::new())),
            Token::Atom(atom) => {
                let node = Node {
                    offset: pos,
                    kind: NodeKind::Atom(atom.to_owned()),
                };
                if let Some((_, parent)) = stack.last_mut() {
                    parent.push(node);
                } else {
                    root = Some(node);
                }
            }
            Token::Close => {
                let Some((offset, children)) = stack.pop() else {
                    return invalid(pos, "unexpected ')'");
                };
                let node = Node {
                    offset,
                    kind: NodeKind::List(children),
                };
                if let Some((_, parent)) = stack.last_mut() {
                    parent.push(node);
                } else {
                    root = Some(node);
                }
            }
        }
    }
    if !stack.is_empty() {
        return invalid(input.len(), "expected ')' to close list");
    }
    root.ok_or_else(|| KernelError::Invalid(format!("byte {}: expected S-expression", input.len())))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn atom(text: &str, offset: usize) -> Node {
        Node {
            offset,
            kind: NodeKind::Atom(text.to_owned()),
        }
    }

    fn list(offset: usize, children: Vec<Node>) -> Node {
        Node {
            offset,
            kind: NodeKind::List(children),
        }
    }

    fn assert_invalid(src: &str, offset: usize, text: &str) {
        assert_eq!(
            parse_module_tree(src, Limits::default()),
            Err(KernelError::Invalid(format!("byte {offset}: {text}"))),
            "source: {src:?}",
        );
    }

    fn assert_limit(src: &str, limits: Limits, expected: &str) {
        let Err(KernelError::ResourceLimit(msg)) = parse_module_tree(src, limits) else {
            panic!("expected resource-limit failure");
        };
        assert_eq!(msg, expected);
    }

    #[test]
    fn exact_tree_and_offsets() {
        let src = " \t(module M\n(def f (sort 0) zero)) \r\n";
        let d = parse_module_tree(src, Limits::default()).unwrap();
        assert_eq!(
            d,
            list(
                2,
                vec![
                    atom("module", 3),
                    atom("M", 10),
                    list(
                        12,
                        vec![
                            atom("def", 13),
                            atom("f", 17),
                            list(19, vec![atom("sort", 20), atom("0", 25)]),
                            atom("zero", 28)
                        ]
                    )
                ]
            )
        );
        assert_eq!(
            parse_module_tree("()", Limits::default()),
            Ok(list(0, vec![]))
        );
        assert_eq!(
            parse_module_tree("nat-elim", Limits::default()),
            Ok(atom("nat-elim", 0))
        );
        assert_eq!(
            parse_module_tree("(_test A-9 007())", Limits::default()),
            Ok(list(
                0,
                vec![
                    atom("_test", 1),
                    atom("A-9", 7),
                    atom("007", 11),
                    list(14, vec![])
                ]
            ))
        );
    }

    #[test]
    fn rejects_non_ascii_punctuation_comments_quotes_and_mixed_atoms() {
        let expected = "expected '(', ')' or ASCII identifier/decimal atom";
        for src in [
            "\u{00a0}",
            "λ",
            "; comment",
            "#comment",
            "//",
            "\"",
            "-1",
            "\0",
            "[x]",
        ] {
            assert_invalid(src, 0, expected);
        }
        assert_invalid("(abc! x)", 4, "invalid byte in ASCII identifier atom");
        assert_invalid("(abλ)", 3, "invalid byte in ASCII identifier atom");
        assert_invalid("(23x)", 3, "invalid byte in decimal atom");
        assert_invalid("(0-1)", 2, "invalid byte in decimal atom");
    }

    #[test]
    fn exact_one_expression_and_balanced_delimiters() {
        assert_invalid("", 0, "expected S-expression");
        assert_invalid(" \r\n", 3, "expected S-expression");
        assert_invalid(")", 0, "unexpected ')'");
        assert_invalid("(x", 2, "expected ')' to close list");
        assert_invalid("((x) ", 5, "expected ')' to close list");
        assert_invalid("(x))", 3, "unexpected trailing input");
        assert_invalid("(x) (y)", 4, "unexpected trailing input");
        assert_invalid("abc z", 4, "unexpected trailing input");
    }

    #[test]
    fn depth_limit_is_inclusive_and_root_is_zero() {
        let mut l = Limits {
            max_depth: 0,
            ..Limits::default()
        };
        assert!(parse_module_tree("()", l).is_ok());
        assert!(parse_module_tree("nat", l).is_ok());
        assert_limit("(x)", l, "byte 1: tree depth");
        l.max_depth = 2;
        assert!(parse_module_tree("((x))", l).is_ok());
        assert_limit("(((x)))", l, "byte 3: tree depth");

        l.max_depth = 256;
        let exact = "(".repeat(256) + "x" + &")".repeat(256);
        assert!(parse_module_tree(&exact, l).is_ok());
        let oversized = "(".repeat(257) + "x" + &")".repeat(257);
        assert_limit(&oversized, l, "byte 257: tree depth");
    }

    #[test]
    fn lists_and_atoms_charge_nodes_and_all_tokens_charge_fuel() {
        let mut l = Limits {
            max_nodes: 3,
            steps: 4,
            ..Limits::default()
        };
        assert!(parse_module_tree("(a b)", l).is_ok());
        l.max_nodes = 2;
        assert_limit("(a b)", l, "byte 3: tree node count");
        l.max_nodes = 3;
        l.steps = 3;
        assert_limit("(a b)", l, "byte 4: parser fuel exhausted");
        l.steps = 0;
        assert_limit(" x ", l, "byte 1: parser fuel exhausted");
        l.steps = 100;
        l.max_nodes = 0;
        assert_limit("()", l, "byte 0: tree node count");
    }

    #[test]
    fn source_byte_cap_and_kernel_hard_limits() {
        let exact = " ".repeat(MAX_INPUT_BYTES - 1) + "x";
        let tree = parse_module_tree(&exact, Limits::default()).unwrap();
        assert_eq!(tree, atom("x", MAX_INPUT_BYTES - 1));
        let oversized = exact + " ";
        assert_limit(
            &oversized,
            Limits::default(),
            "byte 8388608: source byte limit",
        );
        let defaults = Limits::default();
        for l in [
            Limits {
                max_depth: 257,
                ..defaults
            },
            Limits {
                max_nodes: 1_000_001,
                ..defaults
            },
            Limits {
                steps: 10_000_001,
                ..defaults
            },
            Limits {
                max_universe: 65,
                ..defaults
            },
        ] {
            assert_limit("x", l, "requested resource bound exceeds prototype limit");
        }
    }

    #[test]
    fn deterministic_small_corpus() {
        // Exercise punctuation, malformed UTF-8-adjacent atoms and arbitrary
        // nesting of short syntactic inputs without requiring semantic data.
        let alphabet = ["(", ")", " ", "a", "-", "_", "42", "λ", "\n", "#", "\""];
        let mut state = 0xdbaab975u32;
        for len in 0..256 {
            let mut s = String::new();
            for _ in 0..(len % 40) {
                state = state.wrapping_mul(1664525).wrapping_add(1013904223);
                s.push_str(alphabet[state as usize % alphabet.len()]);
            }
            let result = parse_module_tree(&s, Limits::default());
            assert_eq!(result, parse_module_tree(&s, Limits::default()));
        }
    }
}

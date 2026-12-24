//! Strict serialization for closed explicit theorem terms, without proof search.
use super::{Budget, KResult, KernelError, Limits, Term};

/// Labels do not introduce definitions or assumptions into the proof kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Theorem {
    pub name: String,
    pub ty: Term,
    pub proof: Term,
}
const MAX_INPUT_BYTES: usize = 8 * 1024 * 1024;
const MAX_NAME_BYTES: usize = 128;

fn invalid<T>(pos: usize, why: &str) -> KResult<T> {
    Err(KernelError::Invalid(format!("byte {pos}: {why}")))
}
fn limit<T>(pos: usize, why: &str) -> KResult<T> {
    Err(KernelError::ResourceLimit(format!("byte {pos}: {why}")))
}

#[derive(Clone, Copy)]
enum Token<'a> {
    Open,
    Close,
    Atom(&'a str),
}

struct Parser<'a> {
    text: &'a str,
    pos: usize,
    limits: Limits,
    nodes: usize,
    fuel: usize,
}
impl<'a> Parser<'a> {
    /// Each scan consumes at least one byte, unless reaching EOF. Delimiters
    /// are ASCII bytes, so all atom slice boundaries remain UTF-8 boundaries.
    fn next(&mut self) -> Option<(usize, Token<'a>)> {
        let bytes = self.text.as_bytes();
        while bytes.get(self.pos).is_some_and(u8::is_ascii_whitespace) {
            self.pos += 1;
        }
        let start = self.pos;
        let byte = *bytes.get(start)?;
        self.pos += 1;
        let tok = match byte {
            b'(' => Token::Open,
            b')' => Token::Close,
            _ => {
                while bytes
                    .get(self.pos)
                    .is_some_and(|b| !b.is_ascii_whitespace() && !matches!(b, b'(' | b')'))
                {
                    self.pos += 1;
                }
                Token::Atom(&self.text[start..self.pos])
            }
        };
        Some((start, tok))
    }
    fn atom(&mut self, description: &str) -> KResult<(usize, &'a str)> {
        match self.next() {
            Some((pos, Token::Atom(a))) => Ok((pos, a)),
            Some((pos, _)) => invalid(pos, description),
            None => invalid(self.pos, description),
        }
    }
    fn open(&mut self) -> KResult<()> {
        match self.next() {
            Some((_, Token::Open)) => Ok(()),
            Some((pos, _)) => invalid(pos, "expected '('"),
            None => invalid(self.pos, "expected '('"),
        }
    }
    fn close(&mut self) -> KResult<()> {
        match self.next() {
            Some((_, Token::Close)) => Ok(()),
            Some((pos, _)) => invalid(pos, "expected ')' after exact constructor arguments"),
            None => invalid(self.pos, "expected ')'"),
        }
    }
    fn number(&mut self) -> KResult<(usize, u32)> {
        let (pos, a) = self.atom("expected decimal unsigned integer")?;
        if a.is_empty() || !a.bytes().all(|b| b.is_ascii_digit()) {
            return invalid(pos, "expected decimal unsigned integer");
        }
        let mut value = 0u32;
        for b in a.bytes() {
            let Some(v) = value
                .checked_mul(10)
                .and_then(|v| v.checked_add(u32::from(b - b'0')))
            else {
                return invalid(pos, "decimal integer exceeds u32");
            };
            value = v;
        }
        Ok((pos, value))
    }
    fn term(&mut self, depth: usize) -> KResult<Term> {
        // Check before allocating or recursing. The hard depth cap was
        // independently validated by Budget::new at parser entry.
        if depth > self.limits.max_depth {
            return limit(self.pos, "term depth");
        }
        if self.nodes >= self.limits.max_nodes {
            return limit(self.pos, "combined theorem node count");
        }
        if self.fuel == 0 {
            return limit(self.pos, "parser fuel exhausted");
        }
        self.nodes += 1;
        self.fuel -= 1;
        let (pos, token) = self
            .next()
            .ok_or_else(|| KernelError::Invalid(format!("byte {}: expected term", self.pos)))?;
        match token {
            Token::Atom("nat") => Ok(Term::Nat),
            Token::Atom("zero") => Ok(Term::Zero),
            Token::Atom("bool") => Ok(Term::Bool),
            Token::Atom("false") => Ok(Term::False),
            Token::Atom("true") => Ok(Term::True),
            Token::Atom("unit") => Ok(Term::Unit),
            Token::Atom("star") => Ok(Term::Star),
            Token::Atom("empty") => Ok(Term::Empty),
            Token::Atom(_) => invalid(
                pos,
                "unknown atom; expected primitive type, value or explicit constructor",
            ),
            Token::Close => invalid(pos, "expected term before ')'"),
            Token::Open => {
                let (head_pos, head) = self.atom("expected constructor name")?;
                let child = |s: &mut Self| s.term(depth + 1).map(Box::new);
                let node = match head {
                    "var" => Term::Var(self.number()?.1),
                    "sort" => {
                        let (n_pos, n) = self.number()?;
                        if n > self.limits.max_universe {
                            return limit(n_pos, "universe level");
                        }
                        Term::Sort(n)
                    }
                    "pi" => Term::Pi(child(self)?, child(self)?),
                    "lam" => Term::Lam(child(self)?, child(self)?),
                    "app" => Term::App(child(self)?, child(self)?),
                    "sigma" => Term::Sigma(child(self)?, child(self)?),
                    "pair" => Term::Pair {
                        sigma: child(self)?,
                        first: child(self)?,
                        second: child(self)?,
                    },
                    "fst" => Term::Fst(child(self)?),
                    "snd" => Term::Snd(child(self)?),
                    "succ" => Term::Succ(child(self)?),
                    "nat-elim" => Term::NatElim {
                        motive: child(self)?,
                        base: child(self)?,
                        step: child(self)?,
                        scrutinee: child(self)?,
                    },
                    "bool-elim" => Term::BoolElim {
                        motive: child(self)?,
                        false_case: child(self)?,
                        true_case: child(self)?,
                        scrutinee: child(self)?,
                    },
                    "unit-elim" => Term::UnitElim {
                        motive: child(self)?,
                        star_case: child(self)?,
                        scrutinee: child(self)?,
                    },
                    "empty-elim" => Term::EmptyElim {
                        motive: child(self)?,
                        scrutinee: child(self)?,
                    },
                    "eq" => Term::Eq {
                        ty: child(self)?,
                        lhs: child(self)?,
                        rhs: child(self)?,
                    },
                    "refl" => Term::Refl {
                        ty: child(self)?,
                        value: child(self)?,
                    },
                    "transport" => Term::Transport {
                        ty: child(self)?,
                        from: child(self)?,
                        to: child(self)?,
                        motive: child(self)?,
                        proof: child(self)?,
                        value: child(self)?,
                    },
                    _ => return invalid(head_pos, "unknown constructor"),
                };
                self.close()?;
                Ok(node)
            }
        }
    }
}

fn name_ok(name: &str) -> bool {
    if name.len() > MAX_NAME_BYTES {
        return false;
    }
    let mut chars = name.bytes();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && chars.all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-'))
}

/// Parse exactly one `(theorem NAME TYPE PROOF)` expression.
/// Whitespace is ASCII; comments, quoting, annotations beyond the documented
/// constructors, and trailing data are not accepted. Byte offsets are UTF-8
/// offsets into the original input. The name is a non-semantic ASCII label.
pub fn parse_theorem(source: &str, limits: Limits) -> KResult<Theorem> {
    // All callers, not just the CLI, must obey the kernel's hard limits.
    let _budget = Budget::new(limits)?;
    if source.len() > MAX_INPUT_BYTES {
        return limit(MAX_INPUT_BYTES, "source byte limit");
    }
    let mut parser = Parser {
        text: source,
        pos: 0,
        limits,
        nodes: 0,
        fuel: limits.steps,
    };
    parser.open()?;
    let (pos, head) = parser.atom("expected theorem")?;
    if head != "theorem" {
        return invalid(pos, "expected theorem");
    }
    let (pos, name) = parser.atom("expected theorem name")?;
    if !name_ok(name) {
        return invalid(
            pos,
            "invalid theorem name (ASCII identifier, up to 128 bytes)",
        );
    }
    let ty = parser.term(0)?;
    let proof = parser.term(0)?;
    parser.close()?;
    if let Some((pos, _)) = parser.next() {
        return invalid(pos, "unexpected trailing input");
    }
    Ok(Theorem {
        name: name.into(),
        ty,
        proof,
    })
}

//! One source-bound Rable compiler MIR is reused for every runtime input.
//! Independent Rust grammar/evaluation and bytecode VM are oracles, not
//! the implementation of the compiler. No generated process execution.
use rable_mir::{RawModuleUnit, resolve_project_modules};
use rable_semantics::{Outcome, Value, execute};
use rable_syntax::parse_project_module;

const ROOT: &str = r#"
mod outcome;
mod mini_ast;
mod mini_lexer;
mod mini_compile;
use crate::mini_compile::Program;
use crate::mini_compile::compile;
#[verified] #[total]
fn run(src:[u64;8],used:u64)->Program {return compile(src,used);}
"#;

fn compiler() -> rable_mir::Program {
    let files = [
        ("", ROOT),
        ("outcome", include_str!("../../../library/outcome.rb")),
        ("mini_ast", include_str!("../../../library/mini_ast.rb")),
        ("mini_lexer", include_str!("../../../library/mini_lexer.rb")),
        (
            "mini_compile",
            include_str!("../../../library/mini_compile.rb"),
        ),
    ];
    let units = files
        .into_iter()
        .enumerate()
        .map(|(i, (name, source))| RawModuleUnit {
            path: if name.is_empty() {
                vec![]
            } else {
                vec![name.into()]
            },
            file: parse_project_module(source).unwrap_or_else(|e| panic!("{name} syntax: {e:?}")),
            offset: i * 100_000,
        })
        .collect();
    rable_mir::lower(&resolve_project_modules(units).expect("compiler module resolution"))
        .expect("compiler MIR")
}

fn observe(p: &rable_mir::Program, data: &[u8], reported: u64, pad: u8) -> (u8, Vec<u8>) {
    let mut source = [pad; 64];
    source[..data.len()].copy_from_slice(data);
    let words = source
        .as_chunks::<8>()
        .0
        .iter()
        .map(|w| Value::U64(u64::from_le_bytes(*w)))
        .collect();
    let result = execute(
        p,
        "run",
        &[Value::Array(words), Value::U64(reported)],
        3_000_000,
    );
    let Outcome::Returned(Value::Record { fields, .. }) = result else {
        panic!("source {data:?}: {result:?}");
    };
    let [Value::Array(words), Value::U64(used), Value::U8(error)] = fields.as_slice() else {
        panic!("wrong compiler result shape: {fields:?}");
    };
    let bytes: Vec<_> = words
        .iter()
        .flat_map(|x| {
            let Value::U16(word) = x else {
                panic!("instruction not a u16")
            };
            word.to_le_bytes()
        })
        .collect();
    assert_eq!(bytes.len(), 32);
    let used = *used as usize;
    assert!(used <= bytes.len() && used.is_multiple_of(2));
    assert!(bytes[used..].iter().all(|&x| x == 0));
    if *error != 0 {
        assert_eq!(used, 0);
    }
    (*error, bytes[..used].to_vec())
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Token {
    Let,
    Return,
    Name(usize),
    Number(u8),
    Eq,
    Semi,
    Add,
    Sub,
    Mul,
    End,
    Bad,
}
struct Lexer<'a>(&'a [u8]);
impl Lexer<'_> {
    fn next(&mut self) -> Token {
        let skipped = self
            .0
            .iter()
            .take_while(|&&b| matches!(b, b' ' | b'\t' | b'\n' | b'\r'))
            .count();
        self.0 = &self.0[skipped..];
        let Some((&c, rest)) = self.0.split_first() else {
            return Token::End;
        };
        if c.is_ascii_alphabetic() || c == b'_' {
            let n = self
                .0
                .iter()
                .take_while(|&&b| b.is_ascii_alphanumeric() || b == b'_')
                .count();
            let (word, rest) = self.0.split_at(n);
            self.0 = rest;
            return match word {
                b"let" => Token::Let,
                b"return" => Token::Return,
                [b'a'..=b'd'] => Token::Name(usize::from(word[0] - b'a')),
                _ => Token::Bad,
            };
        }
        if c.is_ascii_digit() {
            let n = self.0.iter().take_while(|b| b.is_ascii_digit()).count();
            let (digits, rest) = self.0.split_at(n);
            self.0 = rest;
            if n > 3 {
                return Token::Bad;
            }
            return std::str::from_utf8(digits)
                .unwrap()
                .parse::<u8>()
                .map_or(Token::Bad, Token::Number);
        }
        self.0 = rest;
        match c {
            b'=' => Token::Eq,
            b';' => Token::Semi,
            b'+' => Token::Add,
            b'-' => Token::Sub,
            b'*' => Token::Mul,
            _ => Token::Bad,
        }
    }
}

struct Oracle<'a> {
    lexer: Lexer<'a>,
    token: Token,
    values: [Option<u64>; 4],
    code: Vec<u8>,
    nodes: usize,
}
impl<'a> Oracle<'a> {
    fn new(data: &'a [u8]) -> Self {
        let mut lexer = Lexer(data);
        let token = lexer.next();
        Self {
            lexer,
            token,
            values: [None; 4],
            code: vec![],
            nodes: 0,
        }
    }
    fn advance(&mut self) {
        self.token = self.lexer.next();
    }
    fn expect(&mut self, t: Token) -> Result<(), u8> {
        if self.token == Token::Bad {
            return Err(5);
        }
        if self.token != t {
            return Err(1);
        }
        self.advance();
        Ok(())
    }
    fn instruction(&mut self, op: u8, arg: u8, node: bool) -> Result<(), u8> {
        if node {
            self.nodes += 1;
            if self.nodes > 8 {
                return Err(4);
            }
        }
        self.code.extend([op, arg]);
        Ok(())
    }
    fn atom(&mut self) -> Result<u64, u8> {
        let value = match self.token {
            Token::Number(n) => {
                self.instruction(1, n, true)?;
                u64::from(n)
            }
            Token::Name(slot) => {
                let v = self.values[slot].ok_or(2u8)?;
                self.instruction(2, slot as u8, true)?;
                v
            }
            Token::Bad => return Err(5),
            _ => return Err(1),
        };
        self.advance();
        Ok(value)
    }
    fn expression(&mut self) -> Result<u64, u8> {
        let mut x = self.atom()?;
        loop {
            let op = match self.token {
                Token::Add => 3,
                Token::Sub => 4,
                Token::Mul => 5,
                Token::Bad => return Err(5),
                _ => break,
            };
            self.advance();
            let y = self.atom()?;
            self.instruction(op, 0, true)?;
            x = match op {
                3 => x.wrapping_add(y),
                4 => x.wrapping_sub(y),
                _ => x.wrapping_mul(y),
            };
        }
        Ok(x)
    }
    fn program(mut self) -> Result<(Vec<u8>, u64), u8> {
        while self.token == Token::Let {
            self.advance();
            let slot = match self.token {
                Token::Name(slot) => slot,
                Token::Bad => return Err(5),
                _ => return Err(1),
            };
            self.advance();
            self.expect(Token::Eq)?;
            if self.values[slot].is_some() {
                return Err(3);
            }
            let value = self.expression()?;
            self.expect(Token::Semi)?;
            self.instruction(6, slot as u8, false)?;
            self.values[slot] = Some(value);
        }
        self.expect(Token::Return)?;
        let value = self.expression()?;
        self.expect(Token::Semi)?;
        self.expect(Token::End)?;
        self.instruction(7, 0, false)?;
        if self.code.len() > 32 {
            return Err(4);
        }
        Ok((self.code, value))
    }
}
fn run_bytecode(code: &[u8]) -> u64 {
    let mut slots = [None; 4];
    let mut stack = Vec::<u64>::new();
    let (pairs, remainder) = code.as_chunks::<2>();
    assert!(remainder.is_empty());
    for (i, pair) in pairs.iter().enumerate() {
        match pair {
            [1, arg] => stack.push(u64::from(*arg)),
            [2, arg] => stack.push(slots[usize::from(*arg)].unwrap()),
            [3..=5, 0] => {
                let rhs = stack.pop().unwrap();
                let lhs = stack.pop().unwrap();
                stack.push(match pair[0] {
                    3 => lhs.wrapping_add(rhs),
                    4 => lhs.wrapping_sub(rhs),
                    _ => lhs.wrapping_mul(rhs),
                });
            }
            [6, arg] => {
                assert_eq!(stack.len(), 1);
                assert!(slots[usize::from(*arg)].is_none());
                slots[usize::from(*arg)] = stack.pop();
            }
            [7, 0] => {
                assert_eq!(2 * (i + 1), code.len());
                assert_eq!(stack.len(), 1);
                return stack[0];
            }
            _ => panic!("invalid instruction {pair:?}"),
        }
    }
    panic!("missing HALT")
}
fn compare(p: &rable_mir::Program, src: &[u8]) {
    let wanted = Oracle::new(src).program();
    let (error, actual) = observe(p, src, src.len() as u64, 255);
    match wanted {
        Ok((bytes, value)) => {
            assert_eq!(error, 0, "{src:?}");
            assert_eq!(actual, bytes, "{src:?}");
            assert_eq!(run_bytecode(&actual), value);
        }
        Err(e) => {
            assert_eq!((error, actual), (e, vec![]), "{src:?}");
        }
    }
}
#[test]
fn runtime_source_compiler_matches_direct_grammar_and_independent_vm() {
    let p = compiler();
    for src in [
        &b"return 42;"[..],
        b"return 0-1;",
        b"return 255*255+7;",
        b"let a=7;return a*6;",
        b"let a=3;let b=a+4;return b*a;",
        b"let d=1;let c=d-5;let b=c*3;return b+d;",
        b"let a=1;let b=2;let c=3;let d=4;return a+b+c+d;",
        b"return 1+2*3;",
        b" return 001 + 025 ;\r\n",
        b"return 0+0+0+0+0+0+0+0;",
        b"",
        b" ",
        b"return;",
        b"return a;",
        b"let a=a;return a;",
        b"let a=1;let a=2;return a;",
        b"let a=1;",
        b"return 1",
        b"return 1;;",
        b"return 1;return 2;",
        b"return 256;",
        b"return 0000;",
        b"return 1/2;",
        b"return1;",
        b"let x=2;return x;",
        b"return -1;",
        b"return (1+2);",
        b"return 1\x00;",
        b"return 1\xFF;",
        b"return 1+2+3+4+5+6+7+8+9;",
        b"let a=1+2+3;let b=4+5+6;return a+b+7;",
    ] {
        compare(&p, src);
    }
    for a in [0, 1, 7, 128, 255] {
        for b in [0, 2, 127, 255] {
            let src = format!("let d={a};return d-{b}*3;");
            compare(&p, src.as_bytes());
        }
    }
    let src = b"let a=7;return a*6;";
    let zero = observe(&p, src, src.len() as u64, 0);
    let junk = observe(&p, src, src.len() as u64, 255);
    assert_eq!(zero, junk);
    assert_eq!(zero, (0, vec![1, 7, 6, 0, 2, 0, 1, 6, 5, 0, 7, 0]));
    assert_eq!(run_bytecode(&zero.1), 42);
    assert_eq!(observe(&p, &[0; 64], 65, 0), (6, vec![]));
    assert_eq!(observe(&p, &[], u64::MAX, 0), (6, vec![]));
}

#[test]
fn runtime_packed_source_word_boundaries_and_whitespace_are_exact() {
    let p = compiler();
    let statement = b"return 42;";
    for offset in 0..=64 - statement.len() {
        let mut src = (0..offset).map(|i| b" \t\r\n"[i % 4]).collect::<Vec<_>>();
        src.extend(statement);
        compare(&p, &src);
        src.resize(64, b' ');
        compare(&p, &src);
    }
    for bad in [0, 11, 12, 127, 128, 255] {
        let mut src = vec![b' '; 7];
        src.push(bad);
        src.extend(statement);
        compare(&p, &src);
    }
}

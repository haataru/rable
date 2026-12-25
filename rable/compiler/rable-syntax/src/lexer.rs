use crate::{Diagnostic, Span};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Kind {
    Word,
    Int,
    Symbol,
    End,
}

#[derive(Clone, Copy)]
pub(crate) struct Token<'a> {
    pub kind: Kind,
    pub text: &'a str,
    pub span: Span,
}

/// Split a nonnegative literal into its radix and digit spelling.
fn integer_parts(text: &str) -> (u32, &str) {
    for (prefix, radix) in [("0x", 16), ("0o", 8), ("0b", 2)] {
        if let Some(digits) = text.strip_prefix(prefix) {
            return (radix, digits);
        }
    }
    (10, text)
}

fn digit(byte: u8, radix: u32) -> Option<u32> {
    (byte as char).to_digit(radix)
}

fn valid_integer(text: &str) -> bool {
    let (radix, digits) = integer_parts(text);
    // A separator must have a digit on either side. Requiring a final
    // digit also rejects empty prefixed literals.
    let mut previous_digit = false;
    for byte in digits.bytes() {
        if digit(byte, radix).is_some() {
            previous_digit = true;
        } else if byte == b'_' && previous_digit {
            previous_digit = false;
        } else {
            return false;
        }
    }
    previous_digit
}

impl Token<'_> {
    /// The lexer checks digit syntax; here the caller selects the existing
    /// context-specific range (i128 expression, u64 const, usize extent).
    pub(crate) fn integer<T: TryFrom<u128>>(self) -> Option<T> {
        debug_assert!(self.kind == Kind::Int);
        let (radix, digits) = integer_parts(self.text);
        let mut value = 0u128;
        for byte in digits.bytes().filter(|&b| b != b'_') {
            value = value
                .checked_mul(u128::from(radix))?
                .checked_add(u128::from(digit(byte, radix)?))?;
        }
        T::try_from(value).ok()
    }
}

pub(crate) fn lex(s: &str) -> Result<Vec<Token<'_>>, Diagnostic> {
    let bytes = s.as_bytes();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let start = i;
        let c = bytes[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if s[i..].starts_with("//") {
            i += s[i..].find('\n').unwrap_or(s.len() - i);
            continue;
        }
        if s[i..].starts_with("/*") {
            let Some(n) = s[i + 2..].find("*/") else {
                return Err(Diagnostic {
                    span: Span {
                        start,
                        end: s.len(),
                    },
                    message: "unterminated block comment".into(),
                });
            };
            i += n + 4;
            continue;
        }
        let kind = if c.is_ascii_alphabetic() || c == b'_' {
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            Kind::Word
        } else if c.is_ascii_digit() {
            let prefixed = c == b'0' && matches!(bytes.get(i + 1), Some(b'x' | b'o' | b'b'));
            i += if prefixed { 2 } else { 1 };
            while i < bytes.len()
                && (bytes[i].is_ascii_digit()
                    || bytes[i] == b'_'
                    || prefixed && bytes[i].is_ascii_alphabetic())
            {
                i += 1;
            }
            if !valid_integer(&s[start..i]) {
                return Err(Diagnostic {
                    span: Span { start, end: i },
                    message: "invalid integer literal or digit separator".into(),
                });
            }
            Kind::Int
        } else if ["->", "=>", "::", "..", "==", "!=", "<=", ">=", "&&", "||"]
            .iter()
            .any(|op| s[i..].starts_with(op))
        {
            i += 2;
            Kind::Symbol
        } else if b"()[]{}<>#;:,.+-*/%!&|^~=".contains(&c) {
            i += 1;
            Kind::Symbol
        } else {
            let ch = s[i..].chars().next().unwrap();
            return Err(Diagnostic {
                span: Span {
                    start,
                    end: i + ch.len_utf8(),
                },
                message: format!("unexpected character {ch:?}"),
            });
        };
        let spelling = &s[start..i];
        // Generated nominal identities must never be denotable by a source
        // identifier, even in declarations or otherwise unreachable code.
        if kind == Kind::Word && spelling.starts_with("__rable_mono_") {
            return Err(Diagnostic {
                span: Span { start, end: i },
                message: "identifier prefix `__rable_mono_` is reserved for generated types".into(),
            });
        }
        if kind == Kind::Word && spelling.starts_with("__rable_module_") {
            return Err(Diagnostic {
                span: Span { start, end: i },
                message: "identifier prefix `__rable_module_` is reserved for generated module identities"
                    .into(),
            });
        }
        out.push(Token {
            kind,
            text: spelling,
            span: Span { start, end: i },
        });
    }
    out.push(Token {
        kind: Kind::End,
        text: "",
        span: Span { start: i, end: i },
    });
    Ok(out)
}

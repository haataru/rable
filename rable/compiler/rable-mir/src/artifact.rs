//! Versioned, structural canonical MIR encoding. This format is deliberately
//! independent of Rust's enum representation and Debug/serde formatting.
//! Decoding does NOT establish any typing, proof, or execution authority.
use crate::*;
use std::fmt;

const MAGIC: &[u8; 8] = b"RABLEMIR";
pub const ARTIFACT_VERSION: u16 = 4;
pub const MAX_ARTIFACT_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_ARTIFACT_NODES: usize = 200_000;
pub const MAX_ARTIFACT_DEPTH: usize = 128;
pub const MAX_ARTIFACT_STRING_BYTES: usize = 64 * 1024;
pub const MAX_ARTIFACT_FUNCTIONS: usize = 4096;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EncodingErrorKind {
    InvalidHeader,
    UnsupportedVersion(u16),
    UnexpectedEof,
    InvalidTag { domain: &'static str, tag: u8 },
    InvalidUtf8,
    LimitExceeded(&'static str),
    IntegerOverflow,
    TrailingBytes,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EncodingError {
    pub offset: usize,
    pub kind: EncodingErrorKind,
}
impl fmt::Display for EncodingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "MIR artifact byte {}: ", self.offset)?;
        match &self.kind {
            EncodingErrorKind::InvalidHeader => write!(f, "invalid header"),
            EncodingErrorKind::UnsupportedVersion(v) => write!(f, "unsupported version {v}"),
            EncodingErrorKind::UnexpectedEof => write!(f, "unexpected end of input"),
            EncodingErrorKind::InvalidTag { domain, tag } => {
                write!(f, "invalid {domain} tag {tag}")
            }
            EncodingErrorKind::InvalidUtf8 => write!(f, "invalid UTF-8 string"),
            EncodingErrorKind::LimitExceeded(limit) => write!(f, "{limit} limit exceeded"),
            EncodingErrorKind::IntegerOverflow => write!(f, "integer does not fit representation"),
            EncodingErrorKind::TrailingBytes => write!(f, "trailing bytes"),
        }
    }
}
impl std::error::Error for EncodingError {}

type R<T> = Result<T, EncodingError>;
fn error(offset: usize, kind: EncodingErrorKind) -> EncodingError {
    EncodingError { offset, kind }
}
fn limit(offset: usize, what: &'static str) -> EncodingError {
    error(offset, EncodingErrorKind::LimitExceeded(what))
}

struct Budget {
    remaining: usize,
}
impl Budget {
    fn new() -> Self {
        Self {
            remaining: MAX_ARTIFACT_NODES,
        }
    }
    fn charge(&mut self, n: usize, offset: usize) -> R<()> {
        self.remaining = self
            .remaining
            .checked_sub(n)
            .ok_or_else(|| limit(offset, "node and collection item"))?;
        Ok(())
    }
    fn enter(&mut self, depth: usize, offset: usize) -> R<()> {
        if depth > MAX_ARTIFACT_DEPTH {
            return Err(limit(offset, "nesting depth"));
        }
        self.charge(1, offset)
    }
}

/// Encode the complete ordered Program as canonical bytes, subject to the
/// same structural resource limits as decoding. No proof admission occurs.
pub fn encode_program(program: &Program) -> R<Vec<u8>> {
    let mut w = Writer {
        out: Vec::new(),
        budget: Budget::new(),
    };
    w.bytes(MAGIC)?;
    w.bytes(&ARTIFACT_VERSION.to_le_bytes())?;
    w.functions(&program.functions)?;
    Ok(w.out)
}

/// Decode exactly one canonical structural Program. All tags, lengths and
/// strings are checked before use; no stored verifier token exists.
pub fn decode_program(bytes: &[u8]) -> R<Program> {
    if bytes.len() > MAX_ARTIFACT_BYTES {
        return Err(limit(MAX_ARTIFACT_BYTES, "artifact byte"));
    }
    let mut r = Reader {
        input: bytes,
        pos: 0,
        budget: Budget::new(),
    };
    let magic = r.take(MAGIC.len())?;
    if magic != MAGIC {
        let i = magic
            .iter()
            .zip(MAGIC)
            .position(|(a, b)| a != b)
            .unwrap_or(0);
        return Err(error(i, EncodingErrorKind::InvalidHeader));
    }
    let at = r.pos;
    let version = u16::from_le_bytes(r.fixed()?);
    if version != ARTIFACT_VERSION {
        return Err(error(at, EncodingErrorKind::UnsupportedVersion(version)));
    }
    let functions = r.functions()?;
    if r.pos != bytes.len() {
        return Err(error(r.pos, EncodingErrorKind::TrailingBytes));
    }
    Ok(Program { functions })
}

struct Writer {
    out: Vec<u8>,
    budget: Budget,
}
impl Writer {
    fn bytes(&mut self, bytes: &[u8]) -> R<()> {
        let at = self.out.len();
        if at
            .checked_add(bytes.len())
            .is_none_or(|n| n > MAX_ARTIFACT_BYTES)
        {
            return Err(limit(at, "artifact byte"));
        }
        self.out.extend_from_slice(bytes);
        Ok(())
    }
    fn tag(&mut self, tag: u8) -> R<()> {
        self.bytes(&[tag])
    }
    fn flag(&mut self, b: bool) -> R<()> {
        self.tag(u8::from(b))
    }
    fn usize(&mut self, n: usize) -> R<()> {
        let value = u64::try_from(n)
            .map_err(|_| error(self.out.len(), EncodingErrorKind::IntegerOverflow))?;
        self.bytes(&value.to_le_bytes())
    }
    fn string(&mut self, value: &str) -> R<()> {
        if value.len() > MAX_ARTIFACT_STRING_BYTES {
            return Err(limit(self.out.len(), "string byte"));
        }
        self.usize(value.len())?;
        self.bytes(value.as_bytes())
    }
    fn enter(&mut self, depth: usize) -> R<()> {
        self.budget.enter(depth, self.out.len())
    }
    fn items<T>(&mut self, xs: &[T], max: usize, write: impl Fn(&mut Self, &T) -> R<()>) -> R<()> {
        let at = self.out.len();
        if xs.len() > max {
            return Err(limit(at, "collection length"));
        }
        self.budget.charge(xs.len(), at)?;
        self.usize(xs.len())?;
        for x in xs {
            write(self, x)?;
        }
        Ok(())
    }
    fn ids(&mut self, xs: &[usize]) -> R<()> {
        self.items(xs, MAX_ARTIFACT_NODES, |w, x| w.usize(*x))
    }
    fn strings(&mut self, xs: &[String]) -> R<()> {
        self.items(xs, MAX_ARTIFACT_NODES, |w, x| w.string(x))
    }
    fn types(&mut self, xs: &[Ty], depth: usize) -> R<()> {
        self.items(xs, MAX_ARTIFACT_NODES, |w, x| w.ty(x, depth))
    }
    fn exprs(&mut self, xs: &[Expr], depth: usize) -> R<()> {
        self.items(xs, MAX_ARTIFACT_NODES, |w, x| w.expr(x, depth))
    }
    fn optional_expr(&mut self, x: &Option<Expr>, depth: usize) -> R<()> {
        self.flag(x.is_some())?;
        if let Some(e) = x {
            self.expr(e, depth)?;
        }
        Ok(())
    }
    fn ty(&mut self, t: &Ty, depth: usize) -> R<()> {
        self.enter(depth)?;
        let d = depth + 1;
        match t {
            Ty::I8 => self.tag(0),
            Ty::I16 => self.tag(1),
            Ty::I32 => self.tag(2),
            Ty::I64 => self.tag(3),
            Ty::U8 => self.tag(4),
            Ty::U16 => self.tag(5),
            Ty::U32 => self.tag(6),
            Ty::U64 => self.tag(7),
            Ty::Bool => self.tag(8),
            Ty::Unit => self.tag(9),
            Ty::Array(elem, n) => {
                self.tag(10)?;
                self.ty(elem, d)?;
                self.usize(*n)
            }
            Ty::Slice(elem) => {
                self.tag(11)?;
                self.ty(elem, d)
            }
            Ty::Record { name, fields } => {
                self.tag(12)?;
                self.string(name)?;
                self.items(fields, MAX_ARTIFACT_NODES, |w, (n, t)| {
                    w.string(n)?;
                    w.ty(t, d)
                })
            }
            Ty::Enum { name, variants } => {
                self.tag(13)?;
                self.string(name)?;
                self.strings(variants)
            }
            Ty::Sum { name, variants } => {
                self.tag(14)?;
                self.string(name)?;
                self.items(variants, MAX_ARTIFACT_NODES, |w, (n, ts)| {
                    w.string(n)?;
                    w.types(ts, d)
                })
            }
            Ty::Ref { mutable, inner } => {
                self.tag(15)?;
                self.flag(*mutable)?;
                self.ty(inner, d)
            }
        }
    }
    fn expr(&mut self, e: &Expr, depth: usize) -> R<()> {
        self.enter(depth)?;
        let d = depth + 1;
        self.ty(&e.ty, d)?;
        match &e.kind {
            ExprKind::Int(n) => {
                self.tag(0)?;
                self.bytes(&n.to_le_bytes())
            }
            ExprKind::Bool(b) => {
                self.tag(1)?;
                self.flag(*b)
            }
            ExprKind::Unit => self.tag(2),
            ExprKind::Local(id) => {
                self.tag(3)?;
                self.usize(*id)
            }
            ExprKind::Result => self.tag(4),
            ExprKind::Old(id) => {
                self.tag(5)?;
                self.usize(*id)
            }
            ExprKind::Binary(op, l, r) => {
                self.tag(6)?;
                self.tag(bin_tag(*op))?;
                self.expr(l, d)?;
                self.expr(r, d)
            }
            ExprKind::Unary(op, x) => {
                self.tag(7)?;
                self.tag(un_tag(*op))?;
                self.expr(x, d)
            }
            ExprKind::Cast(x) => {
                self.tag(8)?;
                self.expr(x, d)
            }
            ExprKind::Record(xs) => {
                self.tag(9)?;
                self.exprs(xs, d)
            }
            ExprKind::Field(base, index) => {
                self.tag(10)?;
                self.expr(base, d)?;
                self.usize(*index)
            }
            ExprKind::EnumVariant(index) => {
                self.tag(11)?;
                self.usize(*index)
            }
            ExprKind::SumVariant { variant, fields } => {
                self.tag(12)?;
                self.usize(*variant)?;
                self.exprs(fields, d)
            }
            ExprKind::SumTag(x) => {
                self.tag(13)?;
                self.expr(x, d)
            }
            ExprKind::SumField {
                base,
                variant,
                field,
            } => {
                self.tag(14)?;
                self.expr(base, d)?;
                self.usize(*variant)?;
                self.usize(*field)
            }
            ExprKind::Index(base, index) => {
                self.tag(15)?;
                self.expr(base, d)?;
                self.expr(index, d)
            }
            ExprKind::SliceIndex {
                base,
                start,
                len,
                index,
            } => {
                self.tag(16)?;
                self.expr(base, d)?;
                self.expr(start, d)?;
                self.expr(len, d)?;
                self.expr(index, d)
            }
            ExprKind::Len(x) => {
                self.tag(17)?;
                self.expr(x, d)
            }
            ExprKind::Array(xs) => {
                self.tag(18)?;
                self.exprs(xs, d)
            }
            ExprKind::Borrow { mutable, local } => {
                self.tag(19)?;
                self.flag(*mutable)?;
                self.usize(*local)
            }
            ExprKind::BorrowSlice { local, start, len } => {
                self.tag(20)?;
                self.usize(*local)?;
                self.expr(start, d)?;
                self.expr(len, d)
            }
            ExprKind::BorrowSharedSubslice { parent, start, len } => {
                self.tag(24)?;
                self.usize(*parent)?;
                self.expr(start, d)?;
                self.expr(len, d)
            }
            ExprKind::BorrowExclusiveSubslice { parent, start, len } => {
                self.tag(25)?;
                self.usize(*parent)?;
                self.expr(start, d)?;
                self.expr(len, d)
            }
            ExprKind::ValueEq(a, b) => {
                self.tag(26)?;
                self.expr(a, d)?;
                self.expr(b, d)
            }
            ExprKind::Deref(x) => {
                self.tag(21)?;
                self.expr(x, d)
            }
            ExprKind::Quantifier {
                universal,
                local,
                lower,
                upper,
                body,
            } => {
                self.tag(22)?;
                self.flag(*universal)?;
                self.usize(*local)?;
                self.expr(lower, d)?;
                self.expr(upper, d)?;
                self.expr(body, d)
            }
            ExprKind::Fits { ty, value } => {
                self.tag(23)?;
                self.ty(ty, d)?;
                self.expr(value, d)
            }
        }
    }
    fn place(&mut self, p: &Place, depth: usize) -> R<()> {
        self.enter(depth)?;
        let d = depth + 1;
        match p {
            Place::Local(local) => {
                self.tag(0)?;
                self.usize(*local)
            }
            Place::Index { local, index } => {
                self.tag(1)?;
                self.usize(*local)?;
                self.expr(index, d)
            }
            Place::DerefIndex { local, index } => {
                self.tag(2)?;
                self.usize(*local)?;
                self.expr(index, d)
            }
            Place::Field { local, path } => {
                self.tag(3)?;
                self.usize(*local)?;
                self.ids(path)
            }
            Place::FieldIndex { local, path, index } => {
                self.tag(4)?;
                self.usize(*local)?;
                self.ids(path)?;
                self.expr(index, d)
            }
        }
    }
    fn span(&mut self, s: Span) -> R<()> {
        self.usize(s.start)?;
        self.usize(s.end)
    }
    fn stmt(&mut self, s: &Statement, depth: usize) -> R<()> {
        self.enter(depth)?;
        let d = depth + 1;
        match s {
            Statement::Call {
                dest,
                function,
                args,
            } => {
                self.tag(0)?;
                self.usize(*dest)?;
                self.string(function)?;
                self.exprs(args, d)
            }
            Statement::Assign { place, value } => {
                self.tag(1)?;
                self.place(place, d)?;
                self.expr(value, d)
            }
            Statement::Check {
                id,
                kind,
                predicate,
                span,
            } => {
                self.tag(2)?;
                self.bytes(&id.to_le_bytes())?;
                self.tag(check_tag(*kind))?;
                self.expr(predicate, d)?;
                self.span(*span)
            }
        }
    }
    fn term(&mut self, t: &Terminator, depth: usize) -> R<()> {
        self.enter(depth)?;
        match t {
            Terminator::Goto(id) => {
                self.tag(0)?;
                self.usize(*id)
            }
            Terminator::Branch {
                condition,
                then_block,
                else_block,
            } => {
                self.tag(1)?;
                self.expr(condition, depth + 1)?;
                self.usize(*then_block)?;
                self.usize(*else_block)
            }
            Terminator::Return(e) => {
                self.tag(2)?;
                self.expr(e, depth + 1)
            }
            Terminator::Unreachable => self.tag(3),
        }
    }
    fn local(&mut self, l: &Local, depth: usize) -> R<()> {
        self.enter(depth)?;
        self.string(&l.name)?;
        self.ty(&l.ty, depth + 1)?;
        self.flag(l.mutable)
    }
    fn block(&mut self, b: &BasicBlock, depth: usize) -> R<()> {
        self.enter(depth)?;
        let d = depth + 1;
        self.items(&b.statements, MAX_ARTIFACT_NODES, |w, s| w.stmt(s, d))?;
        self.term(&b.terminator, d)?;
        self.exprs(&b.invariants, d)?;
        self.optional_expr(&b.decreases, d)
    }
    fn function(&mut self, f: &Function) -> R<()> {
        self.enter(0)?;
        self.string(&f.name)?;
        self.items(&f.locals, MAX_ARTIFACT_NODES, |w, l| w.local(l, 1))?;
        self.ids(&f.params)?;
        self.ty(&f.ret, 1)?;
        self.usize(f.entry)?;
        self.items(&f.blocks, MAX_ARTIFACT_NODES, |w, b| w.block(b, 1))?;
        self.exprs(&f.requires, 1)?;
        self.exprs(&f.ensures, 1)?;
        self.flag(f.total)?;
        self.flag(f.verified)
    }
    fn functions(&mut self, fs: &[Function]) -> R<()> {
        self.items(fs, MAX_ARTIFACT_FUNCTIONS, Self::function)
    }
}

fn bin_tag(op: BinOp) -> u8 {
    match op {
        BinOp::Add => 0,
        BinOp::Sub => 1,
        BinOp::Mul => 2,
        BinOp::Div => 3,
        BinOp::Rem => 4,
        BinOp::Eq => 5,
        BinOp::Ne => 6,
        BinOp::Lt => 7,
        BinOp::Le => 8,
        BinOp::Gt => 9,
        BinOp::Ge => 10,
        BinOp::And => 11,
        BinOp::Or => 12,
        BinOp::BitAnd => 13,
        BinOp::BitOr => 14,
        BinOp::BitXor => 15,
        BinOp::Shl => 16,
        BinOp::Shr => 17,
    }
}
fn un_tag(op: UnOp) -> u8 {
    match op {
        UnOp::Not => 0,
        UnOp::Neg => 1,
        UnOp::BitNot => 2,
    }
}
fn check_tag(kind: CheckKind) -> u8 {
    match kind {
        CheckKind::Bounds => 0,
        CheckKind::Overflow => 1,
        CheckKind::Division => 2,
        CheckKind::Assertion => 3,
        CheckKind::Shift => 4,
    }
}

struct Reader<'a> {
    input: &'a [u8],
    pos: usize,
    budget: Budget,
}
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> R<&'a [u8]> {
        let at = self.pos;
        let end = at
            .checked_add(n)
            .ok_or_else(|| error(at, EncodingErrorKind::IntegerOverflow))?;
        let data = self
            .input
            .get(at..end)
            .ok_or_else(|| error(at, EncodingErrorKind::UnexpectedEof))?;
        self.pos = end;
        Ok(data)
    }
    fn fixed<const N: usize>(&mut self) -> R<[u8; N]> {
        // Slice length is guaranteed by take, without inspecting untrusted
        // bytes or assuming the platform's endian representation.
        let mut out = [0; N];
        out.copy_from_slice(self.take(N)?);
        Ok(out)
    }
    fn tag(&mut self) -> R<u8> {
        Ok(self.fixed::<1>()?[0])
    }
    fn tagged<T>(&mut self, domain: &'static str, decode: impl FnOnce(u8) -> Option<T>) -> R<T> {
        let at = self.pos;
        let tag = self.tag()?;
        decode(tag).ok_or_else(|| error(at, EncodingErrorKind::InvalidTag { domain, tag }))
    }
    fn flag(&mut self) -> R<bool> {
        self.tagged("boolean", |tag| match tag {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        })
    }
    fn usize(&mut self) -> R<usize> {
        let at = self.pos;
        let n = u64::from_le_bytes(self.fixed()?);
        usize::try_from(n).map_err(|_| error(at, EncodingErrorKind::IntegerOverflow))
    }
    fn string(&mut self) -> R<String> {
        let at = self.pos;
        let len = self.usize()?;
        if len > MAX_ARTIFACT_STRING_BYTES {
            return Err(limit(at, "string byte"));
        }
        let start = self.pos;
        let bytes = self.take(len)?;
        std::str::from_utf8(bytes)
            .map(str::to_owned)
            .map_err(|e| error(start + e.valid_up_to(), EncodingErrorKind::InvalidUtf8))
    }
    fn enter(&mut self, depth: usize) -> R<()> {
        self.budget.enter(depth, self.pos)
    }
    fn items<T>(&mut self, max: usize, read: impl Fn(&mut Self) -> R<T>) -> R<Vec<T>> {
        let at = self.pos;
        let len = self.usize()?;
        if len > max {
            return Err(limit(at, "collection length"));
        }
        self.budget.charge(len, at)?;
        // Every item in this version has at least one encoded byte. Reject
        // obviously impossible lengths before any allocation or loop.
        if len > self.input.len() - self.pos {
            return Err(error(self.pos, EncodingErrorKind::UnexpectedEof));
        }
        // No reserve/with_capacity from an encoded length. Only validated
        // individual items are retained. The shared budget bounds growth.
        let mut xs = Vec::new();
        for _ in 0..len {
            xs.push(read(self)?);
        }
        Ok(xs)
    }
    fn ids(&mut self) -> R<Vec<usize>> {
        self.items(MAX_ARTIFACT_NODES, Self::usize)
    }
    fn strings(&mut self) -> R<Vec<String>> {
        self.items(MAX_ARTIFACT_NODES, Self::string)
    }
    fn types(&mut self, depth: usize) -> R<Vec<Ty>> {
        self.items(MAX_ARTIFACT_NODES, |r| r.ty(depth))
    }
    fn exprs(&mut self, depth: usize) -> R<Vec<Expr>> {
        self.items(MAX_ARTIFACT_NODES, |r| r.expr(depth))
    }
    fn boxed_expr(&mut self, depth: usize) -> R<Box<Expr>> {
        Ok(Box::new(self.expr(depth)?))
    }
    fn boxed_ty(&mut self, depth: usize) -> R<Box<Ty>> {
        Ok(Box::new(self.ty(depth)?))
    }
    fn optional_expr(&mut self, depth: usize) -> R<Option<Expr>> {
        let present = self.tagged("optional expression", |tag| match tag {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        })?;
        if present {
            Ok(Some(self.expr(depth)?))
        } else {
            Ok(None)
        }
    }
    fn ty(&mut self, depth: usize) -> R<Ty> {
        self.enter(depth)?;
        let d = depth + 1;
        let at = self.pos;
        let tag = self.tag()?;
        Ok(match tag {
            0 => Ty::I8,
            1 => Ty::I16,
            2 => Ty::I32,
            3 => Ty::I64,
            4 => Ty::U8,
            5 => Ty::U16,
            6 => Ty::U32,
            7 => Ty::U64,
            8 => Ty::Bool,
            9 => Ty::Unit,
            10 => Ty::Array(self.boxed_ty(d)?, self.usize()?),
            11 => Ty::Slice(self.boxed_ty(d)?),
            12 => Ty::Record {
                name: self.string()?,
                fields: self.items(MAX_ARTIFACT_NODES, |r| Ok((r.string()?, r.ty(d)?)))?,
            },
            13 => Ty::Enum {
                name: self.string()?,
                variants: self.strings()?,
            },
            14 => Ty::Sum {
                name: self.string()?,
                variants: self.items(MAX_ARTIFACT_NODES, |r| Ok((r.string()?, r.types(d)?)))?,
            },
            15 => Ty::Ref {
                mutable: self.flag()?,
                inner: self.boxed_ty(d)?,
            },
            _ => {
                return Err(error(
                    at,
                    EncodingErrorKind::InvalidTag {
                        domain: "type",
                        tag,
                    },
                ));
            }
        })
    }
    fn expr(&mut self, depth: usize) -> R<Expr> {
        self.enter(depth)?;
        let d = depth + 1;
        let ty = self.ty(d)?;
        let at = self.pos;
        let tag = self.tag()?;
        let kind = match tag {
            0 => ExprKind::Int(i128::from_le_bytes(self.fixed()?)),
            1 => ExprKind::Bool(self.flag()?),
            2 => ExprKind::Unit,
            3 => ExprKind::Local(self.usize()?),
            4 => ExprKind::Result,
            5 => ExprKind::Old(self.usize()?),
            6 => ExprKind::Binary(
                self.tagged("binary operator", decode_bin)?,
                self.boxed_expr(d)?,
                self.boxed_expr(d)?,
            ),
            7 => ExprKind::Unary(
                self.tagged("unary operator", decode_un)?,
                self.boxed_expr(d)?,
            ),
            8 => ExprKind::Cast(self.boxed_expr(d)?),
            9 => ExprKind::Record(self.exprs(d)?),
            10 => ExprKind::Field(self.boxed_expr(d)?, self.usize()?),
            11 => ExprKind::EnumVariant(self.usize()?),
            12 => ExprKind::SumVariant {
                variant: self.usize()?,
                fields: self.exprs(d)?,
            },
            13 => ExprKind::SumTag(self.boxed_expr(d)?),
            14 => ExprKind::SumField {
                base: self.boxed_expr(d)?,
                variant: self.usize()?,
                field: self.usize()?,
            },
            15 => ExprKind::Index(self.boxed_expr(d)?, self.boxed_expr(d)?),
            16 => ExprKind::SliceIndex {
                base: self.boxed_expr(d)?,
                start: self.boxed_expr(d)?,
                len: self.boxed_expr(d)?,
                index: self.boxed_expr(d)?,
            },
            17 => ExprKind::Len(self.boxed_expr(d)?),
            18 => ExprKind::Array(self.exprs(d)?),
            19 => ExprKind::Borrow {
                mutable: self.flag()?,
                local: self.usize()?,
            },
            20 => ExprKind::BorrowSlice {
                local: self.usize()?,
                start: self.boxed_expr(d)?,
                len: self.boxed_expr(d)?,
            },
            21 => ExprKind::Deref(self.boxed_expr(d)?),
            22 => ExprKind::Quantifier {
                universal: self.flag()?,
                local: self.usize()?,
                lower: self.boxed_expr(d)?,
                upper: self.boxed_expr(d)?,
                body: self.boxed_expr(d)?,
            },
            23 => ExprKind::Fits {
                ty: self.ty(d)?,
                value: self.boxed_expr(d)?,
            },
            24 => ExprKind::BorrowSharedSubslice {
                parent: self.usize()?,
                start: self.boxed_expr(d)?,
                len: self.boxed_expr(d)?,
            },
            25 => ExprKind::BorrowExclusiveSubslice {
                parent: self.usize()?,
                start: self.boxed_expr(d)?,
                len: self.boxed_expr(d)?,
            },
            26 => ExprKind::ValueEq(self.boxed_expr(d)?, self.boxed_expr(d)?),
            _ => {
                return Err(error(
                    at,
                    EncodingErrorKind::InvalidTag {
                        domain: "expression",
                        tag,
                    },
                ));
            }
        };
        Ok(Expr { ty, kind })
    }
    fn place(&mut self, depth: usize) -> R<Place> {
        self.enter(depth)?;
        let d = depth + 1;
        let at = self.pos;
        let tag = self.tag()?;
        Ok(match tag {
            0 => Place::Local(self.usize()?),
            1 => Place::Index {
                local: self.usize()?,
                index: self.expr(d)?,
            },
            2 => Place::DerefIndex {
                local: self.usize()?,
                index: self.expr(d)?,
            },
            3 => Place::Field {
                local: self.usize()?,
                path: self.ids()?,
            },
            4 => Place::FieldIndex {
                local: self.usize()?,
                path: self.ids()?,
                index: self.expr(d)?,
            },
            _ => {
                return Err(error(
                    at,
                    EncodingErrorKind::InvalidTag {
                        domain: "place",
                        tag,
                    },
                ));
            }
        })
    }
    fn span(&mut self) -> R<Span> {
        Ok(Span {
            start: self.usize()?,
            end: self.usize()?,
        })
    }
    fn stmt(&mut self, depth: usize) -> R<Statement> {
        self.enter(depth)?;
        let d = depth + 1;
        let at = self.pos;
        let tag = self.tag()?;
        Ok(match tag {
            0 => Statement::Call {
                dest: self.usize()?,
                function: self.string()?,
                args: self.exprs(d)?,
            },
            1 => Statement::Assign {
                place: self.place(d)?,
                value: self.expr(d)?,
            },
            2 => Statement::Check {
                id: u32::from_le_bytes(self.fixed()?),
                kind: self.tagged("check kind", decode_check)?,
                predicate: self.expr(d)?,
                span: self.span()?,
            },
            _ => {
                return Err(error(
                    at,
                    EncodingErrorKind::InvalidTag {
                        domain: "statement",
                        tag,
                    },
                ));
            }
        })
    }
    fn term(&mut self, depth: usize) -> R<Terminator> {
        self.enter(depth)?;
        let at = self.pos;
        let tag = self.tag()?;
        Ok(match tag {
            0 => Terminator::Goto(self.usize()?),
            1 => Terminator::Branch {
                condition: self.expr(depth + 1)?,
                then_block: self.usize()?,
                else_block: self.usize()?,
            },
            2 => Terminator::Return(self.expr(depth + 1)?),
            3 => Terminator::Unreachable,
            _ => {
                return Err(error(
                    at,
                    EncodingErrorKind::InvalidTag {
                        domain: "terminator",
                        tag,
                    },
                ));
            }
        })
    }
    fn local(&mut self, depth: usize) -> R<Local> {
        self.enter(depth)?;
        Ok(Local {
            name: self.string()?,
            ty: self.ty(depth + 1)?,
            mutable: self.flag()?,
        })
    }
    fn block(&mut self, depth: usize) -> R<BasicBlock> {
        self.enter(depth)?;
        let d = depth + 1;
        Ok(BasicBlock {
            statements: self.items(MAX_ARTIFACT_NODES, |r| r.stmt(d))?,
            terminator: self.term(d)?,
            invariants: self.exprs(d)?,
            decreases: self.optional_expr(d)?,
        })
    }
    fn function(&mut self) -> R<Function> {
        self.enter(0)?;
        Ok(Function {
            name: self.string()?,
            locals: self.items(MAX_ARTIFACT_NODES, |r| r.local(1))?,
            params: self.ids()?,
            ret: self.ty(1)?,
            entry: self.usize()?,
            blocks: self.items(MAX_ARTIFACT_NODES, |r| r.block(1))?,
            requires: self.exprs(1)?,
            ensures: self.exprs(1)?,
            total: self.flag()?,
            verified: self.flag()?,
        })
    }
    fn functions(&mut self) -> R<Vec<Function>> {
        self.items(MAX_ARTIFACT_FUNCTIONS, Self::function)
    }
}

fn decode_bin(tag: u8) -> Option<BinOp> {
    Some(match tag {
        0 => BinOp::Add,
        1 => BinOp::Sub,
        2 => BinOp::Mul,
        3 => BinOp::Div,
        4 => BinOp::Rem,
        5 => BinOp::Eq,
        6 => BinOp::Ne,
        7 => BinOp::Lt,
        8 => BinOp::Le,
        9 => BinOp::Gt,
        10 => BinOp::Ge,
        11 => BinOp::And,
        12 => BinOp::Or,
        13 => BinOp::BitAnd,
        14 => BinOp::BitOr,
        15 => BinOp::BitXor,
        16 => BinOp::Shl,
        17 => BinOp::Shr,
        _ => return None,
    })
}
fn decode_un(tag: u8) -> Option<UnOp> {
    Some(match tag {
        0 => UnOp::Not,
        1 => UnOp::Neg,
        2 => UnOp::BitNot,
        _ => return None,
    })
}
fn decode_check(tag: u8) -> Option<CheckKind> {
    Some(match tag {
        0 => CheckKind::Bounds,
        1 => CheckKind::Overflow,
        2 => CheckKind::Division,
        3 => CheckKind::Assertion,
        4 => CheckKind::Shift,
        _ => return None,
    })
}

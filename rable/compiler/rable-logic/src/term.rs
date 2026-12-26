//! Typed SMT terms. Rable scalars have mathematical-Int denotations with explicit
//! representation constraints at every executable operation. Fixed arrays are
//! represented extensionally (including zero-length arrays), never via an
//! unconstrained "out of bounds" value usable on an executable path.
use rable_mir::{BinOp as B, Expr, ExprKind as E, Local, MAX_SHARED_SLICE_LEN, Ty, UnOp};
pub(super) type Res<T> = Result<T, String>;
pub(super) const MAX_CELLS: usize = 256;
const MAX_TERM: usize = 128 * 1024;
#[derive(Clone, Debug)]
pub(super) enum Repr {
    Atom(String),
    // A finite operation has both its mathematical integer
    // interpretation and the exact canonical declared-width BV term.
    // The independent operand-domain guards still accompany the value.
    Word {
        integer: String,
        bits: String,
    },
    Unit,
    Array(Vec<Term>),
    BorrowedArray(Box<Term>),
    Slice {
        backing: Box<Term>,
        start: Box<Term>,
        len: Box<Term>,
    },
    Record(Vec<Term>),
    Sum {
        tag: Box<Term>,
        slots: Vec<Term>,
    },
}
#[derive(Clone, Debug)]
pub(super) struct Term {
    pub ty: Ty,
    pub repr: Repr,
}
impl Term {
    pub fn a(ty: Ty, s: impl Into<String>) -> Self {
        Self {
            ty,
            repr: Repr::Atom(s.into()),
        }
    }
    fn unit() -> Self {
        Self {
            ty: Ty::Unit,
            repr: Repr::Unit,
        }
    }
    pub fn atom(&self) -> Res<&str> {
        match &self.repr {
            Repr::Atom(s) | Repr::Word { integer: s, .. } => Ok(s),
            _ => Err("expected scalar term".into()),
        }
    }
    pub fn array(&self) -> Res<&[Term]> {
        if let Repr::Array(a) = &self.repr {
            Ok(a)
        } else {
            Err("expected fixed-size array".into())
        }
    }
    pub fn record(&self) -> Res<&[Term]> {
        if let Repr::Record(values) = &self.repr {
            Ok(values)
        } else {
            Err("expected record value".into())
        }
    }
    pub fn sum(&self) -> Res<(&Term, &[Term])> {
        match &self.repr {
            Repr::Sum { tag, slots } => Ok((tag, slots)),
            _ => Err("expected sum value".into()),
        }
    }
    fn checked(self, ty: &Ty) -> Res<Self> {
        if &self.ty != ty {
            return Err("ill-typed MIR expression".into());
        }
        if matches!(&self.repr, Repr::Atom(s) if s.len()>MAX_TERM)
            || matches!(&self.repr,Repr::Word{integer,bits} if integer.len()>MAX_TERM || bits.len()>MAX_TERM)
        {
            return Err("symbolic expression size limit".into());
        }
        if matches!(self.repr, Repr::Word { .. }) && !integer(ty) {
            return Err("finite word requires an exact integer type".into());
        }
        Ok(self)
    }
}
pub(super) fn integer(ty: &Ty) -> bool {
    ty.is_integer()
}
pub(super) fn enum_range(ty: &Ty, s: &str) -> Res<String> {
    let n = crate::calls::enum_variants(ty)
        .ok_or("invalid enum domain")?
        .len();
    Ok(format!("(and (<= 0 {s}) (< {s} {n}))"))
}
pub(super) fn range(ty: &Ty, s: &str) -> Res<String> {
    let (lo, hi) = ty.integer_bounds().ok_or("expected integer range")?;
    let (a, b) = (numeral(lo), numeral(hi));
    Ok(format!("(and (<= {a} {s}) (<= {s} {b}))"))
}
fn numeral(n: i128) -> String {
    if n < 0 {
        format!("(- {})", n.unsigned_abs())
    } else {
        n.to_string()
    }
}
/// Recognize only exact SMT numeral atoms emitted by this evaluator.
/// Mathematical overflow of host i128 simply leaves the SMT expression
/// intact; execution-mode representability guards are still generated.
fn integer_numeral(s: &str) -> Option<i128> {
    if let Ok(n) = s.parse::<i128>() {
        return Some(n);
    }
    s.strip_prefix("(- ")?
        .strip_suffix(')')?
        .parse::<i128>()
        .ok()?
        .checked_neg()
}
fn add_sub_numerals(x: &str, y: &str, subtract: bool) -> Option<String> {
    let a = integer_numeral(x)?;
    let b = integer_numeral(y)?;
    let result = if subtract {
        a.checked_sub(b)?
    } else {
        a.checked_add(b)?
    };
    Some(numeral(result))
}
/// Convert a proven-representable mathematical integer to its exact
/// declared finite word, perform the bitvector operation, and interpret
/// the result mathematically in the original type. The caller must prove
/// operand representability (and shift count validity) independently.
fn as_word(t: &Term, width: u32) -> Res<String> {
    // At the same declared width, converting the signed/unsigned
    // interpretation back into bits is exactly the original word.
    if t.ty.integer_width() == Some(width)
        && let Repr::Word { bits, .. } = &t.repr
    {
        return Ok(bits.clone());
    }
    Ok(format!("((_ int2bv {width}) {})", t.atom()?))
}
/// For a representable finite word, complement is max-x for an
/// unsigned word and -1-x for a signed word. This exact arithmetic
/// identity avoids a mixed Int/BV round trip without dropping the
/// independently generated operand-domain proof.
fn complement_word(t: &Term) -> Res<Term> {
    let all_ones = word_all_ones(&t.ty)?;
    let width = t.ty.integer_width().ok_or("integer word type required")?;
    Term {
        ty: t.ty.clone(),
        repr: Repr::Word {
            integer: format!("(- {all_ones} {})", t.atom()?),
            bits: format!("(bvnot {})", as_word(t, width)?),
        },
    }
    .checked(&t.ty)
}
fn word_all_ones(ty: &Ty) -> Res<String> {
    let (_, max) = ty.integer_bounds().ok_or("integer word type required")?;
    Ok(numeral(if ty.is_signed_integer() { -1 } else { max }))
}
/// Exact finite identities on representable same-type words. Textual
/// equality here denotes the same generated SMT term; no arbitrary
/// equivalence or range fact is guessed. All operand/shift guards have
/// already been emitted, even where an operand's bits become irrelevant.
fn word_identity(op: B, a: &Term, b: &Term) -> Res<Option<Term>> {
    let x = a.atom()?;
    let y = b.atom()?;
    let ones = word_all_ones(&a.ty)?;
    let constant = |s: &str| Term::a(a.ty.clone(), s);
    Ok(match op {
        B::BitAnd if x == "0" || y == "0" => Some(constant("0")),
        B::BitAnd if x == ones => Some(b.clone()),
        B::BitAnd if y == ones || x == y => Some(a.clone()),
        B::BitOr if x == ones || y == ones => Some(constant(&ones)),
        B::BitOr | B::BitXor if x == "0" => Some(b.clone()),
        B::BitOr | B::BitXor if y == "0" => Some(a.clone()),
        B::BitOr if x == y => Some(a.clone()),
        B::BitXor if x == y => Some(constant("0")),
        B::BitXor if x == ones => Some(complement_word(b)?),
        B::BitXor if y == ones => Some(complement_word(a)?),
        B::Shl | B::Shr if y == "0" => Some(a.clone()),
        _ => None,
    })
}
fn interpret_word(ty: &Ty, word: &str) -> Res<Term> {
    let width = ty.integer_width().ok_or("integer word type required")?;
    let value = if ty.is_signed_integer() {
        let sign = width - 1;
        let modulus = 1u128 << width;
        format!(
            "(let ((word {word})) (ite (= ((_ extract {sign} {sign}) word) #b1) (- (bv2int word) {modulus}) (bv2int word)))"
        )
    } else {
        format!("(bv2int {word})")
    };
    Term {
        ty: ty.clone(),
        repr: Repr::Word {
            integer: value,
            bits: word.to_owned(),
        },
    }
    .checked(ty)
}
pub(super) fn conjunction(xs: &[String]) -> String {
    match xs {
        [] => "true".into(),
        [x] => x.clone(),
        x => format!("(and {})", x.join(" ")),
    }
}
fn scalar_eq(a: &Term, b: &Term) -> Res<String> {
    if a.ty != b.ty {
        return Err("equality type mismatch".into());
    }
    // Complement and the exact identities may already provide a pure
    // mathematical integer interpretation. In that case preserve
    // ordinary integer equality rather than introducing an unnecessary
    // mixed-theory conversion. Both representations are exact; this
    // tests only the generated expression shape, not a proof fact.
    if (matches!(a.repr, Repr::Word { .. }) || matches!(b.repr, Repr::Word { .. }))
        && let (Ok(x), Ok(y)) = (a.atom(), b.atom())
        && !x.contains("bv2int")
        && !y.contains("bv2int")
    {
        return Ok(format!("(= {x} {y})"));
    }
    match (&a.repr, &b.repr) {
        (Repr::Word { bits: a, .. }, Repr::Word { bits: b, .. }) => {
            // Fixed width and signedness agree (checked above), so the
            // mathematical interpretation is injective on its bits.
            Ok(format!("(= {a} {b})"))
        }
        (Repr::Word { bits, .. }, Repr::Atom(_)) | (Repr::Atom(_), Repr::Word { bits, .. }) => {
            // A plain mathematical expression may lie outside its
            // annotated machine type. Comparing modulo the word width
            // would be wrong in that case. Equality with a finite word
            // is then false, not undefined: conjoin the exact range
            // predicate with bitvector equality rather than adding a
            // new definedness obligation for the plain expression.
            let plain = if matches!(a.repr, Repr::Word { .. }) {
                b
            } else {
                a
            };
            // Selection and stores may intentionally forget word metadata
            // while retaining a conditional mathematical interpretation.
            // Re-encoding such an expression would introduce a nested
            // int2bv(bv2int(...)) under the conditional and a duplicated
            // range test. Compare the original exact integers instead.
            if plain.atom()?.contains("bv2int") {
                return Ok(format!("(= {} {})", a.atom()?, b.atom()?));
            }
            let width = plain
                .ty
                .integer_width()
                .ok_or("finite word comparison requires integer type")?;
            Ok(format!(
                "(and {} (= {bits} {}))",
                range(&plain.ty, plain.atom()?)?,
                as_word(plain, width)?
            ))
        }
        (Repr::Unit, Repr::Unit) => Ok("true".into()),
        (Repr::Array(_), Repr::Array(_)) if matches!(&a.ty,Ty::Array(elem,_) if matches!(elem.as_ref(),Ty::Record {..})) => {
            Err("whole-record array equality is unsupported".into())
        }
        (Repr::Array(aa), Repr::Array(bb)) if aa.len() == bb.len() => Ok(conjunction(
            &aa.iter()
                .zip(bb)
                .map(|(x, y)| scalar_eq(x, y))
                .collect::<Res<Vec<_>>>()?,
        )),
        (Repr::Sum { tag: ta, slots: sa }, Repr::Sum { tag: tb, slots: sb })
            if sa.len() == sb.len() =>
        {
            if a.ty.sum_layout().is_none_or(|layout| !layout.scalar_only) {
                return Err("aggregate sum equality is unsupported".into());
            }
            let mut eqs = vec![scalar_eq(ta, tb)?];
            for (x, y) in sa.iter().zip(sb) {
                eqs.push(scalar_eq(x, y)?);
            }
            Ok(conjunction(&eqs))
        }
        _ => Ok(format!("(= {} {})", a.atom()?, b.atom()?)),
    }
}
/// Compare the exact closed value tree, not flattened words or hidden
/// identity. Operand evaluation has already produced all definedness
/// guards. Charge each recursive node to the existing translation budget.
fn owned_value_eq(a: &Term, b: &Term, ty: &Ty, budget: &std::cell::Cell<usize>) -> Res<String> {
    budget.set(
        budget
            .get()
            .checked_sub(1)
            .ok_or("expression translation work limit")?,
    );
    if &a.ty != ty || &b.ty != ty {
        return Err("owned value equality type mismatch".into());
    }
    let expression = match ty {
        t if crate::calls::scalar(t) => {
            a.atom()?;
            b.atom()?;
            scalar_eq(a, b)?
        }
        Ty::Record { .. } => {
            let fields = crate::calls::record_fields(ty).ok_or("invalid owned equality record")?;
            let aa = a.record()?;
            let bb = b.record()?;
            if aa.len() != fields.len() || bb.len() != fields.len() {
                return Err("owned equality record shape mismatch".into());
            }
            let mut eqs = Vec::new();
            for ((x, y), (_, field)) in aa.iter().zip(bb).zip(fields) {
                eqs.push(owned_value_eq(x, y, field, budget)?);
            }
            bounded_value_eq_conjunction(&eqs)?
        }
        Ty::Array(elem, n) => {
            let aa = a.array()?;
            let bb = b.array()?;
            if aa.len() != *n || bb.len() != *n || *n > MAX_CELLS {
                return Err("owned equality array shape mismatch".into());
            }
            let mut eqs = Vec::new();
            for (x, y) in aa.iter().zip(bb) {
                eqs.push(owned_value_eq(x, y, elem, budget)?);
            }
            bounded_value_eq_conjunction(&eqs)?
        }
        _ => return Err("unsupported owned equality leaf type".into()),
    };
    if expression.len() > MAX_TERM {
        return Err("symbolic expression size limit".into());
    }
    Ok(expression)
}

fn bounded_value_eq_conjunction(eqs: &[String]) -> Res<String> {
    let bytes = eqs
        .iter()
        .try_fold(7usize, |n, e| n.checked_add(e.len() + 1))
        .ok_or("symbolic expression size limit")?;
    if bytes > MAX_TERM {
        return Err("symbolic expression size limit".into());
    }
    Ok(conjunction(eqs))
}

pub(super) fn choose(cond: &str, a: &Term, b: &Term) -> Res<Term> {
    if a.ty != b.ty {
        return Err("ite type mismatch".into());
    }
    let ty = a.ty.clone();
    match (&a.repr, &b.repr) {
        (Repr::Unit, Repr::Unit) => Ok(Term::unit()),
        (Repr::Array(aa), Repr::Array(bb)) => {
            let Ty::Array(elem, n) = &ty else {
                return Err("conditional array type mismatch".into());
            };
            if aa.len() != *n
                || bb.len() != *n
                || aa.iter().chain(bb).any(|x| &x.ty != elem.as_ref())
            {
                return Err("conditional array shape mismatch".into());
            }
            Ok(Term {
                ty,
                repr: Repr::Array(
                    aa.iter()
                        .zip(bb)
                        .map(|(x, y)| choose(cond, x, y))
                        .collect::<Res<_>>()?,
                ),
            })
        }
        (Repr::Record(aa), Repr::Record(bb)) => {
            let fields =
                crate::calls::record_fields(&ty).ok_or("invalid conditional record layout")?;
            if aa.len() != fields.len()
                || bb.len() != fields.len()
                || fields
                    .iter()
                    .zip(aa)
                    .zip(bb)
                    .any(|(((_, t), a), b)| &a.ty != t || &b.ty != t)
            {
                return Err("conditional record shape mismatch".into());
            }
            Ok(Term {
                ty: ty.clone(),
                repr: Repr::Record(
                    aa.iter()
                        .zip(bb)
                        .map(|(x, y)| choose(cond, x, y))
                        .collect::<Res<_>>()?,
                ),
            })
        }
        _ => Term::a(
            ty.clone(),
            format!("(ite {cond} {} {})", a.atom()?, b.atom()?),
        )
        .checked(&ty),
    }
}
pub(super) fn valid_index(i: &Term, n: usize) -> Res<String> {
    if !matches!(i.ty, Ty::I64 | Ty::U64) {
        return Err("array index must be i64 or u64".into());
    }
    let s = i.atom()?;
    Ok(format!("(and (<= 0 {s}) (< {s} {n}))"))
}
pub(super) fn offset(start: &str, index: &str) -> String {
    if start == "0" {
        return index.to_owned();
    }
    if index == "0" {
        return start.to_owned();
    }
    // Quantifying a slice through its physical backing substitutes the
    // relative index as (physical - start). Cancel exactly this integer
    // expression so its projection selects one concrete backing cell.
    if let Some(physical) = index
        .strip_prefix("(- ")
        .and_then(|s| s.strip_suffix(')'))
        .and_then(|s| s.strip_suffix(&format!(" {start}")))
        .and_then(|s| s.parse::<u128>().ok())
    {
        return physical.to_string();
    }
    if let (Ok(s), Ok(i)) = (start.parse::<u128>(), index.parse::<u128>())
        && let Some(sum) = s.checked_add(i)
    {
        return sum.to_string();
    }
    format!("(+ {start} {index})")
}

/// Exact relative slice coordinate and its independent extent/bounds
/// obligation. The physical addition is mathematical, never wrapping.
pub(super) fn slice_coordinate(
    backing: &Term,
    start: &Term,
    len: &Term,
    index: &Term,
) -> Res<(Term, String)> {
    let Ty::Array(_, n) = &backing.ty else {
        return Err("invalid slice backing".into());
    };
    if *n > MAX_CELLS
        || backing.array()?.len() != *n
        || start.ty != Ty::U64
        || len.ty != Ty::U64
        || index.ty != Ty::U64
    {
        return Err("invalid slice coordinate shape".into());
    }
    let (s, l, i) = (start.atom()?, len.atom()?, index.atom()?);
    let at = offset(s, i);
    let guard = format!(
        "(and (<= 0 {s}) (<= 0 {l}) (<= {l} {MAX_SHARED_SLICE_LEN}) (<= (+ {s} {l}) {n}) (<= 0 {i}) (< {i} {l}) (< {at} {n}))"
    );
    Ok((Term::a(Ty::U64, at), guard))
}

/// Select a finite backing array element in the mathematical model. Its
/// caller must separately establish the domain of the index before this
/// conditional term is used. Even the empty-array default is unreachable
/// under a valid bound.
fn select_at(a: &Term, index: &str) -> Res<Term> {
    let values = a.array()?;
    let Ty::Array(elem, n) = &a.ty else {
        return Err("expected array".into());
    };
    if values.len() != *n {
        return Err("array symbolic shape mismatch".into());
    }
    // Select a concrete in-range cell directly. For an out-of-range
    // literal retain the guarded fallback, so the caller still produces
    // an actual failed bound obligation rather than an early Unknown.
    if let Ok(index) = index.parse::<usize>()
        && let Some(value) = values.get(index)
    {
        return value.clone().checked(elem);
    }
    let mut value = values
        .last()
        .cloned()
        .map(Ok)
        .unwrap_or_else(|| default_term(elem))?;
    for (j, x) in values.iter().enumerate().rev().skip(1) {
        value = choose(&format!("(= {index} {j})"), x, &value)?;
    }
    value.checked(elem)
}
/// Read an exact owned nested field by declaration indices; independently
/// validate the current symbolic tree's shape along the bounded path.
pub(super) fn record_field_at<'a>(root: &'a Term, path: &[usize]) -> Res<&'a Term> {
    let (_, terminal) = root
        .ty
        .record_field_path(path)
        .ok_or("invalid record field read path")?;
    let mut value = root;
    for &index in path {
        let fields =
            crate::calls::record_fields(&value.ty).ok_or("invalid record field read shape")?;
        let cells = value.record()?;
        if fields.len() != cells.len() || fields.iter().zip(cells).any(|((_, ty), v)| ty != &v.ty) {
            return Err("record field read value shape mismatch".into());
        }
        value = cells.get(index).ok_or("invalid record field read index")?;
    }
    if &value.ty != terminal {
        return Err("record field read terminal mismatch".into());
    }
    Ok(value)
}
/// Replace one exact owned nominal field path. The path consists of
/// declaration indices, not flattened ABI offsets. The shared layout
/// helper establishes its bounded shape and terminal type; the recursive
/// value update replaces only the selected immediate child at each level.
pub(super) fn replace_record_field(root: &Term, path: &[usize], value: &Term) -> Res<Term> {
    let (_, terminal) = root
        .ty
        .record_field_path(path)
        .ok_or("invalid record field update path")?;
    if terminal != &value.ty {
        return Err("record field update type mismatch".into());
    }
    fn update(current: &Term, path: &[usize], value: &Term) -> Res<Term> {
        let (&first, rest) = path.split_first().ok_or("empty record field update path")?;
        let fields =
            crate::calls::record_fields(&current.ty).ok_or("invalid record update layout")?;
        let mut values = current.record()?.to_vec();
        if fields.len() != values.len()
            || fields.iter().zip(&values).any(|((_, ty), v)| ty != &v.ty)
        {
            return Err("record update value shape mismatch".into());
        }
        let (_, expected) = fields
            .get(first)
            .ok_or("record update field index out of range")?;
        let child = values.get_mut(first).ok_or("record update field missing")?;
        *child = if rest.is_empty() {
            value.clone().checked(expected)?
        } else {
            update(child, rest, value)?.checked(expected)?
        };
        Ok(Term {
            ty: current.ty.clone(),
            repr: Repr::Record(values),
        })
    }
    update(root, path, value)
}
pub(super) fn store(a: &Term, i: &Term, v: &Term) -> Res<Term> {
    let Ty::Array(ty, n) = &a.ty else {
        return Err("expected array".into());
    };
    if a.array()?.len() != *n || a.array()?.iter().any(|cell| &cell.ty != ty.as_ref()) {
        return Err("store array shape mismatch".into());
    }
    if ty.as_ref() != &v.ty {
        return Err("store type mismatch".into());
    }
    // A concrete nonnegative index can update just one symbolic cell,
    // rather than constructing a redundant ite for every cell. The
    // independent bounds VC has already been proved in the caller.
    if let Ok(index) = i.atom()?.parse::<usize>() {
        let mut xs = a.array()?.to_vec();
        *xs.get_mut(index).ok_or("constant store out of bounds")? = v.clone();
        return Ok(Term {
            ty: a.ty.clone(),
            repr: Repr::Array(xs),
        });
    }
    let mut xs = vec![];
    for (j, old) in a.array()?.iter().enumerate() {
        xs.push(choose(&format!("(= {} {j})", i.atom()?), v, old)?);
    }
    Ok(Term {
        ty: a.ty.clone(),
        repr: Repr::Array(xs),
    })
}
/// Internal representation predicate for inactive sum payloads only. This is
/// intentionally not a language-level aggregate equality operation. Recurse
/// over exactly the declared owned tree, checking shape/type at every node.
pub(super) fn inactive_default_constraints(
    value: &Term,
    expected: &Ty,
    tag: &str,
    variant: usize,
    out: &mut Vec<String>,
) -> Res<()> {
    if &value.ty != expected {
        return Err("inactive payload type mismatch".into());
    }
    match expected {
        t if crate::calls::scalar(t) => {
            let zero = default_term(t)?;
            out.push(format!(
                "(or (= {tag} {variant}) (= {} {}))",
                value.atom()?,
                zero.atom()?
            ));
        }
        Ty::Sum { .. } => {
            let variants =
                crate::calls::sum_variants(expected).ok_or("invalid inactive sum layout")?;
            let (inner_tag, slots) = value.sum()?;
            if slots.len()
                != variants
                    .iter()
                    .map(|(_, fields)| fields.len())
                    .sum::<usize>()
            {
                return Err("inactive sum shape mismatch".into());
            }
            // Inactivity of this outer field zeros the complete inner
            // representation, not merely whichever payload the inner tag
            // happens to leave inactive. The outer guard is deliberately
            // retained for the inner tag and every recursively owned slot.
            inactive_default_constraints(inner_tag, &Ty::U64, tag, variant, out)?;
            for (slot, ty) in slots
                .iter()
                .zip(variants.iter().flat_map(|(_, fields)| fields))
            {
                inactive_default_constraints(slot, ty, tag, variant, out)?;
            }
        }
        Ty::Record { .. } => {
            let fields =
                crate::calls::record_fields(expected).ok_or("invalid inactive record layout")?;
            let vals = value.record()?;
            if vals.len() != fields.len() {
                return Err("inactive record shape mismatch".into());
            }
            for (v, (_, t)) in vals.iter().zip(fields) {
                inactive_default_constraints(v, t, tag, variant, out)?;
            }
        }
        Ty::Array(elem, n) if crate::calls::record_field_array(expected) => {
            let vals = value.array()?;
            if vals.len() != *n {
                return Err("inactive array shape mismatch".into());
            }
            for v in vals {
                inactive_default_constraints(v, elem, tag, variant, out)?;
            }
        }
        _ => return Err("unsupported inactive payload type".into()),
    }
    Ok(())
}
pub(super) fn default_term(ty: &Ty) -> Res<Term> {
    match ty {
        t if integer(t) => Ok(Term::a(t.clone(), "0")),
        Ty::Bool => Ok(Term::a(Ty::Bool, "false")),
        Ty::Enum { .. } if crate::calls::enum_variants(ty).is_some() => {
            Ok(Term::a(ty.clone(), "0"))
        }
        Ty::Unit => Ok(Term::unit()),
        Ty::Sum { .. } => Ok(Term {
            ty: ty.clone(),
            repr: Repr::Sum {
                tag: Box::new(Term::a(Ty::U64, "0")),
                slots: crate::calls::sum_variants(ty)
                    .ok_or("invalid sum layout")?
                    .iter()
                    .flat_map(|(_, fields)| fields)
                    .map(default_term)
                    .collect::<Res<_>>()?,
            },
        }),
        Ty::Record { .. } => Ok(Term {
            ty: ty.clone(),
            repr: Repr::Record(
                crate::calls::record_fields(ty)
                    .ok_or("invalid record layout")?
                    .iter()
                    .map(|(_, t)| default_term(t))
                    .collect::<Res<_>>()?,
            ),
        }),
        Ty::Array(t, n) if *n <= MAX_CELLS => Ok(Term {
            ty: ty.clone(),
            repr: Repr::Array(vec![default_term(t)?; *n]),
        }),
        _ => Err("unsupported array element type".into()),
    }
}
pub(super) struct Eval<'a> {
    pub locals: &'a [Local],
    pub current: &'a [Option<Term>],
    pub old: &'a [Option<Term>],
    pub result: Option<&'a Term>,
    pub finite_slice_quantifiers: bool,
}
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    Math,
    Exec,
}
impl Eval<'_> {
    pub fn value(&self, expr: &Expr, mode: Mode) -> Res<(Term, Vec<String>)> {
        let mut guards = vec![];
        // A shared visit budget bounds exact expansion as well as ordinary
        // recursive expression translation. Exhaustion is inconclusive.
        let budget = std::cell::Cell::new(200_000usize);
        let value = self.visit(expr, mode, &mut guards, &mut vec![], 0, &budget)?;
        Ok((value, guards))
    }
    fn visit(
        &self,
        e: &Expr,
        mode: Mode,
        g: &mut Vec<String>,
        bindings: &mut Vec<(usize, Term)>,
        depth: usize,
        budget: &std::cell::Cell<usize>,
    ) -> Res<Term> {
        budget.set(
            budget
                .get()
                .checked_sub(1)
                .ok_or("expression translation work limit")?,
        );
        if depth > 64 {
            return Err("expression nesting limit".into());
        }
        let mut sub =
            |e: &Expr, g: &mut Vec<String>| self.visit(e, mode, g, bindings, depth + 1, budget);
        let t = match &e.kind {
            E::Int(i) if integer(&e.ty) => {
                let (lo, hi) = e.ty.integer_bounds().ok_or("noninteger literal")?;
                if !(lo..=hi).contains(i) {
                    return Err("integer literal outside its declared representation".into());
                }
                let t = Term::a(e.ty.clone(), numeral(*i));
                if mode == Mode::Exec {
                    g.push(range(&t.ty, t.atom()?)?);
                }
                t
            }
            E::Bool(b) => Term::a(Ty::Bool, b.to_string()),
            E::EnumVariant(tag) => {
                let variants =
                    crate::calls::enum_variants(&e.ty).ok_or("invalid enum variant type")?;
                if *tag >= variants.len() {
                    return Err("enum variant tag out of range".into());
                }
                Term::a(e.ty.clone(), tag.to_string())
            }
            E::Unit => Term::unit(),
            E::Local(k) => bindings
                .iter()
                .rev()
                .find(|(i, _)| i == k)
                .map(|(_, x)| x)
                .or_else(|| self.current.get(*k).and_then(Option::as_ref))
                .ok_or("uninitialized or invalid local")?
                .clone(),
            E::Old(k) if mode == Mode::Math => self
                .old
                .get(*k)
                .and_then(Option::as_ref)
                .ok_or("old requires an initialized entry value")?
                .clone(),
            E::Result if mode == Mode::Math => self
                .result
                .ok_or("result used outside a postcondition")?
                .clone(),
            E::Array(xs) => {
                let Ty::Array(inner, n) = &e.ty else {
                    return Err("array expression type mismatch".into());
                };
                if *n != xs.len() || *n > MAX_CELLS {
                    return Err("unsupported array length".into());
                }
                let mut values = vec![];
                for x in xs {
                    values.push(sub(x, g)?.checked(inner)?);
                }
                Term {
                    ty: e.ty.clone(),
                    repr: Repr::Array(values),
                }
            }
            E::SumVariant { variant, fields } => {
                let variants = crate::calls::sum_variants(&e.ty).ok_or("invalid sum layout")?;
                let (_, active) = variants.get(*variant).ok_or("sum variant out of range")?;
                if active.len() != fields.len() {
                    return Err("sum constructor payload shape mismatch".into());
                }
                let mut slots = Vec::new();
                for (i, (_, expected)) in variants.iter().enumerate() {
                    if i == *variant {
                        for (x, t) in fields.iter().zip(expected) {
                            slots.push(sub(x, g)?.checked(t)?);
                        }
                    } else {
                        for t in expected {
                            slots.push(default_term(t)?);
                        }
                    }
                }
                Term {
                    ty: e.ty.clone(),
                    repr: Repr::Sum {
                        tag: Box::new(Term::a(Ty::U64, variant.to_string())),
                        slots,
                    },
                }
            }
            E::SumTag(base) => {
                let a = sub(base, g)?;
                let (tag, _) = a.sum()?;
                tag.clone().checked(&Ty::U64)?
            }
            E::SumField {
                base,
                variant,
                field,
            } => {
                let a = sub(base, g)?;
                let (offset, t) = crate::calls::sum_field(&a.ty, *variant, *field)
                    .ok_or("sum payload projection index out of range")?;
                let (tag, slots) = a.sum()?;
                g.push(format!("(= {} {variant})", tag.atom()?));
                slots
                    .get(offset)
                    .ok_or("sum payload slot missing")?
                    .clone()
                    .checked(t)?
            }
            E::Record(xs) => {
                let fields = crate::calls::record_fields(&e.ty)
                    .ok_or("invalid record constructor layout")?;
                if fields.len() != xs.len() {
                    return Err("record constructor shape mismatch".into());
                }
                let mut values = Vec::with_capacity(xs.len());
                for (x, (_, t)) in xs.iter().zip(fields) {
                    values.push(sub(x, g)?.checked(t)?);
                }
                Term {
                    ty: e.ty.clone(),
                    repr: Repr::Record(values),
                }
            }
            E::Field(base, index) => {
                let a = sub(base, g)?;
                let fields =
                    crate::calls::record_fields(&a.ty).ok_or("invalid record projection layout")?;
                let values = a.record()?;
                if values.len() != fields.len() {
                    return Err("record value shape mismatch".into());
                }
                let (_, ty) = fields
                    .get(*index)
                    .ok_or("record field index out of range")?;
                let v = values
                    .get(*index)
                    .ok_or("record field index out of range")?
                    .clone();
                v.checked(ty)?
            }
            E::Len(a) => {
                let a = sub(a, g)?;
                if let Repr::Slice { len, .. } = &a.repr {
                    if !matches!(a.ty, Ty::Slice(_)) {
                        return Err("length requires dereferenced slice".into());
                    }
                    len.as_ref().clone().checked(&Ty::U64)?
                } else {
                    Term::a(Ty::U64, a.array()?.len().to_string())
                }
            }
            E::Borrow { mutable, local } => {
                if mode != Mode::Exec {
                    return Err("borrow only allowed in executable call argument".into());
                }
                let (elem, n, exclusive) =
                    e.ty.borrowed_array().ok_or("invalid array borrow type")?;
                if *mutable != exclusive {
                    return Err("borrow mutability mismatch".into());
                }
                let array_ty = Ty::Array(Box::new(elem.clone()), n);
                let owner = self
                    .current
                    .get(*local)
                    .and_then(Option::as_ref)
                    .ok_or("uninitialized borrowed array owner")?
                    .clone()
                    .checked(&array_ty)?;
                if owner.array()?.len() != n {
                    return Err("borrowed owner shape mismatch".into());
                }
                Term {
                    ty: e.ty.clone(),
                    repr: Repr::BorrowedArray(Box::new(owner)),
                }
            }
            E::BorrowSharedSubslice { parent, start, len }
            | E::BorrowExclusiveSubslice { parent, start, len } => {
                if mode != Mode::Exec {
                    return Err("subslice only allowed as executable call argument".into());
                }
                let (elem, exclusive) = e.ty.borrowed_slice().ok_or("invalid subslice type")?;
                if exclusive != matches!(e.kind, E::BorrowExclusiveSubslice { .. }) {
                    return Err("subslice authority mode mismatch".into());
                }
                if self
                    .locals
                    .get(*parent)
                    .is_none_or(|decl| decl.mutable || decl.ty != e.ty)
                    || !crate::calls::captured_u64(self.locals, start)
                    || !crate::calls::captured_u64(self.locals, len)
                {
                    return Err("invalid subslice parent or captured coordinate".into());
                }
                let parent = self
                    .current
                    .get(*parent)
                    .and_then(Option::as_ref)
                    .ok_or("uninitialized subslice parent")?
                    .clone()
                    .checked(&e.ty)?;
                let Repr::Slice {
                    backing,
                    start: parent_start,
                    len: parent_len,
                } = parent.repr
                else {
                    return Err("subslice parent has no slice view".into());
                };
                let Ty::Array(t, n) = &backing.ty else {
                    return Err("subslice parent has no array backing".into());
                };
                if elem != t.as_ref()
                    || *n > MAX_CELLS
                    || backing.array()?.len() != *n
                    || parent_start.ty != Ty::U64
                    || parent_len.ty != Ty::U64
                {
                    return Err("subslice parent shape mismatch".into());
                }
                let start = sub(start, g)?.checked(&Ty::U64)?;
                let len = sub(len, g)?.checked(&Ty::U64)?;
                let (s, p, a, l) = (
                    parent_start.atom()?,
                    parent_len.atom()?,
                    start.atom()?,
                    len.atom()?,
                );
                // The relative bound is against the *active parent extent*,
                // not its physical backing. Absolute offsets are mathematical
                // sums, with fit established by the finite backing extent.
                let absolute = offset(s, a);
                g.push(format!("(and (<= 0 {s}) (<= 0 {p}) (<= {p} {MAX_SHARED_SLICE_LEN}) (<= (+ {s} {p}) {n}) (<= 0 {a}) (<= 0 {l}) (<= {l} {MAX_SHARED_SLICE_LEN}) (<= (+ {a} {l}) {p}) (<= {absolute} {n}) (<= (+ {absolute} {l}) {n}))"));
                Term {
                    ty: e.ty.clone(),
                    repr: Repr::Slice {
                        backing,
                        start: Box::new(Term::a(Ty::U64, absolute)),
                        len: Box::new(len),
                    },
                }
            }
            E::BorrowSlice { local, start, len } => {
                if mode != Mode::Exec {
                    return Err("slice borrow only allowed in executable call argument".into());
                }
                let (elem, exclusive) = e.ty.borrowed_slice().ok_or("invalid slice type")?;
                if exclusive && self.locals.get(*local).is_none_or(|l| !l.mutable) {
                    return Err("exclusive slice requires mutable owner".into());
                }
                let backing = self
                    .current
                    .get(*local)
                    .and_then(Option::as_ref)
                    .ok_or("uninitialized borrowed slice owner")?
                    .clone();
                let Ty::Array(t, n) = &backing.ty else {
                    return Err("slice requires fixed array backing".into());
                };
                if elem != t.as_ref() || *n > MAX_CELLS || backing.array()?.len() != *n {
                    return Err("slice backing element or shape mismatch".into());
                }
                let start = sub(start, g)?.checked(&Ty::U64)?;
                let len = sub(len, g)?.checked(&Ty::U64)?;
                let (s, l) = (start.atom()?, len.atom()?);
                g.push(format!("(and (<= 0 {s}) (<= 0 {l}) (<= {l} {MAX_SHARED_SLICE_LEN}) (<= (+ {s} {l}) {n}))"));
                Term {
                    ty: e.ty.clone(),
                    repr: Repr::Slice {
                        backing: Box::new(backing),
                        start: Box::new(start),
                        len: Box::new(len),
                    },
                }
            }
            E::Deref(reference) if reference.ty.borrowed_slice().is_some() => {
                let (elem, _) = reference
                    .ty
                    .borrowed_slice()
                    .ok_or("invalid slice reference")?;
                if !matches!(&e.ty, Ty::Slice(t) if t.as_ref()==elem) {
                    return Err("slice dereference element mismatch".into());
                }
                let x = sub(reference, g)?;
                let Repr::Slice { .. } = &x.repr else {
                    return Err("invalid slice view".into());
                };
                Term {
                    ty: e.ty.clone(),
                    repr: x.repr,
                }
            }
            E::Deref(reference) => {
                let (elem, n, _) = reference
                    .ty
                    .borrowed_array()
                    .ok_or("dereference requires borrowed array reference")?;
                let x = sub(reference, g)?;
                let Repr::BorrowedArray(owner) = x.repr else {
                    return Err("reference has no array backing".into());
                };
                let array_ty = Ty::Array(Box::new(elem.clone()), n);
                if e.ty != array_ty || owner.array()?.len() != n {
                    return Err("dereference result shape mismatch".into());
                }
                owner.checked(&array_ty)?
            }
            E::SliceIndex {
                base,
                start,
                len,
                index,
            } => {
                if mode != Mode::Math {
                    return Err("slice logical index is specification-only".into());
                }
                let backing = sub(base, g)?;
                let Ty::Array(elem, n) = &backing.ty else {
                    return Err("slice logical index requires fixed scalar array backing".into());
                };
                if !crate::calls::scalar(elem) || **elem != e.ty || *n > MAX_CELLS {
                    return Err("slice logical index backing or result type mismatch".into());
                }
                let s = sub(start, g)?.checked(&Ty::U64)?;
                let l = sub(len, g)?.checked(&Ty::U64)?;
                let i = sub(index, g)?.checked(&Ty::U64)?;
                let (s, l, i) = (s.atom()?, l.atom()?, i.atom()?);
                // Although annotated u64, mathematical expressions inside
                // specifications are unbounded. Check nonnegativity as well
                // as the complete borrow interval, relative slice index and
                // physical backing bound. The sum is mathematical, not wrap.
                let at = offset(s, i);
                g.push(format!("(and (<= 0 {s}) (<= 0 {l}) (<= 0 {i}) (<= (+ {s} {l}) {n}) (< {i} {l}) (< {at} {n}))"));
                select_at(&backing, &at)?
            }
            E::Index(a, i) => {
                let a = sub(a, g)?;
                let i = sub(i, g)?;
                if let Repr::Slice {
                    backing,
                    start,
                    len,
                } = &a.repr
                {
                    let Ty::Slice(elem) = &a.ty else {
                        return Err("index requires dereferenced slice".into());
                    };
                    let Ty::Array(t, n) = &backing.ty else {
                        return Err("invalid slice backing".into());
                    };
                    if elem != t
                        || elem.as_ref() != &e.ty
                        || i.ty != Ty::U64
                        || backing.array()?.len() != *n
                    {
                        return Err("slice index shape mismatch".into());
                    }
                    let (at, guard) = slice_coordinate(backing, start, len, &i)?;
                    g.push(guard);
                    select_at(backing, at.atom()?)?
                } else {
                    let vs = a.array()?;
                    g.push(valid_index(&i, vs.len())?);
                    select_at(&a, i.atom()?)?
                }
            }
            E::Cast(value) => {
                // Both machine and mathematical explicit casts are partial:
                // the source value is unchanged, and the target must contain
                // it. Machine mode additionally checks all source operations
                // in their original widths.
                if !integer(&e.ty) || !integer(&value.ty) {
                    return Err("cast requires integer source and target".into());
                }
                let v = sub(value, g)?;
                let repr = v.atom()?.to_owned();
                g.push(range(&e.ty, &repr)?);
                Term::a(e.ty.clone(), repr)
            }
            E::Fits { ty, value } => {
                if mode != Mode::Math || !integer(ty) || !integer(&value.ty) {
                    return Err("invalid use of Fits".into());
                }
                let v = self.visit(value, Mode::Math, g, bindings, depth + 1, budget)?;
                Term::a(Ty::Bool, range(ty, v.atom()?)?)
            }
            E::Unary(op, x) => {
                let a = sub(x, g)?;
                match op {
                    UnOp::Not if a.ty == Ty::Bool => {
                        Term::a(Ty::Bool, format!("(not {})", a.atom()?))
                    }
                    UnOp::BitNot if integer(&a.ty) && a.ty == e.ty => {
                        g.push(range(&a.ty, a.atom()?)?);
                        complement_word(&a)?
                    }
                    UnOp::Neg if a.ty.is_signed_integer() => {
                        let t = Term::a(a.ty, format!("(- {})", x_atom(&a.repr)?));
                        if mode == Mode::Exec {
                            g.push(range(&t.ty, t.atom()?)?);
                        }
                        t
                    }
                    _ => return Err("unary type mismatch".into()),
                }
            }
            E::Binary(op, x, y) => {
                let a = sub(x, g)?;
                let mut gy = vec![];
                let b = sub(y, &mut gy)?;
                if matches!(op, B::Shl | B::Shr) {
                    if !integer(&a.ty) || b.ty != Ty::U64 || a.ty != e.ty {
                        return Err("shift requires exact integer left/result and u64 count".into());
                    }
                } else if a.ty != b.ty {
                    return Err("binary operand types differ".into());
                }
                if matches!(op, B::And | B::Or) {
                    if a.ty != Ty::Bool {
                        return Err("logical operands must be bool".into());
                    }
                    let cond = if *op == B::And {
                        a.atom()?.to_string()
                    } else {
                        format!("(not {})", a.atom()?)
                    };
                    for v in gy {
                        g.push(format!("(=> {cond} {v})"));
                    }
                } else {
                    g.extend(gy);
                }
                match op {
                    B::Eq | B::Ne => {
                        let s = scalar_eq(&a, &b)?;
                        Term::a(
                            Ty::Bool,
                            if *op == B::Eq {
                                s
                            } else {
                                format!("(not {s})")
                            },
                        )
                    }
                    B::And | B::Or => Term::a(
                        Ty::Bool,
                        format!(
                            "({} {} {})",
                            if *op == B::And { "and" } else { "or" },
                            a.atom()?,
                            b.atom()?
                        ),
                    ),
                    B::BitAnd | B::BitOr | B::BitXor | B::Shl | B::Shr => {
                        if !integer(&a.ty) || e.ty != a.ty {
                            return Err("bitwise requires exact integer operands/result".into());
                        }
                        let width = a.ty.integer_width().ok_or("invalid finite word")?;
                        // Unlike ordinary unbounded specification
                        // arithmetic, finite word conversion is defined
                        // only inside each operand's declared domain.
                        g.push(range(&a.ty, a.atom()?)?);
                        let smt_op = match op {
                            B::Shl | B::Shr => {
                                let count = b.atom()?;
                                g.push(format!("(and (<= 0 {count}) (< {count} {width}))"));
                                if *op == B::Shl {
                                    "bvshl"
                                } else if a.ty.is_signed_integer() {
                                    "bvashr"
                                } else {
                                    "bvlshr"
                                }
                            }
                            B::BitAnd | B::BitOr | B::BitXor => {
                                if b.ty != a.ty {
                                    return Err("bitwise operand type mismatch".into());
                                }
                                g.push(range(&b.ty, b.atom()?)?);
                                match op {
                                    B::BitAnd => "bvand",
                                    B::BitOr => "bvor",
                                    B::BitXor => "bvxor",
                                    _ => unreachable!(),
                                }
                            }
                            _ => unreachable!(),
                        };
                        if let Some(simplified) = word_identity(*op, &a, &b)? {
                            simplified.checked(&a.ty)?
                        } else {
                            interpret_word(
                                &a.ty,
                                &format!(
                                    "({smt_op} {} {})",
                                    as_word(&a, width)?,
                                    as_word(&b, width)?
                                ),
                            )?
                        }
                    }
                    _ if !integer(&a.ty) => return Err("expected integer operands".into()),
                    B::Lt | B::Le | B::Gt | B::Ge => {
                        let o = match op {
                            B::Lt => "<",
                            B::Le => "<=",
                            B::Gt => ">",
                            _ => ">=",
                        };
                        Term::a(Ty::Bool, format!("({o} {} {})", a.atom()?, b.atom()?))
                    }
                    _ => {
                        let (x, y) = (a.atom()?, b.atom()?);
                        let s = match op {
                            B::Add => add_sub_numerals(x, y, false)
                                .unwrap_or_else(|| format!("(+ {x} {y})")),
                            B::Sub => add_sub_numerals(x, y, true)
                                .unwrap_or_else(|| format!("(- {x} {y})")),
                            B::Mul => format!("(* {x} {y})"),
                            B::Div | B::Rem => {
                                g.push(format!("(distinct {y} 0)"));
                                if mode == Mode::Exec && a.ty.is_signed_integer() {
                                    let (lo, _) =
                                        a.ty.integer_bounds().ok_or("signed division type")?;
                                    let min = numeral(lo);
                                    // The underlying machine's division/remainder
                                    // domain excludes the signed min/-1 pair at
                                    // every integer width, even when remainder is 0.
                                    g.push(format!("(not (and (= {x} {min}) (= {y} (- 1))))"));
                                }
                                // SMT integer div is Euclidean, Rable uses truncation toward zero.
                                let ax = format!("(ite (< {x} 0) (- {x}) {x})");
                                let ay = format!("(ite (< {y} 0) (- {y}) {y})");
                                let q = format!(
                                    "(let ((q (div {ax} {ay}))) (ite (= (< {x} 0) (< {y} 0)) q (- q)))"
                                );
                                if *op == B::Div {
                                    q
                                } else {
                                    format!("(- {x} (* {y} {q}))")
                                }
                            }
                            _ => return Err("unhandled arithmetic".into()),
                        };
                        if mode == Mode::Exec {
                            g.push(range(&a.ty, &s)?);
                        }
                        Term::a(a.ty, s)
                    }
                }
            }
            E::ValueEq(left, right) => {
                if mode != Mode::Math
                    || e.ty != Ty::Bool
                    || left.ty != right.ty
                    || !left.ty.proof_value_equality()
                {
                    return Err(
                        "owned value equality requires exact same admitted type in a specification"
                            .into(),
                    );
                }
                let a = sub(left, g)?;
                let b = sub(right, g)?;
                Term::a(Ty::Bool, owned_value_eq(&a, &b, &left.ty, budget)?)
            }
            E::Quantifier {
                universal,
                local,
                lower,
                upper,
                body,
            } if mode == Mode::Math => {
                let lo = sub(lower, g)?;
                let hi = sub(upper, g)?;
                let ty = &self
                    .locals
                    .get(*local)
                    .ok_or("invalid quantifier local")?
                    .ty;
                if !integer(ty) || lo.ty != *ty || hi.ty != *ty {
                    return Err("quantifier bound type mismatch".into());
                }
                // A direct dynamic-slice Len has a precisely bounded
                // domain by the shared ABI invariant, not merely its u64
                // annotation. When the lower endpoint is an exact
                // nonnegative literal, the quantified interval is equal
                // to a finite guarded disjunction/conjunction. Keep an
                // explicit extent VC to independently establish the fact
                // used by this translation before adopting its result.
                let lo_atom = lo.atom()?;
                let h = hi.atom()?;
                let literal_interval =
                    integer_numeral(lo_atom)
                        .zip(integer_numeral(h))
                        .and_then(|(first, last)| {
                            if last <= first {
                                Some((first, first, false))
                            } else if last
                                .checked_sub(first)
                                .is_some_and(|count| count <= MAX_SHARED_SLICE_LEN as i128)
                            {
                                Some((first, last, false))
                            } else {
                                None
                            }
                        });
                let bounded_slice_interval = if matches!(&upper.kind,E::Len(view) if matches!(view.ty,Ty::Slice(_)))
                    && h.strip_prefix('v').is_some_and(|tail| {
                        !tail.is_empty() && tail.bytes().all(|c| c.is_ascii_digit())
                    }) {
                    lo_atom.parse::<u128>().ok().map(|first| {
                        (
                            first.min(MAX_SHARED_SLICE_LEN as u128) as i128,
                            MAX_SHARED_SLICE_LEN as i128,
                            true,
                        )
                    })
                } else {
                    None
                };
                // A composed subview can have symbolic start and compound
                // length. Enumerate physical cells instead of relative
                // indices; j = physical-start is an order-preserving
                // bijection exactly when the displayed geometry holds.
                // This keeps same-view old/current reads direct selections
                // rather than rebuilding a 64-way selector for each j.
                let mut physical = None;
                if self.finite_slice_quantifiers
                    && let Ok(lower) = lo_atom.parse::<u128>()
                    && let E::Len(view) = &upper.kind
                    && matches!(view.ty, Ty::Slice(_))
                {
                    let projected = sub(view, g)?;
                    if let Repr::Slice {
                        backing,
                        start,
                        len,
                    } = &projected.repr
                        && let Ty::Array(_, capacity) = &backing.ty
                        && *capacity <= MAX_CELLS
                        && backing.array()?.len() == *capacity
                        && start.ty == Ty::U64
                        && len.ty == Ty::U64
                        && len.atom()? == h
                        && integer_numeral(start.atom()?).is_none()
                    {
                        let s = start.atom()?.to_owned();
                        physical = Some((s, *capacity, lower));
                    }
                }
                let physical_interval = physical
                    .as_ref()
                    .map(|(_, capacity, _)| (0, *capacity as i128, true));
                if self.finite_slice_quantifiers
                    && let Some((first, last, requires_cap)) = physical_interval
                        .or(literal_interval)
                        .or(bounded_slice_interval)
                {
                    // Try finite expansion privately. Its guards and
                    // temporary bound-variable environment are published
                    // only if the whole exact translation succeeds. A
                    // local size/work exhaustion falls back to the
                    // original quantified formula, without assuming
                    // anything about the interval or skipping obligations.
                    // Charge the actual attempted work to the overall
                    // budget, preserving capacity for symbolic fallback.
                    let available = budget.get();
                    let attempt_limit = (available / 2).min(20_000);
                    let attempt_budget = std::cell::Cell::new(attempt_limit);
                    let mut trial_bindings = bindings.clone();
                    let attempt = (|| -> Res<Option<(Term, String)>> {
                        let mut truth = Vec::with_capacity((last - first) as usize);
                        let mut truth_size = 0usize;
                        let mut defined = String::from("true");
                        // Build suffix definedness in reverse: if candidate
                        // k is inactive every later one is inactive. If
                        // active, establish its guards and require the
                        // suffix only while evaluation would continue.
                        for k in (first..last).rev() {
                            let numeral = numeral(k);
                            let (bound, active) = if let Some((s, _, lower)) = &physical {
                                (
                                    format!("(- {numeral} {s})"),
                                    format!(
                                        "(and (<= (+ {s} {lower}) {numeral}) (< {numeral} (+ {s} {h})))"
                                    ),
                                )
                            } else if requires_cap {
                                (numeral.clone(), format!("(< {numeral} {h})"))
                            } else {
                                (numeral, "true".into())
                            };
                            trial_bindings.push((*local, Term::a(ty.clone(), bound)));
                            let mut gb = vec![];
                            let b = self
                                .visit(
                                    body,
                                    mode,
                                    &mut gb,
                                    &mut trial_bindings,
                                    depth + 1,
                                    &attempt_budget,
                                )?
                                .checked(&Ty::Bool)?;
                            trial_bindings.pop();
                            let b = b.atom()?;
                            let clause = if *universal {
                                format!("(=> {active} {b})")
                            } else {
                                format!("(and {active} {b})")
                            };
                            truth_size = truth_size
                                .checked_add(clause.len() + 1)
                                .ok_or("finite quantifier size overflow")?;
                            if truth_size > MAX_TERM {
                                return Ok(None);
                            }
                            truth.push(clause);
                            if physical.is_some() {
                                // Physical enumeration can have inactive
                                // cells *before* the first active cell. Skip
                                // such a cell, rather than suppressing all
                                // later definedness obligations. A suffix is
                                // required when skipped OR when evaluation
                                // of an active body actually continues.
                                let guards = conjunction(&gb);
                                let continues = if *universal {
                                    b.to_owned()
                                } else {
                                    format!("(not {b})")
                                };
                                defined = format!(
                                    "(and (=> {active} {guards}) (=> (or (not {active}) {continues}) {defined}))"
                                );
                                if defined.len() > MAX_TERM {
                                    return Ok(None);
                                }
                            } else if !gb.is_empty() || defined != "true" {
                                let suffix = if defined == "true" {
                                    String::from("true")
                                } else {
                                    let continues = if *universal {
                                        b.to_owned()
                                    } else {
                                        format!("(not {b})")
                                    };
                                    format!("(=> {continues} {defined})")
                                };
                                defined =
                                    format!("(=> {active} (and {} {suffix}))", conjunction(&gb));
                                if defined.len() > MAX_TERM {
                                    return Ok(None);
                                }
                            }
                        }
                        truth.reverse();
                        let value = if *universal {
                            conjunction(&truth)
                        } else {
                            match truth.as_slice() {
                                [] => "false".into(),
                                [one] => one.clone(),
                                many => format!("(or {})", many.join(" ")),
                            }
                        };
                        Ok(Some((Term::a(Ty::Bool, value).checked(&e.ty)?, defined)))
                    })();
                    budget.set(available - (attempt_limit - attempt_budget.get()));
                    let finite = match attempt {
                        // These are translation resource failures only;
                        // propagate malformed shapes/types and unsupported
                        // operations unchanged.
                        Err(reason)
                            if matches!(
                                reason.as_str(),
                                "expression translation work limit"
                                    | "symbolic expression size limit"
                                    | "finite quantifier size overflow"
                            ) =>
                        {
                            None
                        }
                        other => other?,
                    };
                    if let Some((value, defined)) = finite {
                        if let Some((s, capacity, _)) = &physical {
                            g.push(format!("(and (<= 0 {s}) (<= 0 {h}) (<= {h} {MAX_SHARED_SLICE_LEN}) (<= (+ {s} {h}) {capacity}))"));
                        } else if requires_cap {
                            g.push(format!("(and (<= 0 {h}) (<= {h} {MAX_SHARED_SLICE_LEN}))"));
                        }
                        if defined != "true" {
                            g.push(defined);
                        }
                        return Ok(value);
                    }
                }
                let name = format!("q{depth}");
                let interval =
                    format!("(and (<= {} {name}) (< {name} {}))", lo.atom()?, hi.atom()?);
                bindings.push((*local, Term::a(ty.clone(), &name)));
                let mut gb = vec![];
                let b = self
                    .visit(body, mode, &mut gb, bindings, depth + 1, budget)?
                    .checked(&Ty::Bool)?;
                bindings.pop();
                if !gb.is_empty() {
                    // Quantifiers visit [lo, hi) in ascending order, stopping
                    // at the first witness/counterexample. Only bodies reached
                    // before that short circuit must be defined.
                    let p = format!("p{depth}");
                    let continues = if *universal {
                        b.atom()?.to_string()
                    } else {
                        format!("(not {})", b.atom()?)
                    };
                    let prior = format!(
                        "(forall (({p} Int)) (=> (and (<= {} {p}) (< {p} {name})) (let (({name} {p})) {continues})))",
                        lo.atom()?
                    );
                    g.push(format!(
                        "(forall (({name} Int)) (=> (and {interval} {prior}) {}))",
                        conjunction(&gb)
                    ));
                }
                let (q, o) = if *universal {
                    ("forall", "=>")
                } else {
                    ("exists", "and")
                };
                Term::a(
                    Ty::Bool,
                    format!("({q} (({name} Int)) ({o} {interval} {}))", b.atom()?),
                )
            }
            _ => return Err("expression not supported in this proof context".into()),
        };
        t.checked(&e.ty)
    }
}
fn x_atom(r: &Repr) -> Res<&str> {
    match r {
        Repr::Atom(x) | Repr::Word { integer: x, .. } => Ok(x),
        _ => Err("expected scalar".into()),
    }
}

#[cfg(test)]
mod physical_quantifier_tests {
    use super::*;
    use crate::solver::{self, Answer};

    fn expr(ty: Ty, kind: E) -> Expr {
        Expr { ty, kind }
    }

    fn u64_(value: i128) -> Expr {
        expr(Ty::U64, E::Int(value))
    }

    fn binary(ty: Ty, op: B, left: Expr, right: Expr) -> Expr {
        expr(ty, E::Binary(op, Box::new(left), Box::new(right)))
    }

    #[test]
    fn exact_physical_translation_matches_ordered_reference_including_inactive_prefix() {
        let data = [3, 9, 4, 9, 7];
        let elem = Ty::I64;
        let view_ty = Ty::Slice(Box::new(elem.clone()));
        let ref_ty = Ty::Ref {
            mutable: true,
            inner: Box::new(view_ty.clone()),
        };
        let locals = [
            Local {
                name: "r".into(),
                ty: ref_ty.clone(),
                mutable: false,
            },
            Local {
                name: "j".into(),
                ty: Ty::U64,
                mutable: false,
            },
        ];
        let view = expr(
            view_ty,
            E::Deref(Box::new(expr(ref_ty.clone(), E::Local(0)))),
        );
        let parent = Term {
            ty: ref_ty,
            repr: Repr::Slice {
                backing: Box::new(Term {
                    ty: Ty::Array(Box::new(elem.clone()), data.len()),
                    repr: Repr::Array(
                        data.iter()
                            .map(|n| Term::a(elem.clone(), n.to_string()))
                            .collect(),
                    ),
                }),
                start: Box::new(Term::a(Ty::U64, "s")),
                len: Box::new(Term::a(Ty::U64, "n")),
            },
        };
        let snapshot = [Some(parent), None];
        let context = Eval {
            locals: &locals,
            current: &snapshot,
            old: &snapshot,
            result: None,
            finite_slice_quantifiers: true,
        };
        // At j+1 the final active j is undefined. Whether that body is
        // reached depends on both polarity and preceding truth values;
        // inactive physical cells before s must never suppress it.
        for universal in [true, false] {
            for lower in [0, 1, 6] {
                for delta in [0, 1] {
                    let j = binary(Ty::U64, B::Add, expr(Ty::U64, E::Local(1)), u64_(delta));
                    let body = binary(
                        Ty::Bool,
                        B::Eq,
                        expr(elem.clone(), E::Index(Box::new(view.clone()), Box::new(j))),
                        expr(elem.clone(), E::Int(9)),
                    );
                    let e = expr(
                        Ty::Bool,
                        E::Quantifier {
                            universal,
                            local: 1,
                            lower: Box::new(u64_(lower)),
                            upper: Box::new(expr(Ty::U64, E::Len(Box::new(view.clone())))),
                            body: Box::new(body),
                        },
                    );
                    let (term, guards) = context.value(&e, Mode::Math).unwrap();
                    let truth = term.atom().unwrap();
                    let defined = conjunction(&guards);
                    assert!(!truth.contains("(forall") && !truth.contains("(exists"));
                    assert!(!defined.contains("(forall") && !defined.contains("(exists"));
                    let mut expected = Vec::new();
                    for start in 0..=data.len() {
                        for len in 0..=data.len() - start {
                            let mut result = Some(universal);
                            for index in lower as usize..len {
                                let actual = index + delta as usize;
                                if actual >= len {
                                    result = None;
                                    break;
                                }
                                let b = data[start + actual] == 9;
                                if universal != b {
                                    result = Some(b);
                                    break;
                                }
                            }
                            let observation = match result {
                                Some(result) => format!("(and g (= t {result}))"),
                                None => "(not g)".into(),
                            };
                            expected.push(format!(
                                "(=> (and (= s {start}) (= n {len})) {observation})"
                            ));
                        }
                    }
                    // The explicit geometry guard must also reject an invalid
                    // backing extent; shortcut truth cannot license it.
                    expected.push("(=> (and (= s 4) (= n 2)) (not g))".into());
                    let domain = format!(
                        "(or (and (<= 0 s) (<= 0 n) (<= (+ s n) {})) (and (= s 4) (= n 2)))",
                        data.len()
                    );
                    let query = format!(
                        "(set-option :timeout 2500)\n(set-option :rlimit 1500000)\n(declare-const s Int)\n(declare-const n Int)\n(define-fun t () Bool {truth})\n(define-fun g () Bool {defined})\n(assert {domain})\n(assert (not {}))\n(check-sat)\n",
                        conjunction(&expected),
                    );
                    assert!(
                        matches!(solver::solve(&query, &[], |_| {}), Answer::Unsat),
                        "universal={universal}, lower={lower}, delta={delta}"
                    );
                }
            }
        }
    }

    #[test]
    fn exact_offset_cancellation_requires_matching_subtrahend() {
        assert_eq!(offset("v1", "(- 3 v1)"), "3");
        assert_eq!(offset("(+ v1 v2)", "(- 7 (+ v1 v2))"), "7");
        assert_eq!(offset("v1", "(- 3 v10)"), "(+ v1 (- 3 v10))");
        assert_eq!(offset("v1", "(- v2 v1)"), "(+ v1 (- v2 v1))");
    }
}

#[cfg(test)]
mod nested_sum_default_tests {
    use super::*;

    fn sum(name: &str, variants: &[(&str, Vec<Ty>)]) -> Ty {
        Ty::Sum {
            name: name.into(),
            variants: variants
                .iter()
                .map(|(n, fs)| ((*n).into(), fs.clone()))
                .collect(),
        }
    }

    #[test]
    fn ancestor_inactivity_zeros_every_descendant_tag_and_leaf() {
        let leaf = sum(
            "Leaf",
            &[("First", vec![Ty::I8]), ("Second", vec![Ty::Bool])],
        );
        let middle = sum(
            "Middle",
            &[("Wrap", vec![leaf.clone()]), ("Fail", vec![Ty::U8])],
        );
        let symbolic_leaf = Term {
            ty: leaf.clone(),
            repr: Repr::Sum {
                tag: Box::new(Term::a(Ty::U64, "leaf_tag")),
                slots: vec![
                    Term::a(Ty::I8, "leaf_first"),
                    Term::a(Ty::Bool, "leaf_second"),
                ],
            },
        };
        let symbolic = Term {
            ty: middle.clone(),
            repr: Repr::Sum {
                tag: Box::new(Term::a(Ty::U64, "middle_tag")),
                slots: vec![symbolic_leaf, Term::a(Ty::U8, "middle_fail")],
            },
        };
        let mut constraints = vec![];
        inactive_default_constraints(&symbolic, &middle, "outer_tag", 1, &mut constraints).unwrap();
        assert_eq!(
            constraints,
            [
                "(or (= outer_tag 1) (= middle_tag 0))",
                "(or (= outer_tag 1) (= leaf_tag 0))",
                "(or (= outer_tag 1) (= leaf_first 0))",
                "(or (= outer_tag 1) (= leaf_second false))",
                "(or (= outer_tag 1) (= middle_fail 0))",
            ]
        );
        let zero = default_term(&middle).unwrap();
        let (tag, slots) = zero.sum().unwrap();
        assert_eq!(tag.atom().unwrap(), "0");
        let (leaf_tag, leaf_slots) = slots[0].sum().unwrap();
        assert_eq!(leaf_tag.atom().unwrap(), "0");
        assert_eq!(leaf_slots[0].atom().unwrap(), "0");
        assert_eq!(leaf_slots[1].atom().unwrap(), "false");
        assert_eq!(slots[1].atom().unwrap(), "0");
        assert!(
            scalar_eq(&zero, &zero).is_err(),
            "nested sum equality remains unsupported"
        );
    }

    #[test]
    fn inactive_constraint_rejects_malformed_typed_symbolic_shape() {
        let ty = sum("Inner", &[("A", vec![Ty::U8]), ("B", vec![])]);
        for bad in [
            Term {
                ty: ty.clone(),
                repr: Repr::Sum {
                    tag: Box::new(Term::a(Ty::U8, "tag")),
                    slots: vec![Term::a(Ty::U8, "slot")],
                },
            },
            Term {
                ty: ty.clone(),
                repr: Repr::Sum {
                    tag: Box::new(Term::a(Ty::U64, "tag")),
                    slots: vec![],
                },
            },
            Term {
                ty: ty.clone(),
                repr: Repr::Sum {
                    tag: Box::new(Term::a(Ty::U64, "tag")),
                    slots: vec![Term::a(Ty::I8, "slot")],
                },
            },
        ] {
            assert!(inactive_default_constraints(&bad, &ty, "outer_tag", 0, &mut vec![]).is_err());
        }
    }
}

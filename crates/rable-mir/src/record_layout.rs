//! Shared bounded representation of recursively owned scalar records.
//! Offsets and widths are in private ABI 64-bit words, not bytes or host
//! object layout. No pointers, padding, dynamic arrays or sums are admitted.
use crate::Ty;
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_RECORD_DEPTH: usize = 8;
pub const MAX_RECORD_WORDS: usize = 32;
pub const MAX_RECORD_FIELDS: usize = 16;
pub const MAX_RECORD_ARRAY_ELEMENTS: usize = MAX_RECORD_WORDS;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordFieldLayout {
    pub offset: usize,
    pub words: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordLayout {
    /// Number of scalar words in declaration order.
    pub words: usize,
    /// Number of record nodes on the longest path (a flat record has depth 1).
    pub depth: usize,
    /// Immediate declaration-order fields, not flattened leaf indices.
    pub fields: Vec<RecordFieldLayout>,
}

fn valid_name(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

impl Ty {
    /// Compute an exact bounded layout for an owned record, failing closed
    /// on invalid nominal trees. A scalar has one word only as a leaf;
    /// calling this method on a non-record returns None.
    ///
    /// Each immediate field's offset is relative to this record. Consumers
    /// selecting a nested record may recursively request that child's
    /// descriptor. Distinct nominal identities are not interchangeable
    /// merely because their layouts coincide.
    pub fn record_layout(&self) -> Option<RecordLayout> {
        let mut checker = Checker {
            // Every record has at least one stored word, so the expanded
            // tree has at most MAX_RECORD_WORDS * MAX_RECORD_DEPTH record
            // nodes. Each can also carry zero-width array fields (one array
            // type node plus one scalar element type), so bound those too.
            remaining: MAX_RECORD_WORDS * MAX_RECORD_DEPTH * (1 + 2 * MAX_RECORD_FIELDS),
            active: BTreeSet::new(),
            known: BTreeMap::new(),
        };
        checker.record(self, 1)
    }

    /// Resolve a nonempty declaration-index path within an already owned
    /// record. Returns its checked word offset and the exact terminal type.
    /// Scalar leaves, owned scalar array fields and nested record targets are legal.
    /// This describes layout only; it confers no write/borrow permission.
    pub fn record_field_path(&self, path: &[usize]) -> Option<(usize, &Ty)> {
        if path.is_empty() || path.len() > MAX_RECORD_DEPTH {
            return None;
        }
        let root = self.record_layout()?;
        let root_words = root.words;
        let mut current = self;
        let mut layout = root;
        let mut offset = 0usize;
        for (position, &index) in path.iter().enumerate() {
            let Ty::Record { fields, .. } = current else {
                return None;
            };
            let field = layout.fields.get(index)?;
            let child = &fields.get(index)?.1;
            offset = offset.checked_add(field.offset)?;
            if offset.checked_add(field.words)? > root_words {
                return None;
            }
            if position + 1 == path.len() {
                return Some((offset, child));
            }
            current = child;
            layout = current.record_layout()?;
        }
        None
    }
}

struct Checker<'a> {
    remaining: usize,
    active: BTreeSet<&'a str>,
    known: BTreeMap<&'a str, &'a Ty>,
}
impl<'a> Checker<'a> {
    fn visit(&mut self) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        Some(())
    }
    fn record(&mut self, t: &'a Ty, level: usize) -> Option<RecordLayout> {
        self.visit()?;
        if level > MAX_RECORD_DEPTH {
            return None;
        }
        let Ty::Record { name, fields } = t else {
            return None;
        };
        if !valid_name(name)
            || !(1..=MAX_RECORD_FIELDS).contains(&fields.len())
            || !self.active.insert(name.as_str())
        {
            return None;
        }
        let mut names = BTreeSet::new();
        let mut words = 0usize;
        let mut depth = 1usize;
        let mut immediate = Vec::with_capacity(fields.len());
        for (field, ty) in fields {
            if !valid_name(field) || !names.insert(field.as_str()) {
                return None;
            }
            let width = if ty.is_integer() || *ty == Ty::Bool {
                self.visit()?;
                1
            } else if let Ty::Array(elem, n) = ty {
                self.visit()?;
                self.visit()?;
                if *n > MAX_RECORD_ARRAY_ELEMENTS || !(elem.is_integer() || **elem == Ty::Bool) {
                    return None;
                }
                *n
            } else {
                let child = self.record(ty, level + 1)?;
                depth = depth.max(child.depth.checked_add(1)?);
                child.words
            };
            let next = words.checked_add(width)?;
            if next > MAX_RECORD_WORDS || depth > MAX_RECORD_DEPTH {
                return None;
            }
            immediate.push(RecordFieldLayout {
                offset: words,
                words: width,
            });
            words = next;
        }
        if words == 0 {
            return None;
        }
        self.active.remove(name.as_str());
        // Compare only trees already validated within the depth/word/node
        // limits, so this equality cannot recurse into unbounded input.
        if let Some(previous) = self.known.get(name.as_str()) {
            if *previous != t {
                return None;
            }
        } else {
            self.known.insert(name.as_str(), t);
        }
        Some(RecordLayout {
            words,
            depth,
            fields: immediate,
        })
    }
}

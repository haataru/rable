//! Shared bounded representation of recursively owned scalar records.
//! Offsets and widths are in private ABI 64-bit words, not bytes or host
//! object layout. No pointers, padding, dynamic arrays or sums are admitted.
use crate::Ty;
use std::collections::{BTreeMap, BTreeSet};

pub const MAX_RECORD_DEPTH: usize = 8;
pub const MAX_RECORD_WORDS: usize = 32;
pub const MAX_RECORD_FIELDS: usize = 16;
pub const MAX_RECORD_ARRAY_ELEMENTS: usize = MAX_RECORD_WORDS;
/// Even a zero-length array has an exact element type. Bound expanded
/// metadata independently from actual stored words.
pub const MAX_RECORD_LAYOUT_NODES: usize = 16_384;
/// Number of direct sum nodes along a nested payload path, including the root.
pub const MAX_SUM_DEPTH: usize = 8;
pub const MAX_SUM_VARIANTS: usize = 16;
pub const MAX_SUM_PAYLOAD_FIELDS: usize = 15;
pub const MAX_SUM_WORDS: usize = 32;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SumFieldLayout {
    /// Absolute flattened word offset, including the leading tag.
    pub offset: usize,
    pub words: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SumVariantLayout {
    pub fields: Vec<SumFieldLayout>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SumLayout {
    /// Leading tag plus all variant payload slots in declaration order.
    pub words: usize,
    pub variants: Vec<SumVariantLayout>,
    /// The original scalar-only sums support Eq/Ne. Aggregate sums do not.
    pub scalar_only: bool,
}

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordArrayLayout {
    pub length: usize,
    pub element_words: usize,
    pub words: usize,
    /// Number of record nodes on the longest element path.
    pub depth: usize,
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
        self.record_layout_stats().map(|(layout, _)| layout)
    }

    pub(crate) fn record_layout_stats(&self) -> Option<(RecordLayout, usize)> {
        let mut checker = Checker::new();
        let layout = checker.record(self, 1)?;
        Some((layout, MAX_RECORD_LAYOUT_NODES - checker.remaining))
    }

    /// Exact owned one-dimensional array of nominal records. The record
    /// element's full layout is checked even when the element count is zero.
    /// The array itself contributes no record depth.
    pub fn owned_record_array_layout(&self) -> Option<RecordArrayLayout> {
        let mut checker = Checker::new();
        checker.record_array(self, 1)
    }

    /// Exact layout of a closed nominal sum. Includes inactive slots, even
    /// when a variant is never constructed. Aggregate fields are owned
    /// scalar arrays, records, arrays of records, or direct bounded nested sums.
    /// Empty arrays have zero words but still require a valid element type.
    pub fn sum_layout(&self) -> Option<SumLayout> {
        self.sum_layout_stats().map(|(layout, _)| layout)
    }

    pub(crate) fn sum_layout_stats(&self) -> Option<(SumLayout, usize)> {
        let mut checker = Checker::new();
        let layout = checker.sum(self, 1)?;
        Some((layout, MAX_RECORD_LAYOUT_NODES - checker.remaining))
    }

    /// Resolve a nonempty declaration-index path within an already owned
    /// record. Returns its checked word offset and the exact terminal type.
    /// Scalar leaves, owned array fields and nested record targets are legal.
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
    fn new() -> Self {
        Self {
            remaining: MAX_RECORD_LAYOUT_NODES,
            active: BTreeSet::new(),
            known: BTreeMap::new(),
        }
    }
    fn visit(&mut self) -> Option<()> {
        self.remaining = self.remaining.checked_sub(1)?;
        Some(())
    }
    fn owned_payload(&mut self, t: &'a Ty, sum_level: usize) -> Option<usize> {
        if t.is_integer() || *t == Ty::Bool {
            self.visit()?;
            Some(1)
        } else if let Ty::Array(elem, n) = t {
            if elem.is_integer() || **elem == Ty::Bool {
                self.visit()?;
                self.visit()?;
                (*n <= MAX_RECORD_ARRAY_ELEMENTS).then_some(*n)
            } else {
                Some(self.record_array(t, 1)?.words)
            }
        } else if matches!(t, Ty::Sum { .. }) {
            Some(self.sum(t, sum_level.checked_add(1)?)?.words)
        } else {
            Some(self.record(t, 1)?.words)
        }
    }

    fn sum(&mut self, t: &'a Ty, level: usize) -> Option<SumLayout> {
        self.visit()?;
        if level > MAX_SUM_DEPTH {
            return None;
        }
        let Ty::Sum { name, variants } = t else {
            return None;
        };
        if !valid_name(name)
            || !(1..=MAX_SUM_VARIANTS).contains(&variants.len())
            || !self.active.insert(name.as_str())
        {
            return None;
        }
        let mut names = BTreeSet::new();
        let mut words = 1usize;
        let mut count = 0usize;
        let mut scalar_only = true;
        let mut layout = Vec::with_capacity(variants.len());
        for (variant, fields) in variants {
            if !valid_name(variant) || !names.insert(variant.as_str()) {
                return None;
            }
            count = count.checked_add(fields.len())?;
            if count > MAX_SUM_PAYLOAD_FIELDS {
                return None;
            }
            let mut field_layout = Vec::with_capacity(fields.len());
            for field in fields {
                let width = self.owned_payload(field, level)?;
                scalar_only &= field.is_integer() || *field == Ty::Bool;
                let next = words.checked_add(width)?;
                if next > MAX_SUM_WORDS {
                    return None;
                }
                field_layout.push(SumFieldLayout {
                    offset: words,
                    words: width,
                });
                words = next;
            }
            layout.push(SumVariantLayout {
                fields: field_layout,
            });
        }
        if count == 0 {
            return None; // all-unit uses Ty::Enum
        }
        self.active.remove(name.as_str());
        // Compare only fully validated finite nominal trees. A repeated name
        // must denote the same declaration, including inactive nested fields.
        if let Some(previous) = self.known.get(name.as_str()) {
            if *previous != t {
                return None;
            }
        } else {
            self.known.insert(name.as_str(), t);
        }
        Some(SumLayout {
            words,
            variants: layout,
            scalar_only,
        })
    }

    fn record_array(&mut self, t: &'a Ty, element_level: usize) -> Option<RecordArrayLayout> {
        self.visit()?;
        let Ty::Array(elem, n) = t else { return None };
        if *n > MAX_RECORD_ARRAY_ELEMENTS {
            return None;
        }
        let element = self.record(elem, element_level)?;
        let words = element.words.checked_mul(*n)?;
        if words > MAX_RECORD_WORDS {
            return None;
        }
        Some(RecordArrayLayout {
            length: *n,
            element_words: element.words,
            words,
            depth: element.depth,
        })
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
                if elem.is_integer() || **elem == Ty::Bool {
                    self.visit()?;
                    self.visit()?;
                    if *n > MAX_RECORD_ARRAY_ELEMENTS {
                        return None;
                    }
                    *n
                } else {
                    let array = self.record_array(ty, level + 1)?;
                    depth = depth.max(array.depth.checked_add(1)?);
                    array.words
                }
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

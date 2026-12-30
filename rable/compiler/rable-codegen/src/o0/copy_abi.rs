//! Source-only Copy aggregate layout for the future private O0 route.
//! Layout comes from Rable's own verified MIR word descriptors, not host
//! object layout. No pointer, sum, enum, borrow or aggregate-call admission.
//! Every scalar leaf uses one full canonical 64-bit lane; declaration order
//! corresponds to decreasing RBP displacements. Empty arrays have no lane.
use super::asm::{FrameLayout, StackSlot};
#[cfg(test)]
use super::width_abi::TransportWord;
use super::word_width::WordKind;
use rable_logic::VerifiedProgram;
use rable_mir::{ExprKind, Function, Statement, Ty};

const MAX_VALUE_WORDS: usize = 32;
const MAX_FRAME_WORDS: usize = 256;

fn err(reason: &str) -> String {
    format!("private Copy O0 ABI: {reason}")
}

#[derive(Clone, Debug)]
pub(super) struct CopyShape<'p> {
    ty: &'p Ty,
    lanes: Vec<WordKind>,
}

#[derive(Debug)]
pub(super) struct Projection<'p> {
    pub(super) offset: usize,
    pub(super) shape: CopyShape<'p>,
}

impl<'p> CopyShape<'p> {
    /// A shape is validated before expansion, so empty arrays do not bypass
    /// checking their exact element's nominal layout; recursive expansion is
    /// bounded by the existing MIR record depth/word/metadata constraints.
    pub(super) fn new(ty: &'p Ty) -> Result<Self, String> {
        fn flatten(ty: &Ty, lanes: &mut Vec<WordKind>) -> Result<(), String> {
            if let Ok(word) = WordKind::from_ty(ty) {
                lanes.push(word);
            } else {
                match ty {
                    Ty::Record { fields, .. } => {
                        let descriptor = ty
                            .record_layout()
                            .ok_or_else(|| err("invalid nominal record layout"))?;
                        let first = lanes.len();
                        for ((_, field), declared) in fields.iter().zip(&descriptor.fields) {
                            if lanes.len() - first != declared.offset {
                                return Err(err("record field offset differs from MIR"));
                            }
                            let before = lanes.len();
                            flatten(field, lanes)?;
                            if lanes.len() - before != declared.words {
                                return Err(err("record field width differs from MIR"));
                            }
                        }
                        if lanes.len() - first != descriptor.words
                            || fields.len() != descriptor.fields.len()
                        {
                            return Err(err("record extent differs from MIR"));
                        }
                    }
                    Ty::Array(element, len) => {
                        if *len > MAX_VALUE_WORDS {
                            return Err(err("array length exceeds closed layout budget"));
                        }
                        let element_kind = WordKind::from_ty(element).ok();
                        let (stride, words) = if element_kind.is_some() {
                            (1, *len)
                        } else {
                            let declared = ty.owned_record_array_layout().ok_or_else(|| {
                                err("unsupported or invalid array element layout")
                            })?;
                            if declared.length != *len {
                                return Err(err("array length differs from MIR"));
                            }
                            (declared.element_words, declared.words)
                        };
                        if words > MAX_VALUE_WORDS || stride.checked_mul(*len) != Some(words) {
                            return Err(err("array storage extent exceeds budget"));
                        }
                        let start = lanes.len();
                        for _ in 0..*len {
                            let before = lanes.len();
                            flatten(element, lanes)?;
                            if lanes.len() - before != stride {
                                return Err(err("array stride differs from MIR"));
                            }
                        }
                        if lanes.len() - start != words {
                            return Err(err("array expanded extent differs"));
                        }
                    }
                    _ => return Err(err("non-Copy or unsupported type")),
                }
            }
            if lanes.len() > MAX_VALUE_WORDS {
                return Err(err("value word budget exceeded"));
            }
            Ok(())
        }
        let mut lanes = Vec::new();
        flatten(ty, &mut lanes)?;
        Ok(Self { ty, lanes })
    }
    #[cfg(any(
        all(test, feature = "own-o0-nominal-abi-catalog"),
        feature = "own-o0-nominal-call-model"
    ))]
    pub(super) fn new_nominal_boundary(ty: &'p Ty) -> Result<Self, String> {
        let tag = WordKind::from_ty(&Ty::U64).map_err(|why| err(&format!("{why:?}")))?;
        let lanes = match ty {
            Ty::Enum { .. } => {
                super::sum_copy::enum_variants(ty)?;
                vec![tag]
            }
            Ty::Sum { variants, .. } => {
                let layout = ty
                    .sum_layout()
                    .filter(|l| l.scalar_only && l.words <= MAX_VALUE_WORDS)
                    .ok_or_else(|| err("only direct scalar-payload nominal sum"))?;
                if variants.len() != layout.variants.len() {
                    return Err(err("nominal variant count"));
                }
                let mut lanes = vec![tag];
                for ((_, fields), declared) in variants.iter().zip(&layout.variants) {
                    if fields.len() != declared.fields.len() {
                        return Err(err("nominal field count"));
                    }
                    for (field, stored) in fields.iter().zip(&declared.fields) {
                        if stored.offset != lanes.len() || stored.words != 1 {
                            return Err(err("nominal distinct variant lane layout"));
                        }
                        lanes.push(
                            WordKind::from_ty(field)
                                .map_err(|_| err("nominal scalar payload kind"))?,
                        );
                    }
                }
                if lanes.len() != layout.words {
                    return Err(err("nominal payload extent"));
                }
                lanes
            }
            _ => return Self::new(ty),
        };
        Ok(Self { ty, lanes })
    }
    #[cfg(any(
        all(test, feature = "own-o0-nominal-abi-catalog"),
        feature = "own-o0-nominal-call-model"
    ))]
    pub(super) fn require_nominal_words(&self, raw: &[u64]) -> Result<(), String> {
        self.require_canonical_words(raw)?;
        match self.ty {
            Ty::Enum { .. } => {
                let variants = super::sum_copy::enum_variants(self.ty)?;
                if raw[0] >= variants.len() as u64 {
                    return Err(err("nominal tag outside declaration"));
                }
            }
            Ty::Sum { .. } => {
                let layout = self
                    .ty
                    .sum_layout()
                    .ok_or_else(|| err("nominal sum layout"))?;
                let active = usize::try_from(raw[0])
                    .ok()
                    .filter(|i| *i < layout.variants.len())
                    .ok_or_else(|| err("nominal tag outside declaration"))?;
                for (i, variant) in layout.variants.iter().enumerate() {
                    if i != active && variant.fields.iter().any(|f| raw[f.offset] != 0) {
                        return Err(err("nonzero inactive nominal payload"));
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }
    pub(super) fn ty(&self) -> &'p Ty {
        self.ty
    }
    pub(super) fn lanes(&self) -> &[WordKind] {
        &self.lanes
    }
    pub(super) fn word_count(&self) -> usize {
        self.lanes.len()
    }
    fn project(&self, offset: usize, ty: &'p Ty) -> Result<Projection<'p>, String> {
        let shape = Self::new(ty)?;
        let end = offset
            .checked_add(shape.word_count())
            .ok_or_else(|| err("projection extent overflow"))?;
        if self.lanes.get(offset..end) != Some(shape.lanes.as_slice()) {
            return Err(err(
                "projection lanes differ from parent nominal descriptor",
            ));
        }
        Ok(Projection { offset, shape })
    }
    pub(super) fn field(&self, index: usize) -> Result<Projection<'p>, String> {
        let Ty::Record { fields, .. } = self.ty else {
            return Err(err("field of non-record"));
        };
        let (_, ty) = fields
            .get(index)
            .ok_or_else(|| err("field index outside record"))?;
        let descriptor = self
            .ty
            .record_layout()
            .ok_or_else(|| err("record descriptor absent"))?;
        let field = descriptor
            .fields
            .get(index)
            .ok_or_else(|| err("field descriptor absent"))?;
        let projection = self.project(field.offset, ty)?;
        if projection.shape.word_count() != field.words {
            return Err(err("field projection extent differs"));
        }
        Ok(projection)
    }
    pub(super) fn element(&self, index: usize) -> Result<Projection<'p>, String> {
        let Ty::Array(element, len) = self.ty else {
            return Err(err("element of non-array"));
        };
        if index >= *len {
            return Err(err("array index outside verified extent"));
        }
        let shape = Self::new(element)?;
        let offset = index
            .checked_mul(shape.word_count())
            .ok_or_else(|| err("array offset overflow"))?;
        self.project(offset, element)
    }
    // Exact non-repairing source-observation check, without the test-only
    // TransportWord convenience wrapper. Both use the same canonical rule.
    #[cfg(any(test, feature = "own-o0-experimental"))]
    pub(super) fn require_canonical_words(&self, raw: &[u64]) -> Result<(), String> {
        if raw.len() != self.lanes.len() {
            return Err(err("observed word count differs"));
        }
        if self
            .lanes
            .iter()
            .zip(raw)
            .any(|(&kind, &word)| !kind.canonical(word))
        {
            return Err("private width ABI: noncanonical full-width word".into());
        }
        Ok(())
    }
    #[cfg(test)]
    pub(super) fn observe(&self, raw: &[u64]) -> Result<Vec<TransportWord>, String> {
        if raw.len() != self.lanes.len() {
            return Err(err("observed word count differs"));
        }
        self.lanes
            .iter()
            .zip(raw)
            .map(|(&kind, &word)| TransportWord::observe(kind, word))
            .collect()
    }
    /// Equal storage widths/leaf kinds are not sufficient for value copying.
    /// Full nominal MIR type identity (including empty array element type)
    /// is required. Validate source and destination; no padding or partial
    /// register repair, even on a narrow scalar leaf.
    #[cfg(test)]
    pub(super) fn observe_copy_to(
        &self,
        destination: &CopyShape<'_>,
        source_words: &[u64],
        destination_words: &[u64],
    ) -> Result<(), String> {
        if self.ty != destination.ty {
            return Err(err("distinct nominal Copy types"));
        }
        let source = self.observe(source_words)?;
        let dest = destination.observe(destination_words)?;
        if source != dest {
            return Err(err("Copy transport changed value"));
        }
        Ok(())
    }
}

/// A logical extent of contiguous lanes of one activation frame. A zero
/// word region has no usable address and no slot access. The assembler
/// remains the sole source of physical StackSlot types and displacement.
#[derive(Clone, Debug)]
pub(super) struct CopyRegion<'p> {
    layout: FrameLayout,
    first: usize,
    shape: CopyShape<'p>,
}
impl<'p> CopyRegion<'p> {
    fn new(layout: FrameLayout, first: usize, shape: CopyShape<'p>) -> Result<Self, String> {
        if first
            .checked_add(shape.word_count())
            .is_none_or(|end| end > layout.slot_count())
        {
            return Err(err("Copy region outside exact declared frame slots"));
        }
        Ok(Self {
            layout,
            first,
            shape,
        })
    }
    pub(super) fn shape(&self) -> &CopyShape<'p> {
        &self.shape
    }
    pub(super) fn first_word(&self) -> usize {
        self.first
    }
    pub(super) fn word_count(&self) -> usize {
        self.shape.word_count()
    }
    pub(super) fn word(&self, index: usize) -> Result<StackSlot, String> {
        if index >= self.word_count() {
            return Err(err("lane outside Copy region"));
        }
        self.layout
            .slot(self.first + index)
            .map_err(|why| format!("O0 Copy lane: {why:?}"))
    }
    fn projection(&self, projection: Projection<'p>) -> Result<Self, String> {
        let first = self
            .first
            .checked_add(projection.offset)
            .ok_or_else(|| err("projected offset overflow"))?;
        if projection
            .offset
            .checked_add(projection.shape.word_count())
            .is_none_or(|end| end > self.word_count())
        {
            return Err(err("projection outside parent region"));
        }
        Self::new(self.layout, first, projection.shape)
    }
    pub(super) fn field(&self, index: usize) -> Result<Self, String> {
        self.projection(self.shape.field(index)?)
    }
    pub(super) fn element(&self, index: usize) -> Result<Self, String> {
        self.projection(self.shape.element(index)?)
    }
}

/// Closed aggregate-local layout only. A multi-word parameter/result needs
/// a separate internal ABI, complete proof and actual machine ingress and
/// egress validation; this frame does not admit either. The scalar result
/// remains the independently verified full canonical word.
#[derive(Debug)]
pub(super) struct CopyFrame<'p> {
    source: &'p Function,
    layout: FrameLayout,
    locals: Vec<CopyRegion<'p>>,
    local_words: usize,
    scratch_words: usize,
    result: WordKind,
}
impl<'p> CopyFrame<'p> {
    pub(super) fn from_proof(
        proof: &'p VerifiedProgram,
        function: usize,
        scratch_words: usize,
    ) -> Result<Self, String> {
        let source = proof
            .program()
            .functions
            .get(function)
            .ok_or_else(|| err("source function absent"))?;
        Self::new(source, scratch_words)
    }
    /// Shape-only; not machine or proof admission.
    pub(super) fn new(source: &'p Function, scratch_words: usize) -> Result<Self, String> {
        if source.name != "main"
            || !source.params.is_empty()
            || !source.total
            || !source.verified
            || source.blocks.is_empty()
            || source.entry >= source.blocks.len()
            || source
                .blocks
                .iter()
                .flat_map(|b| &b.statements)
                .any(|s| matches!(s, Statement::Call { .. }))
            || source
                .requires
                .iter()
                .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true))
        {
            return Err(err(
                "closed aggregate frame excludes calls/arguments and conditional entry",
            ));
        }
        let result = WordKind::from_ty(&source.ret).map_err(|_| err("result not a scalar word"))?;
        let mut shapes = Vec::with_capacity(source.locals.len());
        let mut local_words = 0usize;
        for local in &source.locals {
            let shape = CopyShape::new(&local.ty)?;
            let count = shape.word_count();
            shapes.push((local_words, shape));
            local_words = local_words
                .checked_add(count)
                .ok_or_else(|| err("local word overflow"))?;
            if local_words > MAX_FRAME_WORDS || shapes.len() > MAX_FRAME_WORDS {
                return Err(err("local extent exceeds frame metadata budget"));
            }
        }
        let words = local_words
            .checked_add(scratch_words)
            .filter(|&n| n <= MAX_FRAME_WORDS)
            .ok_or_else(|| err("aggregate frame budget exceeded"))?;
        let layout = FrameLayout::new(words).map_err(|why| format!("O0 Copy frame: {why:?}"))?;
        if layout.slot_count() != words || layout.frame_bytes() as usize != words.div_ceil(2) * 16 {
            return Err(err("aggregate frame extent differs from assembler"));
        }
        for index in 0..words {
            let slot = layout
                .slot(index)
                .map_err(|why| format!("O0 Copy slot: {why:?}"))?;
            if slot.displacement() != -((index as i32 + 1) * 8) {
                return Err(err("aggregate lane displacement differs"));
            }
        }
        let locals = shapes
            .into_iter()
            .map(|(first, shape)| CopyRegion::new(layout, first, shape))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            source,
            layout,
            locals,
            local_words,
            scratch_words,
            result,
        })
    }
    pub(super) fn source(&self) -> &'p Function {
        self.source
    }
    pub(super) fn layout(&self) -> FrameLayout {
        self.layout
    }
    pub(super) fn local_words(&self) -> usize {
        self.local_words
    }
    pub(super) fn scratch_words(&self) -> usize {
        self.scratch_words
    }
    pub(super) fn local(&self, id: usize) -> Result<&CopyRegion<'p>, String> {
        self.locals
            .get(id)
            .ok_or_else(|| err("local ID outside frame"))
    }
    pub(super) fn scratch(&self, index: usize) -> Result<StackSlot, String> {
        if index >= self.scratch_words {
            return Err(err("scratch lane outside frame"));
        }
        self.layout
            .slot(self.local_words + index)
            .map_err(|why| format!("O0 Copy scratch: {why:?}"))
    }
    pub(super) fn result(&self) -> WordKind {
        self.result
    }
}

/// Shape-only logical local catalog for a source-selected ordinary body.
/// Unlike the closed CopyFrame it does not pretend the function has no
/// parameters/calls or a scalar result. The later exact ABI frame supplies
/// the sole physical layout; only relative local positions are used here.
#[derive(Debug)]
#[cfg(any(test, feature = "own-o0-experimental"))]
pub(super) struct SelectedLocals<'p> {
    locals: Vec<CopyRegion<'p>>,
    words: usize,
}
#[cfg(any(test, feature = "own-o0-experimental"))]
impl<'p> SelectedLocals<'p> {
    pub(super) fn new(source: &'p Function) -> Result<Self, String> {
        if !source.verified || !source.total || source.locals.len() > MAX_FRAME_WORDS {
            return Err(err("selected local shape outside exact bounds"));
        }
        let mut words = 0usize;
        let mut shapes = Vec::new();
        for local in &source.locals {
            let shape = CopyShape::new(&local.ty)?;
            let count = shape.word_count();
            shapes.push((words, shape));
            words = words
                .checked_add(count)
                .filter(|n| *n <= MAX_FRAME_WORDS)
                .ok_or_else(|| err("selected local extent exceeds frame"))?;
        }
        let layout =
            FrameLayout::new(words).map_err(|why| format!("selected local geometry: {why:?}"))?;
        let locals = shapes
            .into_iter()
            .map(|(first, shape)| CopyRegion::new(layout, first, shape))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self { locals, words })
    }
    pub(super) fn local(&self, id: usize) -> Result<&CopyRegion<'p>, String> {
        self.locals
            .get(id)
            .ok_or_else(|| err("selected local ID absent"))
    }
    pub(super) fn words(&self) -> usize {
        self.words
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_mir::{BasicBlock, Local, Terminator};

    fn record(name: &str, fields: Vec<(&str, Ty)>) -> Ty {
        Ty::Record {
            name: name.into(),
            fields: fields.into_iter().map(|(n, t)| (n.into(), t)).collect(),
        }
    }
    fn sample() -> Ty {
        record(
            "Sample",
            vec![("a", Ty::I8), ("valid", Ty::Bool), ("b", Ty::U16)],
        )
    }
    fn array(ty: Ty, n: usize) -> Ty {
        Ty::Array(Box::new(ty), n)
    }
    #[test]
    fn exact_record_array_offsets_and_nominal_words() {
        let ty = record(
            "Root",
            vec![
                ("first", Ty::U64),
                ("empty", array(sample(), 0)),
                ("items", array(sample(), 2)),
                ("last", Ty::I32),
            ],
        );
        let shape = CopyShape::new(&ty).unwrap();
        assert_eq!(shape.word_count(), 8);
        assert_eq!(shape.field(0).unwrap().offset, 0);
        let empty = shape.field(1).unwrap();
        assert_eq!(empty.offset, 1);
        assert_eq!(empty.shape.word_count(), 0);
        assert!(empty.shape.element(0).is_err());
        let items = shape.field(2).unwrap();
        assert_eq!(items.offset, 1);
        let second = items.shape.element(1).unwrap();
        assert_eq!(second.offset, 3);
        assert_eq!(second.shape.field(2).unwrap().offset, 2);
        assert_eq!(shape.field(3).unwrap().offset, 7);
        assert!(shape.field(4).is_err());
        let words = [42, u64::MAX, 1, 65535, (-128i64) as u64, 0, 0, 0];
        let observed = shape.observe(&words).unwrap();
        assert_eq!(observed.len(), shape.lanes().len());
        assert_eq!(shape.ty(), &ty);
        let mut bad = words;
        bad[1] = 255;
        assert!(shape.observe(&bad).is_err());
        bad = words;
        bad[2] = 2;
        assert!(shape.observe(&bad).is_err());
        assert!(shape.observe(&words[..7]).is_err());
    }
    #[test]
    fn equal_width_nominal_types_never_interchange() {
        let a = sample();
        let b = record(
            "Peer",
            vec![("a", Ty::I8), ("valid", Ty::Bool), ("b", Ty::U16)],
        );
        let a = CopyShape::new(&a).unwrap();
        let b = CopyShape::new(&b).unwrap();
        assert_eq!(a.lanes(), b.lanes());
        assert!(a.observe_copy_to(&b, &[0, 1, 7], &[0, 1, 7]).is_err());
        assert!(a.observe_copy_to(&a, &[0, 1, 7], &[0, 1, 7]).is_ok());
        assert!(a.observe_copy_to(&a, &[0, 1, 7], &[0, 1, 8]).is_err());
        let bad = array(
            Ty::Ref {
                mutable: false,
                inner: Box::new(Ty::U64),
            },
            0,
        );
        assert!(CopyShape::new(&bad).is_err());
        assert!(CopyShape::new(&array(Ty::U8, 33)).is_err());
        let bad = record("Bad", vec![("x", Ty::U8), ("x", Ty::U8)]);
        assert!(CopyShape::new(&bad).is_err());
        let ea = array(sample(), 0);
        let eb = array(Ty::U8, 0);
        let ea = CopyShape::new(&ea).unwrap();
        let eb = CopyShape::new(&eb).unwrap();
        assert_eq!(ea.word_count(), 0);
        assert_eq!(eb.word_count(), 0);
        assert!(ea.observe_copy_to(&eb, &[], &[]).is_err());
    }
    fn function(types: Vec<Ty>) -> Function {
        Function {
            name: "main".into(),
            locals: types
                .into_iter()
                .enumerate()
                .map(|(i, ty)| Local {
                    name: format!("v{i}"),
                    ty,
                    mutable: false,
                })
                .collect(),
            params: Vec::new(),
            ret: Ty::U64,
            entry: 0,
            blocks: vec![BasicBlock {
                statements: Vec::new(),
                terminator: Terminator::Unreachable,
                invariants: Vec::new(),
                decreases: None,
            }],
            requires: Vec::new(),
            ensures: Vec::new(),
            total: true,
            verified: true,
        }
    }
    #[test]
    fn frame_banks_exact_descending_lanes_and_zero_extent() {
        let f = function(vec![
            Ty::U8,
            array(sample(), 0),
            array(sample(), 2),
            Ty::Bool,
        ]);
        let frame = CopyFrame::new(&f, 3).unwrap();
        assert!(std::ptr::eq(frame.source(), &f));
        assert_eq!(frame.local_words(), 8);
        assert_eq!(frame.scratch_words(), 3);
        assert_eq!(frame.layout().frame_bytes(), 96);
        assert_eq!(frame.result(), WordKind::from_ty(&Ty::U64).unwrap());
        assert_eq!(frame.local(0).unwrap().word(0).unwrap().displacement(), -8);
        let empty = frame.local(1).unwrap();
        assert_eq!(empty.first_word(), 1);
        assert_eq!(empty.word_count(), 0);
        assert!(empty.word(0).is_err());
        let pair = frame.local(2).unwrap();
        assert_eq!(pair.first_word(), 1);
        assert_eq!(pair.word_count(), 6);
        let field = pair.element(1).unwrap().field(2).unwrap();
        assert_eq!(field.first_word(), 6);
        assert_eq!(field.shape().ty(), &Ty::U16);
        assert_eq!(field.word(0).unwrap().displacement(), -56);
        assert_eq!(frame.local(3).unwrap().word(0).unwrap().displacement(), -64);
        assert_eq!(frame.scratch(2).unwrap().displacement(), -88);
        assert!(frame.scratch(3).is_err());
        assert!(frame.local(4).is_err());
        assert!(CopyFrame::new(&f, usize::MAX).is_err());
    }
    #[test]
    fn layout_is_only_bound_proof_metadata() {
        let parsed = rable_syntax::parse(
            r#"
#[verified] #[total] fn main()->u64 ensures {result==42} { return 42; }
"#,
        )
        .unwrap();
        let program = rable_mir::lower(&parsed).unwrap();
        let proof = rable_logic::verify(&program).verified.unwrap();
        let frame = CopyFrame::from_proof(&proof, 0, 1).unwrap();
        assert!(std::ptr::eq(frame.source(), &proof.program().functions[0]));
        assert!(CopyFrame::from_proof(&proof, 1, 0).is_err());
        let mut f = function(vec![sample()]);
        f.ret = sample();
        assert!(CopyFrame::new(&f, 0).is_err());
        f.ret = Ty::U64;
        f.params.push(0);
        assert!(CopyFrame::new(&f, 0).is_err());
    }
}

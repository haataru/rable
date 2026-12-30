//! Own O0 typed Text/loan ET_REL packaging. Four separate sealed source
//! profiles retain exact packed roles, nominal owner/loan signatures,
//! ordered hidden token results, actual marker and source-site relocations.
//! No linker invocation, executable admission, observer replacement or
//! arbitrary external names. The immutable capture catalog is available to
//! the separate existing-observer adapter on the linked original later.
use super::asm::typed_resource::{MarkerCapture, Target};
use super::reloc_object::{
    CallSite, Definition, Flavor, Import, RelocObject, RelocText, RuntimeImport, Signature,
    TYPED_APPEND_IMPORT, TYPED_APPEND_NAME, TYPED_TERMINATOR_SITE, TYPED_UTF8_IMPORT,
    TYPED_UTF8_NAME, TypedLoanWire, TypedOwnerWire, Word, typed_append_signature,
    typed_utf8_signature,
};
use super::typed_resource_abi::{Role, TypedAbi, TypedPrimitive as P, TypedResourceAbi};
use super::typed_text_loan_emit::{
    Emission, Kind, Operand, Relocation, RuntimeArg, RuntimeResult, RuntimeSignature, Symbol, When,
    emit_typed_text_loan, runtime_signature,
};
use rable_mir::owned_sequence::{LoanMode, OwnerFlavor};
use rable_semantics::TypedGraphShape;
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private typed Text/loan O0 object: {s}")
}
fn small(n: usize) -> R<u16> {
    u16::try_from(n).map_err(|_| err("nominal shape bound"))
}
fn signature(abi: &TypedAbi, kind: Kind) -> R<Signature> {
    let (params, result) = match abi {
        TypedAbi::EntryU8 => (vec![], Word::U8),
        TypedAbi::Owner { owner, take, .. } if matches!(kind, Kind::Text | Kind::TextAppend) => {
            let wire = TypedOwnerWire {
                shape: small(owner.shape)?,
                utf8: owner.flavor == OwnerFlavor::Utf8Text,
            };
            (
                take.iter().map(|_| Word::TypedOwnerTake(wire)).collect(),
                Word::TypedOwnerResult {
                    owner: wire,
                    transfer: take.is_some(),
                },
            )
        }
        TypedAbi::LoanTokens(formals) if matches!(kind, Kind::SingleLoan | Kind::PairLoan) => {
            let wires = formals
                .iter()
                .map(|f| {
                    Ok(TypedLoanWire {
                        shape: small(f.shape)?,
                        exclusive: f.mode == LoanMode::Exclusive,
                    })
                })
                .collect::<R<Vec<_>>>()?;
            let result = match (kind, wires.as_slice()) {
                (Kind::SingleLoan, [a]) => Word::TypedLoanToken(*a),
                (Kind::PairLoan, [a, b]) => Word::TypedLoanPair(*a, *b),
                _ => return Err(err("exact single/pair hidden result arity differs")),
            };
            (wires.into_iter().map(Word::TypedLoan).collect(), result)
        }
        _ => return Err(err("source ABI outside selected separate profile")),
    };
    Ok(Signature { params, result })
}
fn flavor(kind: Kind, entry_id: usize) -> Flavor {
    match kind {
        Kind::Text => Flavor::TypedTextGraph { entry_id },
        Kind::TextAppend => Flavor::TypedTextAppendGraph { entry_id },
        Kind::SingleLoan => Flavor::TypedScopedLoanGraph { entry_id },
        Kind::PairLoan => Flavor::TypedScopedPairGraph { entry_id },
    }
}
fn import(p: P, kind: Kind) -> R<(usize, &'static str, Signature)> {
    let runtime = match p {
        P::New => Some(RuntimeImport::New),
        P::Cap => Some(RuntimeImport::Cap),
        P::Len => Some(RuntimeImport::Len),
        P::Grow => Some(RuntimeImport::Grow),
        P::Push => Some(RuntimeImport::Push),
        P::Read => Some(RuntimeImport::Read),
        P::Release => Some(RuntimeImport::Release),
        P::Utf8Valid if matches!(kind, Kind::Text | Kind::TextAppend) => None,
        P::Append if kind == Kind::TextAppend => None,
        _ => return Err(err("unknown or profile-incompatible runtime import")),
    };
    let expected = if let Some(r) = runtime {
        (r.graph_id(), r.name(), r.signature())
    } else if p == P::Utf8Valid {
        (TYPED_UTF8_IMPORT, TYPED_UTF8_NAME, typed_utf8_signature())
    } else {
        (
            TYPED_APPEND_IMPORT,
            TYPED_APPEND_NAME,
            typed_append_signature(),
        )
    };
    let RuntimeSignature { name, args, result } = runtime_signature(p)?;
    let actual = Signature {
        params: args
            .iter()
            .map(|a| match a {
                RuntimeArg::Handle => Word::BufferHandle,
                RuntimeArg::Count => Word::U64,
                RuntimeArg::Byte => Word::U8,
            })
            .collect(),
        result: match result {
            RuntimeResult::HandleOrError => Word::HandleOrError,
            RuntimeResult::CountOrError => Word::CountOrError,
            RuntimeResult::ByteOrError => Word::ByteOrError,
            RuntimeResult::StatusOrError => Word::StatusOrError,
            RuntimeResult::Bool => Word::Bool,
        },
    };
    if name != expected.1 || actual != expected.2 {
        return Err(err("actual fixed runtime signature differs"));
    }
    Ok(expected)
}
/// Exact per-frame observer-input evidence, not a decoded observation. The
/// separate existing-model adapter must derive the original Text/loan
/// descriptor from these immutable source/physical roles and call offsets.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct FrameCatalog {
    pub(super) id: usize,
    pub(super) frame_size: u32,
    pub(super) slot_offset: u32,
    pub(super) slot_words: u16,
    pub(super) marker_slot: u16,
    pub(super) source_abi: TypedAbi,
    pub(super) roles: Vec<Role>,
    pub(super) relocations: Vec<Relocation>,
    pub(super) markers: Vec<MarkerCapture>,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct View {
    kind: Kind,
    pub(super) entry: usize,
    text: Vec<u8>,
    defs: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
    pub(super) frames: Vec<FrameCatalog>,
    pub(super) shapes: Vec<TypedGraphShape>,
    names: BTreeMap<usize, String>,
    runtime: BTreeMap<usize, &'static str>,
}
impl View {
    fn reloc(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.defs,
            imports: &self.imports,
            calls: &self.calls,
            flavor: flavor(self.kind, self.entry),
        }
    }
}
fn project(e: &Emission<'_, '_>) -> R<View> {
    let abi = e.abi();
    let kind = e.kind();
    let entry = e.entry();
    if e.frames().len() != abi.frames().len()
        || !e
            .frames()
            .iter()
            .map(|f| f.id())
            .eq(std::iter::once(entry).chain((0..abi.frames().len()).filter(|&id| id != entry)))
    {
        return Err(err("exact original function inventory differs"));
    }
    let shapes = (0..abi.verified_module().module().shapes.len())
        .map(|id| {
            abi.shape(id)
                .map(|s| s.observer().clone())
                .ok_or_else(|| err("original nominal shape absent"))
        })
        .collect::<R<Vec<_>>>()?;
    let mut view = View {
        kind,
        entry,
        text: vec![],
        defs: vec![],
        imports: vec![],
        calls: vec![],
        frames: vec![],
        shapes,
        names: BTreeMap::new(),
        runtime: BTreeMap::new(),
    };
    let mut imports = BTreeMap::new();
    let mut original_runtime = BTreeMap::new();
    for &(p, actual) in e.runtime() {
        let (id, name, sig) = import(p, kind)?;
        if actual != runtime_signature(p)?
            || original_runtime
                .insert(id, Import { id, signature: sig })
                .is_some()
            || view.runtime.insert(id, name).is_some()
        {
            return Err(err("original exact runtime inventory differs"));
        }
    }
    for f in e.frames() {
        let id = f.id();
        let frame = abi
            .frame(id)
            .ok_or_else(|| err("original typed frame absent"))?;
        if !std::ptr::eq(f.frame(), frame) || f.signature() != frame.abi() || f.bytes().is_empty() {
            return Err(err("exact actual frame proof/byte extent differs"));
        }
        let start = view.text.len();
        view.text.extend_from_slice(f.bytes());
        view.names.insert(id, e.frame_name(id)?);
        view.defs.push(Definition {
            id,
            start,
            end: view.text.len(),
            signature: signature(frame.abi(), kind)?,
            export: id == entry,
        });
        let mut ranges = Vec::new();
        let mut markers = BTreeSet::new();
        for m in f.markers() {
            if usize::from(m.site.function) != id
                || !frame.markers().contains(&m.site)
                || !markers.insert(m.site)
                || m.start >= m.end
                || m.end > f.bytes().len()
            {
                return Err(err("actual source marker identity/extent differs"));
            }
            ranges.push((m.start, m.end));
        }
        if markers != frame.markers().iter().copied().collect() {
            return Err(err("actual source marker coverage differs"));
        }
        let mut logical = BTreeSet::new();
        let mut previous_end = 0;
        for r in f.relocations() {
            let c = r.call;
            if c.function != id
                || !frame.emission_order().contains(&c.block)
                || c.offset < previous_end
                || c.next != c.offset + 5
                || f.bytes().get(c.offset..c.next) != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err(err("actual original direct call extent differs"));
            }
            previous_end = c.next;
            ranges.push((c.offset, c.next));
            let (target, sig, ordinal, lane) = match (r.symbol, c.target) {
                (
                    Symbol::Runtime(p),
                    Target::Runtime {
                        primitive,
                        owner,
                        ordinal,
                        lane,
                    },
                ) if primitive == p => {
                    let (target, _, sig) = import(p, kind)?;
                    if p == P::Utf8Valid {
                        if c.op.is_some()
                            || !matches!(r.operand,Operand::Utf8{source,..} if source==owner)
                            || r.when != When::Always
                        {
                            return Err(err("actual UTF8 terminator source role differs"));
                        }
                    } else if c.op.is_none() {
                        return Err(err("ordinary runtime call lacks original source op"));
                    }
                    (target, sig, ordinal, lane)
                }
                (
                    Symbol::Runtime(P::Append),
                    Target::Append {
                        dest,
                        source,
                        success,
                    },
                ) if kind == Kind::TextAppend && c.op.is_some() => {
                    if r.when != When::AppendFits
                        || r.operand
                            != (Operand::Append {
                                dest,
                                source,
                                success,
                                max_bytes: 64,
                            })
                    {
                        return Err(err("actual Append source packet differs"));
                    }
                    let (target, _, sig) = import(P::Append, kind)?;
                    (target, sig, 0, None)
                }
                (
                    Symbol::Frame(callee),
                    Target::OwnerCall {
                        callee: called,
                        take,
                        dest,
                    },
                ) if callee == called
                    && matches!(kind, Kind::Text | Kind::TextAppend)
                    && c.op.is_some() =>
                {
                    let target = abi
                        .frame(callee)
                        .ok_or_else(|| err("exact owner callee absent"))?;
                    let TypedAbi::Owner {
                        owner,
                        take: formal,
                        ..
                    } = target.abi()
                    else {
                        return Err(err("exact owner callee ABI differs"));
                    };
                    if callee == entry
                        || r.when != When::Always
                        || r.operand != Operand::None
                        || frame.role(dest)?.owner_type()? != *owner
                        || take.is_some() != formal.is_some()
                        || take.is_some_and(|t| {
                            frame.role(t).and_then(|r| r.owner_type()).ok() != Some(*owner)
                        })
                    {
                        return Err(err("actual exact owner call shape/flavor/result differs"));
                    }
                    (callee, signature(target.abi(), kind)?, 0, None)
                }
                (
                    Symbol::Frame(callee),
                    Target::LoanCall {
                        callee: called,
                        bindings,
                    },
                ) if callee == called
                    && matches!(kind, Kind::SingleLoan | Kind::PairLoan)
                    && c.op.is_some() =>
                {
                    let target = abi
                        .frame(callee)
                        .ok_or_else(|| err("exact loan callee absent"))?;
                    let TypedAbi::LoanTokens(formals) = target.abi() else {
                        return Err(err("exact loan callee tokens absent"));
                    };
                    if callee == entry
                        || r.when != When::Always
                        || r.operand != Operand::None
                        || bindings.iter().flatten().count() != formals.len()
                    {
                        return Err(err("actual loan call packet/arity differs"));
                    }
                    let mut lenders = BTreeSet::new();
                    for (i, formal) in formals.iter().enumerate() {
                        let capture = bindings[i]
                            .ok_or_else(|| err("missing actual ordered loan binding"))?;
                        let lender = frame.role(capture.lender)?.owner_type()?;
                        if capture.holder != formal.local
                            || capture.shape != formal.shape
                            || capture.mode != formal.mode
                            || lender.shape != formal.shape
                            || lender.flavor != OwnerFlavor::Vector
                            || !lenders.insert(capture.lender)
                        {
                            return Err(err("actual original ordered lender/holder type differs"));
                        }
                    }
                    (callee, signature(target.abi(), kind)?, 0, None)
                }
                _ => return Err(err("actual relocation target outside exact source profile")),
            };
            if !logical.insert((c.block, c.op, target, ordinal, lane)) {
                return Err(err("actual duplicate logical source relocation"));
            }
            if target >= 64 {
                let expected = original_runtime
                    .get(&target)
                    .ok_or_else(|| err("actual runtime outside retained exact imports"))?;
                if expected.signature != sig
                    || imports
                        .insert(target, expected.clone())
                        .is_some_and(|prior| prior != *expected)
                {
                    return Err(err("actual runtime exact typed signature differs"));
                }
            }
            view.calls.push(CallSite {
                caller: id,
                block: c.block,
                statement: c.op.unwrap_or(TYPED_TERMINATOR_SITE),
                callee: target,
                opcode_offset: start
                    .checked_add(c.offset)
                    .ok_or_else(|| err("rebase overflow"))?,
                next_offset: start
                    .checked_add(c.next)
                    .ok_or_else(|| err("rebase overflow"))?,
                signature: sig,
            });
        }
        ranges.sort_unstable();
        if ranges.windows(2).any(|p| p[0].1 > p[1].0) {
            return Err(err("actual marker/call ranges overlap"));
        }
        view.frames.push(FrameCatalog {
            id,
            frame_size: frame.layout().frame_bytes(),
            slot_offset: frame.slot_offset(),
            slot_words: frame.slot_words(),
            marker_slot: frame.marker_observer_word(),
            source_abi: frame.abi().clone(),
            roles: frame.roles().to_vec(),
            relocations: f.relocations().to_vec(),
            markers: f.markers().to_vec(),
        });
    }
    if imports != original_runtime {
        return Err(err("actual complete runtime import inventory differs"));
    }
    view.imports = imports.into_values().collect();
    Ok(view)
}
#[derive(Debug)]
pub(super) struct Candidate<'a, 'g> {
    emission: Emission<'a, 'g>,
    view: View,
    object: RelocObject,
}
impl<'a, 'g> Candidate<'a, 'g> {
    pub(super) fn build(abi: &'a TypedResourceAbi<'g>) -> R<Self> {
        let emission = emit_typed_text_loan(abi)?;
        let view = project(&emission)?;
        let object = RelocObject::new(view.reloc())?;
        let c = Self {
            emission,
            view,
            object,
        };
        c.check(abi)?;
        Ok(c)
    }
    pub(super) fn abi(&self) -> &'a TypedResourceAbi<'g> {
        self.emission.abi()
    }
    pub(super) fn kind(&self) -> Kind {
        self.view.kind
    }
    #[cfg(any(
        test,
        feature = "own-o0-scoped-loan-model",
        feature = "own-o0-typed-text-model"
    ))]
    pub(super) fn frames(&self) -> &[FrameCatalog] {
        &self.view.frames
    }
    #[cfg(any(
        test,
        feature = "own-o0-scoped-loan-model",
        feature = "own-o0-typed-text-model"
    ))]
    pub(super) fn shapes(&self) -> &[TypedGraphShape] {
        &self.view.shapes
    }
    #[cfg(feature = "own-o0-effects-experimental")]
    pub(super) fn into_unlinked(self) -> (View, Vec<u8>) {
        (self.view, self.object.bytes().to_vec())
    }
    pub(super) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(super) fn check(&self, abi: &TypedResourceAbi<'_>) -> R<()> {
        if !std::ptr::eq(self.abi(), abi)
            || project(&emit_typed_text_loan(self.abi())?)? != self.view
            || project(&self.emission)? != self.view
        {
            return Err(err(
                "exact retained actual proof/frame/marker/relocation catalog differs",
            ));
        }
        self.object.check_binding(self.view.reloc())?;
        crate::buffer_link::validate_object(
            self.object(),
            &self.view.runtime.values().copied().collect(),
            &["rable_main"].into(),
        )
    }
    /// Existing fixed runtime provider; no authentication of arbitrary bytes
    /// merely by format check, actual linker must retain compiler output.
    #[cfg(any(
        test,
        feature = "own-o0-scoped-loan-model",
        feature = "own-o0-typed-text-model"
    ))]
    pub(super) fn validate_fixed_runtime(&self, runtime: &[u8]) -> R<()> {
        self.check(self.abi())?;
        let mut exports = crate::buffer_link::FUNCTIONS
            .map(|(n, _)| n)
            .into_iter()
            .collect::<BTreeSet<_>>();
        if matches!(self.kind(), Kind::Text | Kind::TextAppend) {
            exports.insert(TYPED_UTF8_NAME);
        }
        if self.kind() == Kind::TextAppend {
            // The existing fixed bulk runtime exports reserve as well as append.
            // No own caller import or admission is added for reserve.
            exports.insert("rable_buffer_reserve_additional");
            exports.insert(TYPED_APPEND_NAME);
        }
        crate::buffer_link::validate_object(runtime, &BTreeSet::new(), &exports)
    }
    /// Exact linked-body binding (data-only): all bytes except the original
    /// relocation fields must match and every E8 resolves to its exact
    /// source helper or fixed known runtime. An independent model is still
    /// required; this method never creates an ELF or executes anything.
    #[cfg(any(
        test,
        feature = "own-o0-scoped-loan-model",
        feature = "own-o0-typed-text-model"
    ))]
    pub(super) fn bind_linked_image(&self, image: &[u8]) -> R<()> {
        self.check(self.abi())?;
        use object_reader::{
            Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
            read::elf::ElfFile64,
        };
        let file = ElfFile64::<object_reader::Endianness>::parse(image)
            .map_err(|e| err(&e.to_string()))?;
        if file.kind() != ObjectKind::Executable
            || file.architecture() != Architecture::X86_64
            || !file.is_little_endian()
            || file.dynamic_symbols().next().is_some()
        {
            return Err(err("not exact linked static ELF"));
        }
        let body = |name: &str, global: bool| -> R<(u64, &[u8])> {
            let mut found = file.symbols().filter(|s| s.name() == Ok(name));
            let s = found.next().ok_or_else(|| err("linked symbol absent"))?;
            if found.next().is_some()
                || !s.is_definition()
                || s.is_global() != global
                || s.kind() != SymbolKind::Text
                || s.size() == 0
            {
                return Err(err("linked symbol identity differs"));
            }
            let section = file
                .section_by_index(
                    s.section_index()
                        .ok_or_else(|| err("linked section absent"))?,
                )
                .map_err(|e| err(&e.to_string()))?;
            if section.kind() != SectionKind::Text {
                return Err(err("linked symbol outside text"));
            }
            Ok((
                s.address(),
                section
                    .data_range(s.address(), s.size())
                    .map_err(|e| err(&e.to_string()))?
                    .ok_or_else(|| err("linked body absent"))?,
            ))
        };
        let mut targets = BTreeMap::new();
        for (&id, n) in &self.view.names {
            targets.insert(id, body(n, id == self.view.entry)?.0);
        }
        for (&id, n) in &self.view.runtime {
            targets.insert(id, body(n, true)?.0);
        }
        for s in file.symbols() {
            if let Ok(name) = s.name()
                && name.starts_with("rable_resource_fn_")
                && !self.view.names.values().any(|n| n == name)
            {
                return Err(err("unexpected linked resource helper"));
            }
        }
        for d in &self.view.defs {
            let (address, actual) = body(&self.view.names[&d.id], d.export)?;
            let mut expected = self.view.text[d.start..d.end].to_vec();
            if actual.len() != expected.len() {
                return Err(err("linked function size differs"));
            }
            for c in self.view.calls.iter().filter(|c| c.caller == d.id) {
                let a = c.opcode_offset - d.start;
                let b = c.next_offset - d.start;
                let target = *targets
                    .get(&c.callee)
                    .ok_or_else(|| err("linked exact target absent"))?;
                let disp = i32::try_from(i128::from(target) - i128::from(address) - b as i128)
                    .map_err(|_| err("linked rel32 bound"))?;
                expected[a + 1..b].copy_from_slice(&disp.to_le_bytes());
            }
            if expected != actual {
                return Err(err("linked original function bytes/targets differ"));
            }
        }
        Ok(())
    }
    /// Report-only Text profile: original caller bytes/E8 relocations and
    /// exact mapped RX symbol extents, including the startup and all fixed
    /// runtime exports. The independent Text-only runtime binder is called
    /// separately for object relocation and STATE/readonly correspondence.
    #[cfg(feature = "own-o0-typed-text-model")]
    pub(super) fn bind_text_report_image(&self, image: &[u8]) -> R<()> {
        if self.kind() != Kind::Text {
            return Err(err("not the exact Text-only report profile"));
        }
        self.bind_text_family_report_image(image)
    }

    /// Append-only caller/startup and mapped export envelope; not an
    /// independent runtime object-to-image relocation/data certificate.
    #[cfg(feature = "own-o0-typed-append-model")]
    pub(super) fn bind_append_report_image(&self, image: &[u8]) -> R<()> {
        if self.kind() != Kind::TextAppend {
            return Err(err("not the exact TextAppend report profile"));
        }
        self.bind_text_family_report_image(image)
    }

    #[cfg(feature = "own-o0-typed-text-model")]
    fn bind_text_family_report_image(&self, image: &[u8]) -> R<()> {
        use super::fixed_runtime_image::{bind_startup, loads, mapped};
        use object_reader::{
            Object, ObjectSection, ObjectSymbol, SectionKind, SymbolKind, read::elf::ElfFile64,
        };
        self.bind_linked_image(image)?;
        bind_startup(image)?;
        let load = loads(image)?;
        let file =
            ElfFile64::<object_reader::Endianness>::parse(image).map_err(|why| why.to_string())?;
        let mut names = BTreeMap::new();
        names.insert("_start", true);
        for (&id, name) in &self.view.names {
            if names.insert(name.as_str(), id == self.view.entry).is_some() {
                return Err(err("duplicate exact source function identity"));
            }
        }
        for (name, _) in crate::buffer_link::FUNCTIONS {
            if names.insert(name, true).is_some() {
                return Err(err("duplicate exact runtime export identity"));
            }
        }
        if names.insert(TYPED_UTF8_NAME, true).is_some() {
            return Err(err("duplicate exact UTF8 export identity"));
        }
        if self.kind() == Kind::TextAppend {
            for name in ["rable_buffer_reserve_additional", TYPED_APPEND_NAME] {
                if names.insert(name, true).is_some() {
                    return Err(err("duplicate exact Append runtime export identity"));
                }
            }
        }
        let mut extents = Vec::new();
        for (name, global) in names {
            let mut found = file.symbols().filter(|s| s.name() == Ok(name));
            let s = found.next().ok_or_else(|| err("report symbol absent"))?;
            if found.next().is_some()
                || !s.is_definition()
                || s.is_global() != global
                || s.is_weak()
                || s.kind() != SymbolKind::Text
                || s.size() == 0
            {
                return Err(err("report symbol identity differs"));
            }
            let section = file
                .section_by_index(
                    s.section_index()
                        .ok_or_else(|| err("report section absent"))?,
                )
                .map_err(|why| why.to_string())?;
            let body = section
                .data_range(s.address(), s.size())
                .map_err(|why| why.to_string())?
                .ok_or_else(|| err("report body absent"))?;
            let end = s
                .address()
                .checked_add(s.size())
                .ok_or_else(|| err("report extent overflow"))?;
            if section.kind() != SectionKind::Text
                || mapped(image, &load, s.address(), s.size(), 5)? != body
                || extents.iter().any(|&(a, b)| a < end && s.address() < b)
            {
                return Err(err("report original RX mapping or disjoint extent differs"));
            }
            extents.push((s.address(), end));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::typed_resource_abi::TypedProfile;
    use super::*;
    use rable_logic::{
        prepare_composed_text_append_layout, prepare_composed_text_graph,
        prepare_composed_text_machine_layout, prepare_scoped_loan_byte_graph,
        prepare_scoped_loan_machine_layout, prepare_scoped_pair_machine_layout,
    };
    fn proof(src: &str) -> rable_logic::VerifiedSequenceModule {
        rable_logic::verify_sequence_module(
            &rable_mir::owned_sequence::lower_module(&rable_syntax::parse(src).unwrap()).unwrap(),
        )
        .unwrap()
    }
    fn common(abi: &TypedResourceAbi<'_>, kind: Kind) {
        let c = Candidate::build(abi).unwrap();
        assert_eq!(c.kind(), kind);
        assert_eq!(c.frames().len(), abi.frames().len());
        assert_eq!(
            c.shapes().len(),
            abi.verified_module().module().shapes.len()
        );
        assert_eq!(c.object(), Candidate::build(abi).unwrap().object());
        assert!(c.bind_linked_image(c.object()).is_err());
        assert!(c.validate_fixed_runtime(c.object()).is_err());
        let duplicate = TypedResourceAbi::new(abi.profile()).unwrap();
        assert!(c.check(&duplicate).is_err());
        let mut calls = c.view.calls.clone();
        calls[0].opcode_offset += 1;
        assert!(
            c.object
                .check_binding(RelocText {
                    calls: &calls,
                    ..c.view.reloc()
                })
                .is_err()
        );
        for d in &c.view.defs {
            if d.id != c.view.entry {
                let mut defs = c.view.defs.clone();
                let bad = defs.iter_mut().find(|f| f.id == d.id).unwrap();
                bad.signature.result = Word::UnitResult;
                assert!(
                    c.object
                        .check_binding(RelocText {
                            definitions: &defs,
                            ..c.view.reloc()
                        })
                        .is_err()
                );
            }
        }
        if matches!(kind, Kind::Text | Kind::TextAppend)
            && let Some(i) = c
                .view
                .calls
                .iter()
                .position(|c| c.callee == TYPED_UTF8_IMPORT)
        {
            assert_eq!(c.view.calls[i].statement, TYPED_TERMINATOR_SITE);
            let mut calls = c.view.calls.clone();
            calls[i].statement = 0;
            assert!(
                RelocObject::new(RelocText {
                    calls: &calls,
                    ..c.view.reloc()
                })
                .is_err()
            );
        }
        if kind == Kind::TextAppend {
            assert!(c.view.runtime.contains_key(&TYPED_APPEND_IMPORT));
        }
        if kind == Kind::PairLoan {
            assert!(
                c.view
                    .defs
                    .iter()
                    .any(|d| matches!(d.signature.result, Word::TypedLoanPair(..)))
            );
        }
        if kind == Kind::SingleLoan {
            assert!(
                c.view
                    .defs
                    .iter()
                    .any(|d| matches!(d.signature.result, Word::TypedLoanToken(_)))
            );
        }
    }
    #[test]
    fn actual_own_text_and_append_et_rel() {
        let p = proof(include_str!(
            "../../../../examples/closed-typed-sequence/text-status.rb"
        ));
        let g = prepare_composed_text_graph(&p).unwrap();
        let m = prepare_composed_text_machine_layout(&g).unwrap();
        common(
            &TypedResourceAbi::new(TypedProfile::Text(&m)).unwrap(),
            Kind::Text,
        );
        let p = proof(include_str!("../../tests/fixtures/o0_typed_append.rb"));
        let g = prepare_composed_text_graph(&p).unwrap();
        let m = prepare_composed_text_append_layout(&g).unwrap();
        common(
            &TypedResourceAbi::new(TypedProfile::TextAppend(&m)).unwrap(),
            Kind::TextAppend,
        );
    }
    #[test]
    fn actual_own_single_and_pair_loan_et_rel() {
        let p = proof(include_str!(
            "../../../../examples/closed-typed-sequence/scoped-loan-status.rb"
        ));
        let g = prepare_scoped_loan_byte_graph(&p).unwrap();
        let m = prepare_scoped_loan_machine_layout(&g).unwrap();
        common(
            &TypedResourceAbi::new(TypedProfile::Loan(&m)).unwrap(),
            Kind::SingleLoan,
        );
        let p = proof(include_str!("../../tests/fixtures/o0_typed_pair.rb"));
        let g = prepare_scoped_loan_byte_graph(&p).unwrap();
        let m = prepare_scoped_pair_machine_layout(&g).unwrap();
        common(
            &TypedResourceAbi::new(TypedProfile::Pair(&m)).unwrap(),
            Kind::PairLoan,
        );
    }
}

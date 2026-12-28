//! Private own O0 borrowed map cursor caller. Exact retained iterator proof;
//! no other graph conversion, runtime implementation, or executable admission.
use super::super::reloc_object::{
    CallSite, Definition, Flavor, HeapIteratorImport as H, HeapRuntimeImport as M, Import,
    RelocObject, RelocText, Signature, Word,
};
use super::{AsmError, Assembler, Condition, FrameLayout, Register, StackSlot};
use rable_logic::heap_map_proof::VerifiedMapIterator;
use rable_mir::{
    heap_map_graph::{
        HeapMapTier, MapIteratorField as F, MapIteratorGraph, MapIteratorOperation as I,
        MapIteratorReturnValue as V, MapIteratorSite, Operation as O,
    },
    typed_map_scalar::{CollectionType, ScalarKind},
};
use rable_semantics::{
    HeapMapIteratorOperation as J, HeapMapIteratorPlan, HeapMapIteratorScalarKind as K,
    HeapMapIteratorSite, HeapMapMarker, HeapMapOperation as Q, map_iterator_footprint::Completion,
};
use std::collections::{BTreeMap, BTreeSet};
type R<T> = Result<T, String>;
const A: Register = Register::Rax;
const C: Register = Register::Rcx;
const D: Register = Register::Rdx;
fn err(s: &str) -> String {
    format!("own O0 borrowed iterator: {s}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|e| format!("iterator assembler: {e:?}"))
}
fn narrow(n: usize) -> R<u16> {
    u16::try_from(n).map_err(|_| err("role extent"))
}
fn offset(n: usize) -> R<u32> {
    u32::try_from(n).map_err(|_| err("offset extent"))
}
fn observed_kind(k: ScalarKind) -> K {
    match k {
        ScalarKind::Bool => K::Bool,
        ScalarKind::U8 => K::U8,
        ScalarKind::I16 => K::I16,
        ScalarKind::U64 => K::U64,
    }
}
fn wire_kind(k: ScalarKind) -> Word {
    match k {
        ScalarKind::Bool => Word::Bool,
        ScalarKind::U8 => Word::U8,
        ScalarKind::I16 => Word::I16,
        ScalarKind::U64 => Word::U64,
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ImportKind {
    Map(M),
    Cursor(H),
}
impl ImportKind {
    fn id(self) -> usize {
        match self {
            Self::Map(m) => m.id(),
            Self::Cursor(c) => c.id(),
        }
    }
    fn name(self) -> &'static str {
        match self {
            Self::Map(m) => m.name(),
            Self::Cursor(c) => c.name(),
        }
    }
    fn signature(self) -> R<Signature> {
        match self {
            Self::Map(m) => m.signature(false).ok_or_else(|| err("Map wire absent")),
            Self::Cursor(c) => Ok(c.signature()),
        }
    }
}
#[derive(Debug, Eq, PartialEq)]
struct Body {
    bytes: Vec<u8>,
    plan: HeapMapIteratorPlan,
    definitions: Vec<Definition>,
    imports: Vec<Import>,
    calls: Vec<CallSite>,
    names: BTreeSet<&'static str>,
}
impl Body {
    fn view(&self) -> RelocText<'_> {
        RelocText {
            text: &self.bytes,
            definitions: &self.definitions,
            imports: &self.imports,
            calls: &self.calls,
            flavor: Flavor::HeapIterator { entry_id: 0 },
        }
    }
}
struct Emit<'p> {
    graph: &'p MapIteratorGraph,
    frame: FrameLayout,
    marker: usize,
    code: Assembler,
    sites: Vec<HeapMapIteratorSite>,
    calls: Vec<CallSite>,
    imports: BTreeMap<usize, ImportKind>,
}
impl<'p> Emit<'p> {
    fn owner(&self, n: usize) -> R<u16> {
        if n >= self.graph.owner_types().len() {
            return Err(err("owner role absent"));
        }
        narrow(n)
    }
    fn cursor(&self, n: usize) -> R<u16> {
        if n >= self.graph.cursors().len() {
            return Err(err("cursor role absent"));
        }
        narrow(self.graph.owner_types().len() + n)
    }
    fn result(&self, n: usize) -> R<[u16; 3]> {
        if n >= self.graph.result_types().len() {
            return Err(err("result role absent"));
        }
        let s = self.graph.owner_types().len() + self.graph.cursors().len() + 3 * n;
        Ok([narrow(s)?, narrow(s + 1)?, narrow(s + 2)?])
    }
    fn slot(&self, role: u16) -> R<StackSlot> {
        let i = self
            .marker
            .checked_sub(usize::from(role))
            .ok_or_else(|| err("role out of frame"))?;
        asm(self.frame.slot(i))
    }
    fn load(&mut self, role: u16, reg: Register) -> R<()> {
        let slot = self.slot(role)?;
        asm(self.code.load(reg, slot))
    }
    fn store(&mut self, role: u16, reg: Register) -> R<()> {
        let slot = self.slot(role)?;
        asm(self.code.store(slot, reg))
    }
    fn imm(&mut self, n: u64) -> R<()> {
        asm(self.code.mov_imm(A, n))
    }
    fn require(&mut self, n: u64, c: Condition) -> R<()> {
        asm(self.code.mov_imm(C, n))?;
        asm(self.code.cmp(A, C))?;
        let ok = asm(self.code.new_label())?;
        asm(self.code.jcc(c, ok))?;
        asm(self.code.trap())?;
        asm(self.code.bind(ok))
    }
    fn exact(&mut self, n: u64) -> R<()> {
        self.require(n, Condition::Eq)
    }
    fn upper(&mut self, n: u64) -> R<()> {
        self.require(n, Condition::BelowEq)
    }
    fn positive(&mut self) -> R<()> {
        self.require(0, Condition::Greater)
    }
    fn canonical(&mut self, k: ScalarKind) -> R<()> {
        match k {
            ScalarKind::Bool => self.upper(1),
            ScalarKind::U8 => self.upper(255),
            ScalarKind::I16 => self.upper(65535),
            ScalarKind::U64 => Ok(()),
        }
    }
    fn token_arg(&mut self, role: u16) -> R<()> {
        self.load(role, A)?;
        self.positive()?;
        asm(self.code.mov_reg(Register::Rdi, A))
    }
    fn word_arg(&mut self, n: u64, pos: usize) -> R<()> {
        self.imm(n)?;
        asm(self.code.mov_reg(asm(Register::sysv_argument(pos))?, A))
    }
    fn vacant(&mut self, role: u16) -> R<()> {
        self.load(role, A)?;
        self.exact(0)
    }
    fn field_kind(&self, res: usize, f: F) -> R<ScalarKind> {
        self.graph
            .result_types()
            .get(res)
            .and_then(|r| r.field_kind(f))
            .ok_or_else(|| err("original typed result field absent"))
    }
    fn owner_kind(&self, id: usize) -> R<(ScalarKind, ScalarKind)> {
        match self.graph.owner_types().get(id) {
            Some(CollectionType::Map { key, value }) => Ok((*key, *value)),
            _ => Err(err("source not exact Map owner")),
        }
    }
    fn call(&mut self, ordinal: usize, rt: ImportKind) -> R<u32> {
        let s = self.code.position();
        asm(self.code.emit(&[0xe8, 0, 0, 0, 0]))?;
        let end = self.code.position();
        let sig = rt.signature()?;
        self.imports.insert(rt.id(), rt);
        self.calls.push(CallSite {
            caller: 0,
            block: 0,
            statement: ordinal,
            callee: rt.id(),
            opcode_offset: s,
            next_offset: end,
            signature: sig,
        });
        offset(s)
    }
    fn packet(&mut self, ordinal: usize, source: &'p MapIteratorSite) -> R<()> {
        if !self
            .graph
            .sites()
            .get(ordinal)
            .is_some_and(|s| std::ptr::eq(s, source))
            || ordinal != self.sites.len()
        {
            return Err(err("original packet identity differs"));
        }
        let mut d = HeapMapIteratorSite {
            offset: 0,
            operation: J::Begin,
            owner: None,
            cursor: None,
            dest: None,
            status: None,
            key: None,
            value: None,
            marker: HeapMapMarker {
                start: 0,
                end: 0,
                value: narrow(ordinal + 1)?,
            },
        };
        match source.operation {
            I::Map(op) => {
                let (owner, kind) = match op {
                    O::Empty { owner } => (owner, Q::Create),
                    O::Reserve { owner, .. } => (owner, Q::Reserve),
                    O::Put { owner, .. } => (owner, Q::Put),
                    O::Get { owner, .. } => (owner, Q::Get),
                    O::Remove { owner, .. } => (owner, Q::Remove),
                    O::Move { source, .. } => (source, Q::Move),
                    O::Drop { owner } => (owner, Q::Drop),
                };
                let role = self.owner(owner)?;
                d.owner = Some(role);
                d.operation = J::Map(kind);
                let (key_kind, value_kind) = self.owner_kind(owner)?;
                match op {
                    O::Empty { .. } => {
                        self.vacant(role)?;
                        d.offset = self.call(ordinal, ImportKind::Map(M::Create))?;
                        self.positive()?;
                        self.store(role, A)?;
                    }
                    O::Reserve { target, dest, .. } => {
                        if !HeapMapTier::Slots8.allows_capacity(target) {
                            return Err(err("capacity outside Slots8"));
                        }
                        let [status, ..] = self.result(dest)?;
                        d.status = Some(status);
                        self.token_arg(role)?;
                        self.word_arg(target, 1)?;
                        d.offset = self.call(ordinal, ImportKind::Map(M::Reserve))?;
                        self.upper(2)?;
                        self.store(status, A)?;
                    }
                    O::Put { key, dest, .. }
                    | O::Get { key, dest, .. }
                    | O::Remove { key, dest, .. } => {
                        if key_kind.decode(key).is_err() {
                            return Err(err("typed key not canonical"));
                        }
                        let [status, _, payload] = self.result(dest)?;
                        d.status = Some(status);
                        d.value = Some(payload);
                        self.token_arg(role)?;
                        self.word_arg(key, 1)?;
                        let (rt, max) = match op {
                            O::Put { value, .. } => {
                                if value_kind.decode(value).is_err() {
                                    return Err(err("typed value not canonical"));
                                }
                                self.word_arg(value, 2)?;
                                (M::Put, 2)
                            }
                            O::Get { .. } => (M::Get, 1),
                            O::Remove { .. } => (M::Remove, 1),
                            _ => unreachable!(),
                        };
                        d.offset = self.call(ordinal, ImportKind::Map(rt))?;
                        self.upper(max)?;
                        self.store(status, A)?;
                        asm(self.code.mov_reg(A, D))?;
                        self.canonical(self.field_kind(dest, F::Value)?)?;
                        self.store(payload, A)?;
                    }
                    O::Move { dest, .. } => {
                        if owner == dest || self.owner_kind(dest)? != (key_kind, value_kind) {
                            return Err(err("move nominal role alias"));
                        }
                        let dest = self.owner(dest)?;
                        d.dest = Some(dest);
                        self.load(role, A)?;
                        self.positive()?;
                        asm(self.code.mov_reg(D, A))?;
                        self.vacant(dest)?;
                        self.imm(0)?;
                        d.offset = offset(self.code.position())?;
                        self.store(role, A)?;
                        self.store(dest, D)?;
                    }
                    O::Drop { .. } => {
                        self.token_arg(role)?;
                        d.offset = self.call(ordinal, ImportKind::Map(M::Drop))?;
                        self.exact(0)?;
                        self.store(role, A)?;
                    }
                }
            }
            I::Begin { owner, cursor } => {
                let o = self.owner(owner)?;
                let c = self.cursor(cursor)?;
                if self.graph.cursors()[cursor].owner != owner {
                    return Err(err("cursor lender identity differs"));
                }
                d.operation = J::Begin;
                d.owner = Some(o);
                d.cursor = Some(c);
                self.vacant(c)?;
                self.token_arg(o)?;
                d.offset = self.call(ordinal, ImportKind::Cursor(H::Begin))?;
                self.positive()?;
                self.store(c, A)?;
            }
            I::Next { cursor, dest } => {
                let c = self.cursor(cursor)?;
                let [present, key, value] = self.result(dest)?;
                d.operation = J::Next;
                d.cursor = Some(c);
                d.status = Some(present);
                d.key = Some(key);
                d.value = Some(value);
                self.token_arg(c)?;
                // Logical lane order is increasing address, unlike assembler
                // slot numbering. The sole pointer names exactly the two
                // source-bound adjacent result words, never the status lane.
                let k = self.slot(key)?.displacement();
                let v = self.slot(value)?.displacement();
                if k.checked_add(8) != Some(v) || present.checked_add(1) != Some(key) {
                    return Err(err("next pair not exactly adjacent"));
                }
                let mut lea = vec![0x48, 0x8d, 0xb5];
                lea.extend(k.to_le_bytes());
                asm(self.code.emit(&lea))?;
                d.offset = self.call(ordinal, ImportKind::Cursor(H::Next))?;
                self.upper(1)?;
                self.store(present, A)?;
                self.load(key, A)?;
                self.canonical(self.field_kind(dest, F::Key)?)?;
                self.load(value, A)?;
                self.canonical(self.field_kind(dest, F::Value)?)?;
            }
            I::End { cursor } => {
                let c = self.cursor(cursor)?;
                d.operation = J::End;
                d.cursor = Some(c);
                self.token_arg(c)?;
                d.offset = self.call(ordinal, ImportKind::Cursor(H::End))?;
                self.exact(0)?;
                self.store(c, A)?;
            }
        }
        self.imm(u64::from(d.marker.value))?;
        d.marker.start = offset(self.code.position())?;
        self.store(narrow(self.marker)?, A)?;
        d.marker.end = offset(self.code.position())?;
        self.sites.push(d);
        Ok(())
    }
}
fn emit(proof: &VerifiedMapIterator) -> R<Body> {
    let g = proof.graph();
    if g.tier() != HeapMapTier::Slots8
        || g.sites().is_empty()
        || g.sites().len() > 64
        || g.owner_types().len() > 8
        || g.cursors().is_empty()
        || g.cursors().len() > 2
        || g.result_types().len() > 64
        || g.positive_reserve_sites() > 3
        || proof.histories().len() != proof.references().len()
        || g.allowed_returns().iter().any(|&v| v > 255)
        || proof.histories().iter().any(|h| match h.completion {
            Completion::Returned(v) => g.return_kind().encode(v).ok().is_none_or(|n| n > 255),
            Completion::MissingResponse { .. } => false,
        })
    {
        return Err(err("original proof outside exact iterator bounds"));
    }
    let marker = g.owner_types().len() + g.cursors().len() + 3 * g.result_types().len();
    let frame = asm(FrameLayout::new(marker + 1))?;
    let mut e = Emit {
        graph: g,
        frame,
        marker,
        code: Assembler::new(),
        sites: vec![],
        calls: vec![],
        imports: BTreeMap::new(),
    };
    asm(e.code.prologue(frame))?;
    e.imm(0)?;
    for role in 0..=marker {
        e.store(narrow(role)?, A)?;
    }
    for (ordinal, source) in g.sites().iter().enumerate() {
        e.packet(ordinal, source)?;
    }
    for role in 0..(g.owner_types().len() + g.cursors().len()) {
        e.vacant(narrow(role)?)?;
    }
    match g.return_value() {
        V::Literal(v) => e.imm(
            g.return_kind()
                .encode(v)
                .map_err(|_| err("invalid typed return"))?,
        )?,
        V::Field { result, field } => {
            if e.field_kind(result, field)? != g.return_kind() {
                return Err(err("return field type differs"));
            }
            let [s, k, v] = e.result(result)?;
            e.load(
                match field {
                    F::Status | F::Present => s,
                    F::Key => k,
                    F::Value => v,
                },
                A,
            )?;
        }
    }
    e.canonical(g.return_kind())?;
    e.upper(255)?;
    let mut add = vec![0x48, 0x81, 0xc4];
    add.extend(frame.frame_bytes().to_le_bytes());
    asm(e.code.emit(&add))?;
    asm(e.code.epilogue())?;
    let bytes = asm(e.code.finish())?;
    let owner_types = (0..g.owner_types().len())
        .map(|i| match g.owner_types()[i] {
            CollectionType::Map { key, value } => Ok((observed_kind(key), observed_kind(value))),
            _ => Err(err("nonmap owner")),
        })
        .collect::<R<Vec<_>>>()?;
    let plan = HeapMapIteratorPlan {
        frame_size: frame.frame_bytes(),
        slot_offset: frame.frame_bytes() - (frame.slot_count() * 8) as u32,
        slot_words: narrow(marker + 1)?,
        owner_slots: (0..g.owner_types().len())
            .map(narrow)
            .collect::<R<Vec<_>>>()?,
        owner_types,
        cursor_slots: (0..g.cursors().len())
            .map(|id| narrow(g.owner_types().len() + id))
            .collect::<R<Vec<_>>>()?,
        marker_slot: narrow(marker)?,
        sites: e.sites,
    };
    rable_semantics::map_iterator_comparison::compare_iterator_catalog(g, &plan)
        .map_err(|why| format!("iterator source catalog: {why:?}"))?;
    let definitions = vec![Definition {
        id: 0,
        start: 0,
        end: bytes.len(),
        signature: Signature {
            params: vec![],
            result: wire_kind(g.return_kind()),
        },
        export: true,
    }];
    let names = e.imports.values().map(|r| r.name()).collect();
    let imports = e
        .imports
        .into_values()
        .map(|r| {
            Ok(Import {
                id: r.id(),
                signature: r.signature()?,
            })
        })
        .collect::<R<Vec<_>>>()?;
    Ok(Body {
        bytes,
        plan,
        definitions,
        imports,
        calls: e.calls,
        names,
    })
}
struct Candidate<'p> {
    proof: &'p VerifiedMapIterator,
    body: Body,
    object: RelocObject,
}
impl<'p> Candidate<'p> {
    fn build(proof: &'p VerifiedMapIterator) -> R<Self> {
        let body = emit(proof)?;
        let object = RelocObject::new(body.view())?;
        let out = Self {
            proof,
            body,
            object,
        };
        out.check(proof)?;
        Ok(out)
    }
    fn check(&self, proof: &VerifiedMapIterator) -> R<()> {
        if !std::ptr::eq(self.proof, proof) || emit(self.proof)? != self.body {
            return Err(err("original iterator proof or caller bytes differ"));
        }
        self.object.check_binding(self.body.view())?;
        crate::buffer_link::validate_object(
            self.object.bytes(),
            &self.body.names,
            &["rable_main"].into(),
        )
    }
}

/// Held no-launch original. No process/path API and unchanged runtime source.
struct Retained {
    directory: tempfile::TempDir,
    directory_file: std::fs::File,
    file: std::fs::File,
    path: std::path::PathBuf,
    bytes: Vec<u8>,
}
impl Retained {
    fn link(c: &Candidate<'_>, runtime: &[u8]) -> R<Self> {
        use std::{
            fs,
            os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt, PermissionsExt},
        };
        c.check(c.proof)?;
        crate::buffer_link::validate_own_iterator_runtime(runtime)?;
        let directory = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir()
            .map_err(|e| e.to_string())?;
        let directory_file = fs::OpenOptions::new()
            .read(true)
            .custom_flags(0o200000 | 0o400000)
            .open(directory.path())
            .map_err(|e| e.to_string())?;
        let path = directory.path().join("private-iterator-model");
        if !matches!(fs::symlink_metadata(&path),Err(e) if e.kind()==std::io::ErrorKind::NotFound) {
            return Err(err("unexpected preexisting model image"));
        }
        crate::link_parts(c.object.bytes(), Some(runtime), None, &path)?;
        let file = fs::OpenOptions::new()
            .read(true)
            .custom_flags(0o400000)
            .open(&path)
            .map_err(|e| e.to_string())?;
        let m = file.metadata().map_err(|e| e.to_string())?;
        if !m.is_file() || m.nlink() != 1 || !(1..=16 * 1024 * 1024).contains(&m.len()) {
            return Err(err("bad held original"));
        }
        file.set_permissions(fs::Permissions::from_mode(0o400))
            .map_err(|e| e.to_string())?;
        let mut bytes = vec![0; m.len() as usize];
        file.read_exact_at(&mut bytes, 0)
            .map_err(|e| e.to_string())?;
        let this = Self {
            directory,
            directory_file,
            file,
            path,
            bytes,
        };
        this.check(c)?;
        Ok(this)
    }
    fn check(&self, c: &Candidate<'_>) -> R<()> {
        use std::{
            fs,
            os::unix::fs::{FileExt, MetadataExt},
        };
        let dm = self.directory_file.metadata().map_err(|e| e.to_string())?;
        let dn = fs::symlink_metadata(self.directory.path()).map_err(|e| e.to_string())?;
        let held = self.file.metadata().map_err(|e| e.to_string())?;
        let named = fs::symlink_metadata(&self.path).map_err(|e| e.to_string())?;
        if !dm.is_dir()
            || !dn.is_dir()
            || dm.mode() & 0o7777 != 0o700
            || dm.dev() != dn.dev()
            || dm.ino() != dn.ino()
            || !held.is_file()
            || !named.is_file()
            || held.dev() != named.dev()
            || held.ino() != named.ino()
            || held.mode() & 0o7777 != 0o400
            || named.mode() & 0o7777 != 0o400
            || held.uid() != dm.uid()
            || held.nlink() != 1
            || named.nlink() != 1
            || held.len() != self.bytes.len() as u64
        {
            return Err(err("held original identity/mode differs"));
        }
        let mut actual = vec![0; self.bytes.len()];
        self.file
            .read_exact_at(&mut actual, 0)
            .map_err(|e| e.to_string())?;
        if actual != self.bytes {
            return Err(err("held original changed"));
        }
        crate::typed_sequence_kernel::heap_map_fixture::check_own_iterator_linked(
            &c.body.bytes,
            &c.body.plan,
            &self.bytes,
        )
    }
}

#[test]
fn actual_own_o0_borrowed_iterator_original_histories_no_launch() {
    use crate::typed_sequence_kernel::heap_map_fixture::own_iterator_source;
    use rable_semantics::{
        HeapMapIteratorModelRun as Run, ResourceFixtureAllocation as A,
        map_iterator_comparison::{compare_iterator_catalog, compare_iterator_machine},
        model_closed_heap_map_iterator_elf_checked,
        resource_reference::ReserveResponse as R,
    };
    let runtime = crate::buffer_link::compile_heap_map_iterator_runtime().unwrap();
    let plain = crate::buffer_link::compile_heap_map_runtime().unwrap();
    let set = crate::buffer_link::compile_heap_set_runtime().unwrap();
    assert!(crate::buffer_link::validate_own_iterator_runtime(&plain).is_err());
    assert!(crate::buffer_link::validate_own_iterator_runtime(&set).is_err());
    let mut total = 0;
    for (case, k, normal) in [(0, 1, 73), (1, 3, 1)] {
        let proof = own_iterator_source(case).unwrap();
        let c = Candidate::build(&proof).unwrap();
        let duplicate = own_iterator_source(case).unwrap();
        assert!(c.check(&duplicate).is_err());
        let retained = Retained::link(&c, &runtime).unwrap();
        let mut counts = (0, 0);
        for (history, expected) in proof.histories().iter().zip(proof.references()) {
            retained.check(&c).unwrap();
            let schedule: Vec<_> = history
                .responses
                .iter()
                .map(|r| match r {
                    R::Available => A::Available,
                    R::Denied => A::Denied,
                })
                .collect();
            let actual = model_closed_heap_map_iterator_elf_checked(
                &retained.bytes,
                1_000_000,
                &c.body.plan,
                &schedule,
            )
            .unwrap();
            let returned = match history.completion {
                Completion::Returned(v) => Some(v),
                Completion::MissingResponse { .. } => None,
            };
            compare_iterator_machine(
                proof.graph(),
                &history.responses,
                expected,
                returned,
                &c.body.plan,
                &actual,
            )
            .unwrap();
            match actual {
                Run::Complete(actual) => {
                    assert_eq!(history.responses.len(), k);
                    assert_eq!(actual.allocations_consumed, k);
                    assert_eq!(actual.unused_allocations, 0);
                    let want = proof
                        .graph()
                        .return_kind()
                        .encode(returned.unwrap())
                        .unwrap();
                    assert_eq!(actual.elf.exit_arg, want);
                    if schedule.iter().all(|r| *r == A::Available) {
                        assert_eq!(actual.elf.exit, normal);
                    }
                    counts.0 += 1;
                }
                Run::MissingResponse(actual) => {
                    assert!(history.responses.len() < k);
                    assert_eq!(actual.allocations_consumed, history.responses.len());
                    counts.1 += 1;
                }
            }
            retained.check(&c).unwrap();
        }
        assert_eq!(counts, (1 << k, (1 << k) - 1));
        total += counts.0 + counts.1;
        // Reject even well-formed adjacent pair substitution. This is not a
        // generic pointer test; exact frame pair identity belongs to source.
        let mut wrong = c.body.plan.clone();
        let next: Vec<_> = wrong
            .sites
            .iter()
            .enumerate()
            .filter_map(|(i, s)| (s.operation == J::Next).then_some(i))
            .collect();
        let (a, b) = (next[0], next[1]);
        let first = (wrong.sites[a].key, wrong.sites[a].value);
        let second = (wrong.sites[b].key, wrong.sites[b].value);
        (wrong.sites[a].key, wrong.sites[a].value) = second;
        (wrong.sites[b].key, wrong.sites[b].value) = first;
        assert!(compare_iterator_catalog(proof.graph(), &wrong).is_err());
        assert!(
            model_closed_heap_map_iterator_elf_checked(
                &retained.bytes,
                1_000_000,
                &wrong,
                &vec![A::Available; k]
            )
            .is_err()
        );
        let mut bad = c.body.plan.clone();
        bad.sites[next[0]].offset += 1;
        assert!(
            model_closed_heap_map_iterator_elf_checked(
                &retained.bytes,
                1_000_000,
                &bad,
                &vec![A::Available; k]
            )
            .is_err()
        );
        eprintln!(
            "own O0 borrowed iterator case {case}: {} retained bytes, {counts:?}, normal {normal}",
            retained.bytes.len()
        );
    }
    assert_eq!(total, 18);
}

#[path = "heap_iterator_fixed_smoke.rs"]
mod fixed_smoke;

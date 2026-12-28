//! First private proof-bound own O0 freestanding object. No public route,
//! startup/process entry in the object, external loader, linker, filesystem
//! publication or generated child process. The model-only observer embeds the
//! actual object text in an isolated fixed test caller as data.
use super::{Text, elf, lower, object};
use rable_logic::VerifiedProgram;
use rable_mir::{Program, Ty};
use rable_semantics::{ElfObservation, Outcome, compare_model_return, execute, model_linux_elf};

const FUEL: u64 = 100_000;

fn selected_id(proof: &VerifiedProgram, entry: &str) -> Result<usize, String> {
    let p = proof.program();
    let selected = rable_mir::freestanding_entry(p, entry)?;
    if !matches!(selected.ret, Ty::U64 | Ty::Bool) {
        return Err("private O0 closed object result outside u64/bool subset".into());
    }
    p.functions
        .iter()
        .position(|f| std::ptr::eq(f, selected))
        .ok_or_else(|| "private O0 object selected source identity missing".into())
}

/// Proof-bound immutable object data. The original source identity remains
/// exact, including the unselected original declarations. Only the selected
/// noncalling body participates in this first closed object's text extent.
#[derive(Debug)]
pub(super) struct Candidate {
    original: Program,
    entry: String,
    selected: usize,
    text: Text,
    bytes: Vec<u8>,
}
impl Candidate {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub(super) fn build(proof: &VerifiedProgram, entry: &str) -> Result<Self, String> {
        let selected = selected_id(proof, entry)?;
        let (actual, text) = lower::lower_selected(proof, entry)?;
        if actual != selected || text.entry_offset != 0 {
            return Err("private O0 object lowered selected source identity differs".into());
        }
        let ranges = [object::FunctionRange {
            source_id: selected,
            start: 0,
            end: text.bytes.len(),
        }];
        let bytes = object::encode(object::ClosedText {
            text: &text.bytes,
            functions: &ranges,
            entry_id: selected,
        })?;
        let result = Self {
            original: proof.program().clone(),
            entry: entry.to_owned(),
            selected,
            text,
            bytes,
        };
        result.check_binding(proof, entry)?;
        Ok(result)
    }

    pub(super) fn check_binding(&self, proof: &VerifiedProgram, entry: &str) -> Result<(), String> {
        if self.original != *proof.program()
            || self.entry != entry
            || self.selected != selected_id(proof, entry)?
            || self.text.entry_offset != 0
        {
            return Err("private O0 object differs from original selected proof".into());
        }
        // Re-run the exact selected-source lowering with the supplied proof;
        // the cached object's bytes cannot stand in for per-check evidence.
        let (actual, fresh) = lower::lower_selected(proof, entry)?;
        if actual != self.selected || fresh.entry_offset != 0 || fresh.bytes != self.text.bytes {
            return Err("private O0 object retained proof/body differs".into());
        }
        let ranges = [object::FunctionRange {
            source_id: self.selected,
            start: 0,
            end: self.text.bytes.len(),
        }];
        object::validate(
            &self.bytes,
            object::ClosedText {
                text: &self.text.bytes,
                functions: &ranges,
                entry_id: self.selected,
            },
        )
    }

    pub(super) fn observe(
        &self,
        proof: &VerifiedProgram,
        entry: &str,
    ) -> Result<ElfObservation, String> {
        self.check_binding(proof, entry)?;
        observe_object(proof, entry, &self.bytes)
    }
}

fn read<const N: usize>(bytes: &[u8], at: usize) -> Result<[u8; N], String> {
    let end = at
        .checked_add(N)
        .ok_or("private O0 object field offset overflow")?;
    bytes
        .get(at..end)
        .ok_or("private O0 object truncated field")?
        .try_into()
        .map_err(|_| "private O0 object field extent".into())
}
fn u16_at(bytes: &[u8], at: usize) -> Result<u16, String> {
    Ok(u16::from_le_bytes(read(bytes, at)?))
}
fn u32_at(bytes: &[u8], at: usize) -> Result<u32, String> {
    Ok(u32::from_le_bytes(read(bytes, at)?))
}
fn u64_at(bytes: &[u8], at: usize) -> Result<u64, String> {
    Ok(u64::from_le_bytes(read(bytes, at)?))
}
fn region(bytes: &[u8], offset: u64, len: u64) -> Result<&[u8], String> {
    let at = usize::try_from(offset).map_err(|_| "private O0 object offset bound")?;
    let len = usize::try_from(len).map_err(|_| "private O0 object size bound")?;
    let end = at
        .checked_add(len)
        .ok_or("private O0 object range overflow")?;
    bytes
        .get(at..end)
        .ok_or_else(|| "private O0 object range outside bytes".into())
}

/// Independently extract the actual section bytes and `rable_entry` from the
/// serialized ET_REL header/section/symbol records. No compiler-supplied
/// entry offset or cached Text is used. Closed single-function objects have
/// only the null and one global text symbol; no relocation is permitted.
pub(super) fn extract_closed(bytes: &[u8]) -> Result<(&[u8], usize), String> {
    if bytes.get(..7) != Some(b"\x7fELF\x02\x01\x01")
        || u16_at(bytes, 16)? != 1
        || u16_at(bytes, 18)? != 62
        || u64_at(bytes, 24)? != 0
        || u64_at(bytes, 32)? != 0
        || u16_at(bytes, 56)? != 0
        || u16_at(bytes, 58)? != 64
        || u16_at(bytes, 60)? != 7
        || u16_at(bytes, 62)? != 5
    {
        return Err("private O0 object actual header not closed ET_REL".into());
    }
    let table = region(bytes, u64_at(bytes, 40)?, 7 * 64)?;
    let text = &table[64..128];
    let rela = &table[128..192];
    let sym = &table[192..256];
    let strtab = &table[256..320];
    let note = &table[384..448];
    if u32_at(text, 4)? != 1
        || u64_at(text, 8)? != 6
        || u64_at(text, 16)? != 0
        || u32_at(rela, 4)? != 4
        || u64_at(rela, 32)? != 0
        || u32_at(sym, 4)? != 2
        || u64_at(sym, 32)? != 48
        || u32_at(sym, 40)? != 4
        || u32_at(sym, 44)? != 1
        || u64_at(sym, 56)? != 24
        || u32_at(strtab, 4)? != 3
        || u32_at(note, 4)? != 1
        || u64_at(note, 8)? != 0
        || u64_at(note, 32)? != 0
    {
        return Err("private O0 object actual section/symbol/stack catalog differs".into());
    }
    let text = region(bytes, u64_at(text, 24)?, u64_at(text, 32)?)?;
    let syms = region(bytes, u64_at(sym, 24)?, u64_at(sym, 32)?)?;
    let names = region(bytes, u64_at(strtab, 24)?, u64_at(strtab, 32)?)?;
    if syms[..24].iter().any(|&v| v != 0) || names != b"\0rable_entry\0" {
        return Err("private O0 object actual null/export name differs".into());
    }
    let entry = &syms[24..];
    if u32_at(entry, 0)? != 1
        || entry[4] != 0x12
        || entry[5] != 0
        || u16_at(entry, 6)? != 1
        || u64_at(entry, 16)? != text.len() as u64
    {
        return Err("private O0 object actual export symbol differs".into());
    }
    let offset =
        usize::try_from(u64_at(entry, 8)?).map_err(|_| "private O0 object actual export offset")?;
    if text.is_empty() || offset != 0 {
        return Err("private O0 object actual entry not at sole function start".into());
    }
    Ok((text, offset))
}

fn observe_object(
    proof: &VerifiedProgram,
    entry: &str,
    bytes: &[u8],
) -> Result<ElfObservation, String> {
    let selected = selected_id(proof, entry)?;
    observe_closed_actual(proof, entry, selected, bytes)
}
/// Original parameterless selected entry and actual extracted ET_REL model.
/// Every producer must first validate its own immutable exact body binding.
pub(super) fn observe_closed_actual(
    proof: &VerifiedProgram,
    entry: &str,
    selected: usize,
    bytes: &[u8],
) -> Result<ElfObservation, String> {
    let source = rable_mir::freestanding_entry(proof.program(), entry)?;
    if proof
        .program()
        .functions
        .get(selected)
        .is_none_or(|f| !std::ptr::eq(f, source))
    {
        return Err("actual closed object selected original source differs".into());
    }
    let (text, offset) = extract_closed(bytes)?;
    let ranges = [object::FunctionRange {
        source_id: selected,
        start: 0,
        end: text.len(),
    }];
    object::validate(
        bytes,
        object::ClosedText {
            text,
            functions: &ranges,
            entry_id: selected,
        },
    )?;
    // Test caller bytes are separate from ET_REL. Direct CALL targets the
    // *extracted* symbol address, transfers the full RAX return into RDI
    // for the independent model's exit observation and then traps if the
    // exit unexpectedly returns. No file or actual OS child is created.
    let displacement = 17usize
        .checked_add(offset)
        .and_then(|n| n.checked_sub(5))
        .and_then(|n| i32::try_from(n).ok())
        .ok_or("private O0 object test caller rel32 extent")?;
    let mut payload = vec![0xe8];
    payload.extend_from_slice(&displacement.to_le_bytes());
    payload.extend([0x48, 0x89, 0xc7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05, 0x0f, 0x0b]);
    payload.extend_from_slice(text);
    let image = elf::encode(&payload, 0)?;
    let expected = execute(proof.program(), entry, &[], FUEL);
    if !matches!(expected, Outcome::Returned(_)) {
        return Err("private O0 object original source did not return".into());
    }
    let actual = model_linux_elf(&image, FUEL)?;
    compare_model_return(&expected, &actual)?;
    if actual.exit != actual.exit_arg as u8 {
        return Err("private O0 object test model low projection differs".into());
    }
    Ok(actual)
}

/// Second private freestanding object subset: whole original acyclic scalar
/// call graph, with one selected zero-argument entry and no unrelated
/// functions, imports, unresolved relocation or external link stage.
#[derive(Debug)]
pub(super) struct DirectCandidate {
    original: Program,
    entry: String,
    selected: usize,
    direct: super::direct::DirectArtifact,
    bytes: Vec<u8>,
}

fn direct_ranges(direct: &super::direct::DirectArtifact) -> Vec<object::FunctionRange> {
    direct
        .entries()
        .iter()
        .map(|r| object::FunctionRange {
            source_id: r.function,
            start: r.start,
            end: r.end,
        })
        .collect()
}

impl DirectCandidate {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub(super) fn build(proof: &VerifiedProgram, entry: &str) -> Result<Self, String> {
        let selected = selected_id(proof, entry)?;
        let direct = super::direct::build_direct_selected(proof, entry)?;
        let ranges = direct_ranges(&direct);
        if ranges
            .first()
            .is_none_or(|r| r.source_id != selected || r.start != 0)
        {
            return Err("private O0 direct object entry identity differs".into());
        }
        let bytes = object::encode(object::ClosedText {
            text: direct.raw_text(),
            functions: &ranges,
            entry_id: selected,
        })?;
        let candidate = Self {
            original: proof.program().clone(),
            entry: entry.to_owned(),
            selected,
            direct,
            bytes,
        };
        candidate.check_binding(proof, entry)?;
        Ok(candidate)
    }

    pub(super) fn check_binding(&self, proof: &VerifiedProgram, entry: &str) -> Result<(), String> {
        if self.original != *proof.program()
            || self.entry != entry
            || self.selected != selected_id(proof, entry)?
        {
            return Err("private O0 direct object wrong selected source".into());
        }
        self.direct.check_binding_for(proof, Some(entry))?;
        let fresh = super::direct::build_direct_selected(proof, entry)?;
        if fresh.raw_text() != self.direct.raw_text()
            || fresh.entries() != self.direct.entries()
            || fresh.calls() != self.direct.calls()
        {
            return Err("private O0 direct object retained text or call identities differ".into());
        }
        let ranges = direct_ranges(&self.direct);
        object::validate(
            &self.bytes,
            object::ClosedText {
                text: self.direct.raw_text(),
                functions: &ranges,
                entry_id: self.selected,
            },
        )
    }

    pub(super) fn observe(
        &self,
        proof: &VerifiedProgram,
        entry: &str,
    ) -> Result<rable_semantics::O0MachineObservation, String> {
        self.check_binding(proof, entry)?;
        observe_direct_object(proof, entry, &self.direct, &self.bytes)
    }
}

/// The exact object serializer/reader verifies every canonical section and
/// symbol byte. Here independently extract the actual symbol ranges and text
/// from the input object to be modeled; do not construct them from cached
/// lowering metadata. The symbol-to-source ID map must match the original.
pub(super) fn extract_direct(
    bytes: &[u8],
    selected: usize,
) -> Result<(&[u8], Vec<object::FunctionRange>), String> {
    extract_direct_for(bytes, selected, false)
}
pub(super) fn extract_checked_scalar(
    bytes: &[u8],
) -> Result<(&[u8], Vec<object::FunctionRange>), String> {
    extract_direct_for(bytes, object::SCALAR_WRAPPER_ID, true)
}
fn extract_direct_for(
    bytes: &[u8],
    selected: usize,
    scalar: bool,
) -> Result<(&[u8], Vec<object::FunctionRange>), String> {
    if bytes.get(..7) != Some(b"\x7fELF\x02\x01\x01")
        || u16_at(bytes, 16)? != 1
        || u16_at(bytes, 18)? != 62
        || u64_at(bytes, 24)? != 0
        || u64_at(bytes, 32)? != 0
        || u16_at(bytes, 56)? != 0
        || u16_at(bytes, 58)? != 64
        || u16_at(bytes, 60)? != 7
        || u16_at(bytes, 62)? != 5
    {
        return Err("private O0 direct object actual ET_REL header differs".into());
    }
    let table = region(bytes, u64_at(bytes, 40)?, 7 * 64)?;
    let text = &table[64..128];
    let rela = &table[128..192];
    let sym = &table[192..256];
    let names = &table[256..320];
    let stack = &table[384..448];
    let count = u32_at(sym, 44)? as usize;
    if !(2..=16).contains(&count)
        || u32_at(text, 4)? != 1
        || u64_at(text, 8)? != 6
        || u32_at(rela, 4)? != 4
        || u64_at(rela, 32)? != 0
        || u32_at(sym, 4)? != 2
        || u64_at(sym, 32)? != ((count + 1) * 24) as u64
        || u32_at(sym, 40)? != 4
        || u64_at(sym, 56)? != 24
        || u32_at(names, 4)? != 3
        || u32_at(stack, 4)? != 1
        || u64_at(stack, 8)? != 0
        || u64_at(stack, 32)? != 0
    {
        return Err("private O0 direct object actual section/symbol/stack catalog differs".into());
    }
    let text = region(bytes, u64_at(text, 24)?, u64_at(text, 32)?)?;
    let symbols = region(bytes, u64_at(sym, 24)?, u64_at(sym, 32)?)?;
    let names = region(bytes, u64_at(names, 24)?, u64_at(names, 32)?)?;
    if symbols[..24].iter().any(|&v| v != 0) || names.first() != Some(&0) {
        return Err("private O0 direct object actual null symbol differs".into());
    }
    let (records, remainder) = symbols[24..].as_chunks::<24>();
    if !remainder.is_empty() {
        return Err("private O0 direct object actual incomplete symbol record".into());
    }
    let mut ranges = Vec::new();
    for (i, symbol) in records.iter().enumerate() {
        let global = i == count - 1;
        let name = names
            .get(u32_at(symbol, 0)? as usize..)
            .ok_or("private O0 actual symbol name offset")?;
        let end = name
            .iter()
            .position(|&b| b == 0)
            .ok_or("private O0 actual symbol name missing terminator")?;
        let name =
            std::str::from_utf8(&name[..end]).map_err(|_| "private O0 actual symbol name UTF8")?;
        let source_id = if global {
            if name
                != if scalar {
                    "rable_entry_scalar"
                } else {
                    "rable_entry"
                }
            {
                return Err("private O0 direct object actual export name differs".into());
            }
            selected
        } else {
            let id = name
                .strip_prefix("rable_fn_")
                .ok_or("private O0 actual local symbol prefix")?
                .parse::<usize>()
                .map_err(|_| "private O0 actual local ID")?;
            if id == selected || name != format!("rable_fn_{id}") {
                return Err("private O0 actual local symbol identity differs".into());
            }
            id
        };
        if symbol[4] != if global { 0x12 } else { 0x02 }
            || symbol[5] != 0
            || u16_at(symbol, 6)? != 1
        {
            return Err("private O0 actual symbol binding/section differs".into());
        }
        let start =
            usize::try_from(u64_at(symbol, 8)?).map_err(|_| "private O0 actual symbol offset")?;
        let size =
            usize::try_from(u64_at(symbol, 16)?).map_err(|_| "private O0 actual symbol size")?;
        let end = start
            .checked_add(size)
            .ok_or("private O0 actual symbol extent overflow")?;
        if size == 0 || end > text.len() || (global && start != 0) {
            return Err("private O0 actual symbol extent/entry differs".into());
        }
        ranges.push(object::FunctionRange {
            source_id,
            start,
            end,
        });
    }
    ranges.sort_by_key(|r| r.start);
    let input = object::ClosedText {
        text,
        functions: &ranges,
        entry_id: selected,
    };
    if scalar {
        object::validate_scalar(bytes, input)?;
    } else {
        object::validate(bytes, input)?;
    }
    Ok((text, ranges))
}

fn observe_direct_object(
    proof: &VerifiedProgram,
    entry: &str,
    direct: &super::direct::DirectArtifact,
    bytes: &[u8],
) -> Result<rable_semantics::O0MachineObservation, String> {
    let (text, ranges) = extract_direct(bytes, selected_id(proof, entry)?)?;
    if ranges != direct_ranges(direct) {
        return Err("private O0 actual object symbol catalog differs from original".into());
    }
    // All rel32 offsets within .text remain invariant under moving the whole
    // section into a separate data-only test caller. No external linker runs.
    let test_text = Text::new(text.to_vec(), 0)?;
    let image = elf::encode(&super::payload(&test_text)?, 0)?;
    super::direct_validate::validate_selected_image(proof, direct, entry, &image)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn proof(source: &str) -> VerifiedProgram {
        let ast = rable_syntax::parse(source).unwrap();
        let program = rable_mir::lower(&ast).unwrap();
        let report = rable_logic::verify(&program);
        report
            .verified
            .unwrap_or_else(|| panic!("fixed original source proof: {:?}", report.findings))
    }

    #[test]
    fn o0_closed_object_selected_original_without_main_full_word_model() {
        let p = proof(
            "#[verified] #[total] fn a_unused()->u64 ensures{result==42}{return 42;} #[verified] #[total] fn selected()->u64 ensures{result==298}{let a:u64=149;return a*2;}",
        );
        let selected = Candidate::build(&p, "selected").unwrap();
        assert_eq!(selected.original, *p.program());
        assert_eq!(p.program().functions[selected.selected].name, "selected");
        assert_eq!(selected.selected, 1);
        assert_eq!(
            selected.bytes,
            Candidate::build(&p, "selected").unwrap().bytes
        );
        let actual = selected.observe(&p, "selected").unwrap();
        assert_eq!((actual.exit_arg, actual.exit), (298, 42));
        let unused = Candidate::build(&p, "a_unused").unwrap();
        assert_eq!(unused.observe(&p, "a_unused").unwrap().exit_arg, 42);
        assert_ne!(selected.bytes, unused.bytes);
        assert!(selected.check_binding(&p, "a_unused").is_err());
        assert!(lower::lower(&p).is_err()); // ordinary unchanged
    }

    #[test]
    fn o0_closed_object_bool_and_max_full_words() {
        for (source, want) in [
            (
                "#[verified] #[total] fn selected()->bool ensures{result}{let a:u64=18446744073709551615;return a>1;}",
                1,
            ),
            (
                "#[verified] #[total] fn selected()->u64 ensures{result==18446744073709551615}{return 18446744073709551615;}",
                u64::MAX,
            ),
            (
                "#[verified] #[total] fn selected()->bool ensures{!result}{return false;}",
                0,
            ),
        ] {
            let p = proof(source);
            let object = Candidate::build(&p, "selected").unwrap();
            assert_eq!(object.observe(&p, "selected").unwrap().exit_arg, want);
        }
    }

    #[test]
    fn o0_closed_object_binding_and_actual_text_tamper_no_launch() {
        let p = proof("#[verified] #[total] fn selected()->u64 ensures{result==42}{return 42;}");
        let alternate =
            proof("#[verified] #[total] fn selected()->u64 ensures{result==298}{return 298;}");
        let good = Candidate::build(&p, "selected").unwrap();
        let wrong = Candidate::build(&alternate, "selected").unwrap();
        assert!(good.check_binding(&alternate, "selected").is_err());
        assert!(observe_object(&p, "selected", &wrong.bytes).is_err()); // same low byte, actual wrong body
        let mut bad = good.bytes.clone();
        let (text, _) = extract_closed(&bad).unwrap();
        let text_len = text.len(); // canonical object begins its sole .text at 64
        let positions = bad[64..64 + text_len]
            .windows(10)
            .enumerate()
            .filter_map(|(i, w)| {
                ((w[0] == 0x48) && (0xb8..=0xbf).contains(&w[1]) && w[2..] == 42u64.to_le_bytes())
                    .then_some(64 + i + 2)
            })
            .collect::<Vec<_>>();
        assert_eq!(positions.len(), 1);
        bad[positions[0] + 1] = 1; // 42 -> 298; geometry remains exact
        assert!(observe_object(&p, "selected", &bad).is_err());
        let mut wrong_metadata = good.bytes.clone();
        let shoff = u64_at(&wrong_metadata, 40).unwrap() as usize;
        wrong_metadata[shoff + 3 * 64 + 44] ^= 1;
        assert!(observe_object(&p, "selected", &wrong_metadata).is_err());
    }

    #[test]
    fn o0_closed_object_equal_bytes_do_not_rebind_selected_identity() {
        let p = proof(
            "#[verified] #[total] fn same_a()->u64 ensures{result==42}{return 42;} #[verified] #[total] fn same_b()->u64 ensures{result==42}{return 42;}",
        );
        let a = Candidate::build(&p, "same_a").unwrap();
        let b = Candidate::build(&p, "same_b").unwrap();
        // The fixed sole export intentionally does not encode the source
        // declaration name. Exact source/proof binding lives in Candidate.
        assert_eq!(a.bytes, b.bytes);
        assert_ne!(a.selected, b.selected);
        assert!(a.check_binding(&p, "same_b").is_err());
        let altered = proof(
            "#[verified] #[total] fn same_a()->u64 ensures{result==42}{return 42;} #[verified] #[total] fn same_b()->u64 ensures{result==43}{return 43;}",
        );
        assert_eq!(a.bytes, Candidate::build(&altered, "same_a").unwrap().bytes);
        assert!(a.check_binding(&altered, "same_a").is_err());
    }

    #[test]
    fn o0_closed_object_rejects_unsupported_and_invalid_entry() {
        for source in [
            "#[verified] #[total] fn selected()->u8 ensures{result==1}{return 1;}",
            "#[verified] #[total] fn selected()->i64 ensures{result==1}{return 1;}",
            "#[verified] #[total] fn selected(x:u64)->u64 ensures{result==x}{return x;}",
            "#[verified] #[total] fn selected()->u64 requires{1==1} ensures{result==1}{return 1;}",
            "#[verified] #[total] fn helper()->u64 ensures{result==1}{return 1;} #[verified] #[total] fn selected()->u64 ensures{result==1}{return helper();}",
            "#[verified] #[total] fn selected()->u64 ensures{result==2}{let a:u64=4;return a/2;}",
        ] {
            let p = proof(source);
            assert!(Candidate::build(&p, "selected").is_err(), "{source}");
        }
        let p = proof("#[verified] #[total] fn selected()->u64 ensures{result==1}{return 1;}");
        assert!(Candidate::build(&p, "missing").is_err());
        assert!(Candidate::build(&p, "x; bad").is_err());
        assert!(lower::lower(&p).is_err());
        let ast = rable_syntax::parse(
            "#[verified] #[total] fn selected()->u64 ensures{result==2}{return 1;}",
        )
        .unwrap();
        assert!(
            rable_logic::verify(&rable_mir::lower(&ast).unwrap())
                .verified
                .is_none()
        );
    }

    const DIRECT: &str = "#[verified] #[total] fn a(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn middle(x:u64)->u64 ensures{result==x}{return a(x);} #[verified] #[total] fn selected()->u64 ensures{result==298}{let y:u64=middle(298);return middle(y);}";
    const SAME_RESULT: &str = "#[verified] #[total] fn a(x:u64)->u64 ensures{result==42}{return 42;} #[verified] #[total] fn b(x:u64)->u64 ensures{result==42}{return 42;} #[verified] #[total] fn selected()->u64 ensures{result==42}{let x:u64=a(298);return b(x);}";

    #[test]
    fn direct_object_selected_root_full_trace_and_symbol_ranges() {
        let p = proof(DIRECT);
        let object = DirectCandidate::build(&p, "selected").unwrap();
        assert_eq!(object.selected, 2);
        assert_eq!(
            object.bytes,
            DirectCandidate::build(&p, "selected").unwrap().bytes
        );
        let (actual_text, ranges) = extract_direct(&object.bytes, object.selected).unwrap();
        assert_eq!(actual_text, object.direct.raw_text());
        assert_eq!(
            ranges.iter().map(|r| r.source_id).collect::<Vec<_>>(),
            [2, 0, 1]
        );
        assert_eq!(ranges, direct_ranges(&object.direct));
        let actual = object.observe(&p, "selected").unwrap();
        assert_eq!(
            (actual.elf.exit_arg, actual.elf.exit, actual.max_depth),
            (298, 42, 3)
        );
        assert!(matches!(
            actual.events.first(),
            Some(rable_semantics::O0CallEvent::Enter {
                function: 2,
                parent: None,
                ..
            })
        ));
        assert_eq!(actual.events.len(), 14);
        assert!(object.direct.check_binding(&p).is_err()); // no ordinary main artifact
        assert!(super::super::direct::build_direct_candidate(&p).is_err());
    }

    #[test]
    fn direct_object_exact_six_word_and_dead_call_closures() {
        for (src, want, depth) in [
            (
                "#[verified] #[total] fn choose(a:u64,b:bool,c:u64,d:bool,e:u64,f:u64)->u64 ensures{!(b && !d) || result==f}{if b && !d{return f;}return a;} #[verified] #[total] fn selected()->u64 ensures{result==42}{return choose(298,true,17,false,99,42);}",
                42,
                2,
            ),
            (
                "#[verified] #[total] fn helper()->u64 ensures{result==5}{return 5;} #[verified] #[total] fn selected()->u64 ensures{result==42}{if true{return 42;}else{return helper();}}",
                42,
                1,
            ),
            (
                "#[verified] #[total] fn flag(x:bool)->bool ensures{result==x}{return x;} #[verified] #[total] fn selected()->bool ensures{result}{return flag(true);}",
                1,
                2,
            ),
        ] {
            let p = proof(src);
            let object = DirectCandidate::build(&p, "selected").unwrap();
            let actual = object.observe(&p, "selected").unwrap();
            assert_eq!((actual.elf.exit_arg, actual.max_depth), (want, depth));
        }
    }

    #[test]
    fn direct_object_rejects_same_final_word_wrong_call_target_and_argument() {
        let p = proof(SAME_RESULT);
        let object = DirectCandidate::build(&p, "selected").unwrap();
        let first = &object.direct.calls()[0];
        let second = &object.direct.calls()[1];
        let target = object
            .direct
            .entries()
            .iter()
            .find(|r| r.function == second.callee)
            .unwrap()
            .start;
        let mut bad = object.bytes.clone();
        let delta = i32::try_from(target as i64 - first.offset as i64 - 5).unwrap();
        bad[64 + first.offset + 1..64 + first.offset + 5].copy_from_slice(&delta.to_le_bytes());
        assert!(observe_direct_object(&p, "selected", &object.direct, &bad).is_err());
        let mut bad = object.bytes.clone();
        let root = &object.direct.entries()[0];
        let literal = bad[64 + root.start..64 + root.end]
            .windows(10)
            .position(|w| {
                w[0] == 0x48 && (0xb8..=0xbf).contains(&w[1]) && w[2..] == 298u64.to_le_bytes()
            })
            .unwrap();
        bad[64 + root.start + literal + 3] = 0; // 298 -> 42; same final return and geometry.
        assert!(observe_direct_object(&p, "selected", &object.direct, &bad).is_err());
        let mut bad = object.bytes.clone();
        let shoff = u64_at(&bad, 40).unwrap() as usize;
        bad[shoff + 3 * 64 + 44] ^= 1;
        assert!(observe_direct_object(&p, "selected", &object.direct, &bad).is_err());
        assert!(object.observe(&p, "a").is_err());
    }

    #[test]
    fn direct_object_rejects_disconnected_or_wrong_selected_program() {
        let good = proof(DIRECT);
        let object = DirectCandidate::build(&good, "selected").unwrap();
        let other = proof(&DIRECT.replace("298", "42"));
        assert!(object.check_binding(&other, "selected").is_err());
        let disconnected = proof(&format!(
            "{DIRECT} #[verified] #[total] fn unrelated()->u64 ensures{{result==1}}{{return 1;}}"
        ));
        assert!(DirectCandidate::build(&disconnected, "selected").is_err());
        assert!(DirectCandidate::build(&good, "missing").is_err());
        assert!(DirectCandidate::build(&good, "middle").is_err()); // parameterized selected entry
    }
}

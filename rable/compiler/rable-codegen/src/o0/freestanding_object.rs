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
struct Candidate {
    original: Program,
    entry: String,
    selected: usize,
    text: Text,
    bytes: Vec<u8>,
}
impl Candidate {
    fn build(proof: &VerifiedProgram, entry: &str) -> Result<Self, String> {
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

    fn check_binding(&self, proof: &VerifiedProgram, entry: &str) -> Result<(), String> {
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

    fn observe(&self, proof: &VerifiedProgram, entry: &str) -> Result<ElfObservation, String> {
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
fn extract_closed(bytes: &[u8]) -> Result<(&[u8], usize), String> {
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
}

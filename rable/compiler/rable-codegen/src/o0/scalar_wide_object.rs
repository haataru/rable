//! Checked scalar object extension: all eight integer widths plus Bool,
//! at most 8 raw System V words. Also supports a single exact empty Unit
//! definition over these inputs. Exact original selected noncalling acyclic
//! body with proof checks and independently decoded ingress/guard regions.
//! No publication, linker subprocess, loader, host execution or fallback.
mod selected;
mod wrapper;
use super::asm::{
    Assembler, Condition, FrameLayout, FunctionId, LinkedCallSite, Register, link_functions,
};
use super::freestanding_object::extract_checked_scalar;
use super::lower::asm_error;
use super::object;
use super::scalar_object::{check_call, model_image};
#[cfg(test)]
use super::width_validate::validate_selected_body;
use super::word_width::{Signedness, Width, WordKind};
use rable_logic::VerifiedProgram;
use rable_mir::Program;
use rable_semantics::{ScalarObservation, execute_scalar_entry, model_linux_elf};

const FUEL: u64 = 100_000;

#[derive(Debug)]
struct Body {
    selected: usize,
    formals: Vec<(usize, WordKind)>,
    emission: selected::Emission,
    text: Vec<u8>,
    ranges: Vec<object::FunctionRange>,
    call: LinkedCallSite,
}
fn kind(t: &rable_mir::Ty) -> Result<WordKind, String> {
    WordKind::from_ty(t).map_err(|why| format!("checked full scalar type: {why:?}"))
}
fn lower(proof: &VerifiedProgram, entry: &str) -> Result<Body, String> {
    let source = rable_mir::freestanding_scalar_entry(proof.program(), entry)?;
    let selected = proof
        .program()
        .functions
        .iter()
        .position(|f| std::ptr::eq(f, source))
        .ok_or("checked full scalar original source absent")?;
    if selected >= object::SCALAR_WRAPPER_ID {
        return Err("checked full scalar reserved wrapper ID".into());
    }
    let formals = source
        .params
        .iter()
        .map(|&id| Ok((id, kind(&source.locals[id].ty)?)))
        .collect::<Result<Vec<_>, String>>()?;
    let (emission, body) = selected::lower(proof, entry, source, selected)?;
    // Local raw word homes then alignment padding, then outgoing stack bank
    // at fixed pre-call RSP. Stack argument 6 = deepest slot, 7 = next.
    let count = formals.len();
    let stack = count.saturating_sub(6);
    let slots = (count + stack).next_multiple_of(2);
    let frame = FrameLayout::new(slots).map_err(asm_error)?;
    let mut a = Assembler::new();
    a.prologue(frame).map_err(asm_error)?;
    for position in 0..count {
        let slot = frame.slot(position).map_err(asm_error)?;
        if position < 6 {
            a.store(slot, Register::sysv_argument(position).map_err(asm_error)?)
                .map_err(asm_error)?;
        } else {
            a.load_external_stack_word(position).map_err(asm_error)?;
            a.store(slot, Register::Rax).map_err(asm_error)?;
        }
    }
    let invalid = a.new_label().map_err(asm_error)?;
    for (position, (_, kind)) in formals.iter().enumerate() {
        let slot = frame.slot(position).map_err(asm_error)?;
        match *kind {
            WordKind::Bool => {
                a.load(Register::Rax, slot).map_err(asm_error)?;
                a.mov_imm(Register::Rcx, 1).map_err(asm_error)?;
                a.cmp(Register::Rax, Register::Rcx).map_err(asm_error)?;
                a.jcc(Condition::Above, invalid).map_err(asm_error)?;
            }
            WordKind::Integer {
                width: Width::W64, ..
            } => {}
            WordKind::Integer {
                width,
                sign: Signedness::Unsigned,
            } => {
                a.load(Register::Rax, slot).map_err(asm_error)?;
                a.mov_imm(Register::Rcx, width.mask()).map_err(asm_error)?;
                a.cmp(Register::Rax, Register::Rcx).map_err(asm_error)?;
                a.jcc(Condition::Above, invalid).map_err(asm_error)?;
            }
            WordKind::Integer {
                sign: Signedness::Signed,
                ..
            } => {
                let (lo, hi) = kind
                    .bounds()
                    .map_err(|why| format!("checked full scalar signed bounds: {why:?}"))?;
                a.load(Register::Rax, slot).map_err(asm_error)?;
                a.mov_imm(Register::Rcx, lo as u64).map_err(asm_error)?;
                a.cmp(Register::Rax, Register::Rcx).map_err(asm_error)?;
                a.jcc(Condition::Less, invalid).map_err(asm_error)?;
                a.mov_imm(Register::Rcx, hi as u64).map_err(asm_error)?;
                a.cmp(Register::Rax, Register::Rcx).map_err(asm_error)?;
                a.jcc(Condition::Greater, invalid).map_err(asm_error)?;
            }
        }
    }
    // Copy stack arguments while scratch RAX is still free, not by pushing
    // or altering RSP. Check exact pre-call address against ABI geometry.
    for position in 6..count {
        let i = slots - 1 - (position - 6);
        let outgoing = frame.slot(i).map_err(asm_error)?;
        if i < count
            || outgoing.displacement()
                != -(frame.frame_bytes() as i32) + ((position - 6) * 8) as i32
        {
            return Err("checked full scalar outgoing stack bank differs".into());
        }
        a.load(Register::Rax, frame.slot(position).map_err(asm_error)?)
            .map_err(asm_error)?;
        a.store(outgoing, Register::Rax).map_err(asm_error)?;
    }
    for position in 0..count.min(6) {
        a.load(
            Register::sysv_argument(position).map_err(asm_error)?,
            frame.slot(position).map_err(asm_error)?,
        )
        .map_err(asm_error)?;
    }
    let call_site = a.call_local(FunctionId::new(selected)).map_err(asm_error)?;
    match emission {
        selected::Emission::EmptyUnit => {
            // The empty Unit leaf leaves RAX unspecified. Produce both public zero words.
            a.mov_imm(Register::Rax, 0).map_err(asm_error)?;
            a.mov_reg(Register::Rdx, Register::Rax).map_err(asm_error)?;
        }
        selected::Emission::Width(_) => {
            a.mov_reg(Register::Rdx, Register::Rax).map_err(asm_error)?;
            a.mov_imm(Register::Rax, 0).map_err(asm_error)?;
        }
    }
    a.epilogue().map_err(asm_error)?;
    a.bind(invalid).map_err(asm_error)?;
    a.mov_imm(Register::Rax, 0).map_err(asm_error)?;
    a.mov_reg(Register::Rdx, Register::Rax).map_err(asm_error)?;
    a.mov_imm(Register::Rax, 1).map_err(asm_error)?;
    a.epilogue().map_err(asm_error)?;
    let wrapper = FunctionId::new(object::SCALAR_WRAPPER_ID);
    let wrapper_body = a.finish_relocatable(wrapper).map_err(asm_error)?;
    let (text, ranges, calls) = link_functions(vec![body, wrapper_body], wrapper)
        .map_err(asm_error)?
        .into_parts();
    let [call] = calls.as_slice() else {
        return Err("checked full scalar sole call differs".into());
    };
    if call.caller != wrapper
        || call.target.index() != selected
        || call.local_opcode_offset != call_site.opcode_offset
        || call.local_return_offset != call_site.return_offset
    {
        return Err("checked full scalar actual call source differs".into());
    }
    let ranges = ranges
        .iter()
        .map(|r| object::FunctionRange {
            source_id: r.function.index(),
            start: r.start,
            end: r.end,
        })
        .collect::<Vec<_>>();
    check_call(&text, &ranges, *call, selected)?;
    emission.validate(proof, entry, &text[ranges[1].start..ranges[1].end])?;
    Ok(Body {
        selected,
        formals,
        emission,
        text,
        ranges,
        call: *call,
    })
}
fn catalog(body: &Body) -> object::ClosedText<'_> {
    object::ClosedText {
        text: &body.text,
        functions: &body.ranges,
        entry_id: object::SCALAR_WRAPPER_ID,
    }
}
#[derive(Debug)]
pub(super) struct Candidate {
    original: Program,
    entry: String,
    body: Body,
    bytes: Vec<u8>,
}
impl Candidate {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub(super) fn build(proof: &VerifiedProgram, entry: &str) -> Result<Self, String> {
        let body = lower(proof, entry)?;
        let bytes = object::encode_scalar(catalog(&body))?;
        let c = Self {
            original: proof.program().clone(),
            entry: entry.to_owned(),
            body,
            bytes,
        };
        c.check_binding(proof, entry)?;
        Ok(c)
    }
    pub(super) fn check_binding(&self, proof: &VerifiedProgram, entry: &str) -> Result<(), String> {
        if self.original != *proof.program() || self.entry != entry {
            return Err("checked full scalar wrong original proof".into());
        }
        let fresh = lower(proof, entry)?;
        if fresh.selected != self.body.selected
            || fresh.formals != self.body.formals
            || fresh.text != self.body.text
            || fresh.ranges != self.body.ranges
            || fresh.call != self.body.call
            || !fresh.emission.same(&self.body.emission)
        {
            return Err("checked full scalar retained source/body differs".into());
        }
        object::validate_scalar(&self.bytes, catalog(&self.body))?;
        let (text, ranges) = extract_checked_scalar(&self.bytes)?;
        wrapper::validate(proof, entry, text, &ranges)?;
        self.body
            .emission
            .validate(proof, entry, &text[ranges[1].start..ranges[1].end])
    }
    pub(super) fn observe(
        &self,
        proof: &VerifiedProgram,
        entry: &str,
        words: &[u64],
    ) -> Result<ScalarObservation, String> {
        self.check_binding(proof, entry)?;
        observe_object(proof, entry, &self.bytes, &self.body, words)
    }
}
fn observe_object(
    proof: &VerifiedProgram,
    entry: &str,
    bytes: &[u8],
    body: &Body,
    words: &[u64],
) -> Result<ScalarObservation, String> {
    let (text, ranges) = extract_checked_scalar(bytes)?;
    if ranges != body.ranges || words.len() != body.formals.len() {
        return Err("checked full scalar actual catalog/arity differs".into());
    }
    wrapper::validate(proof, entry, text, &ranges)?;
    check_call(text, &ranges, body.call, body.selected)?;
    body.emission
        .validate(proof, entry, &text[ranges[1].start..ranges[1].end])?;
    let expected = execute_scalar_entry(proof.program(), entry, words, FUEL)?;
    let actual = model_linux_elf(&model_image(text, words, expected.status)?, FUEL)?;
    if actual.exit_arg != expected.value || actual.exit != expected.value as u8 {
        return Err("checked full scalar actual full return differs".into());
    }
    if expected.status == 1 {
        let mut poison = text.to_vec();
        let start = ranges[1].start;
        poison
            .get_mut(start..start + 2)
            .ok_or("checked full scalar body challenge extent")?
            .copy_from_slice(&[0x0f, 0x0b]);
        let invalid = model_linux_elf(&model_image(&poison, words, 1)?, FUEL)?;
        if invalid.exit_arg != 0 || invalid.exit != 0 {
            return Err("checked full scalar invalid body entry/value differs".into());
        }
    }
    Ok(expected)
}
/// Data-only exact relocation view of the actual checked wrapper/body, not a
/// synthetic source compiler or a link authority. Re-exporting the original
/// bound call as PC32 must recover the same text after local resolution.
#[cfg(test)]
pub(super) struct RelocationView {
    pub(super) text: Vec<u8>,
    pub(super) definitions: Vec<super::reloc_object::Definition>,
    pub(super) calls: Vec<super::reloc_object::CallSite>,
}
#[cfg(test)]
pub(super) fn relocation_view(
    proof: &VerifiedProgram,
    entry: &str,
) -> Result<RelocationView, String> {
    use super::reloc_object::{CallSite, Definition, Signature};
    let c = Candidate::build(proof, entry)?;
    c.check_binding(proof, entry)?;
    let signature = Signature {
        params: c
            .body
            .formals
            .iter()
            .map(|(_, word)| super::verified_link::word(*word))
            .collect(),
        result: match &c.body.emission {
            selected::Emission::Width(e) => super::verified_link::word(e.result),
            selected::Emission::EmptyUnit => {
                return Err("checked Unit relocation view not admitted".into());
            }
        },
    };
    let definitions = c
        .body
        .ranges
        .iter()
        .map(|range| Definition {
            id: range.source_id,
            start: range.start,
            end: range.end,
            signature: signature.clone(),
            export: range.source_id == object::SCALAR_WRAPPER_ID,
        })
        .collect::<Vec<_>>();
    let call = CallSite {
        caller: object::SCALAR_WRAPPER_ID,
        block: 0,
        statement: 0,
        callee: c.body.selected,
        opcode_offset: c.body.call.opcode_offset,
        next_offset: c.body.call.return_offset,
        signature,
    };
    let mut text = c.body.text.clone();
    text[call.opcode_offset + 1..call.next_offset].fill(0);
    // Independently restore exact local displacement from source/body range
    // (not the original instruction bytes) before returning a relocation.
    let mut restored = text.clone();
    let delta = i32::try_from(definitions[1].start as i64 - call.next_offset as i64)
        .map_err(|_| "checked scalar relocation range")?;
    restored[call.opcode_offset + 1..call.next_offset].copy_from_slice(&delta.to_le_bytes());
    if restored != c.body.text {
        return Err("checked scalar relocation round trip differs from actual object body".into());
    }
    Ok(RelocationView {
        text,
        definitions,
        calls: vec![call],
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn proof(src: &str) -> VerifiedProgram {
        let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
        let r = rable_logic::verify(&p);
        r.verified
            .unwrap_or_else(|| panic!("{src}: {:?}", r.findings))
    }
    #[test]
    fn all_eight_widths_bool_full_transport_and_invalid_extensions() {
        for (ty, valid, invalid) in [
            ("i8", vec![(-128i64) as u64, 127, 0], vec![128, 255]),
            (
                "i16",
                vec![(-32768i64) as u64, 32767, 0],
                vec![32768, 65535],
            ),
            (
                "i32",
                vec![(i32::MIN as i64) as u64, i32::MAX as u64, 0],
                vec![0x80000000, 0xffffffff],
            ),
            (
                "i64",
                vec![i64::MIN as u64, i64::MAX as u64, u64::MAX],
                vec![],
            ),
            ("u8", vec![0, 255], vec![256, u64::MAX]),
            ("u16", vec![0, 65535], vec![65536, u64::MAX]),
            ("u32", vec![0, u32::MAX as u64], vec![1u64 << 32, u64::MAX]),
            ("u64", vec![0, 298, u64::MAX], vec![]),
            ("bool", vec![0, 1], vec![2, 256, u64::MAX]),
        ] {
            let p = proof(&format!(
                "#[verified] #[total] fn selected(x:{ty})->{ty} ensures{{result==x}}{{return x;}}"
            ));
            let c = Candidate::build(&p, "selected").unwrap();
            for x in valid {
                assert_eq!(
                    c.observe(&p, "selected", &[x]).unwrap(),
                    ScalarObservation {
                        status: 0,
                        value: x
                    }
                );
            }
            for x in invalid {
                assert_eq!(
                    c.observe(&p, "selected", &[x]).unwrap(),
                    ScalarObservation {
                        status: 1,
                        value: 0
                    }
                );
            }
        }
    }
    const EIGHT: &str = "#[verified] #[total] fn a_unused()->u64 ensures{result==0}{return 0;} #[verified] #[total] fn selected(a:u8,b:i16,c:u32,d:bool,e:i64,f:u64,g:i8,h:i32)->i32 ensures{result==h}{return h;}";
    #[test]
    fn exact_eight_mixed_words_and_seventh_eighth_late_rejection() {
        let p = proof(EIGHT);
        let c = Candidate::build(&p, "selected").unwrap();
        assert_eq!(c.body.selected, 1);
        let words = [
            255,
            (-32768i64) as u64,
            0xffffffff,
            1,
            i64::MIN as u64,
            u64::MAX,
            (-128i64) as u64,
            (i32::MIN as i64) as u64,
        ];
        assert_eq!(
            c.observe(&p, "selected", &words).unwrap(),
            ScalarObservation {
                status: 0,
                value: words[7]
            }
        );
        for (pos, bad) in [
            (0, 256),
            (1, 65535),
            (2, 1u64 << 32),
            (3, 2),
            (6, 255),
            (7, 0xffffffff),
        ] {
            let mut raw = words;
            raw[pos] = bad;
            assert_eq!(
                c.observe(&p, "selected", &raw).unwrap(),
                ScalarObservation {
                    status: 1,
                    value: 0
                }
            );
        }
        assert_eq!(c.bytes, Candidate::build(&p, "selected").unwrap().bytes);
        let p = proof(
            "#[verified] #[total] fn selected(a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:i16)->i16 ensures{result==g}{return g;}",
        );
        let c = Candidate::build(&p, "selected").unwrap();
        assert_eq!(
            c.observe(&p, "selected", &[1, 2, 3, 4, 5, 6, (-32768i64) as u64])
                .unwrap(),
            ScalarObservation {
                status: 0,
                value: (-32768i64) as u64
            }
        );
        assert_eq!(
            c.observe(&p, "selected", &[1, 2, 3, 4, 5, 6, 0xffff])
                .unwrap(),
            ScalarObservation {
                status: 1,
                value: 0
            }
        );
    }
    #[test]
    fn selected_width_exact_guard_and_full_result() {
        let p = proof(
            "#[verified] #[total] fn selected(x:i16)->i16 ensures{result>=-16384 && result<=16383}{return x/2;}",
        );
        let c = Candidate::build(&p, "selected").unwrap();
        let selected::Emission::Width(emission) = &c.body.emission else {
            panic!("expected width body")
        };
        assert!(!emission.guards.is_empty());
        assert_eq!(
            c.observe(&p, "selected", &[(-32768i64) as u64]).unwrap(),
            ScalarObservation {
                status: 0,
                value: (-16384i64) as u64
            }
        );
        assert!(c.observe(&p, "selected", &[]).is_err());
        let mut wrong = c.bytes.clone();
        let at = 64 + c.body.ranges[1].start + emission.guards[0].start;
        wrong[at] ^= 1;
        assert!(observe_object(&p, "selected", &wrong, &c.body, &[(-32768i64) as u64]).is_err());
    }
    #[test]
    fn selected_ingress_wrong_stack_word_and_source_rejected() {
        let p = proof(EIGHT);
        let c = Candidate::build(&p, "selected").unwrap();
        let selected::Emission::Width(emission) = &c.body.emission else {
            panic!("expected width body")
        };
        let mut altered = emission.bytes.clone();
        let at = altered
            .windows(7)
            .position(|w| w == [0x48, 0x8b, 0x85, 24, 0, 0, 0])
            .unwrap();
        altered[at + 3] = 16;
        let mut witness = super::super::width_emit::emit_selected_width(&p, "selected")
            .unwrap()
            .0;
        witness.bytes = altered.clone();
        assert!(validate_selected_body(&p, "selected", &witness, &altered).is_err());
        let other = proof(
            &EIGHT
                .replace("result==h", "result==0")
                .replace("return h;", "return 0;"),
        );
        assert!(c.check_binding(&other, "selected").is_err());
        assert!(c.check_binding(&p, "a_unused").is_err());
    }

    #[test]
    fn checked_empty_unit_guards_all_formals_before_call_and_returns_full_zeros() {
        let p = proof(
            "#[verified] #[total] fn selected(a:u8,b:i16,c:u32,d:bool,e:i64,f:u64,g:i8,h:i32) {}",
        );
        let c = Candidate::build(&p, "selected").unwrap();
        let good = [
            200,
            (-32000i64) as u64,
            0xabcd,
            1,
            u64::MAX,
            42,
            (-9i64) as u64,
            321,
        ];
        assert_eq!(
            c.observe(&p, "selected", &good).unwrap(),
            ScalarObservation {
                status: 0,
                value: 0
            }
        );
        // Even ignored params are checked. Includes both stack words and a
        // nonzero valid final stack word left in scratch RAX before CALL.
        for (i, bad) in [
            (0, 256),
            (1, 0xffff),
            (2, 1 << 32),
            (3, 2),
            (6, 255),
            (7, 0xffff_ffff),
        ] {
            let mut raw = good;
            raw[i] = bad;
            assert_eq!(
                c.observe(&p, "selected", &raw).unwrap(),
                ScalarObservation {
                    status: 1,
                    value: 0
                }
            );
        }
        let (text, ranges) = extract_checked_scalar(c.bytes()).unwrap();
        let mut changed = text.to_vec();
        // Exchange the success tail with the old width tail of identical
        // extent. It looks right when the callee's RAX happens to be zero.
        let at = c.body.call.return_offset;
        changed[at..at + 13].rotate_right(3);
        assert!(wrapper::validate(&p, "selected", &changed, &ranges).is_err());
        let at = ranges[1].start;
        changed[at] ^= 1;
        assert!(
            c.body
                .emission
                .validate(&p, "selected", &changed[at..])
                .is_err()
        );
        assert!(c.observe(&p, "selected", &good[..7]).is_err());
        assert!(relocation_view(&p, "selected").is_err());
    }

    #[test]
    fn checked_empty_unit_does_not_replace_nonempty_or_conditional_source() {
        for src in [
            "#[verified] #[total] fn selected(x:u8) { let n:u8=x; }",
            "#[verified] #[total] fn other() {} #[verified] #[total] fn selected() {}",
        ] {
            let p = proof(src);
            assert!(rable_mir::freestanding_scalar_entry(p.program(), "selected").is_ok());
            assert!(Candidate::build(&p, "selected").is_err());
        }
        // Unlike the supported external ABI with an unsupported body above,
        // a nonliteral requires fails the original external entry gate itself.
        let p = proof("#[verified] #[total] fn selected(x:u8) requires{x<42} {}");
        let original = rable_mir::freestanding_scalar_entry(p.program(), "selected").unwrap_err();
        assert_eq!(Candidate::build(&p, "selected").unwrap_err(), original);
    }

    #[test]
    fn actual_checked_wrapper_matches_source_at_each_arity() {
        for n in 0..=8 {
            let parameters = (0..n)
                .map(|i| format!("p{i}:u16"))
                .collect::<Vec<_>>()
                .join(",");
            let p = proof(&format!(
                "#[verified] #[total] fn selected({parameters})->u64 ensures{{result==298}}{{return 298;}}"
            ));
            let c = Candidate::build(&p, "selected").unwrap();
            let (text, ranges) = extract_checked_scalar(c.bytes()).unwrap();
            wrapper::validate(&p, "selected", text, &ranges).unwrap();
            assert_eq!(
                c.observe(&p, "selected", &vec![0xabcd; n]).unwrap(),
                ScalarObservation {
                    status: 0,
                    value: 298
                }
            );
        }
    }

    #[test]
    fn actual_checked_wrapper_rejects_each_changed_instruction_byte() {
        // The original contains signed, unsigned, Bool, unrestricted and stack
        // formals. Test the independent reader itself, not the re-emitter's
        // equality check. A one-bit change must not be hidden by choosing a
        // sample input which never visits the mutated instruction.
        let p = proof(EIGHT);
        let c = Candidate::build(&p, "selected").unwrap();
        let (text, ranges) = extract_checked_scalar(c.bytes()).unwrap();
        let mut changed = text.to_vec();
        for at in 0..ranges[0].end {
            changed[at] ^= 1;
            assert!(
                wrapper::validate(&p, "selected", &changed, &ranges).is_err(),
                "accepted changed wrapper byte {at}"
            );
            changed[at] ^= 1;
        }
        let other = proof(&EIGHT.replace("g:i8", "g:u8"));
        assert!(wrapper::validate(&other, "selected", text, &ranges).is_err());
        assert!(wrapper::validate(&p, "a_unused", text, &ranges).is_err());
    }
}

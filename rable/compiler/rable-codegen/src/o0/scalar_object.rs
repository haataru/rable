//! Private checked scalar freestanding ABI. One original u64/bool body
//! (acyclic and noncalling), at most six SysV register arguments. The sole
//! export returns status in RAX, value in RDX. No runtime, imports, unresolved
//! relocations, external linker, object publication or generated child.
#[cfg(test)]
use super::abi::{ScalarWord, SignatureMetadata};
use super::asm::LinkedCallSite;
#[cfg(test)]
use super::asm::{Assembler, Condition, FrameLayout, FunctionId, Register, link_functions};
#[cfg(test)]
use super::{call_lower, freestanding_object::extract_checked_scalar, lower::asm_error};
use super::{elf, object};
#[cfg(test)]
use rable_logic::VerifiedProgram;
#[cfg(test)]
use rable_mir::Program;
#[cfg(test)]
use rable_semantics::{ScalarObservation, execute_scalar_entry, model_linux_elf};

#[cfg(test)]
const FUEL: u64 = 100_000;

#[cfg(test)]
#[derive(Debug)]
struct Body {
    selected: usize,
    signature: SignatureMetadata,
    text: Vec<u8>,
    ranges: Vec<object::FunctionRange>,
    call: LinkedCallSite,
}

#[cfg(test)]
fn lower(proof: &VerifiedProgram, entry: &str) -> Result<Body, String> {
    let source = rable_mir::freestanding_scalar_entry(proof.program(), entry)?;
    let signature = SignatureMetadata::from_function(source)?;
    if !matches!(signature.result(), ScalarWord::U64 | ScalarWord::Bool)
        || signature
            .parameters()
            .iter()
            .any(|p| !matches!(p.word(), ScalarWord::U64 | ScalarWord::Bool))
    {
        return Err("checked scalar object currently supports u64/bool only".into());
    }
    let (selected, body) = call_lower::lower_scalar_object_body(proof, entry)?;
    if !std::ptr::eq(source, &proof.program().functions[selected]) {
        return Err("checked scalar object source identity differs".into());
    }
    let frame = FrameLayout::new(signature.parameters().len()).map_err(asm_error)?;
    let mut a = Assembler::new();
    a.prologue(frame).map_err(asm_error)?;
    // Preserve all argument words before touching the scratch pair, including
    // the fourth argument originally in RCX. Only a fully validated input
    // reaches the one body call; invalid late arguments never invoke it.
    for (position, _) in signature.parameters().iter().enumerate() {
        a.store(
            frame.slot(position).map_err(asm_error)?,
            Register::sysv_argument(position).map_err(asm_error)?,
        )
        .map_err(asm_error)?;
    }
    let invalid = a.new_label().map_err(asm_error)?;
    for (position, parameter) in signature.parameters().iter().enumerate() {
        if parameter.word() == ScalarWord::Bool {
            a.load(Register::Rax, frame.slot(position).map_err(asm_error)?)
                .map_err(asm_error)?;
            a.mov_imm(Register::Rcx, 1).map_err(asm_error)?;
            a.cmp(Register::Rax, Register::Rcx).map_err(asm_error)?;
            a.jcc(Condition::Above, invalid).map_err(asm_error)?;
        }
    }
    for (position, _) in signature.parameters().iter().enumerate() {
        a.load(
            Register::sysv_argument(position).map_err(asm_error)?,
            frame.slot(position).map_err(asm_error)?,
        )
        .map_err(asm_error)?;
    }
    let witness = a.call_local(FunctionId::new(selected)).map_err(asm_error)?;
    a.mov_reg(Register::Rdx, Register::Rax).map_err(asm_error)?;
    a.mov_imm(Register::Rax, 0).map_err(asm_error)?;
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
        return Err("checked scalar object call count differs".into());
    };
    if call.caller != wrapper
        || call.target.index() != selected
        || call.local_opcode_offset != witness.opcode_offset
        || call.local_return_offset != witness.return_offset
    {
        return Err("checked scalar object sole call source identity differs".into());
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
    Ok(Body {
        selected,
        signature,
        text,
        ranges,
        call: *call,
    })
}
pub(super) fn check_call(
    text: &[u8],
    ranges: &[object::FunctionRange],
    call: LinkedCallSite,
    selected: usize,
) -> Result<(), String> {
    let [wrapper, body] = ranges else {
        return Err("checked scalar object function partition differs".into());
    };
    if wrapper.source_id != object::SCALAR_WRAPPER_ID
        || wrapper.start != 0
        || wrapper.end != body.start
        || body.source_id != selected
        || body.end != text.len()
        || call.caller.index() != wrapper.source_id
        || call.target.index() != selected
        || call.opcode_offset.checked_add(5) != Some(call.return_offset)
        || call.return_offset > wrapper.end
    {
        return Err("checked scalar object function/call extent differs".into());
    }
    let instruction = text
        .get(call.opcode_offset..call.return_offset)
        .ok_or("checked scalar object call bytes absent")?;
    let delta = i32::from_le_bytes(
        instruction[1..]
            .try_into()
            .map_err(|_| "checked scalar object rel32 extent")?,
    );
    if instruction[0] != 0xe8
        || call.return_offset.checked_add_signed(delta as isize) != Some(body.start)
    {
        return Err("checked scalar object call target differs".into());
    }
    Ok(())
}
#[cfg(test)]
fn catalog(body: &Body) -> object::ClosedText<'_> {
    object::ClosedText {
        text: &body.text,
        functions: &body.ranges,
        entry_id: object::SCALAR_WRAPPER_ID,
    }
}
#[cfg(test)]
#[derive(Debug)]
struct Candidate {
    original: Program,
    entry: String,
    body: Body,
    bytes: Vec<u8>,
}
#[cfg(test)]
impl Candidate {
    fn build(proof: &VerifiedProgram, entry: &str) -> Result<Self, String> {
        let body = lower(proof, entry)?;
        let bytes = object::encode_scalar(catalog(&body))?;
        let result = Self {
            original: proof.program().clone(),
            entry: entry.to_owned(),
            body,
            bytes,
        };
        result.check_binding(proof, entry)?;
        Ok(result)
    }
    fn check_binding(&self, proof: &VerifiedProgram, entry: &str) -> Result<(), String> {
        if self.original != *proof.program() || self.entry != entry {
            return Err("checked scalar object original proof differs".into());
        }
        let fresh = lower(proof, entry)?;
        if fresh.selected != self.body.selected
            || fresh.signature != self.body.signature
            || fresh.text != self.body.text
            || fresh.ranges != self.body.ranges
            || fresh.call != self.body.call
        {
            return Err("checked scalar object retained source or text differs".into());
        }
        object::validate_scalar(&self.bytes, catalog(&self.body))
    }
    fn observe(
        &self,
        proof: &VerifiedProgram,
        entry: &str,
        words: &[u64],
    ) -> Result<ScalarObservation, String> {
        self.check_binding(proof, entry)?;
        observe_object(proof, entry, &self.bytes, &self.body, words)
    }
}

/// Construct an independent, data-only test caller; check the *full* status
/// word before projecting the full RDX value into the model's exit argument.
/// The test envelope uses a local fixed instruction grammar, not the emitter.
/// Nothing here writes a file or launches a generated executable.
pub(super) fn model_image(text: &[u8], words: &[u64], status: u64) -> Result<Vec<u8>, String> {
    if words.len() > 8 || status > 1 {
        return Err("checked scalar object model caller bounds".into());
    }
    let mut caller = vec![];
    // Exact two-word aligned stack window for 7th/8th raw words. This
    // independent test caller's padding word is zero, not a hidden argument.
    if words.len() > 6 {
        caller.extend([0x48, 0x83, 0xec, 0x10]);
        for (i, word) in [words[6], words.get(7).copied().unwrap_or(0)]
            .into_iter()
            .enumerate()
        {
            caller.extend([0x48, 0xb8]);
            caller.extend(word.to_le_bytes());
            if i == 0 {
                caller.extend([0x48, 0x89, 0x04, 0x24]);
            } else {
                caller.extend([0x48, 0x89, 0x44, 0x24, 0x08]);
            }
        }
    }
    // independent exact MOVABS opcodes for RDI RSI RDX RCX R8 R9
    for (&word, lo) in words.iter().zip([
        [0x48, 0xbf],
        [0x48, 0xbe],
        [0x48, 0xba],
        [0x48, 0xb9],
        [0x49, 0xb8],
        [0x49, 0xb9],
    ]) {
        caller.extend(lo);
        caller.extend(word.to_le_bytes());
    }
    let call = caller.len();
    caller.extend([0xe8, 0, 0, 0, 0]);
    if words.len() > 6 {
        caller.extend([0x48, 0x83, 0xc4, 0x10]);
    }
    caller.extend([0x48, 0xb9]);
    caller.extend(status.to_le_bytes()); // RCX expected status
    caller.extend([0x48, 0x39, 0xc8]); // CMP RAX,RCX
    let branch = caller.len();
    caller.extend([0x0f, 0x85, 0, 0, 0, 0]);
    caller.extend([0x48, 0x89, 0xd7, 0xb8, 60, 0, 0, 0, 0x0f, 0x05]); // RDI=RDX, exit
    let trap = caller.len();
    caller.extend([0x0f, 0x0b]);
    let body = caller.len();
    let disp =
        i32::try_from(body - call - 5).map_err(|_| "checked scalar object test caller rel32")?;
    caller[call + 1..call + 5].copy_from_slice(&disp.to_le_bytes());
    let disp =
        i32::try_from(trap - branch - 6).map_err(|_| "checked scalar object test branch rel32")?;
    caller[branch + 2..branch + 6].copy_from_slice(&disp.to_le_bytes());
    caller.extend_from_slice(text);
    elf::encode(&caller, 0)
}
#[cfg(test)]
fn observe_object(
    proof: &VerifiedProgram,
    entry: &str,
    bytes: &[u8],
    body: &Body,
    words: &[u64],
) -> Result<ScalarObservation, String> {
    let (text, ranges) = extract_checked_scalar(bytes)?;
    if ranges != body.ranges || words.len() != body.signature.parameters().len() {
        return Err("checked scalar object actual catalog/arity differs".into());
    }
    check_call(text, &ranges, body.call, body.selected)?;
    let expected = execute_scalar_entry(proof.program(), entry, words, FUEL)?;
    let actual = model_linux_elf(&model_image(text, words, expected.status)?, FUEL)?;
    if actual.exit_arg != expected.value || actual.exit != expected.value as u8 {
        return Err("checked scalar object full native return differs".into());
    }
    if expected.status == 1 {
        // Independent mutation challenge: poison the first exact body byte
        // pair to UD2 in a separate test-only model image. Invalid input must
        // observe the same status/value without entering the body at all.
        let mut poisoned = text.to_vec();
        let start = ranges[1].start;
        poisoned
            .get_mut(start..start + 2)
            .ok_or("checked scalar object body poison extent")?
            .copy_from_slice(&[0x0f, 0x0b]);
        let invalid = model_linux_elf(&model_image(&poisoned, words, 1)?, FUEL)?;
        if invalid.exit_arg != 0 || invalid.exit != 0 {
            return Err("checked scalar object invalid path entered body or returned value".into());
        }
    }
    Ok(expected)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn proof(source: &str) -> VerifiedProgram {
        let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
        let report = rable_logic::verify(&p);
        report
            .verified
            .unwrap_or_else(|| panic!("{source}: {:?}", report.findings))
    }
    const SIX: &str = "#[verified] #[total] fn a_unused()->u64 ensures{result==0}{return 0;} #[verified] #[total] fn selected(a:u64,b:bool,c:u64,d:bool,e:u64,f:u64)->u64 ensures{!(b && !d)||result==f}{if b && !d {return f;} return a;}";
    #[test]
    fn checked_object_exact_six_words_full_result_and_invalid_late_bool() {
        let p = proof(SIX);
        let c = Candidate::build(&p, "selected").unwrap();
        assert_eq!(c.body.selected, 1);
        assert_eq!(extract_checked_scalar(&c.bytes).unwrap().1, c.body.ranges);
        assert_eq!(c.bytes, Candidate::build(&p, "selected").unwrap().bytes);
        for (words, status, value) in [
            ([298, 1, 17, 0, 99, u64::MAX], 0, u64::MAX),
            ([298, 0, 17, 0, 99, 42], 0, 298),
            ([298, 1, 17, 1, 99, 42], 0, 298),
            ([298, 2, 17, 0, 99, 42], 1, 0),
            ([298, 1, 17, u64::MAX, 99, 42], 1, 0),
        ] {
            assert_eq!(
                c.observe(&p, "selected", &words).unwrap(),
                ScalarObservation { status, value }
            );
        }
        assert!(c.observe(&p, "selected", &[0]).is_err());
        assert!(object::validate(&c.bytes, catalog(&c.body)).is_err());
    }
    #[test]
    fn checked_object_bool_full_word_and_zero_arg() {
        let p =
            proof("#[verified] #[total] fn selected(x:bool)->bool ensures{result==x}{return x;}");
        let c = Candidate::build(&p, "selected").unwrap();
        for (word, status, value) in [(0, 0, 0), (1, 0, 1), (256, 1, 0), (u64::MAX, 1, 0)] {
            assert_eq!(
                c.observe(&p, "selected", &[word]).unwrap(),
                ScalarObservation { status, value }
            );
        }
        let p = proof("#[verified] #[total] fn selected()->u64 ensures{result==298}{return 298;}");
        let c = Candidate::build(&p, "selected").unwrap();
        assert_eq!(
            c.observe(&p, "selected", &[]).unwrap(),
            ScalarObservation {
                status: 0,
                value: 298
            }
        );
    }
    #[test]
    fn checked_object_rejects_wrong_original_and_call_metadata() {
        let p = proof(SIX);
        let c = Candidate::build(&p, "selected").unwrap();
        assert!(c.check_binding(&p, "a_unused").is_err());
        let q = proof(
            &SIX.replace("result==0", "result==1")
                .replace("return 0;", "return 1;"),
        );
        assert!(c.check_binding(&q, "selected").is_err());
        let mut wrong = c.bytes.clone();
        wrong[64 + c.body.call.opcode_offset + 1] ^= 1;
        assert!(observe_object(&p, "selected", &wrong, &c.body, &[298, 1, 17, 0, 99, 42]).is_err());
        let mut wrong = c.bytes.clone();
        wrong[64 + c.body.ranges[1].start] = 0x90;
        assert!(object::validate_scalar(&wrong, catalog(&c.body)).is_err());
    }
    #[test]
    fn checked_object_rejects_unsupported_source_shape() {
        for src in [
            "#[verified] #[total] fn selected(x:u8)->u8 ensures{result==x}{return x;}",
            "#[verified] #[total] fn selected(a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64)->u64 ensures{result==g}{return g;}",
            "#[verified] #[total] fn helper(x:u64)->u64 ensures{result==x}{return x;} #[verified] #[total] fn selected(x:u64)->u64 ensures{result==x}{return helper(x);}",
        ] {
            let p = proof(src);
            assert!(Candidate::build(&p, "selected").is_err());
        }
    }
    #[test]
    fn checked_object_rejects_high_status_and_same_low_value() {
        let p = proof("#[verified] #[total] fn selected()->u64 ensures{result==298}{return 298;}");
        let c = Candidate::build(&p, "selected").unwrap();
        let wrapper = &c.body.ranges[0];
        let status_at = c.body.text[wrapper.start..wrapper.end]
            .windows(13)
            .position(|w| w[..5] == [0x48, 0x89, 0xc2, 0x48, 0xb8] && w[5..] == 0u64.to_le_bytes())
            .unwrap()
            + wrapper.start
            + 5;
        let mut bad = c.bytes.clone();
        bad[64 + status_at + 1] = 1; // status 256, not 0
        assert!(observe_object(&p, "selected", &bad, &c.body, &[]).is_err());
        let body = &c.body.ranges[1];
        let value_at = c.body.text[body.start..body.end]
            .windows(10)
            .position(|w| {
                w[0] == 0x48 && (0xb8..=0xb9).contains(&w[1]) && w[2..] == 298u64.to_le_bytes()
            })
            .unwrap()
            + body.start
            + 2;
        let mut bad = c.bytes.clone();
        bad[64 + value_at + 1] = 0; // 298 -> 42
        assert!(observe_object(&p, "selected", &bad, &c.body, &[]).is_err());
    }
}

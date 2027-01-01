//! Read the wrapper in the serialized ELF, against the selected MIR signature.
//! This is an exact instruction-grammar check, not re-emission and not a
//! theorem about the callee. There is intentionally no sample input here.
use super::object::{FunctionRange, SCALAR_WRAPPER_ID};
use rable_logic::VerifiedProgram;
use rable_mir::Ty;

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Cursor<'_> {
    fn take<const N: usize>(&mut self) -> Result<[u8; N], String> {
        let end = self
            .at
            .checked_add(N)
            .ok_or("scalar wrapper offset overflow")?;
        let bytes = self
            .bytes
            .get(self.at..end)
            .ok_or("truncated scalar wrapper")?;
        self.at = end;
        bytes
            .try_into()
            .map_err(|_| "scalar wrapper instruction extent differs".into())
    }

    fn expect<const N: usize>(&mut self, expected: [u8; N]) -> Result<(), String> {
        let at = self.at;
        if self.take::<N>()? != expected {
            return Err(format!(
                "scalar wrapper instruction or operand differs at {at}"
            ));
        }
        Ok(())
    }

    fn target(&mut self) -> Result<usize, String> {
        let disp = i32::from_le_bytes(self.take()?) as isize;
        self.at
            .checked_add_signed(disp)
            .ok_or_else(|| "scalar wrapper branch target overflow".into())
    }

    // Only the canonical disp32 RBP-relative memory operand is admitted.
    fn rbp_word(&mut self, op: u8, register: u8, disp: i32) -> Result<(), String> {
        self.expect([
            0x48 | ((register >> 3) << 2),
            op,
            0x85 | ((register & 7) << 3),
        ])?;
        self.expect(disp.to_le_bytes())
    }

    fn guard(&mut self, bound: u64, branch: u8) -> Result<usize, String> {
        self.expect([0x48, 0xb9])?; // movabs rcx, bound
        self.expect(bound.to_le_bytes())?;
        self.expect([0x48, 0x39, 0xc8, 0x0f, branch])?; // cmp rax, rcx; jcc
        self.target()
    }
}

pub(super) fn validate(
    proof: &VerifiedProgram,
    entry: &str,
    text: &[u8],
    ranges: &[FunctionRange],
) -> Result<(), String> {
    let source = rable_mir::freestanding_scalar_entry(proof.program(), entry)?;
    let [wrapper, callee] = ranges else {
        return Err("scalar wrapper needs exactly two text ranges".into());
    };
    if wrapper.source_id != SCALAR_WRAPPER_ID
        || wrapper.start != 0
        || wrapper.end != callee.start
        || callee.start >= callee.end
        || callee.end != text.len()
        || !proof
            .program()
            .functions
            .get(callee.source_id)
            .is_some_and(|f| std::ptr::eq(f, source))
    {
        return Err("scalar wrapper text partition or selected source differs".into());
    }
    let mut c = Cursor {
        bytes: &text[..wrapper.end],
        at: 0,
    };
    // Word homes plus a disjoint outgoing stack bank; align to 16 before CALL.
    let n = source.params.len(); // selector guarantees 0..=8
    let frame = (8 * (n + n.saturating_sub(6))).next_multiple_of(16) as i32;
    const ARG: [u8; 6] = [7, 6, 2, 1, 8, 9]; // RDI, RSI, RDX, RCX, R8, R9
    let home = |i: usize| -8 * (i as i32 + 1);
    c.expect([0x55, 0x48, 0x89, 0xe5])?;
    if frame != 0 {
        c.expect([0x48, 0x81, 0xec])?;
        c.expect(frame.to_le_bytes())?;
    }
    for i in 0..n {
        let reg = if let Some(&reg) = ARG.get(i) {
            reg
        } else {
            // Saved RBP and caller return address precede the stack inputs.
            c.rbp_word(0x8b, 0, 16 + 8 * (i as i32 - 6))?;
            0
        };
        c.rbp_word(0x89, reg, home(i))?;
    }
    let mut rejects = Vec::new();
    for (i, &id) in source.params.iter().enumerate() {
        let ty = &source.locals[id].ty;
        match ty {
            Ty::I64 | Ty::U64 => continue, // every input bit pattern is canonical
            Ty::Bool => {
                c.rbp_word(0x8b, 0, home(i))?;
                rejects.push(c.guard(1, 0x87)?); // unsigned above
            }
            _ => {
                // Use the original language type, not the emitter's width metadata.
                let (lo, hi) = ty
                    .integer_bounds()
                    .ok_or("unsupported scalar wrapper formal")?;
                c.rbp_word(0x8b, 0, home(i))?;
                if lo < 0 {
                    rejects.push(c.guard(lo as u64, 0x8c)?); // signed less
                    rejects.push(c.guard(hi as u64, 0x8f)?); // signed greater
                } else {
                    rejects.push(c.guard(hi as u64, 0x87)?);
                }
            }
        }
    }
    // Fallthrough means every word passed. Restore unmodified complete words.
    for i in 6..n {
        c.rbp_word(0x8b, 0, home(i))?;
        c.rbp_word(0x89, 0, -frame + 8 * (i as i32 - 6))?;
    }
    for (i, &reg) in ARG.iter().take(n).enumerate() {
        c.rbp_word(0x8b, reg, home(i))?;
    }
    c.expect([0xe8])?;
    if c.target()? != callee.start {
        return Err("scalar wrapper does not call selected source body".into());
    }
    const MOV_RDX_RAX: [u8; 3] = [0x48, 0x89, 0xc2];
    const RET: [u8; 5] = [0x48, 0x89, 0xec, 0x5d, 0xc3];
    if source.ret == Ty::Unit {
        // The empty Unit leaf leaves RAX unspecified. Both public words must be zero,
        // regardless of the callee's arbitrary previous RAX contents.
        c.expect([0x48, 0xb8])?;
        c.expect(0_u64.to_le_bytes())?;
        c.expect(MOV_RDX_RAX)?;
    } else {
        c.expect(MOV_RDX_RAX)?; // (status, value) = (0, callee RAX)
        c.expect([0x48, 0xb8])?;
        c.expect(0_u64.to_le_bytes())?;
    }
    c.expect(RET)?;
    if rejects.iter().any(|&target| target != c.at) {
        return Err("scalar wrapper rejection does not bypass the call".into());
    }
    c.expect([0x48, 0xb8])?;
    c.expect(0_u64.to_le_bytes())?;
    c.expect(MOV_RDX_RAX)?;
    c.expect([0x48, 0xb8])?;
    c.expect(1_u64.to_le_bytes())?; // invalid: always (1, 0)
    c.expect(RET)?;
    if c.at != c.bytes.len() {
        return Err("scalar wrapper has trailing instructions".into());
    }
    Ok(())
}

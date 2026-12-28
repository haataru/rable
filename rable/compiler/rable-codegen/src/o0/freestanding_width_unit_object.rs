//! Separate selected no-argument wide-word and exact empty Unit objects.
//! Unit is a distinct source result and its zero wire is not a fake numeric
//! MIR function. No default/public route, linker, file or generated process.
use super::{
    asm::{Assembler, FrameLayout, Register},
    freestanding_object::{extract_closed, observe_closed_actual},
    lower::asm_error,
    object,
    width_emit::{WidthEmission, emit_selected_width},
    width_validate::validate_selected_body,
    word_width::WordKind,
};
use rable_logic::VerifiedProgram;
use rable_mir::{ExprKind, Program, Terminator, Ty};
use rable_semantics::{ElfObservation, Outcome, Value, execute};
#[derive(Copy, Clone, Debug, Eq, PartialEq)]
pub(super) enum Kind {
    Width,
    EmptyUnit,
}
#[derive(Debug)]
enum Body {
    Width(WidthEmission),
    EmptyUnit(Vec<u8>),
}
impl Body {
    fn text(&self) -> &[u8] {
        match self {
            Self::Width(e) => &e.bytes,
            Self::EmptyUnit(b) => b,
        }
    }
    fn same(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Width(a), Self::Width(b)) => {
                a.bytes == b.bytes
                    && a.frame_bytes == b.frame_bytes
                    && a.block_offsets == b.block_offsets
                    && a.check_sites == b.check_sites
                    && a.guards == b.guards
                    && a.trap_offset == b.trap_offset
                    && a.result == b.result
            }
            (Self::EmptyUnit(a), Self::EmptyUnit(b)) => a == b,
            _ => false,
        }
    }
}
fn selected(proof: &VerifiedProgram, entry: &str) -> Result<usize, String> {
    let source = rable_mir::freestanding_entry(proof.program(), entry)?;
    proof
        .program()
        .functions
        .iter()
        .position(|f| std::ptr::eq(f, source))
        .ok_or_else(|| "selected original closed source absent".into())
}
fn unit_source(proof: &VerifiedProgram, entry: &str) -> Result<usize, String> {
    let id = selected(proof, entry)?;
    let f = &proof.program().functions[id];
    // First, explicitly narrow zero-work Unit body. Refuse nonempty
    // statements, locals, calls, loops, or additional CFG blocks rather
    // than replacing their semantics with an empty result.
    let [block] = f.blocks.as_slice() else {
        return Err("empty Unit object requires one original block".into());
    };
    if f.ret != Ty::Unit
        || !f.locals.is_empty()
        || f.entry != 0
        || !block.statements.is_empty()
        || !block.invariants.is_empty()
        || block.decreases.is_some()
        || !matches!(&block.terminator,Terminator::Return(e) if e.ty==Ty::Unit&&matches!(e.kind,ExprKind::Unit))
        || proof.block_unreachable(&f.name, 0)
    {
        return Err("Unit object outside original exact empty-return body".into());
    }
    Ok(id)
}
fn lower(proof: &VerifiedProgram, entry: &str, kind: Kind) -> Result<(usize, Body), String> {
    let id = selected(proof, entry)?;
    let f = &proof.program().functions[id];
    match kind {
        Kind::Width => {
            let result =
                WordKind::from_ty(&f.ret).map_err(|why| format!("closed width return: {why:?}"))?;
            // Checked-scalar selected *body* lowering has the same private
            // scalar machine return; no checked wrapper or alternate export
            // is included. Closed entry policy above requires zero args.
            let (emission, body) = emit_selected_width(proof, entry)?;
            if body.identity().index() != id
                || body.raw_text() != emission.bytes
                || !body.call_sites().is_empty()
                || body.frame().frame_bytes() != emission.frame_bytes
                || emission.result != result
            {
                return Err("closed width original body identity differs".into());
            }
            Ok((id, Body::Width(emission)))
        }
        Kind::EmptyUnit => {
            if id != unit_source(proof, entry)? {
                return Err("empty Unit selected source differs".into());
            }
            let mut a = Assembler::new();
            a.prologue(FrameLayout::new(0).map_err(asm_error)?)
                .map_err(asm_error)?;
            a.mov_imm(Register::Rax, 0).map_err(asm_error)?;
            a.epilogue().map_err(asm_error)?;
            Ok((id, Body::EmptyUnit(a.finish().map_err(asm_error)?)))
        }
    }
}
#[derive(Debug)]
pub(super) struct Candidate {
    original: Program,
    entry: String,
    selected: usize,
    kind: Kind,
    body: Body,
    bytes: Vec<u8>,
}
impl Candidate {
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub(super) fn build(proof: &VerifiedProgram, entry: &str, kind: Kind) -> Result<Self, String> {
        let (selected, body) = lower(proof, entry, kind)?;
        let text = body.text();
        let ranges = [object::FunctionRange {
            source_id: selected,
            start: 0,
            end: text.len(),
        }];
        let bytes = object::encode(object::ClosedText {
            text,
            functions: &ranges,
            entry_id: selected,
        })?;
        let c = Self {
            original: proof.program().clone(),
            entry: entry.into(),
            selected,
            kind,
            body,
            bytes,
        };
        c.check_binding(proof, entry, kind)?;
        Ok(c)
    }
    pub(super) fn check_binding(
        &self,
        proof: &VerifiedProgram,
        entry: &str,
        kind: Kind,
    ) -> Result<(), String> {
        if self.original != *proof.program()
            || self.entry != entry
            || self.kind != kind
            || self.selected != selected(proof, entry)?
        {
            return Err("closed width/Unit original selected binding differs".into());
        }
        let (id, fresh) = lower(proof, entry, kind)?;
        if id != self.selected || !self.body.same(&fresh) {
            return Err("closed width/Unit exact emitted body/metadata differs".into());
        }
        let (actual, offset) = extract_closed(&self.bytes)?;
        if offset != 0 || actual != self.body.text() {
            return Err("closed width/Unit actual extracted body differs".into());
        }
        let ranges = [object::FunctionRange {
            source_id: id,
            start: 0,
            end: actual.len(),
        }];
        object::validate(
            &self.bytes,
            object::ClosedText {
                text: actual,
                functions: &ranges,
                entry_id: id,
            },
        )?;
        match &self.body {
            Body::Width(emission) => validate_selected_body(proof, entry, emission, actual),
            Body::EmptyUnit(_) => {
                unit_source(proof, entry)?;
                // Independent canonical no-frame unit grammar: only save
                // RBP, materialize canonical Unit wire 0, restore+return.
                // No omitted source statements, input or external effects.
                if actual
                    != [
                        0x55, 0x48, 0x89, 0xe5, 0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0x48, 0x89,
                        0xec, 0x5d, 0xc3,
                    ]
                {
                    return Err("empty Unit actual return grammar differs".into());
                }
                Ok(())
            }
        }
    }
    pub(super) fn observe(
        &self,
        proof: &VerifiedProgram,
        entry: &str,
        kind: Kind,
    ) -> Result<ElfObservation, String> {
        self.check_binding(proof, entry, kind)?;
        if kind == Kind::EmptyUnit
            && !matches!(
                execute(proof.program(), entry, &[], 100_000),
                Outcome::Returned(Value::Unit)
            )
        {
            return Err("original Unit source outcome differs".into());
        }
        let actual = observe_closed_actual(proof, entry, self.selected, &self.bytes)?;
        if kind == Kind::EmptyUnit && (actual.exit_arg != 0 || actual.exit != 0) {
            return Err("canonical Unit wire not zero".into());
        }
        Ok(actual)
    }
}
#[cfg(test)]
fn proof(src: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
    let r = rable_logic::verify(&p);
    r.verified
        .unwrap_or_else(|| panic!("closed object proof: {:?}", r.findings))
}
#[test]
fn exact_parameterless_closed_width_actual_object_all_canonical_results() {
    for (ty, expr, want) in [
        ("u8", "255", 255),
        ("u16", "65535", 65535),
        ("u32", "4294967295", u32::MAX as u64),
        ("u64", "18446744073709551615", u64::MAX),
        ("i8", "-128", (-128i64) as u64),
        ("i16", "-32768", (-32768i64) as u64),
        ("i32", "-2147483648", (i32::MIN as i64) as u64),
        ("i64", "-9223372036854775808", i64::MIN as u64),
        ("bool", "true", 1),
    ] {
        let p = proof(&format!(
            "#[verified] #[total] fn unused()->u64 ensures{{result==42}}{{return 42;}} #[verified] #[total] fn chosen()->{ty} ensures{{result=={expr}}}{{return {expr};}}"
        ));
        let c = Candidate::build(&p, "chosen", Kind::Width).unwrap();
        assert_eq!(c.selected, 1);
        crate::freestanding::validate(c.bytes()).unwrap();
        assert!(crate::freestanding::validate_scalar(c.bytes()).is_err());
        assert_eq!(c.observe(&p, "chosen", Kind::Width).unwrap().exit_arg, want);
        assert!(c.check_binding(&p, "unused", Kind::Width).is_err());
    }
    let p = proof(
        "#[verified] #[total] fn chosen()->i16 ensures{result==-16384}{let x:i16=-32768;return x/2;}",
    );
    let mut c = Candidate::build(&p, "chosen", Kind::Width).unwrap();
    let Body::Width(e) = &c.body else {
        panic!("no original width body")
    };
    assert!(!e.guards.is_empty());
    assert_eq!(
        c.observe(&p, "chosen", Kind::Width).unwrap().exit_arg,
        (-16384i64) as u64
    );
    c.bytes[64 + e.guards[0].start] ^= 1;
    assert!(c.check_binding(&p, "chosen", Kind::Width).is_err());
}
#[test]
fn exact_original_empty_unit_return_actual_object_not_numeric_mir() {
    let p = proof(
        "#[verified] #[total] fn unused()->u64 ensures{result==0}{return 0;} #[verified] #[total] fn chosen() {}",
    );
    let mut c = Candidate::build(&p, "chosen", Kind::EmptyUnit).unwrap();
    assert_eq!(c.selected, 1);
    assert_eq!(p.program().functions[c.selected].ret, Ty::Unit);
    crate::freestanding::validate(c.bytes()).unwrap();
    assert!(crate::freestanding::validate_scalar(c.bytes()).is_err());
    assert_eq!(
        c.observe(&p, "chosen", Kind::EmptyUnit).unwrap().exit_arg,
        0
    );
    assert!(Candidate::build(&p, "chosen", Kind::Width).is_err());
    assert!(c.check_binding(&p, "unused", Kind::EmptyUnit).is_err());
    let nonempty = proof("#[verified] #[total] fn chosen(){let n:u64=1;}");
    assert!(Candidate::build(&nonempty, "chosen", Kind::EmptyUnit).is_err());
    let witharg = proof("#[verified] #[total] fn chosen(x:u8){}");
    assert!(Candidate::build(&witharg, "chosen", Kind::EmptyUnit).is_err());
    c.bytes[64 + 6] = 1;
    assert!(c.observe(&p, "chosen", Kind::EmptyUnit).is_err());
}

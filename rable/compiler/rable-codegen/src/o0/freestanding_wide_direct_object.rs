//! Original selected parameterless wide direct-call ET_REL, with actual
//! extracted symbol ranges and original sparse function IDs. No fake main,
//! checked scalar wrapper, external linker, public route or generated host.
use super::{
    freestanding_object::extract_direct,
    object,
    wide_direct::{WideDirectEmission, emit_selected_wide, finish_link},
    wide_validate::validate_selected_emission,
};
use rable_logic::VerifiedProgram;
use rable_mir::Program;
use rable_semantics::O0MachineObservation;
fn selected(proof: &VerifiedProgram, entry: &str) -> Result<usize, String> {
    let source = rable_mir::freestanding_entry(proof.program(), entry)?;
    if entry == "main" {
        return Err("selected wide object requires original non-main root".into());
    }
    proof
        .program()
        .functions
        .iter()
        .position(|f| std::ptr::eq(f, source))
        .ok_or_else(|| "selected original wide source absent".into())
}
fn lower(proof: &VerifiedProgram, entry: &str) -> Result<WideDirectEmission, String> {
    let id = selected(proof, entry)?;
    let raw = emit_selected_wide(proof, id)?;
    if !(2..=16).contains(&raw.functions.len()) {
        return Err("selected wide object requires multi-function closure".into());
    }
    finish_link(raw, id)
}
fn ranges(emission: &WideDirectEmission) -> Vec<object::FunctionRange> {
    emission
        .functions
        .iter()
        .map(|f| object::FunctionRange {
            source_id: f.function,
            start: f.start,
            end: f.end,
        })
        .collect()
}
#[derive(Debug)]
struct Candidate {
    original: Program,
    entry: String,
    selected: usize,
    emission: WideDirectEmission,
    bytes: Vec<u8>,
}
impl Candidate {
    fn build(proof: &VerifiedProgram, entry: &str) -> Result<Self, String> {
        let selected = selected(proof, entry)?;
        let emission = lower(proof, entry)?;
        if emission.entry != selected {
            return Err("selected wide emitted original root differs".into());
        }
        let bytes = object::encode(object::ClosedText {
            text: &emission.bytes,
            functions: &ranges(&emission),
            entry_id: selected,
        })?;
        let c = Self {
            original: proof.program().clone(),
            entry: entry.into(),
            selected,
            emission,
            bytes,
        };
        c.check_binding(proof, entry)?;
        Ok(c)
    }
    fn check_binding(&self, proof: &VerifiedProgram, entry: &str) -> Result<(), String> {
        if self.original != *proof.program()
            || self.entry != entry
            || self.selected != selected(proof, entry)?
            || self.emission != lower(proof, entry)?
        {
            return Err("selected wide original proof or exact closure lowering differs".into());
        }
        let (actual, actual_ranges) = extract_direct(&self.bytes, self.selected)?;
        if actual != self.emission.bytes || actual_ranges != ranges(&self.emission) {
            return Err("selected wide actual object symbol/source mapping differs".into());
        }
        object::validate(
            &self.bytes,
            object::ClosedText {
                text: actual,
                functions: &actual_ranges,
                entry_id: self.selected,
            },
        )
    }
    fn observe(
        &self,
        proof: &VerifiedProgram,
        entry: &str,
    ) -> Result<O0MachineObservation, String> {
        self.check_binding(proof, entry)?;
        let (actual, _) = extract_direct(&self.bytes, self.selected)?;
        let image = super::image(&super::Text::new(actual.to_vec(), 0)?)?;
        validate_selected_emission(proof, entry, &image, &self.emission)
    }
}
fn proof(source: &str) -> VerifiedProgram {
    let p = rable_mir::lower(&rable_syntax::parse(source).unwrap()).unwrap();
    let r = rable_logic::verify(&p);
    r.verified
        .unwrap_or_else(|| panic!("selected wide proof: {:?}", r.findings))
}
#[test]
fn exact_sparse_original_wide_direct_object_all_scalar_widths() {
    use rable_semantics::O0CallEvent;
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
            "#[verified] #[total] fn unused_a()->u64 ensures{{result==42}}{{return 42;}} #[verified] #[total] fn leaf(x:{ty})->{ty} ensures{{result==x}}{{return x;}} #[verified] #[total] fn unused_b()->u64 ensures{{result==42}}{{return 42;}} #[verified] #[total] fn chosen()->{ty} ensures{{result=={expr}}}{{let v:{ty}=relay({expr});return relay(v);}} #[verified] #[total] fn relay(x:{ty})->{ty} ensures{{result==x}}{{return leaf(x);}}"
        ));
        let c = Candidate::build(&p, "chosen").unwrap();
        assert_eq!(c.selected, 3);
        assert_eq!(
            c.emission
                .functions
                .iter()
                .map(|f| f.function)
                .collect::<Vec<_>>(),
            [3, 1, 4]
        );
        crate::freestanding::validate(&c.bytes).unwrap();
        assert!(crate::freestanding::validate_scalar(&c.bytes).is_err());
        let actual = c.observe(&p, "chosen").unwrap();
        assert_eq!(actual.elf.exit_arg, want);
        assert_eq!(actual.max_depth, 3);
        assert_eq!(
            actual
                .events
                .iter()
                .filter_map(|e| if let O0CallEvent::Enter { function, args, .. } = e {
                    Some((*function, args.clone()))
                } else {
                    None
                })
                .collect::<Vec<_>>(),
            [
                (3, vec![]),
                (4, vec![want]),
                (1, vec![want]),
                (4, vec![want]),
                (1, vec![want])
            ]
        );
        assert_eq!(
            actual
                .events
                .iter()
                .filter(|e| matches!(e,O0CallEvent::Destination{value,..} if *value==want))
                .count(),
            4
        );
        assert_eq!(
            actual
                .events
                .iter()
                .filter(|e| matches!(e,O0CallEvent::Return{value,..} if *value==want))
                .count(),
            5
        );
        assert!(c.check_binding(&p, "unused_a").is_err());
        assert_eq!(c.bytes, Candidate::build(&p, "chosen").unwrap().bytes);
    }
}
#[test]
fn selected_wide_actual_guard_call_and_wrong_source_rejected() {
    let source = "#[verified] #[total] fn unused()->u64 ensures{result==42}{return 42;} #[verified] #[total] fn leaf(x:i16)->i16 ensures{result>=-16384 && result<=16383}{return x/2;} #[verified] #[total] fn chosen()->i16 ensures{result>=-16384 && result<=16383}{return leaf(-32768);}";
    let p = proof(source);
    let mut c = Candidate::build(&p, "chosen").unwrap();
    assert_eq!(
        c.observe(&p, "chosen").unwrap().elf.exit_arg,
        (-16384i64) as u64
    );
    let other = proof(&source.replace("leaf(-32768)", "leaf(-32766)"));
    assert!(c.check_binding(&other, "chosen").is_err());
    let call = c.emission.calls[0];
    c.bytes[64 + call.offset + 1] ^= 1;
    assert!(c.observe(&p, "chosen").is_err());
    let mut c = Candidate::build(&p, "chosen").unwrap();
    let leaf = c
        .emission
        .functions
        .iter()
        .find(|f| f.function == 1)
        .unwrap();
    assert!(!leaf.guards.is_empty());
    c.bytes[64 + leaf.start + leaf.guards[0].start] ^= 1;
    assert!(c.observe(&p, "chosen").is_err());
    let singleton = proof("#[verified] #[total] fn chosen()->i16 ensures{result==1}{return 1;}");
    assert!(Candidate::build(&singleton, "chosen").is_err());
}

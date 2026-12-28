//! Original selected parameterless wide direct-call ET_REL, with actual
//! extracted symbol ranges and original sparse function IDs. No fake main,
//! checked scalar wrapper, external linker, public route or generated host.
use super::{
    freestanding_object::extract_direct,
    object,
    wide_direct::{
        WideDirectEmission, emit_selected_wide, emit_selected_wide_stack8,
        emit_selected_wide_stack32, finish_link,
    },
    wide_validate::{
        validate_selected_emission, validate_selected_stack8_emission,
        validate_selected_stack32_emission,
    },
    width_abi::ScalarTransport,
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
fn lower(
    proof: &VerifiedProgram,
    entry: &str,
    transport: ScalarTransport,
) -> Result<WideDirectEmission, String> {
    let id = selected(proof, entry)?;
    let raw = match transport {
        ScalarTransport::Register6 => emit_selected_wide(proof, id)?,
        ScalarTransport::Stack8 => emit_selected_wide_stack8(proof, id)?,
        ScalarTransport::Stack32 => emit_selected_wide_stack32(proof, id)?,
    };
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
pub(super) struct Candidate {
    original: Program,
    entry: String,
    selected: usize,
    transport: ScalarTransport,
    emission: WideDirectEmission,
    bytes: Vec<u8>,
}
impl Candidate {
    #[cfg(feature = "own-o0-experimental")]
    pub(super) fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    #[cfg(feature = "own-o0-experimental")]
    pub(super) fn transport(&self) -> ScalarTransport {
        self.transport
    }
    #[cfg(test)]
    fn build(proof: &VerifiedProgram, entry: &str) -> Result<Self, String> {
        Self::build_for_transport(proof, entry, false)
    }
    #[cfg(test)]
    fn build_for_transport(
        proof: &VerifiedProgram,
        entry: &str,
        stack8: bool,
    ) -> Result<Self, String> {
        Self::build_mode(
            proof,
            entry,
            if stack8 {
                ScalarTransport::Stack8
            } else {
                ScalarTransport::Register6
            },
        )
    }
    pub(super) fn build_mode(
        proof: &VerifiedProgram,
        entry: &str,
        transport: ScalarTransport,
    ) -> Result<Self, String> {
        let selected = selected(proof, entry)?;
        let emission = lower(proof, entry, transport)?;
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
            transport,
            emission,
            bytes,
        };
        c.check_binding(proof, entry)?;
        Ok(c)
    }
    pub(super) fn check_binding(&self, proof: &VerifiedProgram, entry: &str) -> Result<(), String> {
        if self.original != *proof.program()
            || self.entry != entry
            || self.selected != selected(proof, entry)?
            || self.emission != lower(proof, entry, self.transport)?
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
    pub(super) fn observe(
        &self,
        proof: &VerifiedProgram,
        entry: &str,
    ) -> Result<O0MachineObservation, String> {
        self.check_binding(proof, entry)?;
        let (actual, _) = extract_direct(&self.bytes, self.selected)?;
        let image = super::image(&super::Text::new(actual.to_vec(), 0)?)?;
        match self.transport {
            ScalarTransport::Register6 => {
                validate_selected_emission(proof, entry, &image, &self.emission)
            }
            ScalarTransport::Stack8 => {
                validate_selected_stack8_emission(proof, entry, &image, &self.emission)
            }
            ScalarTransport::Stack32 => {
                validate_selected_stack32_emission(proof, entry, &image, &self.emission)
            }
        }
    }
}
#[cfg(test)]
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

#[test]
fn selected_stack8_object_nested_seven_eight_order_and_repeated_epochs() {
    use rable_semantics::O0CallEvent;
    let p=proof("#[verified] #[total] fn unused()->u64 ensures{result==0}{return 0;}
        #[verified] #[total] fn leaf7(a:i16,b:i16,c:i16,d:i16,e:i16,f:i16,g:i16)->i16 ensures{result==g}{return g;}
        #[verified] #[total] fn chosen()->i16 ensures{result==-32768}{let x:i16=relay(1,2,3,4,5,6,7,-32768);return relay(8,9,10,11,12,13,14,x);}
        #[verified] #[total] fn relay(a:i16,b:i16,c:i16,d:i16,e:i16,f:i16,g:i16,h:i16)->i16 ensures{result==h}{
            let x:i16=leaf7(a,b,c,d,e,f,g);
            return leaf8(a,b,c,d,e,f,x,h);
        }
        #[verified] #[total] fn leaf8(a:i16,b:i16,c:i16,d:i16,e:i16,f:i16,g:i16,h:i16)->i16 ensures{result==h}{return h;}");
    assert!(Candidate::build(&p, "chosen").is_err());
    let c = Candidate::build_for_transport(&p, "chosen", true).unwrap();
    let actual = c.observe(&p, "chosen").unwrap();
    let min = (-32768i64) as u64;
    assert_eq!(actual.elf.exit_arg, min);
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
            (2, vec![]),
            (3, vec![1, 2, 3, 4, 5, 6, 7, min]),
            (1, vec![1, 2, 3, 4, 5, 6, 7]),
            (4, vec![1, 2, 3, 4, 5, 6, 7, min]),
            (3, vec![8, 9, 10, 11, 12, 13, 14, min]),
            (1, vec![8, 9, 10, 11, 12, 13, 14]),
            (4, vec![8, 9, 10, 11, 12, 13, 14, min]),
        ]
    );
    assert_eq!(
        actual
            .events
            .iter()
            .filter(|e| matches!(e, O0CallEvent::Destination { .. }))
            .count(),
        6
    );
    assert_eq!(
        c.bytes,
        Candidate::build_for_transport(&p, "chosen", true)
            .unwrap()
            .bytes
    );
    assert!(c.check_binding(&p, "unused").is_err());
    // Distinct 7-word-only caller forces a possible pad before the outgoing bank.
    let p=proof("#[verified] #[total] fn leaf(a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64)->u64 ensures{result==g}{return g;}
        #[verified] #[total] fn chosen()->u64 ensures{result==18446744073709551615}{return leaf(1,2,3,4,5,6,18446744073709551615);}");
    let c = Candidate::build_for_transport(&p, "chosen", true).unwrap();
    assert_eq!(c.observe(&p, "chosen").unwrap().elf.exit_arg, u64::MAX);
}

#[test]
fn selected_stack8_all_scalar_word_kinds_canonical_homes_and_nine_rejected() {
    use rable_semantics::O0CallEvent;
    for (ty, zero, edge, want) in [
        ("u8", "0", "255", 255),
        ("u16", "0", "65535", 65535),
        ("u32", "0", "4294967295", u32::MAX as u64),
        ("u64", "0", "18446744073709551615", u64::MAX),
        ("i8", "0", "-128", (-128i64) as u64),
        ("i16", "0", "-32768", (-32768i64) as u64),
        ("i32", "0", "-2147483648", i32::MIN as u64),
        ("i64", "0", "-9223372036854775808", i64::MIN as u64),
        ("bool", "false", "true", 1),
    ] {
        let p=proof(&format!("#[verified] #[total] fn leaf(a:u8,b:u16,c:u32,d:u64,e:i8,f:i16,g:{ty},h:{ty})->{ty} ensures{{result==h}}{{return h;}}
            #[verified] #[total] fn chosen()->{ty} ensures{{result=={edge}}}{{return leaf(1,2,3,4,-5,-6,{zero},{edge});}}"));
        let c = Candidate::build_for_transport(&p, "chosen", true).unwrap();
        let actual = c.observe(&p, "chosen").unwrap();
        assert_eq!(actual.elf.exit_arg, want);
        assert!(actual.events.iter().any(|e|matches!(e,O0CallEvent::Enter{function:0,args,..} if args==&[1,2,3,4,(-5i64) as u64,(-6i64) as u64,0,want])));
    }
    let p=proof("#[verified] #[total] fn leaf(a:u64,b:u64,c:u64,d:u64,e:u64,f:u64,g:u64,h:u64,i:u64)->u64 ensures{result==i}{return i;}
        #[verified] #[total] fn chosen()->u64 ensures{result==9}{return leaf(1,2,3,4,5,6,7,8,9);}");
    assert!(Candidate::build_for_transport(&p, "chosen", true).is_err());
}

#[test]
fn selected_stack32_original_nested_full_and_short_calls_repeated_epochs() {
    use rable_semantics::O0CallEvent;
    let params = |n| {
        (0..n)
            .map(|i| format!("a{i}:u64"))
            .collect::<Vec<_>>()
            .join(",")
    };
    let names = |n| {
        (0..n)
            .map(|i| format!("a{i}"))
            .collect::<Vec<_>>()
            .join(",")
    };
    let first = (1..32).chain([u64::MAX]).collect::<Vec<_>>();
    let second = (101..132).chain([u64::MAX]).collect::<Vec<_>>();
    let call = |v: &[u64]| v.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
    let src = format!(
        "#[verified] #[total] fn unused()->u64 ensures{{result==0}}{{return 0;}}
       #[verified] #[total] fn leaf9({})->u64 ensures{{result==a8}}{{return a8;}}
       #[verified] #[total] fn chosen()->u64 ensures{{result==18446744073709551615}} {{
           let x:u64=relay({}); let y:u64=leaf9({}); return relay({});
       }}
       #[verified] #[total] fn relay({})->u64 ensures{{result==a31}} {{
           let z:u64=leaf9({}); return leaf32({});
       }}
       #[verified] #[total] fn leaf32({})->u64 ensures{{result==a31}}{{return a31;}}",
        params(9),
        call(&first),
        call(&second[..9]),
        call(&second),
        params(32),
        names(9),
        names(32),
        params(32)
    );
    let p = proof(&src);
    assert!(Candidate::build(&p, "chosen").is_err());
    assert!(Candidate::build_for_transport(&p, "chosen", true).is_err());
    let c = Candidate::build_mode(&p, "chosen", ScalarTransport::Stack32).unwrap();
    let actual = c.observe(&p, "chosen").unwrap();
    assert_eq!(actual.elf.exit_arg, u64::MAX);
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
            (2, vec![]),
            (3, first.clone()),
            (1, first[..9].to_vec()),
            (4, first.clone()),
            (1, second[..9].to_vec()),
            (3, second.clone()),
            (1, second[..9].to_vec()),
            (4, second.clone())
        ]
    );
    assert_eq!(
        actual
            .events
            .iter()
            .filter(|e| matches!(e, O0CallEvent::Destination { .. }))
            .count(),
        7
    );
    assert_eq!(
        c.bytes,
        Candidate::build_mode(&p, "chosen", ScalarTransport::Stack32)
            .unwrap()
            .bytes
    );
    assert!(c.check_binding(&p, "unused").is_err());
}
#[test]
fn selected_stack32_mixed_actual_full_word_ingress_and_thirty_three_rejected() {
    use rable_semantics::O0CallEvent;
    let kinds = [
        ("u8", "255", 255),
        ("u16", "65535", 65535),
        ("u32", "4294967295", u32::MAX as u64),
        ("u64", "18446744073709551615", u64::MAX),
        ("i8", "-128", (-128i64) as u64),
        ("i16", "-32768", (-32768i64) as u64),
        ("i32", "-2147483648", i32::MIN as u64),
        ("i64", "-9223372036854775808", i64::MIN as u64),
        ("bool", "true", 1),
    ];
    let types = (0..32).map(|i| kinds[i % kinds.len()]).collect::<Vec<_>>();
    let (ret, edge, want) = types[31];
    let params = types
        .iter()
        .enumerate()
        .map(|(i, (t, _, _))| format!("a{i}:{t}"))
        .collect::<Vec<_>>()
        .join(",");
    let args = types
        .iter()
        .map(|(_, x, _)| *x)
        .collect::<Vec<_>>()
        .join(",");
    let expected = types.iter().map(|(_, _, w)| *w).collect::<Vec<_>>();
    let p = proof(&format!(
        "#[verified] #[total] fn leaf({params})->{ret} ensures{{result==a31}}{{return a31;}}
        #[verified] #[total] fn chosen()->{ret} ensures{{result=={edge}}}{{return leaf({args});}}"
    ));
    let c = Candidate::build_mode(&p, "chosen", ScalarTransport::Stack32).unwrap();
    let actual = c.observe(&p, "chosen").unwrap();
    assert_eq!(actual.elf.exit_arg, want);
    assert!(
        actual
            .events
            .iter()
            .any(|e| matches!(e,O0CallEvent::Enter{function:0,args,..} if args==&expected))
    );
    let params = (0..33)
        .map(|i| format!("a{i}:u64"))
        .collect::<Vec<_>>()
        .join(",");
    let args = (1..=33)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let src = format!(
        "#[verified] #[total] fn leaf({params})->u64 ensures{{result==a32}}{{return a32;}}
        #[verified] #[total] fn chosen()->u64 ensures{{result==33}}{{return leaf({args});}}"
    );
    // A source already refused by the original verifier need not be made
    // legal merely to exercise a private backend boundary.
    if let Ok(ast) = rable_syntax::parse(&src)
        && let Ok(m) = rable_mir::lower(&ast)
        && let Some(p) = rable_logic::verify(&m).verified
    {
        assert!(Candidate::build_mode(&p, "chosen", ScalarTransport::Stack32).is_err());
    }
}

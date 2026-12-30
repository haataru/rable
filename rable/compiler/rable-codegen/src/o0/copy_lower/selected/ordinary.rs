//! Original ordinary aggregate preparation. No selected callback proof,
//! generated code or publication authority. The ordinary verifier and exact
//! stored CopyCallPlan supply source facts; independent decoded machine
//! observation must still compare the actual image with them.
use super::*;
#[cfg(test)]
use crate::o0::copy_call_abi::WirePosition;
use crate::o0::{copy_call_abi::CopyCallPlan, copy_source_facts::flat};
use rable_semantics::{
    SelectedCopySourceEvent as Event, Value as SourceValue, trace_selected_copy,
};

#[derive(Debug, Eq, PartialEq)]
struct ExpectedCall {
    ordinal: usize,
    caller_activation: usize,
    callee_activation: usize,
    call_event: usize,
    return_event: usize,
    arguments: Vec<Vec<u64>>,
    result: Vec<u64>,
}

#[derive(Debug)]
pub(in super::super::super) struct OrdinaryAggregatePlan<'p> {
    proof: &'p VerifiedProgram,
    bodies: BTreeMap<usize, Body<'p>>,
    abi: CopyCallPlan<'p>,
    source_return: SourceValue,
    source_events: Vec<Event>,
    // These are independently interpreted **required** words. An eventual
    // machine observer must supply its own staged/wire/ingress/capture/store
    // observations. Never manufacture actual evidence from this vector.
    expected_calls: Vec<ExpectedCall>,
}

fn original_calls<'p>(abi: &CopyCallPlan<'p>) -> R<Vec<OriginalCall<'p>>> {
    abi.sites()
        .iter()
        .map(|site| {
            let caller = abi
                .frame(site.caller)
                .ok_or_else(|| error("ordinary caller frame absent"))?
                .source();
            let target = abi
                .frame(site.callee)
                .ok_or_else(|| error("ordinary callee frame absent"))?
                .source();
            let Statement::Call {
                function,
                args,
                dest,
            } = caller
                .blocks
                .get(site.block)
                .and_then(|b| b.statements.get(site.statement))
                .ok_or_else(|| error("ordinary exact stored call absent"))?
            else {
                return Err(error("ordinary stored call is not a call"));
            };
            if target.name != *function
                || site.destination != *dest
                || args.len() != site.arguments.len()
                || !args
                    .iter()
                    .zip(&site.arguments)
                    .all(|(a, b)| std::ptr::eq(a, b.actual))
            {
                return Err(error("ordinary ABI exact stored call identity differs"));
            }
            Ok(OriginalCall {
                caller: site.caller,
                block: site.block,
                statement: site.statement,
                callee: site.callee,
                destination: *dest,
                arguments: args,
                target,
                live: !abi.proof().block_unreachable(&caller.name, site.block),
            })
        })
        .collect()
}

fn expected_calls(abi: &CopyCallPlan<'_>, events: &[Event]) -> R<Vec<ExpectedCall>> {
    let mut activations = BTreeMap::new();
    let mut expected = Vec::new();
    for (index, event) in events.iter().enumerate() {
        if let Event::Enter { id, function, .. } = event
            && (activations.insert(*id, *function).is_some() || abi.frame(*function).is_none())
        {
            return Err(error("ordinary source activation identity differs"));
        }
        let Event::Call {
            id,
            block,
            statement,
            callee,
            args,
            before,
        } = event
        else {
            continue;
        };
        let caller = *activations
            .get(id)
            .ok_or_else(|| error("ordinary call activation absent"))?;
        let mut sites = abi.sites().iter().enumerate().filter(|(_, s)| {
            (s.caller, s.block, s.statement, s.callee) == (caller, *block, *statement, *callee)
        });
        let (ordinal, s) = sites
            .next()
            .ok_or_else(|| error("ordinary source call site absent"))?;
        if sites.next().is_some() || s.arguments.len() != args.len() {
            return Err(error("ordinary source call site/argument count differs"));
        }
        let Some(Event::Enter {
            id: child,
            function,
            args: ingress,
        }) = events.get(index + 1)
        else {
            return Err(error("ordinary exact callee enter absent"));
        };
        if function != callee || ingress != args {
            return Err(error("ordinary source call/ingress differs"));
        }
        let mut returns = events
            .iter()
            .enumerate()
            .skip(index + 2)
            .filter_map(|(i, e)| match e {
                Event::Return { id, value, .. } if id == child => Some((i, value)),
                _ => None,
            });
        let (return_event, result) = returns
            .next()
            .ok_or_else(|| error("ordinary callee return absent"))?;
        if returns.next().is_some() {
            return Err(error("ordinary duplicate callee return"));
        }
        let Some(Event::Destination {
            id: owner,
            block: returned_block,
            statement: returned_statement,
            value,
            after,
        }) = events.get(return_event + 1)
        else {
            return Err(error("ordinary original destination absent"));
        };
        if (owner, returned_block, returned_statement) != (id, block, statement)
            || value != result
            || after.get(s.destination) != Some(&Some(value.clone()))
            || before.len() != after.len()
            || before
                .iter()
                .zip(after)
                .enumerate()
                .any(|(i, (a, b))| i != s.destination && a != b)
        {
            return Err(error("ordinary original returned value/peer locals differ"));
        }
        let arguments = args
            .iter()
            .zip(&s.arguments)
            .map(|(value, arg)| {
                let words = flat(arg.shape.ty(), value)?;
                arg.shape.require_canonical_words(&words)?;
                Ok(words)
            })
            .collect::<R<Vec<_>>>()?;
        let frame = abi
            .frame(*callee)
            .ok_or_else(|| error("ordinary result frame absent"))?;
        let result = flat(&frame.source().ret, result)?;
        match (&s.result, frame.result_kind()) {
            (SiteResult::Hidden(h), ReturnKind::Hidden(shape)) if h.shape.ty() == shape.ty() => {
                shape.require_canonical_words(&result)?;
            }
            (SiteResult::Scalar { kind, .. }, ReturnKind::Scalar(actual))
                if kind == actual && result.len() == 1 && kind.canonical(result[0]) => {}
            _ => return Err(error("ordinary expected result shape differs")),
        }
        expected.push(ExpectedCall {
            ordinal,
            caller_activation: *id,
            callee_activation: *child,
            call_event: index,
            return_event,
            arguments,
            result,
        });
    }
    Ok(expected)
}

impl<'p> OrdinaryAggregatePlan<'p> {
    pub(in super::super::super) fn bodies(&self) -> &BTreeMap<usize, Body<'p>> {
        &self.bodies
    }

    pub(in super::super::super) fn abi(&self) -> &CopyCallPlan<'p> {
        &self.abi
    }

    pub(in super::super::super) fn source_return(&self) -> &SourceValue {
        &self.source_return
    }

    pub(in super::super::super) fn prepare(proof: &'p VerifiedProgram) -> R<Self> {
        let functions = &proof.program().functions;
        let preliminary = CopyCallPlan::from_proof(proof, &vec![0; functions.len()])?;
        let calls = original_calls(&preliminary)?;
        let mut bodies = BTreeMap::new();
        let mut scratch = vec![];
        // No ranked-loop admission in this first ordinary body plan. The
        // live-flow checker also rejects cyclic/disconnected live CFG.
        for (id, source) in functions.iter().enumerate() {
            if source
                .blocks
                .iter()
                .any(|b| !b.invariants.is_empty() || b.decreases.is_some())
            {
                return Err(error("ordinary aggregate loop outside first plan"));
            }
            let body = plan_original_body(proof, id, source, &calls, 0)?;
            check_original_flow(proof, &calls, &body)?;
            scratch.push(body.scratch_words()?);
            bodies.insert(id, body);
        }
        let abi = CopyCallPlan::from_proof(proof, &scratch)?;
        if abi.entry() != preliminary.entry()
            || abi.sites().len() != calls.len()
            || !abi.sites().iter().zip(&calls).all(|(s, c)| {
                (s.caller, s.block, s.statement, s.callee, s.destination)
                    == (c.caller, c.block, c.statement, c.callee, c.destination)
            })
            || !abi.sites().iter().any(|s| {
                matches!(s.result, SiteResult::Hidden(_))
                    || s.arguments
                        .iter()
                        .any(|a| matches!(a.shape.ty(), Ty::Record { .. } | Ty::Array(..)))
            })
        {
            return Err(error("ordinary stored aggregate call inventory differs"));
        }
        let (source_return, source_events) =
            trace_selected_copy(proof.program(), "main", &[], 100_000)?;
        let expected_calls = expected_calls(&abi, &source_events)?;
        let plan = Self {
            proof,
            bodies,
            abi,
            source_return,
            source_events,
            expected_calls,
        };
        plan.check_binding(proof)?;
        Ok(plan)
    }

    pub(in super::super::super) fn check_binding(&self, proof: &VerifiedProgram) -> R<()> {
        if !std::ptr::eq(self.proof, proof)
            || !std::ptr::eq(self.abi.proof(), proof)
            || self.bodies.len() != proof.program().functions.len()
        {
            return Err(error("ordinary aggregate original proof differs"));
        }
        let calls = original_calls(&self.abi)?;
        for (&id, body) in &self.bodies {
            check_original_flow(proof, &calls, body)?;
            let frame = self
                .abi
                .frame(id)
                .ok_or_else(|| error("ordinary exact ABI frame absent"))?;
            check_body_abi(id, body, frame, self.abi.sites(), |s| {
                !proof.block_unreachable(&body.source.name, s.block)
            })?;
        }
        let (value, events) = trace_selected_copy(proof.program(), "main", &[], 100_000)?;
        if self.source_return != value
            || self.source_events != events
            || self.expected_calls != expected_calls(&self.abi, &events)?
        {
            return Err(error("ordinary independent source chronology differs"));
        }
        Ok(())
    }
}

#[cfg(test)]
fn proof(source: &str) -> VerifiedProgram {
    let parsed = rable_syntax::parse(source).unwrap();
    let program = rable_mir::lower(&parsed).unwrap();
    let report = rable_logic::verify(&program);
    report
        .verified
        .unwrap_or_else(|| panic!("{:?}", report.findings))
}

#[test]
fn original_ordinary_aggregate_hidden_result_and_full_32_word_source_packet_no_emit() {
    let a = (0..16)
        .map(|i| {
            if i == 15 {
                "42".to_string()
            } else {
                i.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let b = (0..15)
        .map(|i| {
            if i == 14 {
                "17".to_string()
            } else {
                i.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join(",");
    let source = format!(
        r#"
struct Pair{{first:u64,second:u64}}
#[verified] #[total] fn relay(a:[u64;16],b:[u64;15])->Pair ensures{{result.first==a[15] && result.second==b[14]}} {{
 let x:u64=a[15];let y:u64=b[14];return new Pair{{first:x,second:y}};
}}
#[verified] #[total] fn main()->u64 ensures{{result==42}} {{
 let a:[u64;16]=[{a}];let b:[u64;15]=[{b}];
 let first:Pair=relay(a,b);
 let second:Pair=relay(a,b);
 return second.first;
}}
"#
    );
    let sealed = proof(&source);
    let mut plan = OrdinaryAggregatePlan::prepare(&sealed).unwrap();
    assert_eq!(plan.source_return, SourceValue::U64(42));
    assert_eq!(plan.abi.depth(), 2);
    assert!(plan.abi.chain_bytes() <= 32 * 1024);
    let [first, second] = plan.abi.sites() else {
        panic!("two exact hidden call sites");
    };
    let (SiteResult::Hidden(a), SiteResult::Hidden(b)) = (&first.result, &second.result) else {
        panic!("hidden Pair results");
    };
    assert_ne!(a.base, b.base);
    for site in [first, second] {
        assert_eq!(site.wire_words, 32);
        assert_eq!(site.arguments[0].first_wire, 1);
        assert_eq!(site.arguments[1].first_wire, 17);
        let last = site.arguments[1].lanes.last().unwrap();
        assert_eq!(last.ordinal, 31);
        assert_eq!(
            last.position,
            WirePosition::Stack {
                caller_rsp_offset: 200,
                callee_rbp_offset: 216
            }
        );
    }
    assert_eq!(plan.expected_calls.len(), 2);
    for call in &plan.expected_calls {
        assert_eq!(call.arguments[0][15], 42);
        assert_eq!(call.arguments[1][14], 17);
        assert_eq!(call.result, [42, 17]);
    }
    let detached = proof(&source);
    assert!(plan.check_binding(&detached).is_err());
    let saved = plan.expected_calls[0].result[1];
    plan.expected_calls[0].result[1] = 18;
    assert!(plan.check_binding(&sealed).is_err());
    plan.expected_calls[0].result[1] = saved;
    plan.check_binding(&sealed).unwrap();
}

#[test]
fn original_ordinary_record_array_empty_hidden_anchor_and_nominal_source_no_emit() {
    let source = r#"
struct Cell{signed:i16,mark:u64,ready:bool}
#[verified] #[total] fn relay(a:[Cell;2])->[Cell;2] ensures{result[1].mark==a[1].mark}{return a;}
#[verified] #[total] fn empty()->[Cell;0]{return [];}
#[verified] #[total] fn main()->u64 ensures{result==73}{
 let a:[Cell;2]=[new Cell{signed:-42,mark:7,ready:false},new Cell{signed:-32768,mark:73,ready:true}];
 let b:[Cell;2]=relay(a);
 let z:[Cell;0]=empty();
 let n:u64=z.len();
 let selected:Cell=b[1];
 return selected.mark;
}
"#;
    let sealed = proof(source);
    let mut plan = OrdinaryAggregatePlan::prepare(&sealed).unwrap();
    assert_eq!(plan.source_return, SourceValue::U64(73));
    let full = plan
        .abi
        .sites()
        .iter()
        .find(|s| matches!(&s.result, SiteResult::Hidden(h) if h.shape.word_count()==6))
        .unwrap();
    assert_eq!(full.wire_words, 7);
    let empty = plan
        .abi
        .sites()
        .iter()
        .find(|s| matches!(&s.result, SiteResult::Hidden(h) if h.shape.word_count()==0))
        .unwrap();
    assert_eq!(empty.wire_words, 1);
    let SiteResult::Hidden(h) = &empty.result else {
        unreachable!()
    };
    assert!(h.buffer.is_empty() && h.capture.is_empty() && h.destination.is_empty());
    assert!(h.pointer_at(0x10000).is_ok());
    let full_words = [(-42i64) as u64, 7, 0, (-32768i64) as u64, 73, 1];
    assert!(plan.expected_calls.iter().any(|c| c.result == full_words));
    assert!(plan.expected_calls.iter().any(|c| c.result.is_empty()));
    let event = plan
        .source_events
        .iter_mut()
        .find_map(|e| match e {
            Event::Call { args, .. } if !args.is_empty() => args.first_mut(),
            _ => None,
        })
        .unwrap();
    let SourceValue::Array(cells) = event else {
        panic!("expected nominal record array");
    };
    let SourceValue::Record { name, .. } = &mut cells[0] else {
        panic!("expected Cell");
    };
    *name = "Peer".into(); // same field widths, different nominal identity
    assert!(plan.check_binding(&sealed).is_err());
}

#[test]
fn original_ordinary_aggregate_plan_rejects_conditional_entry_and_scalar_only_no_emit() {
    let conditional = proof(
        r#"
#[verified] #[total] fn relay(a:[u64;2])->[u64;2] requires{a[0]==42} ensures{result[0]==a[0]}{return a;}
#[verified] #[total] fn main()->u64 ensures{result==42}{
 let a:[u64;2]=[42,7];let b:[u64;2]=relay(a);return b[0];
}
"#,
    );
    assert!(OrdinaryAggregatePlan::prepare(&conditional).is_err());
    let scalar = proof(
        r#"
#[verified] #[total] fn relay(a:u64)->u64 ensures{result==a}{return a;}
#[verified] #[total] fn main()->u64 ensures{result==42}{return relay(42);}
"#,
    );
    assert!(OrdinaryAggregatePlan::prepare(&scalar).is_err());
}

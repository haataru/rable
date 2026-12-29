//! Existing independent Text and TextAppend observer projection for actual
//! own O0 linked original. Separate exact typed profiles, no new model,
//! runtime, public compiler route, or child execution.
use super::{
    asm::typed_resource::Target,
    typed_resource_abi::{FrameEvidence, Phase, TypedAbi, TypedPrimitive as P, TypedProfile},
    typed_text_loan_emit::{Kind, Operand, Symbol, When},
    typed_text_loan_reloc::Candidate,
};
#[cfg(test)]
use super::{typed_resource_abi::TypedResourceAbi, typed_vector_retained::Retained};
use rable_logic::TextMachineConversion;
#[cfg(test)]
use rable_logic::{
    prepare_composed_text_append_layout, prepare_composed_text_graph,
    prepare_composed_text_machine_layout, verify_sequence_module,
};
#[cfg(test)]
use rable_mir::owned_sequence as ir;
use rable_mir::{
    Ty,
    owned_sequence::{LocalKind, OwnerFlavor},
};
use rable_semantics::{
    ComposedTypedCallSite, ResourceFixturePrimitive as M, TextAppendCallSite, TextAppendLinkedSite,
    TextTypedAbi, TextTypedAppendFixturePlan, TextTypedConversion, TextTypedConversionSite,
    TextTypedFixtureFrame, TextTypedFixturePlan, TextTypedFlavor, TextTypedMarkerSite,
    TextTypedOwner, TextTypedPhase, TextTypedUtf8CallSite, TypedSampleCallSite, TypedSampleCopy,
};
#[cfg(test)]
use rable_semantics::{
    ResourceFixtureAllocation as A, TextAppendAllocation, TextAppendRoute,
    TextTypedAppendDecodedObservation, TextTypedEvent, model_closed_text_append_elf,
    model_closed_text_typed_elf,
};
#[cfg(test)]
const FUEL: u64 = 5_000_000;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("own O0 typed Text actual: {s}")
}
fn small(n: usize) -> R<u16> {
    u16::try_from(n).map_err(|_| err("source extent overflow"))
}
fn offset(n: usize) -> R<u32> {
    u32::try_from(n).map_err(|_| err("actual machine offset overflow"))
}
fn flavor(f: OwnerFlavor) -> TextTypedFlavor {
    match f {
        OwnerFlavor::Vector => TextTypedFlavor::Vector,
        OwnerFlavor::Utf8Text => TextTypedFlavor::Utf8Text,
    }
}
fn marker_phase(p: Phase) -> R<TextTypedPhase> {
    use TextTypedPhase as T;
    Ok(match p {
        Phase::Enter => T::Enter,
        Phase::Local => T::Local,
        Phase::Call => T::Call,
        Phase::Resume => T::Resume,
        Phase::Return => T::Return,
        Phase::Utf8Validate => T::Utf8Validate,
        Phase::Utf8Ok => T::Utf8Ok,
        Phase::Utf8Err => T::Utf8Err,
        Phase::IntoBytes => T::IntoBytes,
        _ => return Err(err("unexpected Text marker phase")),
    })
}
fn source_abi(abi: &TypedAbi) -> R<TextTypedAbi> {
    Ok(match abi {
        TypedAbi::EntryU8 => TextTypedAbi::EntryU8,
        TypedAbi::Owner {
            owner,
            take: None,
            returned,
        } => TextTypedAbi::FreshOwner {
            shape: small(owner.shape)?,
            flavor: flavor(owner.flavor),
            return_local: small(*returned)?,
        },
        TypedAbi::Owner {
            owner,
            take: Some(param),
            returned,
        } => TextTypedAbi::TakeReturnOwner {
            shape: small(owner.shape)?,
            flavor: flavor(owner.flavor),
            param: small(*param)?,
            return_local: small(*returned)?,
        },
        _ => return Err(err("non-text ABI")),
    })
}
fn ordinary(p: P) -> R<M> {
    Ok(match p {
        P::New => M::New,
        P::Cap => M::Cap,
        P::Len => M::Len,
        P::Grow => M::Grow,
        P::Push => M::Push,
        P::Read => M::Read,
        P::Release => M::Release,
        _ => return Err(err("unexpected ordinary Text primitive")),
    })
}

/// Bind original exact source conversion metadata, packed owner roles and all
/// actual emitted offsets. TextAppend uses separate linked call sidecar.
pub(super) fn descriptor(c: &Candidate<'_, '_>) -> R<TextTypedAppendFixturePlan> {
    let abi = c.abi();
    c.check(abi)?;
    let (entry, growth, events, depth, activations) = match abi.profile() {
        TypedProfile::Text(p) if c.kind() == Kind::Text => (
            p.entry(),
            p.max_growth_responses(),
            p.event_bound(),
            p.max_depth(),
            p.max_activations(),
        ),
        TypedProfile::TextAppend(p) if c.kind() == Kind::TextAppend => (
            p.entry(),
            p.max_growth_responses(),
            p.event_bound(),
            p.max_depth(),
            p.max_activations(),
        ),
        _ => return Err(err("source not exact Text/Append")),
    };
    let byte_shape = small(
        abi.verified_module()
            .module()
            .shapes
            .iter()
            .position(|t| t == &Ty::U8)
            .ok_or_else(|| err("canonical byte shape absent"))?,
    )?;
    let mut frames = vec![];
    let mut append_sites = vec![];
    for captured in c.frames() {
        let f = abi
            .frame(captured.id)
            .ok_or_else(|| err("original Text frame absent"))?;
        let (FrameEvidence::Text(meta) | FrameEvidence::TextAppend(meta)) = f.evidence() else {
            return Err(err("original Text frame metadata differs"));
        };
        if captured.roles != f.roles()
            || captured.source_abi != *f.abi()
            || captured.frame_size != f.layout().frame_bytes()
            || captured.slot_offset != f.slot_offset()
            || captured.marker_slot != f.marker_observer_word()
            || captured.slot_words != f.slot_words()
        {
            return Err(err("captured actual Text frame geometry differs"));
        }
        let (mut owners, mut copies) = (vec![], vec![]);
        for r in &captured.roles {
            match r.source.kind {
                LocalKind::Owner(owner) => {
                    let stride = small(
                        abi.shape(owner.shape)
                            .ok_or_else(|| err("Text owner shape absent"))?
                            .layout()
                            .stride() as usize,
                    )?;
                    owners.push(TextTypedOwner {
                        local: small(r.local)?,
                        slot: r.observer_word(),
                        shape: small(owner.shape)?,
                        stride,
                        flavor: flavor(owner.flavor),
                    });
                }
                LocalKind::Value(shape) => copies.push(TypedSampleCopy {
                    local: small(r.local)?,
                    slot: r.observer_word(),
                    shape: small(shape)?,
                    width: small(r.width as usize)?,
                }),
                _ => return Err(err("unexpected loan role in Text frame")),
            }
        }
        let markers = captured
            .markers
            .iter()
            .map(|m| {
                Ok(TextTypedMarkerSite {
                    start: offset(m.start)?,
                    end: offset(m.end)?,
                    block: m.site.block,
                    op: m.site.op,
                    phase: marker_phase(m.site.phase)?,
                    value: m.site.value,
                })
            })
            .collect::<R<Vec<_>>>()?;
        let conversions = meta
            .conversions()
            .map(|(site, conv)| TextTypedConversionSite {
                block: site.block,
                op: site.op,
                conversion: match *conv {
                    TextMachineConversion::TryFromUtf8 {
                        source,
                        ok_dest,
                        err_dest,
                        ok_block,
                        err_block,
                    } => TextTypedConversion::TryFromUtf8 {
                        source,
                        ok_dest,
                        err_dest,
                        ok_block,
                        err_block,
                    },
                    TextMachineConversion::IntoBytes { source, dest } => {
                        TextTypedConversion::IntoBytes { source, dest }
                    }
                },
            })
            .collect::<Vec<_>>();
        let (mut primitives, mut calls, mut utf8_calls) = (vec![], vec![], vec![]);
        for r in &captured.relocations {
            let x = r.call;
            if x.function != captured.id {
                return Err(err("actual Text call activation source differs"));
            }
            match x.target {
                Target::Runtime {
                    primitive: P::Utf8Valid,
                    owner,
                    lane: None,
                    ordinal: 0,
                } => {
                    if x.op.is_some()
                        || r.symbol != Symbol::Runtime(P::Utf8Valid)
                        || r.when != When::Always
                    {
                        return Err(err("actual UTF8 validation source phase differs"));
                    }
                    let Operand::Utf8 {
                        source,
                        ok,
                        err: failed,
                    } = r.operand
                    else {
                        return Err(err("actual UTF8 owner packet missing"));
                    };
                    let block_id = small(x.block)?;
                    if owner != source || !conversions.iter().any(|v| v.block == block_id && v.op.is_none() && matches!(v.conversion,TextTypedConversion::TryFromUtf8{source:s,ok_dest:o,err_dest:e,..} if usize::from(s)==source && usize::from(o)==ok && usize::from(e)==failed)) {
                        return Err(err("actual UTF8 validation owner/retag roles differ"));
                    }
                    utf8_calls.push(TextTypedUtf8CallSite {
                        offset: offset(x.offset)?,
                        block: small(x.block)?,
                        source: small(source)?,
                    });
                }
                Target::Runtime {
                    primitive,
                    owner,
                    lane,
                    ordinal,
                } => {
                    let op =
                        x.op.ok_or_else(|| err("ordinary Text operation ordinal absent"))?;
                    if r.symbol != Symbol::Runtime(primitive) {
                        return Err(err("ordinary Text imported runtime differs"));
                    }
                    primitives.push(TypedSampleCallSite {
                        offset: offset(x.offset)?,
                        operation: ordinary(primitive)?,
                        owner: small(owner)?,
                        block: small(x.block)?,
                        instruction: small(op)?,
                        ordinal: small(ordinal)?,
                        lane: lane.map(small).transpose()?,
                    });
                }
                Target::OwnerCall { callee, take, dest } => {
                    if r.symbol != Symbol::Frame(callee) {
                        return Err(err("Text source helper target differs"));
                    }
                    calls.push(ComposedTypedCallSite {
                        offset: offset(x.offset)?,
                        block: small(x.block)?,
                        op: small(x.op.ok_or_else(|| err("source Text call op absent"))?)?,
                        callee: small(callee)?,
                        take: take.map(small).transpose()?,
                        dest: small(dest)?,
                    });
                }
                Target::Append {
                    dest,
                    source,
                    success,
                } => {
                    let TypedProfile::TextAppend(p) = abi.profile() else {
                        return Err(err("append call outside original Append"));
                    };
                    let op = small(x.op.ok_or_else(|| err("original append op absent"))?)?;
                    let block = small(x.block)?;
                    let function_id = small(captured.id)?;
                    let source_site = p
                        .append()
                        .sites()
                        .find(|s| {
                            s.site.function == function_id
                                && s.site.block == block
                                && s.site.op == Some(op)
                        })
                        .ok_or_else(|| err("original append proof site absent"))?;
                    if r.symbol != Symbol::Runtime(P::Append)
                        || r.when != When::AppendFits
                        || r.operand
                            != (Operand::Append {
                                dest,
                                source,
                                success,
                                max_bytes: 64,
                            })
                    {
                        return Err(err("exact append captured packet differs"));
                    }
                    let role = TextAppendCallSite {
                        function: small(captured.id)?,
                        block,
                        op,
                        dst_local: small(dest)?,
                        src_local: small(source)?,
                        success_local: small(success)?,
                        dst_slot: f.role(dest)?.observer_word(),
                        src_slot: f.role(source)?.observer_word(),
                        success_slot: f.role(success)?.observer_word(),
                        byte_shape,
                    };
                    if role.dst_local != source_site.destination.local
                        || role.src_local != source_site.source.local
                        || role.success_local != source_site.success.local
                        || role.byte_shape != source_site.byte_shape
                    {
                        return Err(err("actual append roles differ from sealed original proof"));
                    }
                    append_sites.push(TextAppendLinkedSite {
                        role,
                        offset: offset(x.offset)?,
                    });
                }
                _ => return Err(err("loan target outside Text")),
            }
        }
        frames.push(TextTypedFixtureFrame {
            function: small(captured.id)?,
            frame_size: captured.frame_size,
            slot_offset: captured.slot_offset,
            slot_words: captured.slot_words,
            owners,
            copies,
            marker_slot: captured.marker_slot,
            markers,
            primitives,
            calls,
            abi: source_abi(&captured.source_abi)?,
            utf8_calls,
            conversions,
        });
    }
    if matches!(abi.profile(), TypedProfile::Text(_)) && !append_sites.is_empty() {
        return Err(err("ordinary Text acquired append site"));
    }
    Ok(TextTypedAppendFixturePlan {
        text: TextTypedFixturePlan {
            entry,
            frames,
            shapes: c.shapes().to_vec(),
            byte_shape,
            max_growth_responses: small(growth)?,
            event_bound: events,
            max_depth: depth,
            max_activations: activations,
        },
        append_sites,
    })
}

/// Fixed independently known append outcomes, actual source/dest bytes,
/// boundary refusal without runtime, no-growth and allocation denial preserve
/// prior data, source and all unrelated peer allocations.
#[cfg(test)]
fn append_literal(case: usize, s: &[A], actual: &TextTypedAppendDecodedObservation) -> R<()> {
    let normal = if case == 2 { 44 } else { 42 };
    let status = match s {
        [A::Denied, ..] => 20,
        [A::Available, A::Denied, ..] => 21,
        [A::Available, A::Available, A::Denied] => 22,
        [A::Available, A::Available, A::Available] => normal,
        _ => return Err(err("append literal schedule incomplete")),
    };
    let consumed = if status == 20 {
        1
    } else if status == 21 {
        2
    } else {
        3
    };
    if (
        actual.text.elf.exit,
        actual.text.elf.exit_arg,
        actual.text.allocations_consumed,
        actual.text.unused_allocations,
    ) != (status, u64::from(status), consumed, s.len() - consumed)
    {
        return Err(err("literal append status/consumption differs"));
    }
    if status != normal && !(case == 0 && status == 22) {
        return if actual.appends.is_empty() {
            Ok(())
        } else {
            Err(err("append called after acquisition denial"))
        };
    }
    let [a] = actual.appends.as_slice() else {
        return Err(err("literal one append observation expected"));
    };
    let (old, capacity, suffix) = match case {
        0 => (vec![194, 128], 2, vec![226, 130, 172]),
        1 => (vec![194, 128], 8, vec![226, 130, 172]),
        2 => (vec![97; 64], 64, vec![98]),
        _ => return Err(err("invalid fixed append case")),
    };
    let dst = a
        .before
        .iter()
        .find(|h| h.id == a.destination.id)
        .ok_or_else(|| err("append actual destination absent"))?;
    let src = a
        .before
        .iter()
        .find(|h| h.id == a.source.id)
        .ok_or_else(|| err("append actual source absent"))?;
    let after = a
        .after
        .iter()
        .find(|h| h.id == a.destination.id)
        .ok_or_else(|| err("append actual destination after absent"))?;
    if dst.bytes != old
        || dst.capacity != capacity
        || src.bytes != suffix
        || src.capacity != suffix.len() as u64
        || a.destination.id == a.source.id
        || !a.after.contains(src)
    {
        return Err(err("append exact original bytes/source identity differs"));
    }
    for h in &a.before {
        if h.id != a.destination.id && !a.after.contains(h) {
            return Err(err("append altered independent owner"));
        }
    }
    let mut expected = old.clone();
    let success = case != 2 && status == normal;
    if success {
        expected.extend(&suffix);
    }
    if a.success != u8::from(success) || after.bytes != expected {
        return Err(err(
            "append exact concatenated or preserved old bytes differ",
        ));
    }
    match (&a.route, case, status) {
        (
            TextAppendRoute::Runtime {
                allocation: Some(TextAppendAllocation::Available),
                args,
                reply: 0,
                ..
            },
            0,
            42,
        )
        | (
            TextAppendRoute::Runtime {
                allocation: Some(TextAppendAllocation::Denied),
                args,
                reply: -7,
                ..
            },
            0,
            22,
        )
        | (
            TextAppendRoute::Runtime {
                allocation: None,
                args,
                reply: 0,
                ..
            },
            1,
            42,
        ) if *args == [a.destination.token, a.source.token, 0, suffix.len() as u64] => {}
        (TextAppendRoute::BoundRefusal, 2, 44) => {}
        _ => {
            return Err(err(
                "append exact actual route/allocation/register packet differs",
            ));
        }
    }
    Ok(())
}

#[test]
fn actual_own_o0_text_and_append_all_original_histories_no_launch() {
    use crate::typed_sequence_kernel::{
        compare_own_append, compare_own_text, own_append_sources, own_text_sources,
    };
    let text_runtime = crate::buffer_link::compile_buffer_runtime(true, false).unwrap();
    let append_runtime = crate::buffer_link::compile_buffer_runtime(true, true).unwrap();
    let mut count = 0;
    for (case, (src, normal, k)) in own_text_sources().into_iter().enumerate() {
        let p =
            verify_sequence_module(&ir::lower_module(&rable_syntax::parse(&src).unwrap()).unwrap())
                .unwrap();
        let g = prepare_composed_text_graph(&p).unwrap();
        let m = prepare_composed_text_machine_layout(&g).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::Text(&m)).unwrap();
        let c = Candidate::build(&abi).unwrap();
        c.validate_fixed_runtime(&text_runtime).unwrap();
        assert!(c.validate_fixed_runtime(&append_runtime).is_err());
        let retained = Retained::link(c.object(), &text_runtime).unwrap();
        c.bind_linked_image(&retained.bytes).unwrap();
        let desc = descriptor(&c).unwrap();
        assert!(desc.append_sites.is_empty());
        let observe = |s: &[A]| {
            retained.check()?;
            let result = model_closed_text_typed_elf(&retained.bytes, FUEL, &desc.text, s);
            retained.check()?;
            result
        };
        let facts = compare_own_text(&m, &desc.text, case, observe).unwrap();
        assert_eq!(facts, (normal, (1usize << (k + 1)) - 1));
        count += facts.1;
        let full = vec![A::Available; k];
        let mut wrong = observe(&full).unwrap();
        let v = wrong
            .events
            .iter_mut()
            .find_map(|e| {
                if let TextTypedEvent::Utf8(v) = e {
                    Some(v)
                } else {
                    None
                }
            })
            .unwrap();
        v.result ^= 1;
        assert_eq!(wrong.elf.exit, normal);
        assert!(
            compare_own_text(&m, &desc.text, case, |s| if s == full {
                Ok(wrong.clone())
            } else {
                observe(s)
            })
            .is_err()
        );
        let mut bad = desc.text.clone();
        bad.frames
            .iter_mut()
            .find(|f| !f.utf8_calls.is_empty())
            .unwrap()
            .utf8_calls[0]
            .offset += 1;
        assert!(model_closed_text_typed_elf(&retained.bytes, FUEL, &bad, &full).is_err());
        retained.check().unwrap();
        eprintln!(
            "own O0 Text case {case}: {} retained linked bytes, {} histories, normal {normal}",
            retained.bytes.len(),
            facts.1
        );
    }
    for (case, (src, normal)) in own_append_sources().into_iter().enumerate() {
        let p =
            verify_sequence_module(&ir::lower_module(&rable_syntax::parse(src).unwrap()).unwrap())
                .unwrap();
        let g = prepare_composed_text_graph(&p).unwrap();
        let m = prepare_composed_text_append_layout(&g).unwrap();
        let abi = TypedResourceAbi::new(TypedProfile::TextAppend(&m)).unwrap();
        let c = Candidate::build(&abi).unwrap();
        c.validate_fixed_runtime(&append_runtime).unwrap();
        assert!(c.validate_fixed_runtime(&text_runtime).is_err());
        let retained = Retained::link(c.object(), &append_runtime).unwrap();
        c.bind_linked_image(&retained.bytes).unwrap();
        let desc = descriptor(&c).unwrap();
        let observe = |s: &[A]| {
            retained.check()?;
            let result = model_closed_text_append_elf(&retained.bytes, FUEL, &desc, s);
            retained.check()?;
            result
        };
        let facts = compare_own_append(&m, &desc, |s| {
            let a = observe(s)?;
            append_literal(case, s, &a)?;
            Ok(a)
        })
        .unwrap();
        assert_eq!(facts, (normal, 15));
        count += facts.1;
        let full = [A::Available; 3];
        let mut bad = desc.clone();
        bad.append_sites[0].role.src_local = bad.append_sites[0].role.dst_local;
        assert!(model_closed_text_append_elf(&retained.bytes, FUEL, &bad, &full).is_err());
        let mut wrong = observe(&full).unwrap();
        let observation = &mut wrong.appends[0];
        let id = observation.source.id;
        observation
            .after
            .iter_mut()
            .find(|h| h.id == id)
            .unwrap()
            .bytes[0] ^= 1;
        assert_eq!(wrong.text.elf.exit, normal);
        assert!(
            compare_own_append(&m, &desc, |s| if s == full {
                Ok(wrong.clone())
            } else {
                observe(s)
            })
            .is_err()
        );
        retained.check().unwrap();
        eprintln!(
            "own O0 Append case {case}: {} retained linked bytes, {} histories, normal {normal}",
            retained.bytes.len(),
            facts.1
        );
    }
    assert_eq!(count, 66);
}

#[cfg(test)]
#[path = "typed_text_fixed_smoke.rs"]
mod fixed_smoke;

//! Independent static guard/body audit of both actual nested own O0
//! ordinary roots in the retained linked image. Reuses the existing exact
//! selected wrapper and body decoders without widening them or inventing a
//! source closure. No file write, link, process, or admission route.
use super::{nested_companion_union::Candidate, wide_validate::guard_function};
use cranelift_object::object::{
    Architecture, Object, ObjectKind, ObjectSection, ObjectSymbol, SectionKind, SymbolKind,
    read::elf::ElfFile64,
};
use rable_logic::canonical_resource::VerifiedCanonicalResource;
use rable_mir::{Statement, Ty, canonical_program::CallKind};
use rable_semantics::{
    O0WordKind, SelectedCompanionBody, SelectedCompanionWrapper, check_selected_companion_body,
    check_selected_companion_wrapper,
};

fn word(t: &Ty) -> Result<O0WordKind, String> {
    match t {
        Ty::U64 => Ok(O0WordKind::U64),
        Ty::Bool => Ok(O0WordKind::Bool),
        _ => Err("own nested independent exact selected scalar type differs".into()),
    }
}

/// The resource candidate's exact linked caller/body binder remains mandatory
/// before this audit, followed by all seven source/reference histories.
pub(crate) fn audit_nested_companions(
    proof: &VerifiedCanonicalResource<'_, '_>,
    companion: &Candidate<'_, '_, '_>,
    image: &[u8],
) -> Result<(), String> {
    if proof.graph().source() != crate::canonical_mixed_native::NESTED_SOURCE
        || !std::ptr::eq(proof.graph(), proof.pure().graph())
        || proof.histories().len() != 7
        || proof.complete_histories() != 4
        || proof.shorter_histories() != 3
    {
        return Err("own nested independent audit source/proof differs".into());
    }
    companion.check(proof)?;
    companion.bind_linked_image(proof, image)?;
    let file = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
        .map_err(|why| why.to_string())?;
    if file.kind() != ObjectKind::Executable
        || file.architecture() != Architecture::X86_64
        || !file.is_little_endian()
        || file.dynamic_symbols().next().is_some()
    {
        return Err("own nested independent audit not exact static ELF".into());
    }
    let body = |name: &str, global: bool| -> Result<(u64, &[u8]), String> {
        let mut symbols = file.symbols().filter(|s| s.name() == Ok(name));
        let s = symbols
            .next()
            .ok_or("own nested linked selected symbol absent")?;
        if symbols.next().is_some()
            || !s.is_definition()
            || s.kind() != SymbolKind::Text
            || s.is_global() != global
            || s.size() == 0
        {
            return Err("own nested linked selected symbol identity differs".into());
        }
        let section = file
            .section_by_index(
                s.section_index()
                    .ok_or("own nested linked selected text absent")?,
            )
            .map_err(|why| why.to_string())?;
        if section.kind() != SectionKind::Text {
            return Err("own nested linked selected function outside text".into());
        }
        Ok((
            s.address(),
            section
                .data_range(s.address(), s.size())
                .map_err(|why| why.to_string())?
                .ok_or("own nested linked selected body absent")?,
        ))
    };
    let ordinary = proof.pure().ordinary_proof();
    let emissions = companion.emissions();
    if emissions
        .iter()
        .map(|e| (e.site().caller, e.site().callee, e.selected()))
        .collect::<Vec<_>>()
        != [(1, 0, 0), (1, 2, 1), (4, 0, 0)]
    {
        return Err("own nested independent selected distinct source calls differ".into());
    }
    for e in emissions {
        let site = e.site();
        let id = e.selected();
        if !std::ptr::eq(e.verified(), proof.pure())
            || !std::ptr::eq(e.graph(), proof.graph())
            || !proof.graph().calls().contains(&site)
            || site.kind != CallKind::ResourceToPure
            || proof.graph().pure_function_index(site.callee) != Some(id)
            || e.canonical_ids().len() != 1
            || e.canonical_ids().get(&id) != Some(&site.callee)
            || e.metadata().len() != 1
            || !e.calls().is_empty()
        {
            return Err(
                "own nested independent actual selected original source identity differs".into(),
            );
        }
        let f = ordinary
            .program()
            .functions
            .get(id)
            .ok_or("own nested original pure body absent")?;
        if f.blocks
            .iter()
            .flat_map(|b| &b.statements)
            .any(|s| matches!(s, Statement::Call { .. }))
        {
            return Err("own nested first selected root is not exact leaf body".into());
        }
        let m = e
            .metadata()
            .get(&id)
            .ok_or("own nested original machine metadata absent")?;
        let source = guard_function(ordinary, f, m)?;
        let (body_address, body_bytes) = body(&format!("rable_fn_{id}"), false)?;
        let wrapper_name = crate::canonical_mixed_native::nested_wrapper(site.callee)?;
        let (wrapper_address, wrapper_bytes) = body(&wrapper_name, true)?;
        let [call] = e.wrapper().call_sites() else {
            return Err("own nested independent wrapper actual call absent".into());
        };
        if call.target.index() != id
            || m.staging_words != 0
            || m.start != 0
            || m.end != body_bytes.len()
        {
            return Err("own nested actual selected body geometry differs".into());
        }
        check_selected_companion_wrapper(
            wrapper_bytes,
            &SelectedCompanionWrapper {
                address: wrapper_address,
                target: body_address,
                params: f
                    .params
                    .iter()
                    .map(|&id| word(&f.locals[id].ty))
                    .collect::<Result<Vec<_>, _>>()?,
                call_offset: call.opcode_offset,
                invalid_offset: e.invalid_offset(),
            },
        )?;
        check_selected_companion_body(
            body_bytes,
            &SelectedCompanionBody {
                address: body_address,
                locals: f.locals.len(),
                scratch: m.scratch_words,
                staging: 0,
                params: f.params.clone(),
                source,
                calls: vec![],
            },
        )?;
    }
    Ok(())
}

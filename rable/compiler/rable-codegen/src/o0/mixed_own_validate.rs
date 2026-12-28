//! Model-only acceptance of the first own-resource to own-ordinary mixed
//! image. Caller-side retained own O0 object/ELF binding is a prerequisite
//! performed by the private linker gate. This module never links, writes,
//! executes, or falls back to another backend.
use super::{mixed_companion_reloc::Candidate, wide_validate::guard_function};
use crate::canonical_mixed_native::{MIXED_SOURCE, NESTED_SOURCE, SYMBOL};
use crate::closed_resource_fixture::{
    bind_mixed_direct_call, bind_ordinary_functions, compare_canonical_mixed_history,
    compare_canonical_nested_history, compiled_catalog, fixed_pure_site, ordinary_role,
    scalar_argument, scalar_role,
};
use cranelift_object::object::{
    Object, ObjectSection, ObjectSymbol, SectionKind, SymbolKind, read::elf::ElfFile64,
};
use rable_logic::canonical_resource::VerifiedCanonicalResource;
use rable_mir::{Statement, Ty, canonical_program::CallKind, resource_execution::lower_canonical};
use rable_semantics::{
    CanonicalMixedResourcePlan, CanonicalMixedResourceRun, CanonicalNestedResourcePlan,
    CanonicalNestedResourceRun, O0WordKind, ResourceFixtureAllocation, ResourceFixtureRole,
    SelectedCompanionBody, SelectedCompanionCall, SelectedCompanionWrapper,
    check_selected_companion_body, check_selected_companion_wrapper,
    model_closed_canonical_nested_resource_elf_checked,
    model_closed_canonical_resource_elf_checked, resource_reference::ReserveResponse,
};
use std::collections::{BTreeMap, BTreeSet};
const FUEL: u64 = 5_000_000;
fn word(t: &Ty) -> Result<O0WordKind, String> {
    Ok(match t {
        Ty::U8 => O0WordKind::U8,
        Ty::U64 => O0WordKind::U64,
        Ty::Bool => O0WordKind::Bool,
        _ => return Err("mixed selected boundary type".into()),
    })
}
struct Body<'a> {
    address: u64,
    bytes: &'a [u8],
}
fn linked_bodies<'a>(
    image: &'a [u8],
    names: &BTreeSet<String>,
) -> Result<BTreeMap<String, Body<'a>>, String> {
    let f = ElfFile64::<cranelift_object::object::Endianness>::parse(image)
        .map_err(|why| why.to_string())?;
    let mut out = BTreeMap::new();
    for name in names {
        let mut symbols = f.symbols().filter(|s| s.name() == Ok(name.as_str()));
        let s = symbols.next().ok_or("linked own companion symbol absent")?;
        if symbols.next().is_some()
            || !s.is_definition()
            || s.kind() != SymbolKind::Text
            || s.size() == 0
            || s.is_global() != (name == SYMBOL)
        {
            return Err("linked own companion symbol identity".into());
        }
        let section = f
            .section_by_index(
                s.section_index()
                    .ok_or("linked own companion section absent")?,
            )
            .map_err(|why| why.to_string())?;
        if section.kind() != SectionKind::Text {
            return Err("linked own companion body outside text".into());
        }
        let bytes = section
            .data_range(s.address(), s.size())
            .map_err(|why| why.to_string())?
            .ok_or("linked own companion body absent")?;
        out.insert(
            name.clone(),
            Body {
                address: s.address(),
                bytes,
            },
        );
    }
    Ok(out)
}
fn audit_companion(
    proof: &VerifiedCanonicalResource<'_, '_>,
    companion: &Candidate<'_, '_>,
    bytes: &[u8],
) -> Result<(), String> {
    let emission = companion.emission();
    if !std::ptr::eq(emission.verified(), proof.pure())
        || !std::ptr::eq(emission.graph(), proof.graph())
        || !proof.graph().calls().contains(&emission.site())
        || emission.site().kind != CallKind::ResourceToPure
    {
        return Err("own mixed original companion identity differs".into());
    }
    companion.check(proof.pure(), emission.site())?;
    // Existing exact object/link binder authenticates every non-relocation
    // byte and each actual E8 target. Independent decoder then reads these
    // same text slices, not the unlinked emission or fabricated ELF.
    bind_ordinary_functions(
        companion.object(),
        bytes,
        companion.expected(),
        &[SYMBOL.to_owned()].into(),
    )?;
    let bodies = linked_bodies(bytes, &companion.expected().keys().cloned().collect())?;
    let ordinary = proof.pure().ordinary_proof();
    let selected = ordinary
        .program()
        .functions
        .get(emission.selected())
        .ok_or("original selected ordinary absent")?;
    let selected_name = format!("rable_fn_{}", emission.selected());
    let wrapper = &bodies[SYMBOL];
    let [call] = emission.wrapper().call_sites() else {
        return Err("own mixed selected wrapper call absent".into());
    };
    check_selected_companion_wrapper(
        wrapper.bytes,
        &SelectedCompanionWrapper {
            address: wrapper.address,
            target: bodies[&selected_name].address,
            params: selected
                .params
                .iter()
                .map(|&id| word(&selected.locals[id].ty))
                .collect::<Result<Vec<_>, _>>()?,
            call_offset: call.opcode_offset,
            invalid_offset: emission.invalid_offset(),
        },
    )?;
    for (&id, m) in emission.metadata() {
        let f = ordinary
            .program()
            .functions
            .get(id)
            .ok_or("own mixed original body absent")?;
        let body = &bodies[&format!("rable_fn_{id}")];
        let source = guard_function(ordinary, f, m)?;
        let canonical = *emission
            .canonical_ids()
            .get(&id)
            .ok_or("own mixed original canonical ID absent")?;
        if proof.graph().pure_function_index(canonical) != Some(id) {
            return Err("own mixed original canonical ID differs".into());
        }
        let mut calls = vec![];
        let mut expected = BTreeMap::new();
        let mut staging = 0;
        for (block, b) in f.blocks.iter().enumerate() {
            for (statement, s) in b.statements.iter().enumerate() {
                if let Statement::Call {
                    function,
                    dest,
                    args,
                } = s
                {
                    let callee = ordinary
                        .program()
                        .functions
                        .iter()
                        .position(|g| g.name == *function)
                        .ok_or("own mixed ordinary target absent")?;
                    let g = &ordinary.program().functions[callee];
                    if args.len() != g.params.len()
                        || args.len() > 6
                        || f.locals.get(*dest).is_none_or(|l| l.ty != g.ret)
                        || args
                            .iter()
                            .zip(&g.params)
                            .any(|(a, &i)| g.locals.get(i).is_none_or(|l| l.ty != a.ty))
                    {
                        return Err("own mixed typed original call differs".into());
                    }
                    staging = staging.max(args.len());
                    if !ordinary.block_unreachable(&f.name, block) {
                        expected.insert((block, statement), (*dest, callee, args.len()));
                    }
                }
            }
        }
        for c in emission.calls().iter().filter(|c| c.caller == id) {
            let (destination, callee, arity) = expected
                .remove(&(c.source.block, c.source.operation))
                .ok_or("own mixed emitted call not original live site")?;
            if c.callee != callee
                || c.source.caller != canonical
                || emission.canonical_ids().get(&callee) != Some(&c.source.callee)
                || c.return_offset != c.opcode_offset + 5
            {
                return Err("own mixed exact original helper call identity differs".into());
            }
            let target = bodies
                .get(&format!("rable_fn_{callee}"))
                .ok_or("own mixed linked selected callee absent")?
                .address;
            calls.push(SelectedCompanionCall {
                block: c.source.block,
                offset: c.opcode_offset,
                target,
                destination,
                arity,
            });
        }
        if !expected.is_empty() || staging != m.staging_words || body.bytes.len() != m.end {
            return Err("own mixed missing original calls/body extent".into());
        }
        check_selected_companion_body(
            body.bytes,
            &SelectedCompanionBody {
                address: body.address,
                locals: f.locals.len(),
                scratch: m.scratch_words,
                staging,
                params: f.params.clone(),
                source,
                calls,
            },
        )?;
    }
    Ok(())
}
fn bind_source(
    proof: &VerifiedCanonicalResource<'_, '_>,
    companion: &Candidate<'_, '_>,
    mixed: &CanonicalMixedResourcePlan,
) -> Result<(), String> {
    if proof.graph().source() != MIXED_SOURCE
        || !std::ptr::eq(proof.graph(), proof.pure().graph())
        || proof.histories().len() != 3
        || proof.complete_histories() != 2
        || proof.shorter_histories() != 1
    {
        return Err("own mixed exact first canonical proof differs".into());
    }
    let plan = lower_canonical(proof.graph())
        .map_err(|why| format!("own mixed original role plan: {why:?}"))?;
    if !std::ptr::eq(plan.source(), proof.graph()) || plan.frames().count() != 1 {
        return Err("own mixed original frame closure differs".into());
    }
    let frame = plan
        .frame(plan.entry())
        .ok_or("own mixed original frame absent")?;
    let source = fixed_pure_site(frame)?;
    let (entry, helpers) = compiled_catalog(proof, source)?;
    let ordinary = &proof.graph().pure_program().functions[usize::from(entry)];
    if companion.emission().site() != source.site
        || companion.emission().selected() != usize::from(entry)
        || mixed.entry_mir != entry
        || mixed.helpers != helpers
        || usize::from(mixed.frame.function) != plan.entry()
        || usize::from(mixed.pure.callee_global) != source.site.callee
        || usize::from(mixed.pure.block) != source.site.block
        || usize::from(mixed.pure.instruction) != source.site.operation
        || usize::from(mixed.pure.dest) != source.dest.index()
        || mixed.pure.arguments
            != source
                .args
                .iter()
                .map(|&a| scalar_argument(a))
                .collect::<Result<Vec<_>, _>>()?
        || mixed.pure.params
            != ordinary
                .params
                .iter()
                .map(|&id| ordinary_role(&ordinary.locals[id].ty))
                .collect::<Result<Vec<_>, _>>()?
        || mixed.pure.result != ordinary_role(&ordinary.ret)?
        || mixed.pure.result != ResourceFixtureRole::U64
        || mixed.pure.result != scalar_role(rable_mir::resource_program::ScalarType::U64)
    {
        return Err("own mixed exact original scalar call sidecar differs".into());
    }
    Ok(())
}
fn choices(responses: &[ReserveResponse]) -> Vec<ResourceFixtureAllocation> {
    responses
        .iter()
        .map(|r| match r {
            ReserveResponse::Available => ResourceFixtureAllocation::Available,
            ReserveResponse::Denied => ResourceFixtureAllocation::Denied,
        })
        .collect()
}
/// Invoked only after the actual retained own-resource caller object and
/// linked bytes have passed its source-bound binder. Returns actual raw
/// independent decoder histories, not source-synthesized observations.
/// This is NOT a native or public admission token.
pub(crate) fn compare_all_fixed_histories(
    proof: &VerifiedCanonicalResource<'_, '_>,
    companion: &Candidate<'_, '_>,
    bytes: &[u8],
    mixed: &CanonicalMixedResourcePlan,
) -> Result<Vec<CanonicalMixedResourceRun>, String> {
    bind_source(proof, companion, mixed)?;
    audit_companion(proof, companion, bytes)?;
    bind_mixed_direct_call(bytes, "rable_main", mixed.pure.offset, SYMBOL)?;
    let mut out = vec![];
    for history in proof.histories() {
        let actual = model_closed_canonical_resource_elf_checked(
            bytes,
            FUEL,
            mixed,
            &choices(history.responses()),
        )?;
        compare_canonical_mixed_history(proof, mixed, history, &actual)?;
        out.push(actual);
    }
    bind_source(proof, companion, mixed)?;
    audit_companion(proof, companion, bytes)?;
    if out.len() != 3 {
        return Err("own mixed history comparison incomplete".into());
    }
    Ok(out)
}

/// Future nested gate seam: caller must bind every own wrapper and resource
/// object exactly before replay; this does not authorize or construct them.
pub(crate) fn compare_nested_histories_after_exact_own_binding(
    proof: &VerifiedCanonicalResource<'_, '_>,
    bytes: &[u8],
    plan: &CanonicalNestedResourcePlan,
) -> Result<Vec<CanonicalNestedResourceRun>, String> {
    if proof.graph().source() != NESTED_SOURCE
        || !std::ptr::eq(proof.graph(), proof.pure().graph())
        || proof.histories().len() != 7
        || proof.complete_histories() != 4
        || proof.shorter_histories() != 3
    {
        return Err("own nested exact canonical proof differs".into());
    }
    let mut result = vec![];
    for h in proof.histories() {
        let actual = model_closed_canonical_nested_resource_elf_checked(
            bytes,
            FUEL,
            plan,
            &choices(h.responses()),
        )?;
        compare_canonical_nested_history(proof, plan, h, &actual)?;
        result.push(actual);
    }
    Ok(result)
}

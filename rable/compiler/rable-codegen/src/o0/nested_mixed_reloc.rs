//! Data-only exact source-owned relocation catalog for the first nested
//! canonical mixed fixture. Pending ET_REL objects are not admitted machine
//! artifacts: actual resource and ordinary emissions, exact linked-image
//! binding, and the unchanged complete seven-history observer remain required.
//! No linker, executable, public route, or fallback resides in this module.
use super::asm::FrameLayout;
use super::nested_mixed_lower::{NestedMixedPlan, PrimitiveSite, ResourceSite, plan_nested};
use super::reloc_object::{
    CallSite as ObjectCall, Definition, Flavor, Import, NESTED_WRAPPER_INVERT,
    NESTED_WRAPPER_SCORE, RelocObject, RelocText, RuntimeImport, Signature, Word,
    nested_companion_import,
};
use rable_logic::{ClosedResourcePrimitive as P, canonical_resource::VerifiedCanonicalResource};
use rable_mir::{
    Ty,
    resource_execution::{self as ex, CanonicalFramePlan, PureCallPlan},
    resource_program as rp,
};
use std::collections::{BTreeMap, BTreeSet};

fn scalar(ty: rp::ScalarType) -> Word {
    match ty {
        rp::ScalarType::U8 => Word::U8,
        rp::ScalarType::U64 => Word::U64,
        rp::ScalarType::Bool => Word::Bool,
    }
}
fn ordinary(ty: &Ty) -> Result<Word, String> {
    match ty {
        Ty::U64 => Ok(Word::U64),
        Ty::Bool => Ok(Word::Bool),
        _ => Err("own nested unsupported exact pure word".into()),
    }
}
fn runtime(p: P) -> RuntimeImport {
    match p {
        P::NewEmpty => RuntimeImport::New,
        P::Capacity => RuntimeImport::Cap,
        P::Grow => RuntimeImport::Grow,
        P::Push => RuntimeImport::Push,
        P::Read => RuntimeImport::Read,
        P::Len => RuntimeImport::Len,
        P::Release => RuntimeImport::Release,
    }
}
fn signature(frame: &CanonicalFramePlan) -> Result<Signature, String> {
    let params = frame
        .params
        .iter()
        .map(|p| match p {
            ex::Parameter::Take(_) => Ok(Word::TakeOwner),
            ex::Parameter::Share(_) => Ok(Word::SharedLoan),
            _ => Err("own nested unsupported exact source formal".to_owned()),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let result = match frame.result {
        rp::ResultMode::Scalar(ty) => scalar(ty),
        rp::ResultMode::Owner => Word::OwnedResult,
        _ => return Err("own nested unsupported source result".into()),
    };
    Ok(Signature { params, result })
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct SiteKey {
    pub(super) caller: usize,
    pub(super) block: usize,
    pub(super) operation: usize,
    pub(super) target: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum SiteRole {
    Primitive(PrimitiveSite),
    Resource(ResourceSite),
    Pure(PureCallPlan),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Site {
    pub(super) signature: Signature,
    pub(super) role: SiteRole,
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct Frame {
    source: CanonicalFramePlan,
    layout: FrameLayout,
    order: Vec<usize>,
    role_offset: u32,
    signature: Signature,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Root {
    pub(super) global: usize,
    pub(super) mir: usize,
    pub(super) wrapper: usize,
    pub(super) signature: Signature,
    pub(super) symbol: String,
}
#[derive(Debug, Eq, PartialEq)]
struct Projection {
    frames: Vec<Frame>,
    sites: BTreeMap<SiteKey, Site>,
    imports: Vec<Import>,
    roots: Vec<Root>,
}
fn project(plan: &NestedMixedPlan<'_, '_, '_>) -> Result<Projection, String> {
    let graph = plan.proof().graph();
    let mut frames = Vec::new();
    let mut sites = BTreeMap::new();
    let mut imports = BTreeMap::new();
    if graph.source() != crate::canonical_mixed_native::NESTED_SOURCE
        || plan.entry() != 4
        || plan.frames().len() != 3
        || !std::ptr::eq(graph, plan.proof().pure().graph())
    {
        return Err("own nested exact canonical source identity differs".into());
    }
    for id in [4, 1, 3] {
        let f = plan
            .frame(id)
            .ok_or("own nested exact resource frame absent")?;
        let source = f.frame();
        if source.function != id
            || !std::ptr::eq(
                f.source(),
                graph
                    .resource_function(id)
                    .ok_or("own nested original resource body absent")?,
            )
        {
            return Err("own nested source declaration mismatch".into());
        }
        frames.push(Frame {
            source: source.clone(),
            layout: f.layout(),
            order: f.order().to_vec(),
            role_offset: f.role_offset()?,
            signature: signature(source)?,
        });
        for p in f.primitive_sites() {
            let r = runtime(p.primitive);
            let sig = r.signature();
            if p.function != id
                || !f.order().contains(&p.block)
                || sites
                    .insert(
                        SiteKey {
                            caller: id,
                            block: p.block,
                            operation: p.operation,
                            target: r.graph_id(),
                        },
                        Site {
                            signature: sig.clone(),
                            role: SiteRole::Primitive(*p),
                        },
                    )
                    .is_some()
                || imports
                    .insert(r.graph_id(), sig.clone())
                    .is_some_and(|prior| prior != sig)
            {
                return Err("own nested duplicate/dead primitive relocation role".into());
            }
        }
    }
    let mut roots = BTreeMap::new();
    for p in plan.pure_sites() {
        let id = p.site.callee;
        let f = plan
            .frame(p.site.caller)
            .ok_or("own nested original pure caller absent")?;
        let target = nested_companion_import(id)?;
        let mir = graph
            .pure_function_index(id)
            .ok_or("own nested original pure MIR root absent")?;
        let body = graph
            .pure_program()
            .functions
            .get(mir)
            .ok_or("own nested selected ordinary body absent")?;
        let sig = Signature {
            params: p.params.iter().copied().map(scalar).collect(),
            result: scalar(p.result),
        };
        let body_sig = Signature {
            params: body
                .params
                .iter()
                .map(|&i| ordinary(&body.locals[i].ty))
                .collect::<Result<Vec<_>, _>>()?,
            result: ordinary(&body.ret)?,
        };
        let (wrapper, expected_mir) = match id {
            0 => (NESTED_WRAPPER_SCORE, 0),
            2 => (NESTED_WRAPPER_INVERT, 1),
            _ => return Err("own nested unexpected pure root".into()),
        };
        let pure_graph = crate::graph_for_entry(graph.pure_program(), body, true)?;
        if !f.order().contains(&p.site.block)
            || !graph.calls().contains(&p.site)
            || sig != body_sig
            || mir != expected_mir
            || pure_graph.reachable.len() != 1
            || !pure_graph.reachable.contains(&mir)
            || !pure_graph.edges[mir].is_empty()
        {
            return Err("own nested exact selected ordinary source closure differs".into());
        }
        let root = Root {
            global: id,
            mir,
            wrapper,
            signature: sig.clone(),
            symbol: crate::canonical_mixed_native::nested_wrapper(id)?,
        };
        if roots
            .insert(id, root.clone())
            .is_some_and(|prior| prior != root)
            || imports
                .insert(target, sig.clone())
                .is_some_and(|prior| prior != sig)
            || sites
                .insert(
                    SiteKey {
                        caller: p.site.caller,
                        block: p.site.block,
                        operation: p.site.operation,
                        target,
                    },
                    Site {
                        signature: sig,
                        role: SiteRole::Pure(p.clone()),
                    },
                )
                .is_some()
        {
            return Err("own nested duplicate/inconsistent exact ordinary call role".into());
        }
    }
    for r in plan.resource_sites() {
        let f = plan
            .frame(r.site.caller)
            .ok_or("own nested original resource caller absent")?;
        let target = plan
            .frame(r.site.callee)
            .ok_or("own nested original resource callee absent")?;
        if !f.order().contains(&r.site.block)
            || !graph.calls().contains(&r.site)
            || r.call.callee != r.site.callee
            || sites
                .insert(
                    SiteKey {
                        caller: r.site.caller,
                        block: r.site.block,
                        operation: r.site.operation,
                        target: r.site.callee,
                    },
                    Site {
                        signature: signature(target.frame())?,
                        role: SiteRole::Resource(r.clone()),
                    },
                )
                .is_some()
        {
            return Err("own nested duplicate/dead actual resource call role".into());
        }
    }
    if roots.keys().copied().collect::<Vec<_>>() != [0, 2]
        || sites
            .values()
            .filter(|s| matches!(s.role, SiteRole::Pure(_)))
            .count()
            != 3
        || sites
            .values()
            .filter(|s| matches!(s.role, SiteRole::Resource(_)))
            .count()
            != 2
    {
        return Err("own nested cross-domain call closure incomplete".into());
    }
    Ok(Projection {
        frames,
        sites,
        imports: imports
            .into_iter()
            .map(|(id, signature)| Import { id, signature })
            .collect(),
        roots: roots.into_values().collect(),
    })
}
/// A source-bound inventory, not a native artifact. Definitions and source
/// sites must later be matched to actual own emissions and observed machine
/// instructions; raw text accepted here never authorizes linking/execution.
#[derive(Debug)]
pub(super) struct Catalog<'r, 'p, 'g> {
    proof: &'r VerifiedCanonicalResource<'p, 'g>,
    view: Projection,
}
impl<'r, 'p, 'g> Catalog<'r, 'p, 'g> {
    pub(super) fn prepare(proof: &'r VerifiedCanonicalResource<'p, 'g>) -> Result<Self, String> {
        let view = project(&plan_nested(proof)?)?;
        Ok(Self { proof, view })
    }
    pub(super) fn check(&self, proof: &VerifiedCanonicalResource<'_, '_>) -> Result<(), String> {
        if !std::ptr::eq(self.proof, proof) || project(&plan_nested(self.proof)?)? != self.view {
            return Err("own nested retained exact proof/source catalog differs".into());
        }
        Ok(())
    }
    pub(super) fn sites(&self) -> &BTreeMap<SiteKey, Site> {
        &self.view.sites
    }
    pub(super) fn roots(&self) -> &[Root] {
        &self.view.roots
    }
    pub(super) fn resource_ids(&self) -> Vec<usize> {
        self.view.frames.iter().map(|f| f.source.function).collect()
    }
    pub(super) fn resource_signature(&self, id: usize) -> Option<&Signature> {
        self.view
            .frames
            .iter()
            .find(|f| f.source.function == id)
            .map(|f| &f.signature)
    }
    fn import_names(&self) -> BTreeSet<&str> {
        self.view
            .imports
            .iter()
            .filter_map(|i| {
                RuntimeImport::ALL
                    .into_iter()
                    .find(|r| r.graph_id() == i.id)
                    .map(RuntimeImport::name)
                    .or_else(|| {
                        self.view
                            .roots
                            .iter()
                            .find(|r| nested_companion_import(r.global) == Ok(i.id))
                            .map(|r| r.symbol.as_str())
                    })
            })
            .collect()
    }
    fn validate_sites(&self, calls: &[ObjectCall]) -> Result<(), String> {
        let mut actual = BTreeSet::new();
        for c in calls {
            let key = SiteKey {
                caller: c.caller,
                block: c.block,
                operation: c.statement,
                target: c.callee,
            };
            if !actual.insert(key)
                || self
                    .view
                    .sites
                    .get(&key)
                    .is_none_or(|s| s.signature != c.signature)
            {
                return Err("own nested relocation not an exact live source role".into());
            }
        }
        if actual != self.view.sites.keys().copied().collect() {
            return Err("own nested missing live source relocation".into());
        }
        Ok(())
    }
    pub(super) fn pending_resource_object(
        &self,
        text: &[u8],
        defs: &[Definition],
        calls: &[ObjectCall],
    ) -> Result<RelocObject, String> {
        self.check(self.proof)?;
        self.validate_sites(calls)?;
        if defs.len() != self.view.frames.len()
            || defs.iter().zip(&self.view.frames).any(|(d, f)| {
                d.id != f.source.function || d.signature != f.signature || d.export != (d.id == 4)
            })
        {
            return Err("own nested actual resource definition catalog differs".into());
        }
        let object = RelocObject::new(RelocText {
            text,
            definitions: defs,
            imports: &self.view.imports,
            calls,
            flavor: Flavor::NestedMixedGraph,
        })?;
        crate::buffer_link::validate_object(
            object.bytes(),
            &self.import_names(),
            &["rable_main"].into(),
        )?;
        Ok(object)
    }
    pub(super) fn pending_companion_object(
        &self,
        text: &[u8],
        defs: &[Definition],
        calls: &[ObjectCall],
    ) -> Result<RelocObject, String> {
        self.check(self.proof)?;
        let expected = self
            .view
            .roots
            .iter()
            .flat_map(|r| {
                [
                    (r.wrapper, true, &r.signature),
                    (r.mir, false, &r.signature),
                ]
            })
            .collect::<Vec<_>>();
        if defs.len() != expected.len()
            || defs.iter().zip(expected).any(|(d, (id, export, sig))| {
                d.id != id || d.export != export || &d.signature != sig
            })
            || calls.len() != self.view.roots.len()
        {
            return Err("own nested selected ordinary definitions differ".into());
        }
        for r in &self.view.roots {
            if calls
                .iter()
                .filter(|c| {
                    c.caller == r.wrapper
                        && c.callee == r.mir
                        && c.block == 0
                        && c.statement == 0
                        && c.signature == r.signature
                })
                .count()
                != 1
            {
                return Err("own nested exact selected wrapper relocation differs".into());
            }
        }
        let obj = RelocObject::new(RelocText {
            text,
            definitions: defs,
            imports: &[],
            calls,
            flavor: Flavor::NestedCheckedScalar,
        })?;
        crate::freestanding::validate_scalar_companions(
            obj.bytes(),
            &self
                .view
                .roots
                .iter()
                .map(|r| r.symbol.clone())
                .collect::<Vec<_>>(),
        )?;
        Ok(obj)
    }
    pub(super) fn ordinary_expected(&self) -> BTreeMap<String, Vec<String>> {
        self.view
            .roots
            .iter()
            .flat_map(|r| {
                let old = format!("rable_fn_{}", r.mir);
                [(r.symbol.clone(), vec![old.clone()]), (old, vec![])]
            })
            .collect()
    }
}

#[test]
fn exact_nested_catalog_and_pending_serialization_without_link_or_machine_admission() {
    let graph =
        rable_mir::canonical_program::lower_source(crate::canonical_mixed_native::NESTED_SOURCE)
            .unwrap();
    let pure = rable_logic::canonical_pure::verify_canonical_pure(&graph).unwrap();
    let proof = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    let c = Catalog::prepare(&proof).unwrap();
    assert_eq!(c.resource_ids(), [4, 1, 3]);
    assert_eq!(
        c.roots()
            .iter()
            .map(|r| (r.global, r.mir, r.wrapper, r.symbol.as_str()))
            .collect::<Vec<_>>(),
        [
            (0, 0, 62, "rable_entry_scalar_0"),
            (2, 1, 63, "rable_entry_scalar_2")
        ]
    );
    assert_eq!(
        c.ordinary_expected(),
        [
            ("rable_entry_scalar_0".into(), vec!["rable_fn_0".into()]),
            ("rable_fn_0".into(), vec![]),
            ("rable_entry_scalar_2".into(), vec!["rable_fn_1".into()]),
            ("rable_fn_1".into(), vec![])
        ]
        .into()
    );
    // Deliberately non-executable placeholders for format-only testing. No
    // actual own code emission or linkage is claimed by this synthetic test.
    let mut text = Vec::new();
    let mut defs = Vec::new();
    let mut calls = Vec::new();
    for id in c.resource_ids() {
        let start = text.len();
        for (key, site) in c.sites().iter().filter(|(k, _)| k.caller == id) {
            let at = text.len();
            text.extend([0xe8, 0, 0, 0, 0]);
            calls.push(ObjectCall {
                caller: id,
                block: key.block,
                statement: key.operation,
                callee: key.target,
                opcode_offset: at,
                next_offset: at + 5,
                signature: site.signature.clone(),
            });
        }
        text.push(0xcc);
        defs.push(Definition {
            id,
            start,
            end: text.len(),
            signature: c.resource_signature(id).unwrap().clone(),
            export: id == 4,
        });
    }
    let object = c.pending_resource_object(&text, &defs, &calls).unwrap();
    assert_eq!(
        object.bytes(),
        c.pending_resource_object(&text, &defs, &calls)
            .unwrap()
            .bytes()
    );
    let mut replaced = calls.clone();
    replaced[0].block = 255;
    assert!(c.pending_resource_object(&text, &defs, &replaced).is_err());
    let mut missing = calls.clone();
    missing.pop();
    assert!(c.pending_resource_object(&text, &defs, &missing).is_err());
    let mut changed = defs.clone();
    changed[1].signature.params[0] = Word::SharedLoan;
    assert!(c.pending_resource_object(&text, &changed, &calls).is_err());
    let mut text = Vec::new();
    let mut defs = Vec::new();
    let mut calls = Vec::new();
    for r in c.roots() {
        let start = text.len();
        text.extend([0xe8, 0, 0, 0, 0, 0xcc]);
        defs.push(Definition {
            id: r.wrapper,
            start,
            end: text.len(),
            signature: r.signature.clone(),
            export: true,
        });
        calls.push(ObjectCall {
            caller: r.wrapper,
            block: 0,
            statement: 0,
            callee: r.mir,
            opcode_offset: start,
            next_offset: start + 5,
            signature: r.signature.clone(),
        });
        let start = text.len();
        text.push(0xcc);
        defs.push(Definition {
            id: r.mir,
            start,
            end: text.len(),
            signature: r.signature.clone(),
            export: false,
        });
    }
    let object = c.pending_companion_object(&text, &defs, &calls).unwrap();
    assert_eq!(
        object.bytes(),
        c.pending_companion_object(&text, &defs, &calls)
            .unwrap()
            .bytes()
    );
    let mut replaced = calls.clone();
    replaced[1].callee = 0;
    assert!(c.pending_companion_object(&text, &defs, &replaced).is_err());
    let mut replaced = defs.clone();
    replaced[2].id = 62;
    assert!(
        c.pending_companion_object(&text, &replaced, &calls)
            .is_err()
    );
    let duplicate = rable_logic::canonical_resource::verify_canonical_resource(&pure).unwrap();
    assert!(c.check(&duplicate).is_err());
}

//! Exact original selected report Copy closure, serialized only after the
//! independent full-source/raw-machine chronology gate on the retained bytes.
//! This is private model data; it does not authorize generated host execution.
use super::{
    copy_call_abi::{ReturnKind, WirePosition},
    line_callback_plan::Source,
    object::SCALAR_WRAPPER_ID,
    reloc_object::word,
    reloc_object::{CallSite, Definition, Flavor, RelocObject, RelocText, Signature, Word},
    selected_copy_callback::Candidate,
};
use rable_logic::LineReportStatusProof;
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private checked report Copy companion: {s}")
}
fn name(id: usize) -> String {
    if id == SCALAR_WRAPPER_ID {
        "rable_entry_scalar".into()
    } else {
        format!("rable_fn_{id}")
    }
}

#[derive(Debug, Eq, PartialEq)]
struct Projection {
    text: Vec<u8>,
    defs: Vec<Definition>,
    calls: Vec<CallSite>,
    expected: BTreeMap<String, Vec<String>>,
    selected: usize,
}
impl Projection {
    fn input(&self) -> RelocText<'_> {
        RelocText {
            text: &self.text,
            definitions: &self.defs,
            imports: &[],
            calls: &self.calls,
            flavor: Flavor::CheckedCopyClosure {
                wrapper_id: SCALAR_WRAPPER_ID,
                source_id: self.selected,
            },
        }
    }
}

fn project(proof: &LineReportStatusProof, raw: &Candidate<'_>) -> R<Projection> {
    let emission = raw.emission();
    let plan = &emission.plan;
    if !matches!(plan.selected.source, Source::Report(p) if std::ptr::eq(p, proof)) {
        return Err(err("retained original report proof differs"));
    }
    let selected = raw.selected();
    if selected != plan.abi.entry()
        || selected != plan.selected.selected
        || selected >= SCALAR_WRAPPER_ID
        || plan.abi.depth() == 0
        || plan.abi.depth() > 8
        || plan.abi.chain_bytes() > 32 * 1024
        || emission.frames.len() != plan.abi.frames().len()
        || raw.ranges().len() != emission.frames.len() + 1
    {
        return Err(err("exact original closure extent differs"));
    }
    let signature = |id: usize| -> R<Signature> {
        let id = if id == SCALAR_WRAPPER_ID {
            selected
        } else {
            id
        };
        let frame = plan
            .abi
            .frame(id)
            .ok_or_else(|| err("original nominal frame absent"))?;
        let (mut params, result) = match frame.result_kind() {
            ReturnKind::Scalar(kind) => (vec![], word(*kind)),
            ReturnKind::Hidden(_) => (vec![Word::HiddenResultSlot], Word::HiddenResultSentinel),
        };
        // Aggregate identity stays in the sealed source frame and shapes.
        // Only wire lanes enter object metadata; no hidden pointer is a U64.
        for formal in frame.parameters() {
            if formal.first_wire != params.len() || formal.lanes.len() != formal.shape.lanes().len()
            {
                return Err(err("exact formal nominal lane/ordinal differs"));
            }
            for (lane, kind) in formal.lanes.iter().zip(formal.shape.lanes()) {
                if lane.ordinal != params.len()
                    || lane.position != WirePosition::Register(lane.ordinal)
                    || lane.ordinal >= 6
                    || lane.kind != *kind
                {
                    return Err(err("exact original register argument differs"));
                }
                params.push(word(*kind));
            }
        }
        Ok(Signature { params, result })
    };
    let mut order = emission.frames.iter().collect::<Vec<_>>();
    order.sort_by_key(|body| (body.id != selected, body.id));
    let mut text = vec![];
    let mut defs = vec![];
    let mut calls = vec![];
    let mut expected = BTreeMap::new();
    let mut used_source = BTreeSet::new();
    let mut used_raw = BTreeSet::new();
    for f in std::iter::once(raw.wrapper()).chain(order.iter().map(|b| &b.function)) {
        let id = f.identity().index();
        let start = text.len();
        let range = raw
            .ranges()
            .iter()
            .find(|r| r.function.index() == id)
            .ok_or_else(|| err("retained raw range absent"))?;
        if range.end - range.start != f.bytes().len()
            || range.frame_bytes != f.frame().frame_bytes()
        {
            return Err(err("retained raw range/geometry differs"));
        }
        let mut resolved = f.bytes().to_vec();
        let mut targets = vec![];
        for c in f.call_sites() {
            let callee = c.target.index();
            let (block, statement) = if id == SCALAR_WRAPPER_ID {
                if callee != selected || f.call_sites().len() != 1 {
                    return Err(err("exact wrapper selection differs"));
                }
                (0, 0)
            } else {
                let body = order
                    .iter()
                    .find(|b| b.id == id)
                    .ok_or_else(|| err("exact original body absent"))?;
                let mut captures = body.calls.iter().filter(|s| s.opcode == c.opcode_offset);
                let capture = captures
                    .next()
                    .ok_or_else(|| err("exact source call capture absent"))?;
                let site = plan
                    .abi
                    .sites()
                    .get(capture.ordinal)
                    .ok_or_else(|| err("exact source call ordinal absent"))?;
                if captures.next().is_some()
                    || capture.callee != callee
                    || capture.continuation != c.return_offset
                    || site.caller != id
                    || site.callee != callee
                    || !plan.abi.live(site)
                    || !used_source.insert(capture.ordinal)
                    || site.wire_words != signature(callee)?.params.len()
                {
                    return Err(err("emitted call differs from exact original source/ABI"));
                }
                (site.block, site.statement)
            };
            let target = raw
                .ranges()
                .iter()
                .find(|r| r.function.index() == callee)
                .ok_or_else(|| err("retained raw target absent"))?;
            let next = range.start + c.return_offset;
            let at = range.start + c.opcode_offset;
            let disp = i32::try_from(target.start as i64 - next as i64)
                .map_err(|_| err("retained raw direct call span"))?;
            if !used_raw.insert((id, c.opcode_offset))
                || !raw.calls().iter().any(|link| {
                    link.caller.index() == id
                        && link.target.index() == callee
                        && link.opcode_offset == at
                        && link.return_offset == next
                        && link.local_opcode_offset == c.opcode_offset
                        && link.local_return_offset == c.return_offset
                })
                || f.bytes().get(c.opcode_offset..c.return_offset) != Some(&[0xe8, 0, 0, 0, 0])
            {
                return Err(err("retained raw relocation identity differs"));
            }
            resolved[c.opcode_offset + 1..c.return_offset].copy_from_slice(&disp.to_le_bytes());
            calls.push(CallSite {
                caller: id,
                block,
                statement,
                callee,
                opcode_offset: start + c.opcode_offset,
                next_offset: start + c.return_offset,
                signature: signature(callee)?,
            });
            targets.push(name(callee));
        }
        if raw.bytes().get(range.start..range.end) != Some(resolved.as_slice()) {
            return Err(err(
                "serialized body differs from independently observed raw bytes",
            ));
        }
        if expected.insert(name(id), targets).is_some() {
            return Err(err("duplicate exact source object identity"));
        }
        text.extend(f.bytes());
        defs.push(Definition {
            id,
            start,
            end: text.len(),
            signature: signature(id)?,
            export: id == SCALAR_WRAPPER_ID,
        });
    }
    if used_source.len() != plan.abi.sites().iter().filter(|s| plan.abi.live(s)).count()
        || used_raw.len() != raw.calls().len()
    {
        return Err(err("incomplete exact source and raw relocation catalog"));
    }
    Ok(Projection {
        text,
        defs,
        calls,
        expected,
        selected,
    })
}

pub(super) struct Companion<'p> {
    proof: &'p LineReportStatusProof,
    raw: Candidate<'p>,
    projection: Projection,
    object: RelocObject,
}
impl<'p> Companion<'p> {
    pub(super) fn build(proof: &'p LineReportStatusProof) -> R<Self> {
        let raw = Candidate::build(Source::Report(proof))?;
        // Raw gate uses the existing independently interpreted original
        // source and actual x86 chronology, including hidden-result bytes,
        // nested calls, invalid raw words, and branch-specific source domains.
        // Any observed mismatch prevents even private object construction.
        let mut checked = 0;
        let mut returns = 0;
        let mut hidden_writes = 0;
        for kind in 0..=4 {
            for used in [0, 1, 7, 8, 15, 16, 17] {
                for selector in 0..=4 {
                    for inspect in [0, 1] {
                        let obs = raw.observe(&[
                            0x1122334455667788,
                            0x8877665544332211,
                            used,
                            kind,
                            selector,
                            inspect,
                        ])?;
                        if obs.hidden_writes != 0 {
                            if obs.hidden_writes != 4 {
                                return Err(err(
                                    "raw hidden result does not cover all four original lanes",
                                ));
                            }
                            returns += 1;
                            hidden_writes += obs.hidden_writes;
                        }
                        checked += 1;
                    }
                }
            }
        }
        for args in [
            [0, 0, 0, 256, 0, 1],
            [0, 0, 0, 0, 256, 0],
            [0, 0, 0, 0, 0, 2],
        ] {
            let obs = raw.observe(&args)?;
            if (obs.calls, obs.hidden_writes, obs.elf.exit_arg) != (0, 0, 0) {
                return Err(err("raw invalid word reached original closure"));
            }
            checked += 1;
        }
        if (checked, returns, hidden_writes) != (353, 76, 304) {
            return Err(err("incomplete raw machine gate"));
        }
        let projection = project(proof, &raw)?;
        let object = RelocObject::new(projection.input())?;
        crate::freestanding::validate_scalar(object.bytes())?;
        Ok(Self {
            proof,
            raw,
            projection,
            object,
        })
    }
    pub(super) fn selected(&self) -> usize {
        self.projection.selected
    }
    pub(super) fn object(&self) -> &[u8] {
        self.object.bytes()
    }
    pub(super) fn audit_linked_image(&self, proof: &LineReportStatusProof, image: &[u8]) -> R<()> {
        if !std::ptr::eq(self.proof, proof) || self.projection != project(proof, &self.raw)? {
            return Err(err("exact retained proof/raw/object binding differs"));
        }
        self.object.check_binding(self.projection.input())?;
        crate::ordinary_text_binding::bind_ordinary_functions(
            self.object(),
            image,
            &self.projection.expected,
            &["rable_entry_scalar".to_owned()].into(),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_hidden_result_role_cannot_enter_scalar_or_retyped_copy_object() {
        let p = rable_mir::pure_line_output::lower_project(vec![rable_mir::RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(include_str!(
                "../../../../examples/line-report/raw_echo.rb"
            ))
            .unwrap(),
        }])
        .unwrap();
        let proof = rable_logic::prove_line_report_status(
            rable_logic::verify_pure_line_output(&p).unwrap(),
        )
        .unwrap();
        let raw = Candidate::build(Source::Report(&proof)).unwrap();
        let mut projection = project(&proof, &raw).unwrap();
        let object = RelocObject::new(projection.input()).unwrap();
        let scalar = RelocText {
            flavor: Flavor::CheckedScalarClosure {
                wrapper_id: SCALAR_WRAPPER_ID,
                source_id: projection.selected,
            },
            ..projection.input()
        };
        assert!(RelocObject::new(scalar).is_err());
        let definition = projection
            .defs
            .iter_mut()
            .find(|d| d.signature.result == Word::HiddenResultSentinel)
            .unwrap();
        definition.signature.params[0] = Word::U64;
        let id = definition.id;
        let signature = definition.signature.clone();
        for call in &mut projection.calls {
            if call.callee == id {
                call.signature = signature.clone();
            }
        }
        assert!(RelocObject::new(projection.input()).is_err());
        assert!(object.check_binding(projection.input()).is_err());
    }
}

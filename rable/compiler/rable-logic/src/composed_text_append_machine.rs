//! Private relative machine-descriptor obligations for the closed composed
//! Text append model. This separate sealed metadata has no conversion to the
//! existing Text machine plan, no object emitter, no executable admission.
use crate::{
    ByteSequenceEvent, ComposedByteCompletion, ComposedByteEvent, ComposedByteInstruction,
    ComposedByteReport, ComposedByteStep, PreparedComposedTextGraph, SequenceByteError,
    TextMachineLayoutError as E, TextMachineSite, evaluate_composed_text_graph,
    typed_machine_layout::aligned_role_geometry,
};
use rable_mir::{
    Ty,
    owned_sequence::{LocalKind, OwnerFlavor},
};
use rable_semantics::resource_reference::ReserveResponse as R;
use std::collections::BTreeMap;

const CAP: u64 = 64;
const MAX_FRAME: u32 = 4096;
const MAX_GROWTH: usize = 3;
const MAX_EVENTS: usize = 4096;
type Result<T> = std::result::Result<T, E>;

/// Relative frame role and byte offset; no machine address/call capture.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextAppendRole {
    pub local: u16,
    pub offset: u32,
    pub width: u32,
}

/// Exact per-stored-site ABI obligation for `rable_buffer_append_from`.
/// Future emitter needs a checked language-bound guard before calling it:
/// dst_len + actual src_len must be <= max_initialized_bytes.
/// The call arguments must be the actual dst and src token, zero and source
/// initialized length, never a caller-selected pointer or literal extent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextAppendMachineSite {
    pub site: TextMachineSite,
    pub destination: TextAppendRole,
    pub source: TextAppendRole,
    pub success: TextAppendRole,
    pub byte_shape: u16,
    pub max_initialized_bytes: u64,
    pub max_frame_bytes: u32,
    pub success_reply: i64,
    pub allocation_denial_reply: i64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TextAppendMachineCoverage {
    pub full: usize,
    pub short_complete: usize,
    pub short_incomplete: usize,
}

/// No ability to recover a native-admissible PreparedComposedTextMachineLayout.
#[derive(Debug)]
pub struct PreparedComposedTextAppendSites<'a> {
    graph: &'a PreparedComposedTextGraph<'a>,
    sites: BTreeMap<TextMachineSite, TextAppendMachineSite>,
    coverage: TextAppendMachineCoverage,
}
impl PreparedComposedTextAppendSites<'_> {
    pub fn graph(&self) -> &PreparedComposedTextGraph<'_> {
        self.graph
    }
    pub fn sites(&self) -> impl Iterator<Item = &TextAppendMachineSite> {
        self.sites.values()
    }
    pub fn site(&self, site: TextMachineSite) -> Option<&TextAppendMachineSite> {
        self.sites.get(&site)
    }
    pub fn coverage(&self) -> TextAppendMachineCoverage {
        self.coverage
    }
}

fn narrow(n: usize) -> Result<u16> {
    u16::try_from(n).map_err(|_| E::Bounds)
}
fn site(step: &ComposedByteStep) -> Result<TextMachineSite> {
    Ok(TextMachineSite {
        function: narrow(step.site.function)?,
        block: narrow(step.site.site.block)?,
        op: step.site.site.op.map(narrow).transpose()?,
    })
}
fn schedules(k: usize) -> impl Iterator<Item = Vec<R>> {
    (0..(1usize << k)).map(move |mask| {
        (0..k)
            .map(|i| {
                if mask & (1 << i) == 0 {
                    R::Denied
                } else {
                    R::Available
                }
            })
            .collect()
    })
}

fn check_report(
    plan: &PreparedComposedTextAppendSites<'_>,
    report: &ComposedByteReport,
    schedule: &[R],
    mask: usize,
) -> Result<()> {
    let bad = || E::BadHistory(mask);
    let mut previous = Vec::new();
    let mut consumed = 0usize;
    for step in &report.steps {
        let response = match &step.event {
            ComposedByteEvent::Operation(ByteSequenceEvent::Reserve { response, .. }) => *response,
            ComposedByteEvent::TextAppend {
                dst,
                src,
                before,
                source,
                after,
                response,
                success,
            } => {
                let at = site(step)?;
                let meta = plan.site(at).ok_or_else(bad)?;
                if narrow(*dst)? != meta.destination.local
                    || narrow(*src)? != meta.source.local
                    || before.local != *dst
                    || source.local != *src
                    || before.identity == source.identity
                    || before.owner_type() != source.owner_type()
                    || before.flavor != OwnerFlavor::Utf8Text
                    || narrow(before.shape)? != meta.byte_shape
                    || after.owner_type() != before.owner_type()
                    || after.identity != before.identity
                    || after.local != before.local
                    || [before, source, after].iter().any(|o| {
                        o.initialized.len() as u64 > o.byte_capacity
                            || o.byte_capacity > CAP
                            || std::str::from_utf8(&o.initialized).is_err()
                    })
                {
                    return Err(bad());
                }
                let needed = before.initialized.len() as u64 + source.initialized.len() as u64;
                let growth = needed <= CAP && needed > before.byte_capacity;
                let expected_success =
                    needed <= CAP && (!growth || *response == Some(R::Available));
                if growth != response.is_some() || expected_success != *success {
                    return Err(bad());
                }
                if *success {
                    let mut bytes = before.initialized.clone();
                    bytes.extend_from_slice(&source.initialized);
                    if bytes != after.initialized
                        || after.byte_capacity != before.byte_capacity.max(needed)
                    {
                        return Err(bad());
                    }
                } else if before != after {
                    return Err(bad());
                }
                let dst_present = previous.iter().any(|o: &crate::ComposedByteOwner| {
                    o.function == step.site.function
                        && o.activation == step.site.activation
                        && o.owner == *before
                });
                let src_present = previous.iter().any(|o| {
                    o.function == step.site.function
                        && o.activation == step.site.activation
                        && o.owner == *source
                });
                if !dst_present || !src_present {
                    return Err(bad());
                }
                let mut expected = previous.clone();
                let target = expected
                    .iter_mut()
                    .find(|o| {
                        o.function == step.site.function
                            && o.activation == step.site.activation
                            && o.owner == *before
                    })
                    .ok_or_else(bad)?;
                target.owner = after.clone();
                if expected != step.live {
                    return Err(bad());
                }
                *response
            }
            _ => None,
        };
        if let Some(response) = response {
            if schedule.get(consumed) != Some(&response) {
                return Err(bad());
            }
            consumed += 1;
        }
        previous = step.live.clone();
    }
    if report.responses_consumed != consumed
        || report.unused_responses != schedule.len() - consumed
        || report.live != previous
    {
        return Err(bad());
    }
    Ok(())
}

/// Extract metadata for all stored append sites and validate full/short
/// mathematical histories. An empty catalog is not this profile. Existing
/// Text native layout still refuses even a dormant append instruction.
pub fn prepare_composed_text_append_sites<'a>(
    graph: &'a PreparedComposedTextGraph<'a>,
) -> Result<PreparedComposedTextAppendSites<'a>> {
    if graph.max_growth_responses() > MAX_GROWTH || graph.trace_bound() > MAX_EVENTS {
        return Err(E::Bounds);
    }
    let module = graph.verified_module().module();
    let mut sites = BTreeMap::new();
    let mut total_stack = 0u32;
    for (f, frame) in graph.frames().iter().enumerate() {
        let function = module.functions.get(f).ok_or(E::Bounds)?;
        let mut roles = Vec::new();
        let mut offset = 0u32;
        for (local, d) in function.locals.iter().enumerate() {
            let width = match d.kind {
                LocalKind::Owner(_) => 8,
                LocalKind::Value(shape) => {
                    u32::try_from(graph.layout(shape).ok_or(E::Bounds)?.stride())
                        .map_err(|_| E::Bounds)?
                }
                _ => return Err(E::BadFrame(narrow(f)?)),
            };
            roles.push(TextAppendRole {
                local: narrow(local)?,
                offset,
                width,
            });
            offset = aligned_role_geometry(offset, width).ok_or(E::Bounds)?.1;
        }
        if offset as usize != frame.frame_bytes {
            return Err(E::BadFrame(narrow(f)?));
        }
        let frame_bytes = offset
            .checked_add(8)
            .filter(|n| *n <= MAX_FRAME)
            .ok_or(E::Bounds)?;
        total_stack = total_stack
            .checked_add(frame_bytes)
            .filter(|n| *n <= MAX_FRAME)
            .ok_or(E::Bounds)?;
        for (b, block) in frame.blocks.iter().enumerate() {
            for (op, instruction) in block.instructions.iter().enumerate() {
                let ComposedByteInstruction::TextAppend { dst, src, success } = instruction else {
                    continue;
                };
                let at = TextMachineSite {
                    function: narrow(f)?,
                    block: narrow(b)?,
                    op: Some(narrow(op)?),
                };
                let bad = || E::BadSite(at);
                let get = |local| function.locals.get(local).ok_or_else(bad);
                let d = get(*dst)?;
                let s = get(*src)?;
                let out = get(*success)?;
                let owner = d.kind.owner_type().ok_or_else(bad)?;
                if !d.mutable
                    || *dst == *src
                    || *dst == *success
                    || *src == *success
                    || owner.flavor != OwnerFlavor::Utf8Text
                    || s.kind.owner_type() != Some(owner)
                    || module.shapes.get(owner.shape) != Some(&Ty::U8)
                    || !matches!(out.kind,LocalKind::Value(shape) if module.shapes.get(shape)==Some(&Ty::Bool))
                {
                    return Err(bad());
                }
                let descriptor = TextAppendMachineSite {
                    site: at,
                    destination: roles[*dst],
                    source: roles[*src],
                    success: roles[*success],
                    byte_shape: narrow(owner.shape)?,
                    max_initialized_bytes: CAP,
                    max_frame_bytes: frame_bytes,
                    success_reply: 0,
                    allocation_denial_reply: -7,
                };
                if descriptor.destination.width != 8
                    || descriptor.source.width != 8
                    || descriptor.success.width != 1
                    || sites.insert(at, descriptor).is_some()
                {
                    return Err(bad());
                }
            }
        }
    }
    if sites.is_empty() {
        return Err(E::Bounds);
    }
    let k = graph.max_growth_responses();
    let mut plan = PreparedComposedTextAppendSites {
        graph,
        sites,
        coverage: TextAppendMachineCoverage {
            full: 0,
            short_complete: 0,
            short_incomplete: 0,
        },
    };
    let mut full = Vec::new();
    for (mask, s) in schedules(k).enumerate() {
        let report = evaluate_composed_text_graph(graph, &s);
        check_report(&plan, &report, &s, mask)?;
        if !matches!(report.completion, ComposedByteCompletion::Returned(_)) {
            return Err(E::BadHistory(mask));
        }
        full.push((s, report));
    }
    plan.coverage.full = full.len();
    for n in 0..k {
        for (mask, s) in schedules(n).enumerate() {
            let report = evaluate_composed_text_graph(graph, &s);
            check_report(&plan, &report, &s, mask)?;
            match report.completion {
                ComposedByteCompletion::Returned(_) => {
                    if !full.iter().any(|(f, r)| {
                        f.starts_with(&s)
                            && r.steps == report.steps
                            && r.completion == report.completion
                    }) {
                        return Err(E::BadHistory(mask));
                    }
                    plan.coverage.short_complete += 1;
                }
                ComposedByteCompletion::Stopped {
                    site,
                    error: SequenceByteError::MissingResponse,
                } => {
                    if !full.iter().any(|(f, r)| {
                        f.starts_with(&s)
                            && r.steps.starts_with(&report.steps)
                            && r.steps.get(report.steps.len()).is_some_and(|next| {
                                next.site == site
                                    && matches!(
                                        next.event,
                                        ComposedByteEvent::Operation(ByteSequenceEvent::Reserve {
                                            response: Some(_),
                                            ..
                                        }) | ComposedByteEvent::TextAppend {
                                            response: Some(_),
                                            ..
                                        }
                                    )
                            })
                    }) {
                        return Err(E::BadHistory(mask));
                    }
                    plan.coverage.short_incomplete += 1;
                }
                _ => return Err(E::BadHistory(mask)),
            }
        }
    }
    Ok(plan)
}

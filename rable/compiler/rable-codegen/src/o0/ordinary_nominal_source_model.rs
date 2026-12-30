//! Original source-only prerequisite for nominal call composition. The
//! general machine ABI, emitter and independent x86 observer do not yet
//! admit these packets. Reuse the original interpreted call chronology and
//! the accepted local sum observer's independent source word encoding; no
//! generated image, codegen route, publication or native authority.
use super::{
    copy_abi::CopyShape, copy_source_facts, experimental::OwnO0Error, sum_copy,
    word_width::WordKind,
};
use rable_logic::VerifiedProgram;
use rable_mir::{Function, Statement, Terminator, Ty};
use rable_semantics::{
    Outcome, SelectedCopySourceEvent as Event, Value, execute, trace_selected_nominal_copy,
};
use std::collections::{BTreeMap, VecDeque};
const FUEL: u64 = 100_000;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("original ordinary nominal source model: {s}")
}
fn nominal(t: &Ty) -> bool {
    matches!(t, Ty::Enum { .. } | Ty::Sum { .. })
}
fn width(t: &Ty) -> R<usize> {
    match t {
        Ty::Enum { .. } => sum_copy::enum_variants(t).map(|_| 1),
        Ty::Sum { .. } => t
            .sum_layout()
            .filter(|layout| layout.scalar_only && layout.words <= 32)
            .map(|layout| layout.words)
            .ok_or_else(|| err("only original direct scalar-payload sum")),
        _ => CopyShape::new(t).map(|shape| shape.word_count()),
    }
}
fn boundary_width(t: &Ty) -> R<usize> {
    if matches!(t, Ty::Array(elem, n) if WordKind::from_ty(elem).is_ok() && *n > 16) {
        return Err(err("original by-value scalar array exceeds 16 words"));
    }
    width(t)
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NominalSourceWords {
    /// Original source type identity, not only its flattened extent.
    pub ty: Ty,
    /// Required source words, with canonical declaration tag and zero
    /// inactive lanes. These are not observed machine words.
    pub words: Vec<u64>,
}
fn source_words(ty: &Ty, value: &Value) -> R<NominalSourceWords> {
    let n = width(ty)?;
    let words = if nominal(ty) {
        sum_copy::flatten(value, ty)?
    } else {
        copy_source_facts::flat(ty, value)?
    };
    if words.len() != n {
        return Err(err("original nominal source word extent differs"));
    }
    Ok(NominalSourceWords {
        ty: ty.clone(),
        words,
    })
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NominalSourceCall {
    pub caller: usize,
    pub callee: usize,
    pub block: usize,
    pub statement: usize,
    pub caller_activation: usize,
    pub callee_activation: usize,
    pub arguments: Vec<NominalSourceWords>,
    pub result: NominalSourceWords,
}
fn acyclic(f: &Function) -> R<()> {
    if f.blocks.is_empty() || f.blocks.len() > 256 || f.entry >= f.blocks.len() {
        return Err(err("original CFG extent"));
    }
    let mut edges = vec![vec![]; f.blocks.len()];
    let mut incoming = vec![0usize; f.blocks.len()];
    for (i, body) in f.blocks.iter().enumerate() {
        if !body.invariants.is_empty() || body.decreases.is_some() {
            return Err(err("ranked loop outside first nominal source model"));
        }
        let successors = match &body.terminator {
            Terminator::Goto(to) => vec![*to],
            Terminator::Branch {
                then_block,
                else_block,
                ..
            } => vec![*then_block, *else_block],
            Terminator::Return(_) | Terminator::Unreachable => vec![],
        };
        for &to in &successors {
            *incoming
                .get_mut(to)
                .ok_or_else(|| err("invalid original successor"))? += 1;
        }
        edges[i] = successors;
    }
    let mut pending = incoming
        .iter()
        .enumerate()
        .filter(|(_, n)| **n == 0)
        .map(|(i, _)| i)
        .collect::<VecDeque<_>>();
    let mut seen = 0;
    while let Some(i) = pending.pop_front() {
        seen += 1;
        for &to in &edges[i] {
            incoming[to] -= 1;
            if incoming[to] == 0 {
                pending.push_back(to);
            }
        }
    }
    if seen != f.blocks.len() {
        return Err(err("cyclic original CFG"));
    }
    Ok(())
}
type Site = (usize, usize, usize);
#[derive(Clone, Copy)]
struct OriginalSite {
    callee: usize,
    dest: usize,
    nominal_boundary: bool,
}
fn admit(proof: &VerifiedProgram) -> R<(usize, BTreeMap<Site, OriginalSite>)> {
    let functions = &proof.program().functions;
    if !(2..=64).contains(&functions.len()) {
        return Err(err("original call graph size"));
    }
    let ids = functions
        .iter()
        .enumerate()
        .map(|(id, f)| (f.name.as_str(), id))
        .collect::<BTreeMap<_, _>>();
    if ids.len() != functions.len() {
        return Err(err("duplicate original function"));
    }
    let root = *ids.get("main").ok_or_else(|| err("original main absent"))?;
    let main = &functions[root];
    if !main.verified || !main.params.is_empty() || WordKind::from_ty(&main.ret).is_err() {
        return Err(err("verified closed scalar main required"));
    }
    let mut sites = BTreeMap::new();
    let mut incoming = vec![0usize; functions.len()];
    let mut call_edges = vec![vec![]; functions.len()];
    for (id, f) in functions.iter().enumerate() {
        if !f.total || f.locals.len() > 256 {
            return Err(err("original total function extent"));
        }
        acyclic(f)?;
        boundary_width(&f.ret)?;
        let mut local_words = 0usize;
        for local in &f.locals {
            local_words = local_words
                .checked_add(width(&local.ty)?)
                .filter(|&n| n <= 256)
                .ok_or_else(|| err("original local word bound"))?;
        }
        for &formal in &f.params {
            let ty = &f
                .locals
                .get(formal)
                .ok_or_else(|| err("original formal absent"))?
                .ty;
            boundary_width(ty)?;
        }
        for (block, body) in f.blocks.iter().enumerate() {
            if body.statements.len() > 4096 {
                return Err(err("original source statement bound"));
            }
            for (statement, stmt) in body.statements.iter().enumerate() {
                match stmt {
                    Statement::Check { id, .. }
                        if !proof.block_unreachable(&f.name, block)
                            && !proof.check_proved(&f.name, *id) =>
                    {
                        return Err(err("original check not proved"));
                    }
                    Statement::Call {
                        function,
                        args,
                        dest,
                    } => {
                        let callee = *ids
                            .get(function.as_str())
                            .ok_or_else(|| err("original call target absent"))?;
                        let g = &functions[callee];
                        if args.len() != g.params.len()
                            || f.locals.get(*dest).is_none_or(|l| l.ty != g.ret)
                        {
                            return Err(err("original destination/formal arity differs"));
                        }
                        // Bound the old private call word budget, but this
                        // model neither assigns physical words nor creates a hidden pointer.
                        let mut words = usize::from(matches!(
                            g.ret,
                            Ty::Array(..) | Ty::Record { .. } | Ty::Sum { .. }
                        ));
                        let mut nominal_boundary = nominal(&g.ret);
                        for (arg, &formal) in args.iter().zip(&g.params) {
                            let expected = &g
                                .locals
                                .get(formal)
                                .ok_or_else(|| err("callee formal absent"))?
                                .ty;
                            if &arg.ty != expected {
                                return Err(err("original nominal call operand type differs"));
                            }
                            nominal_boundary |= nominal(expected);
                            words = words
                                .checked_add(boundary_width(expected)?)
                                .filter(|&n| n <= 32)
                                .ok_or_else(|| err("original call word bound"))?;
                        }
                        incoming[callee] += 1;
                        call_edges[id].push(callee);
                        sites.insert(
                            (id, block, statement),
                            OriginalSite {
                                callee,
                                dest: *dest,
                                nominal_boundary,
                            },
                        );
                        if sites.len() > 4096 {
                            return Err(err("original source call-site bound"));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    // Reject recursive stored graphs, even if an individual closed execution
    // would not take the recursive branch. Do not select by emitter error.
    let mut pending = incoming
        .iter()
        .enumerate()
        .filter(|(_, n)| **n == 0)
        .map(|(i, _)| i)
        .collect::<VecDeque<_>>();
    let mut seen = 0;
    while let Some(i) = pending.pop_front() {
        seen += 1;
        for &to in &call_edges[i] {
            incoming[to] -= 1;
            if incoming[to] == 0 {
                pending.push_back(to);
            }
        }
    }
    if seen != functions.len() || !sites.values().any(|s| s.nominal_boundary) {
        return Err(err(
            "recursive graph or missing original nominal call boundary",
        ));
    }
    Ok((root, sites))
}
#[derive(Debug, Eq, PartialEq)]
struct Evidence {
    result: NominalSourceWords,
    trace: Vec<Event>,
    calls: Vec<NominalSourceCall>,
}
fn observe(
    proof: &VerifiedProgram,
    root: usize,
    sites: &BTreeMap<Site, OriginalSite>,
) -> R<Evidence> {
    let p = proof.program();
    let (returned, trace) = trace_selected_nominal_copy(p, "main", &[], FUEL)?;
    if execute(p, "main", &[], FUEL) != Outcome::Returned(returned.clone()) {
        return Err(err("original source results disagree"));
    }
    if !matches!(trace.first(), Some(Event::Enter { id: 0, function, args }) if *function == root && args.is_empty())
        || !matches!(trace.last(), Some(Event::Return { id: 0, value, .. }) if value == &returned)
    {
        return Err(err("original source root history differs"));
    }
    let mut activations = BTreeMap::new();
    let mut returns = BTreeMap::new();
    for (idx, event) in trace.iter().enumerate() {
        match event {
            Event::Enter { id, function, .. } => {
                if activations.insert(*id, *function).is_some() {
                    return Err(err("duplicate original activation"));
                }
            }
            Event::Return { id, .. } => {
                if returns.insert(*id, idx).is_some() {
                    return Err(err("duplicate original return"));
                }
            }
            Event::Block { id, block, .. } => {
                let f = activations
                    .get(id)
                    .and_then(|&function| p.functions.get(function))
                    .ok_or_else(|| err("original source activation absent"))?;
                if proof.block_unreachable(&f.name, *block) {
                    return Err(err("executed proof-dead block"));
                }
            }
            _ => {}
        }
    }
    if activations.keys().ne(returns.keys()) {
        return Err(err("original activation return inventory differs"));
    }
    let mut seen_nominal = false;
    let mut calls = vec![];
    for (idx, event) in trace.iter().enumerate() {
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
            .ok_or_else(|| err("original caller activation absent"))?;
        let site = sites
            .get(&(caller, *block, *statement))
            .ok_or_else(|| err("original source call absent"))?;
        let g = &p.functions[site.callee];
        if site.callee != *callee || args.len() != g.params.len() {
            return Err(err("original actual call target/arity differs"));
        }
        let Some(Event::Enter {
            id: child,
            function,
            args: ingress,
        }) = trace.get(idx + 1)
        else {
            return Err(err("original callee enter absent"));
        };
        if function != callee || ingress != args {
            return Err(err("original callee arguments differ"));
        }
        let at = *returns
            .get(child)
            .ok_or_else(|| err("original callee return absent"))?;
        let Some(Event::Return { value: result, .. }) = trace.get(at).filter(|_| at > idx + 1)
        else {
            return Err(err("invalid original callee return chronology"));
        };
        let Some(Event::Destination {
            id: owner,
            block: returned_block,
            statement: returned_statement,
            value,
            after,
        }) = trace.get(at + 1)
        else {
            return Err(err("original destination absent"));
        };
        if (owner, returned_block, returned_statement) != (id, block, statement)
            || result != value
            || after.get(site.dest) != Some(&Some(value.clone()))
            || before.len() != p.functions[caller].locals.len()
            || before.len() != after.len()
            || before
                .iter()
                .zip(after)
                .enumerate()
                .any(|(i, (a, b))| i != site.dest && a != b)
        {
            return Err(err("original result/destination/peer source values differ"));
        }
        let arguments = args
            .iter()
            .zip(&g.params)
            .map(|(value, &local)| source_words(&g.locals[local].ty, value))
            .collect::<R<Vec<_>>>()?;
        let result = source_words(&g.ret, result)?;
        seen_nominal |= site.nominal_boundary;
        calls.push(NominalSourceCall {
            caller,
            callee: *callee,
            block: *block,
            statement: *statement,
            caller_activation: *id,
            callee_activation: *child,
            arguments,
            result,
        });
    }
    if !seen_nominal || calls.len() + 1 != activations.len() {
        return Err(err(
            "no executed original nominal call or unmatched activation",
        ));
    }
    Ok(Evidence {
        result: source_words(&p.functions[root].ret, &returned)?,
        trace,
        calls,
    })
}

/// Immutable original source chronology and call-value words, not machine
/// code or a claim that an ordinary backend can emit those calls yet.
///
/// ```compile_fail
/// use rable_codegen::{OwnO0NominalCallSourceModel, OwnO0Route, publish_experimental_own_o0};
/// fn cannot_publish(model: &OwnO0NominalCallSourceModel<'_>, proof: &rable_logic::VerifiedProgram) {
///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
/// }
/// ```
#[derive(Debug)]
pub struct OwnO0NominalCallSourceModel<'p> {
    proof: &'p VerifiedProgram,
    evidence: Evidence,
}
impl OwnO0NominalCallSourceModel<'_> {
    pub fn calls(&self) -> &[NominalSourceCall] {
        &self.evidence.calls
    }
    pub fn source_trace(&self) -> &[Event] {
        &self.evidence.trace
    }
    pub fn source_result(&self) -> &NominalSourceWords {
        &self.evidence.result
    }
    pub fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(OwnO0Error::BindingRejected(err(
                "original proof identity differs",
            )));
        }
        let (root, sites) = admit(proof).map_err(OwnO0Error::BindingRejected)?;
        let fresh = observe(proof, root, &sites).map_err(OwnO0Error::BindingRejected)?;
        if fresh != self.evidence {
            return Err(OwnO0Error::BindingRejected(err(
                "fresh original nominal source evidence differs",
            )));
        }
        Ok(())
    }
}
pub fn model_experimental_own_o0_nominal_call_source(
    proof: &VerifiedProgram,
) -> Result<OwnO0NominalCallSourceModel<'_>, OwnO0Error> {
    let (root, sites) = admit(proof).map_err(OwnO0Error::RouteRejected)?;
    let evidence = observe(proof, root, &sites).map_err(OwnO0Error::ModelRejected)?;
    let model = OwnO0NominalCallSourceModel { proof, evidence };
    model.check_binding(proof)?;
    Ok(model)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn original_source_nominal_words_reject_same_extent_type_tag_payload_and_forged_evidence() {
        let ty = Ty::Sum {
            name: "M".into(),
            variants: vec![
                ("Empty".into(), vec![]),
                ("Signed".into(), vec![Ty::I16]),
                ("Flag".into(), vec![Ty::Bool]),
            ],
        };
        let valid = Value::Sum {
            name: "M".into(),
            variant: "Signed".into(),
            fields: vec![Value::I16(-32768)],
        };
        assert_eq!(
            source_words(&ty, &valid).unwrap().words,
            [1, (-32768i64) as u64, 0]
        );
        for (name, variant, fields) in [
            ("N", "Signed", vec![Value::I16(-32768)]),
            ("M", "Other", vec![Value::I16(-32768)]),
            ("M", "Signed", vec![Value::U16(32768)]),
            ("M", "Empty", vec![Value::I16(-32768)]),
        ] {
            assert!(
                source_words(
                    &ty,
                    &Value::Sum {
                        name: name.into(),
                        variant: variant.into(),
                        fields
                    }
                )
                .is_err()
            );
        }
        let src = "enum M { Empty, Signed(i16), Flag(bool) } #[verified] #[total] fn echo(m:M)->M ensures{result==old(m)} {return m;} #[verified] #[total] fn main()->u8 ensures{result==42}{let a:M=M::Signed(-32768);let b:M=echo(a);return 42;}";
        let p = rable_mir::lower(&rable_syntax::parse(src).unwrap()).unwrap();
        let proof = rable_logic::verify(&p).verified.unwrap();
        let mut model = model_experimental_own_o0_nominal_call_source(&proof).unwrap();
        model.evidence.calls[0].arguments[0].words[2] ^= 1;
        assert!(model.check_binding(&proof).is_err());
        model.evidence.calls[0].arguments[0].words[2] ^= 1;
        assert!(model.check_binding(&proof).is_ok());
    }
}

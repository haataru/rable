// Restricted original ordinary MIR Build-admission DATA. The original CLI
// project/effect dispatch, file publication, link mode, Run/Validate and
// native execution are outside this certificate.
use super::*;

#[derive(Clone, Debug, Eq, PartialEq)]
struct ArgFact {
    formal: usize,
    ty: Ty,
    first_wire: usize,
    words: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct SiteFact {
    caller: usize,
    callee: usize,
    block: usize,
    statement: usize,
    destination: usize,
    args: Vec<ArgFact>,
    result: Ty,
    result_words: usize,
    hidden: bool,
    wire_words: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct CheckFact {
    function: usize,
    block: usize,
    statement: usize,
    id: u32,
    kind: rable_mir::CheckKind,
    predicate: Expr,
    unreachable: bool,
}
#[derive(Debug, Eq, PartialEq)]
struct Admission {
    root: usize,
    root_result: Ty,
    names: Vec<String>,
    edges: Vec<BTreeSet<usize>>,
    sites: Vec<SiteFact>,
    checks: Vec<CheckFact>,
    selection: Selected,
}
fn hidden(t: &Ty) -> bool {
    matches!(t, Ty::Sum { .. } | Ty::Record { .. } | Ty::Array(..))
}
impl Admission {
    fn derive(proof: &VerifiedProgram) -> Result<Self, String> {
        let functions = &proof.program().functions;
        let ids = functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name.as_str(), i))
            .collect::<BTreeMap<_, _>>();
        if !(2..=64).contains(&functions.len()) || ids.len() != functions.len() {
            return Err(err(
                "mixed Build data requires unique bounded original source graph",
            ));
        }
        let root = *ids
            .get("main")
            .ok_or_else(|| err("mixed Build data original main absent"))?;
        let main = &functions[root];
        if !main.verified
            || !main.total
            || !main.params.is_empty()
            || main
                .requires
                .iter()
                .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true))
        {
            return Err(err(
                "mixed Build data original closed entry/literal precondition differs",
            ));
        }
        if WordKind::from_ty(&main.ret).is_err() {
            return Err(err(
                "mixed Build data requires integer or Bool original entry; Unit stays separate",
            ));
        }
        // Bound and validate all original expression/layout work before
        // collecting proof/site facts, including dead source roots.
        source_policy(proof)?;
        let mut edges = vec![BTreeSet::new(); functions.len()];
        let mut sites = vec![];
        let mut checks = vec![];
        for (i, f) in functions.iter().enumerate() {
            // The accepted mixed emitter is narrower than legacy Build:
            // all original bodies are verified total and only literal-true
            // preconditions (even callees) are admitted.
            if !f.verified
                || !f.total
                || f.requires
                    .iter()
                    .any(|e| e.ty != Ty::Bool || e.kind != ExprKind::Bool(true))
            {
                return Err(err(
                    "mixed Build data original total body/literal precondition required",
                ));
            }
            let mut params = BTreeSet::new();
            for &n in &f.params {
                if f.locals.get(n).is_none_or(|x| x.mutable) || !params.insert(n) {
                    return Err(err(
                        "mixed Build data original immutable unique formal required",
                    ));
                }
            }
            for (block, b) in f.blocks.iter().enumerate() {
                for (statement, s) in b.statements.iter().enumerate() {
                    let dest = match s {
                        Statement::Assign {
                            place: Place::Local(n),
                            ..
                        } => Some(*n),
                        Statement::Assign { .. } => {
                            return Err(err("mixed Build data partial/reference write excluded"));
                        }
                        Statement::Call {
                            function,
                            args,
                            dest,
                        } => {
                            let j = *ids
                                .get(function.as_str())
                                .ok_or_else(|| err("mixed Build data original callee absent"))?;
                            let callee = &functions[j];
                            if j == root
                                || !callee.total
                                || !callee.verified
                                || args.len() != callee.params.len()
                                || f.locals.get(*dest).is_none_or(|x| x.ty != callee.ret)
                            {
                                return Err(err(
                                    "mixed Build data original call target/destination differs",
                                ));
                            }
                            let result_words = LocalMode::CopyLocals.shape(&callee.ret)?.words;
                            let hidden = hidden(&callee.ret);
                            let mut wire_words = usize::from(hidden);
                            let mut arguments = vec![];
                            for (arg, &formal) in args.iter().zip(&callee.params) {
                                if callee
                                    .locals
                                    .get(formal)
                                    .is_none_or(|x| x.ty != arg.ty || x.mutable)
                                {
                                    return Err(err(
                                        "mixed Build data original call argument differs",
                                    ));
                                }
                                let words = LocalMode::CopyLocals.shape(&arg.ty)?.words;
                                arguments.push(ArgFact {
                                    formal,
                                    ty: arg.ty.clone(),
                                    first_wire: wire_words,
                                    words,
                                });
                                wire_words = wire_words
                                    .checked_add(words)
                                    .filter(|n| *n <= 32)
                                    .ok_or_else(|| {
                                        err("mixed Build data original ABI width exceeded")
                                    })?;
                            }
                            edges[i].insert(j);
                            sites.push(SiteFact {
                                caller: i,
                                callee: j,
                                block,
                                statement,
                                destination: *dest,
                                args: arguments,
                                result: callee.ret.clone(),
                                result_words,
                                hidden,
                                wire_words,
                            });
                            Some(*dest)
                        }
                        Statement::Check {
                            id,
                            kind,
                            predicate,
                            ..
                        } => {
                            let unreachable = proof.block_unreachable(&f.name, block);
                            if !unreachable && !proof.check_proved(&f.name, *id) {
                                return Err(err("mixed Build data original check not proved"));
                            }
                            if predicate.ty != Ty::Bool {
                                return Err(err(
                                    "mixed Build data original check predicate not Bool",
                                ));
                            }
                            checks.push(CheckFact {
                                function: i,
                                block,
                                statement,
                                id: *id,
                                kind: *kind,
                                predicate: predicate.clone(),
                                unreachable,
                            });
                            None
                        }
                    };
                    if dest.is_some_and(|n| params.contains(&n)) {
                        return Err(err("mixed Build data cannot assign original formal"));
                    }
                }
            }
        }
        let mut reachable = BTreeSet::new();
        let mut pending = vec![root];
        while let Some(i) = pending.pop() {
            if reachable.insert(i) {
                pending.extend(&edges[i]);
            }
        }
        let mut incoming = vec![0usize; functions.len()];
        for e in &edges {
            for &j in e {
                incoming[j] += 1;
            }
        }
        let mut work = incoming
            .iter()
            .enumerate()
            .filter_map(|(i, &n)| (n == 0).then_some(i))
            .collect::<Vec<_>>();
        let mut count = 0;
        while let Some(i) = work.pop() {
            count += 1;
            for &j in &edges[i] {
                incoming[j] -= 1;
                if incoming[j] == 0 {
                    work.push(j);
                }
            }
        }
        if reachable.len() != functions.len() || count != functions.len() {
            return Err(err(
                "mixed Build data original graph disconnected or recursive",
            ));
        }
        // Exactly the same original independent mixed source policy and
        // source-selected tier, not a second or permissive Build selector.
        let selection = select_unified(proof)?;
        if sites
            .iter()
            .any(|s| selection.widths.get(s.callee) != Some(&s.wire_words))
        {
            return Err(err("mixed Build data original selected signature differs"));
        }
        Ok(Self {
            root,
            root_result: main.ret.clone(),
            names: functions.iter().map(|f| f.name.clone()).collect(),
            edges,
            sites,
            checks,
            selection,
        })
    }

    fn bind(
        &self,
        h: &OwnO0UnifiedMixedByValueModel<'_>,
        proof: &VerifiedProgram,
    ) -> Result<(), String> {
        if !std::ptr::eq(h.proof, proof)
            || !std::ptr::eq(h.candidate.proof, proof)
            || h.selection != self.selection
            || h.candidate.image != h.sealed_image
        {
            return Err(err(
                "mixed Build data detached original proof/selection/image",
            ));
        }
        let c = &h.candidate;
        c.catalog.check(proof)?;
        if c.catalog.entry() != self.root
            || c.local_mode != LocalMode::CopyLocals
            || c.mode != self.selection.profile.mode()
            || c.copy_boundary != self.selection.profile.boundary()
            || c.ranges.len() != self.names.len()
            || c.ranges
                .iter()
                .map(|r| r.function.index())
                .collect::<BTreeSet<_>>()
                != (0..self.names.len()).collect()
            || c.catalog.sites().len() != self.sites.len()
        {
            return Err(err(
                "mixed Build data original source graph/held ranges differ",
            ));
        }
        for (id, f) in proof.program().functions.iter().enumerate() {
            let frame = c.catalog.frame(id);
            if !std::ptr::eq(f, frame.source())
                || !std::ptr::eq(f, c.bodies[id].source)
                || self.names[id] != f.name
            {
                return Err(err(
                    "mixed Build data original function/frame identity differs",
                ));
            }
            let ingr = Ingress::from_frame(frame)?;
            let n = self.selection.widths[id];
            if !ingr.register_ordinals.iter().copied().eq(0..n.min(6))
                || !ingr.stack_ordinals.iter().copied().eq(6..n)
            {
                return Err(err("mixed Build data original frame ingress width differs"));
            }
        }
        let mut edges = vec![BTreeSet::new(); self.names.len()];
        for (fact, site) in self.sites.iter().zip(c.catalog.sites()) {
            let caller = c.catalog.frame(fact.caller);
            let callee = c.catalog.frame(fact.callee);
            let Statement::Call { args, .. } =
                &caller.source().blocks[fact.block].statements[fact.statement]
            else {
                return Err(err("mixed Build data original call absent"));
            };
            let packet = Packet::from_site(caller, callee, site)?;
            if (
                site.caller,
                site.callee,
                site.block,
                site.statement,
                site.destination,
                site.wire_words,
            ) != (
                fact.caller,
                fact.callee,
                fact.block,
                fact.statement,
                fact.destination,
                fact.wire_words,
            ) || !std::ptr::eq(
                packet.source,
                &caller.source().blocks[fact.block].statements[fact.statement],
            ) || caller.local_shape(fact.destination)?.ty() != &fact.result
                || site.arguments.len() != fact.args.len()
                || args.len() != fact.args.len()
            {
                return Err(err("mixed Build data original site geometry differs"));
            }
            for ((arg, original), fact) in site.arguments.iter().zip(args).zip(&fact.args) {
                if !std::ptr::eq(arg.actual, original)
                    || arg.formal != fact.formal
                    || arg.shape.ty() != &fact.ty
                    || arg.first_wire != fact.first_wire
                    || arg.shape.word_count() != fact.words
                    || arg.lanes.len() != fact.words
                {
                    return Err(err(
                        "mixed Build data original argument lane binding differs",
                    ));
                }
            }
            let result_shape = crate::o0::copy_abi::CopyShape::new_nominal_boundary(&fact.result)?;
            match &site.result {
                SiteResult::Hidden(r)
                    if fact.hidden
                        && r.shape.ty() == &fact.result
                        && r.shape.word_count() == fact.result_words
                        && r.buffer.len() == fact.result_words
                        && r.capture.len() == fact.result_words
                        && r.destination.len() == fact.result_words => {}
                SiteResult::Scalar { kind, .. }
                    if !fact.hidden
                        && fact.result_words == 1
                        && result_shape.lanes() == [*kind] => {}
                _ => {
                    return Err(err(
                        "mixed Build data original hidden/scalar carrier differs",
                    ));
                }
            }
            edges[fact.caller].insert(fact.callee);
        }
        if edges != self.edges {
            return Err(err("mixed Build data original graph edges differ"));
        }
        for fact in &self.checks {
            let f = &proof.program().functions[fact.function];
            let stmt = &f.blocks[fact.block].statements[fact.statement];
            if !matches!(stmt,Statement::Check{id,kind,predicate,..} if *id==fact.id&&*kind==fact.kind&&predicate==&fact.predicate)
                || proof.block_unreachable(&f.name, fact.block) != fact.unreachable
                || (!fact.unreachable && !proof.check_proved(&f.name, fact.id))
            {
                return Err(err("mixed Build data original proof check differs"));
            }
        }
        Ok(())
    }
    fn report(&self, h: &OwnO0UnifiedMixedByValueModel<'_>) -> OwnO0MixedBuildAdmissionReport {
        OwnO0MixedBuildAdmissionReport {
            entry_result: self.root_result.clone(),
            original_functions: self.names.len(),
            original_call_sites: self.sites.len(),
            original_hidden_result_sites: self.sites.iter().filter(|s| s.hidden).count(),
            original_proved_checks: self.checks.iter().filter(|c| !c.unreachable).count(),
            original_unreachable_checks: self.checks.iter().filter(|c| c.unreachable).count(),
            matched: h.report().clone(),
        }
    }
}

/// Restricted original ordinary MIR admission facts and independently matched
/// mixed model result. This is data, not a Build output capability.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OwnO0MixedBuildAdmissionReport {
    pub entry_result: Ty,
    pub original_functions: usize,
    pub original_call_sites: usize,
    pub original_hidden_result_sites: usize,
    pub original_proved_checks: usize,
    pub original_unreachable_checks: usize,
    pub matched: OwnO0UnifiedMixedByValueModelReport,
}

/// A fresh restricted ordinary MIR Build-admission data certificate over the
/// exact original proof, graph, ABI and independently matched held image.
/// Unit, general nonliteral callee contracts, disconnected helpers,
/// references, dynamic/partial access and proof-only whole-value equality
/// remain outside this narrower profile. No project-file resolution,
/// implicit CLI dispatch, publication, native/link parity or Run/Validate.
///
/// ```compile_fail
/// use rable_codegen::{OwnO0MixedBuildAdmissionModel, OwnO0Route, publish_experimental_own_o0};
/// fn cannot_publish(model: &OwnO0MixedBuildAdmissionModel<'_>, proof: &rable_logic::VerifiedProgram) {
///     let _ = publish_experimental_own_o0(model, proof, OwnO0Route::NominalSumCopy, std::path::Path::new(""));
/// }
/// ```
pub struct OwnO0MixedBuildAdmissionModel<'p> {
    admission: Admission,
    held: OwnO0UnifiedMixedByValueModel<'p>,
    report: OwnO0MixedBuildAdmissionReport,
}
impl std::fmt::Debug for OwnO0MixedBuildAdmissionModel<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.debug_struct("OwnO0MixedBuildAdmissionModel")
            .field("report", self.report())
            .finish_non_exhaustive()
    }
}
impl OwnO0MixedBuildAdmissionModel<'_> {
    pub fn report(&self) -> &OwnO0MixedBuildAdmissionReport {
        &self.report
    }
    pub fn check_binding(&self, proof: &VerifiedProgram) -> Result<(), OwnO0Error> {
        if !std::ptr::eq(self.held.proof, proof)
            || Admission::derive(proof).map_err(OwnO0Error::BindingRejected)? != self.admission
        {
            return Err(OwnO0Error::BindingRejected(err(
                "mixed Build data detached original admission",
            )));
        }
        self.admission
            .bind(&self.held, proof)
            .map_err(OwnO0Error::BindingRejected)?;
        let fresh = evaluate(
            &self.held.candidate,
            proof,
            &self.admission.selection,
            &self.held.sealed_image,
        )
        .map_err(OwnO0Error::BindingRejected)?;
        if fresh != self.held.evidence || self.admission.report(&self.held) != self.report {
            return Err(OwnO0Error::BindingRejected(err(
                "mixed Build data original full held report/CPU differs",
            )));
        }
        Ok(())
    }
}
pub fn model_experimental_own_o0_mixed_build_admission(
    proof: &VerifiedProgram,
) -> Result<OwnO0MixedBuildAdmissionModel<'_>, OwnO0Error> {
    let admission = Admission::derive(proof).map_err(OwnO0Error::RouteRejected)?;
    // Fresh original proof and one selected candidate; no conversion from
    // an externally provided opaque summary and no output authority.
    let held = capture_selected(proof, admission.selection.clone())?;
    admission
        .bind(&held, proof)
        .map_err(OwnO0Error::BindingRejected)?;
    let report = admission.report(&held);
    Ok(OwnO0MixedBuildAdmissionModel {
        admission,
        held,
        report,
    })
}

// No public raw image accessor. Only the exact compiler's internal typed
// stage authority can request write/readback against this retained seal.
#[cfg(feature = "own-o0-nominal-mixed-build-output")]
impl OwnO0MixedBuildAdmissionModel<'_> {
    pub(in crate::o0::sum_copy::nominal_call_emit) fn sealed_stage_len(&self) -> usize {
        self.held.sealed_image.len()
    }
    pub(in crate::o0::sum_copy::nominal_call_emit) fn matches_sealed_stage_image(
        &self,
        bytes: &[u8],
    ) -> bool {
        bytes == self.held.sealed_image
    }
    pub(in crate::o0::sum_copy::nominal_call_emit) fn write_sealed_stage_image(
        &self,
        file: &mut std::fs::File,
    ) -> std::io::Result<()> {
        use std::io::Write;
        file.write_all(&self.held.sealed_image)
    }
    pub(in crate::o0::sum_copy::nominal_call_emit) fn same_original_proof(
        &self,
        proof: &VerifiedProgram,
    ) -> bool {
        std::ptr::eq(self.held.proof, proof)
    }
}
#[cfg(all(test, feature = "own-o0-nominal-mixed-build-output"))]
impl OwnO0MixedBuildAdmissionModel<'_> {
    pub(in crate::o0::sum_copy::nominal_call_emit) fn test_detach_graph(&mut self) {
        self.admission.sites[0].wire_words -= 1;
    }
    pub(in crate::o0::sum_copy::nominal_call_emit) fn test_same_result_peer_substitution(
        &mut self,
    ) {
        let c = &mut self.held.candidate;
        let site = &c.catalog.sites()[0];
        let width = site.wire_words;
        assert!(width > 6);
        let call = &c.frames[site.caller].calls[&(site.block, site.statement)];
        let range = c
            .ranges
            .iter()
            .find(|r| r.function.index() == site.caller)
            .unwrap();
        let f = c.catalog.frame(site.caller);
        let at = range.start + call.opcode - 42 - 14;
        let mut raw = c.text.bytes.clone();
        let old = rable_semantics::model_linux_elf(&self.held.sealed_image, FUEL)
            .unwrap()
            .exit_arg;
        assert_eq!(&raw[at..at + 3], &[0x48, 0x8b, 0x85]);
        assert_eq!(
            &raw[at + 3..at + 7],
            &f.staging(width - 1).unwrap().displacement().to_le_bytes()
        );
        raw[at + 3..at + 7]
            .copy_from_slice(&f.staging(width - 2).unwrap().displacement().to_le_bytes());
        c.text = Text::new(raw, 0).unwrap();
        c.image = image(&c.text).unwrap();
        self.held.sealed_image = c.image.clone();
        assert_eq!(
            rable_semantics::model_linux_elf(&self.held.sealed_image, FUEL)
                .unwrap()
                .exit_arg,
            old
        );
        assert!(self.admission.bind(&self.held, self.held.proof).is_ok());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn source(width: usize, array: bool, bool_entry: bool) -> String {
        let formals = (0..width - 6)
            .map(|i| format!(",w{i}:u64"))
            .collect::<String>();
        let args = (0..width - 6)
            .map(|i| format!(",{}", 22 + i))
            .collect::<String>();
        let (decl, ty, val, contract, project) = if array {
            (
                "",
                "[i16;2]",
                "[-1234,57]",
                "result[0]==old(p)[0] && result[1]==old(p)[1]",
                "q[0]",
            )
        } else {
            (
                "struct BuildPair{a:i16,b:i16}",
                "BuildPair",
                "new BuildPair{a:-1234,b:57}",
                "result.a==old(p).a && result.b==old(p).b",
                "q.a",
            )
        };
        let (ret, ensure, value) = if bool_entry {
            ("bool", "result==true", format!("{project} == -1234"))
        } else {
            ("i16", "result==-1234", project.to_owned())
        };
        format!(
            r#"
enum Choice {{Missing,Value(i16),Present(bool)}}
{decl}
#[verified] #[total] fn transport(v:Choice{formals},p:{ty})->{ty} ensures{{{contract}}}{{return p;}}
#[verified] #[total] fn main()->{ret} requires{{true}} ensures{{{ensure}}}{{
 let v:Choice=Choice::Present(true);let p:{ty}={val};let q:{ty}=transport(v{args},p);return {value};
}}
"#
        )
    }
    fn legacy(proof: &VerifiedProgram) {
        let g = crate::graph(proof.program()).unwrap();
        let old = crate::object_for_graph(
            proof.program(),
            g,
            crate::NativeTarget::Linux,
            |name, id| proof.check_proved(name, id),
            |name, b| proof.block_unreachable(name, b),
        )
        .unwrap();
        assert_eq!(&old[..4], b"\x7fELF");
    }
    #[test]
    fn exact_mixed_build_data_original_admission_matches_legacy_object_and_full_source_cpu() {
        for width in [6usize, 9, 14, 32] {
            for array in [false, true] {
                for bool_entry in [false, true] {
                    let src = source(width, array, bool_entry);
                    let p = proof(&src);
                    let model = model_experimental_own_o0_mixed_build_admission(&p).unwrap();
                    legacy(&p);
                    let report = model.report();
                    let expected = if bool_entry { 1 } else { (-1234i64) as u64 };
                    assert_eq!(
                        report.entry_result,
                        if bool_entry { Ty::Bool } else { Ty::I16 }
                    );
                    assert_eq!(report.original_functions, 2);
                    assert_eq!(report.original_call_sites, 1);
                    assert_eq!(report.original_hidden_result_sites, 1);
                    assert_eq!(report.matched.largest_stored_signature_words, width);
                    assert_eq!(report.matched.largest_live_mixed_packet_words, width);
                    assert_eq!(report.matched.matched.result.words, [expected]);
                    assert_eq!(
                        report.matched.matched.calls[0].result.words,
                        [(-1234i64) as u64, 57]
                    );
                    assert_eq!(report.matched.matched.hidden_store_events, 2);
                    assert_eq!(
                        report.matched.matched.stack_word_events,
                        2 * width.saturating_sub(6)
                    );
                    let mut proved = 0;
                    let mut unreachable = 0;
                    for f in &p.program().functions {
                        for (b, block) in f.blocks.iter().enumerate() {
                            for stmt in &block.statements {
                                if let Statement::Check { id, .. } = stmt {
                                    if p.block_unreachable(&f.name, b) {
                                        unreachable += 1;
                                    } else {
                                        assert!(p.check_proved(&f.name, *id));
                                        proved += 1;
                                    }
                                }
                            }
                        }
                    }
                    assert_eq!(report.original_proved_checks, proved);
                    assert_eq!(report.original_unreachable_checks, unreachable);
                    if array {
                        assert!(proved > 0);
                    }
                    model.check_binding(&p).unwrap();
                    assert!(matches!(
                        model.check_binding(&proof(&src)),
                        Err(OwnO0Error::BindingRejected(_))
                    ));
                }
            }
        }
        // Additional connected scalar helper tests actual stored edge/site
        // identity beyond the single mixed call and exact proof token.
        let src=source(6,false,false).replace("#[verified] #[total] fn main()", "#[verified] #[total] fn identity(x:i16)->i16 ensures{result==old(x)}{return x;} #[verified] #[total] fn main()").replace("return q.a;","return identity(q.a);");
        let p = proof(&src);
        legacy(&p);
        let model = model_experimental_own_o0_mixed_build_admission(&p).unwrap();
        assert_eq!(model.report().original_functions, 3);
        assert_eq!(model.report().original_call_sites, 2);
        assert_eq!(model.report().original_hidden_result_sites, 1);
        assert_eq!(
            model.report().matched.matched.result.words,
            [(-1234i64) as u64]
        );
        model.check_binding(&p).unwrap();
    }
    #[test]
    fn exact_mixed_build_data_rejects_graph_proof_packet_report_and_retained_peer_mutations() {
        let p = proof(&source(14, true, false));
        let mut model = model_experimental_own_o0_mixed_build_admission(&p).unwrap();
        model.check_binding(&p).unwrap();
        assert!(!model.admission.checks.is_empty());
        let root = model.admission.root;
        model.admission.root = 1 - root;
        assert!(model.check_binding(&p).is_err());
        model.admission.root = root;
        let old_edges = model.admission.edges.clone();
        model.admission.edges[root].clear();
        assert!(model.check_binding(&p).is_err());
        model.admission.edges = old_edges;
        model.admission.sites[0].wire_words -= 1;
        assert!(model.check_binding(&p).is_err());
        model.admission.sites[0].wire_words += 1;
        model.admission.sites[0].args[0].first_wire += 1;
        assert!(model.check_binding(&p).is_err());
        model.admission.sites[0].args[0].first_wire -= 1;
        model.admission.sites[0].hidden = false;
        assert!(model.check_binding(&p).is_err());
        model.admission.sites[0].hidden = true;
        model.admission.checks[0].id ^= 1;
        assert!(model.check_binding(&p).is_err());
        model.admission.checks[0].id ^= 1;
        model.report.original_hidden_result_sites = 0;
        assert!(model.check_binding(&p).is_err());
        model.report.original_hidden_result_sites = 1;
        model.check_binding(&p).unwrap();
        // Mutate paired retained image and original caller peer source
        // slot; same full outcome but different hidden-return peer value.
        let c = &mut model.held.candidate;
        let site = &c.catalog.sites()[0];
        let call = &c.frames[site.caller].calls[&(site.block, site.statement)];
        let range = c
            .ranges
            .iter()
            .find(|r| r.function.index() == site.caller)
            .unwrap();
        let f = c.catalog.frame(site.caller);
        let at = range.start + call.opcode - 42 - 14;
        let mut raw = c.text.bytes.clone();
        assert_eq!(&raw[at..at + 3], &[0x48, 0x8b, 0x85]);
        assert_eq!(
            &raw[at + 3..at + 7],
            &f.staging(13).unwrap().displacement().to_le_bytes()
        );
        raw[at + 3..at + 7].copy_from_slice(&f.staging(12).unwrap().displacement().to_le_bytes());
        c.text = Text::new(raw, 0).unwrap();
        c.image = image(&c.text).unwrap();
        model.held.sealed_image = c.image.clone();
        assert_eq!(
            rable_semantics::model_linux_elf(&model.held.sealed_image, FUEL)
                .unwrap()
                .exit_arg,
            (-1234i64) as u64
        );
        assert!(model.admission.bind(&model.held, &p).is_ok());
        assert!(matches!(
            model.check_binding(&p),
            Err(OwnO0Error::BindingRejected(_))
        ));
    }
    #[test]
    fn exact_mixed_build_data_restricts_original_legacy_valid_unit_callee_and_disconnected() {
        let record = source(6, false, false);
        for (src,error) in [
            (record.replace("fn main()->i16 requires{true} ensures{result==-1234}","fn main() requires{true}").replace("return q.a;","return;"),"Unit stays separate"),
            (record.replace("->BuildPair ensures{","->BuildPair requires{true && true} ensures{"),"literal precondition"),
            (record.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn unused()->u64{return 1;} #[verified] #[total] fn main()"),"graph disconnected"),
        ]{
            let p=proof(&src);
            legacy(&p);
            assert!(matches!(model_experimental_own_o0_mixed_build_admission(&p),Err(OwnO0Error::RouteRejected(s)) if s.contains(error)));
        }
        for src in [
            record.replace(
                "requires{true} ensures{result==-1234}",
                "requires{1==1} ensures{result==-1234}",
            ),
            record.replace("fn main()", "fn main(unused:i16)"),
        ] {
            let p = proof(&src);
            assert!(crate::graph(p.program()).is_err());
            assert!(matches!(
                model_experimental_own_o0_mixed_build_admission(&p),
                Err(OwnO0Error::RouteRejected(_))
            ));
        }
    }
}

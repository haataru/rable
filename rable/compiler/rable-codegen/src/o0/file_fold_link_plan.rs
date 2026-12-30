//! Original proof-bound FileFold/Report combined object plan. The unchanged
//! observer requires local rable_fn_0/1/2 and rable_format_fn_0 symbols.
//! Keep original source IDs distinct from these physical linkage names.
//! No arbitrary object or helper bytes are accepted; selected conditional
//! aggregate bodies must be independently admitted before serialization.
use super::{
    file_fold_abi::{Evidence, Role},
    file_fold_emit::{Capture, FoldEmission, Runtime, Site, Target, emit_fold, emit_report},
};
use rable_logic::file_fold::{VerifiedFileFold, VerifiedFileFoldReport};
use rable_mir::{Function, Ty};
use rable_semantics::{FileFoldFrame, FileFoldReportFrame, StreamFixtureScalar};
#[cfg(test)]
use std::collections::BTreeMap;
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private own O0 file-fold link plan: {why}")
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) enum Namespace {
    Fold,
    Format,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Identity {
    pub(super) namespace: Namespace,
    pub(super) source_index: usize,
}
#[derive(Debug)]
pub(super) struct Definition<'p> {
    pub(super) identity: Identity,
    pub(super) symbol: String,
    pub(super) body: &'p Function,
    pub(super) role: Option<Role>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Relocation {
    pub(super) capture: Capture,
    pub(super) symbol: String,
    pub(super) local: bool,
    pub(super) displacement: usize,
    pub(super) addend: i64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Observer {
    Fold(FileFoldFrame),
    Report(FileFoldReportFrame),
}
#[derive(Debug)]
pub(super) struct LinkPlan<'p> {
    /// Only actual caller emission from original proof. No supplied plan
    /// or detached helper evidence can impersonate this.
    pub(super) caller: FoldEmission<'p>,
    pub(super) helpers: Vec<Definition<'p>>,
    pub(super) caller_relocations: Vec<Relocation>,
    pub(super) observer: Observer,
    pub(super) runtime: BTreeSet<&'static str>,
}
#[cfg(test)]
impl LinkPlan<'_> {
    /// Explicit nonadmission seam. The combined object serializer requires
    /// an independently verified own conditional aggregate helper closure.
    /// This plan by itself cannot produce a linked model candidate.
    pub(super) fn require_own_companion(&self) -> R<()> {
        Err(err(
            "checked own conditional aggregate companion unavailable",
        ))
    }
}
fn scalar(ty: &Ty) -> R<StreamFixtureScalar> {
    Ok(match ty {
        Ty::I8 => StreamFixtureScalar::I8,
        Ty::I16 => StreamFixtureScalar::I16,
        Ty::I32 => StreamFixtureScalar::I32,
        Ty::I64 => StreamFixtureScalar::I64,
        Ty::U8 => StreamFixtureScalar::U8,
        Ty::U16 => StreamFixtureScalar::U16,
        Ty::U32 => StreamFixtureScalar::U32,
        Ty::U64 => StreamFixtureScalar::U64,
        Ty::Bool => StreamFixtureScalar::Bool,
        _ => return Err(err("state lane outside original scalar ABI")),
    })
}
fn observer(e: &FoldEmission<'_>) -> R<Observer> {
    let abi = e.abi.evidence.fold();
    let role = |r| -> R<Option<u32>> {
        let selected = e
            .abi
            .calls
            .iter()
            .find(|c| c.role == r)
            .ok_or_else(|| err("original helper absent"))?;
        let sites = e
            .calls
            .iter()
            .filter(|c| {
                c.target
                    == Target::Helper {
                        role: r,
                        source_index: selected.source_index,
                    }
            })
            .collect::<Vec<_>>();
        match sites.as_slice() {
            [] => Ok(None),
            [c] => Ok(Some(
                u32::try_from(c.opcode).map_err(|_| err("call offset overflow"))?,
            )),
            _ => Err(err("duplicate exact source helper site")),
        }
    };
    let runtime = |r| -> R<Option<u32>> {
        let sites = e
            .calls
            .iter()
            .filter(|c| c.target == Target::Runtime(r))
            .collect::<Vec<_>>();
        match sites.as_slice() {
            [] => Ok(None),
            [c] => Ok(Some(
                u32::try_from(c.opcode).map_err(|_| err("runtime call offset overflow"))?,
            )),
            _ => Err(err("duplicate special runtime site")),
        }
    };
    let read_site = runtime(Runtime::Read)?;
    let step_site = role(Role::Step)?;
    if read_site.is_some() != (abi.acquisition().limit > 0)
        || step_site.is_some() != (abi.acquisition().limit > 0)
    {
        return Err(err("exact optional fold call sites differ"));
    }
    let fold = FileFoldFrame {
        frame_size: e.abi.frame.frame_bytes,
        slot_offset: e.abi.frame.slot_offset,
        state_types: abi
            .state_fields()
            .iter()
            .map(|(_, ty)| scalar(ty))
            .collect::<R<Vec<_>>>()?,
        read_site,
        init_site: role(Role::Init)?.ok_or_else(|| err("Init call absent"))?,
        step_site,
        finish_site: role(Role::Finish)?.ok_or_else(|| err("Finish call absent"))?,
    };
    if e.abi.frame.report.is_some() {
        Ok(Observer::Report(FileFoldReportFrame {
            fold,
            formatter_site: role(Role::Format)?.ok_or_else(|| err("Format call absent"))?,
            write_site: runtime(Runtime::Write)?.ok_or_else(|| err("report write site absent"))?,
        }))
    } else {
        if runtime(Runtime::Write)?.is_some() {
            return Err(err("nonreport caller contains report write"));
        }
        Ok(Observer::Fold(fold))
    }
}
fn helper_definitions<'p>(e: &FoldEmission<'p>) -> R<Vec<Definition<'p>>> {
    let abi = e.abi.evidence.fold();
    let roots = abi.roots();
    let ordered = [roots.init, roots.step, roots.finish];
    let mut defs = Vec::new();
    let mut names = BTreeSet::new();
    // Original codegen reorders these three roots first, then all stored
    // source indices before filtering reachable bodies. Preserve holes and
    // exact local symbols rather than renumbering a reached subset.
    let order = ordered
        .into_iter()
        .chain((0..abi.program().functions.len()).filter(|i| !ordered.contains(i)));
    for (number, source_index) in order.enumerate() {
        let body = abi
            .program()
            .functions
            .get(source_index)
            .ok_or_else(|| err("original fold source helper missing"))?;
        if !abi.reachable_function(&body.name) {
            continue;
        }
        let role = match number {
            0 => Some(Role::Init),
            1 => Some(Role::Step),
            2 => Some(Role::Finish),
            _ => None,
        };
        let symbol = format!("rable_fn_{number}");
        if !names.insert(symbol.clone()) || !body.total || !body.verified {
            return Err(err("original fold helper inventory differs"));
        }
        defs.push(Definition {
            identity: Identity {
                namespace: Namespace::Fold,
                source_index,
            },
            symbol,
            body,
            role,
        });
    }
    if let Evidence::Report(report) = &e.abi.evidence {
        let root = report.formatter_index();
        let order = std::iter::once(root)
            .chain((0..report.formatter_program().functions.len()).filter(|i| *i != root));
        for (number, source_index) in order.enumerate() {
            let body = report
                .formatter_program()
                .functions
                .get(source_index)
                .ok_or_else(|| err("original format source helper missing"))?;
            if !report.reachable_formatter_function(&body.name) {
                continue;
            }
            let symbol = format!("rable_format_fn_{number}");
            if !names.insert(symbol.clone()) || !body.total || !body.verified {
                return Err(err("formatter helper inventory differs"));
            }
            defs.push(Definition {
                identity: Identity {
                    namespace: Namespace::Format,
                    source_index,
                },
                symbol,
                body,
                role: (number == 0).then_some(Role::Format),
            });
        }
    }
    let ids = defs.iter().map(|d| d.identity).collect::<BTreeSet<_>>();
    if ids.len() != defs.len() || defs.len() > 64 {
        return Err(err(
            "exact helper identities outside closed combined object extent",
        ));
    }
    for call in &e.abi.calls {
        let expected = defs
            .iter()
            .filter(|d| d.role == Some(call.role))
            .collect::<Vec<_>>();
        let [definition] = expected.as_slice() else {
            return Err(err("exact helper role missing/duplicate"));
        };
        if definition.identity.source_index != call.source_index
            || !std::ptr::eq(definition.body, call.source)
        {
            return Err(err("selected original helper body differs"));
        }
    }
    if defs.iter().filter(|d| d.role.is_some()).count() != e.abi.calls.len() {
        return Err(err("extra source root role"));
    }
    // The existing source proof controls all closure edges. A future
    // companion must bind each actual emitted call to this same namespace
    // and source index, including unreachable-block handling.
    for d in &defs {
        for b in &d.body.blocks {
            for stmt in &b.statements {
                if let rable_mir::Statement::Call { function, .. } = stmt
                    && defs
                        .iter()
                        .filter(|target| {
                            target.identity.namespace == d.identity.namespace
                                && target.body.name == *function
                        })
                        .count()
                        != 1
                {
                    return Err(err(
                        "helper stored dependency absent or ambiguous in original closure",
                    ));
                }
            }
        }
    }
    Ok(defs)
}
fn plan<'p>(caller: FoldEmission<'p>) -> R<LinkPlan<'p>> {
    let helpers = helper_definitions(&caller)?;
    let mut relocations = Vec::new();
    let mut seen = BTreeSet::new();
    for &capture in &caller.calls {
        let (symbol, local) = match capture.target {
            Target::Runtime(r) => (r.signature().0.to_owned(), false),
            Target::Helper { role, source_index } => {
                let d = helpers
                    .iter()
                    .find(|d| d.role == Some(role) && d.identity.source_index == source_index)
                    .ok_or_else(|| {
                        err("caller relocation target not original helper definition")
                    })?;
                (d.symbol.clone(), true)
            }
        };
        if !seen.insert(capture.opcode)
            || capture.next != capture.opcode + 5
            || caller.bytes.get(capture.opcode..capture.next) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err("actual own caller relocation placeholder differs"));
        }
        if matches!(capture.site, Site::Snapshot)
            && capture.target == Target::Runtime(Runtime::Read)
            && caller.abi.frame.snapshot.active == 0
        {
            return Err(err("zero snapshot contains read"));
        }
        relocations.push(Relocation {
            capture,
            symbol,
            local,
            displacement: capture.opcode + 1,
            addend: -4,
        });
    }
    let runtime = relocations
        .iter()
        .filter(|r| !r.local)
        .map(|r| r.symbol.as_str())
        .collect::<BTreeSet<_>>();
    if runtime != caller.imports {
        return Err(err("exact runtime relocation set differs"));
    }
    let runtime = caller.imports.clone();
    let actual_observer = observer(&caller)?;
    Ok(LinkPlan {
        caller,
        helpers,
        caller_relocations: relocations,
        observer: actual_observer,
        runtime,
    })
}
pub(super) fn plan_fold(proof: &VerifiedFileFold) -> R<LinkPlan<'_>> {
    plan(emit_fold(proof)?)
}
pub(super) fn plan_report(proof: &VerifiedFileFoldReport) -> R<LinkPlan<'_>> {
    plan(emit_report(proof)?)
}
/// Expected original symbol→source-ID map for the *future* verified
/// aggregate companion. It is not assembly authority or a raw byte API.
#[cfg(test)]
pub(super) fn companion_manifest(plan: &LinkPlan<'_>) -> BTreeMap<String, Identity> {
    plan.helpers
        .iter()
        .map(|d| (d.symbol.clone(), d.identity))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
    const SOURCE: &str = r#"
struct State{count:u64,flag:bool}
#[verified] #[total] fn fold_init()->State{return new State{count:0,flag:false};}
#[verified] #[total] fn fold_step(s:State,lo:u64,hi:u64,used:u64)->State requires{s.count<=4096} requires{used>=1 && used<=16}{
    let mut count:u64=s.count+used;if count>4096{count=4096;}
    return new State{count:count,flag:true};
}
#[verified] #[total] fn fold_finish(s:State)->u8 ensures{result<=127}{if s.flag {return 1;}return 0;}
"#;
    #[test]
    fn exact_original_local_roots_and_observer_sites_fail_closed() {
        let pure =
            rable_mir::pure_file_fold::lower_standalone(&rable_syntax::parse(SOURCE).unwrap())
                .unwrap();
        for n in [0, 17, 4096] {
            let proof = verify_fixed_file_fold(&pure, n).unwrap();
            let p = plan_fold(&proof).unwrap();
            let roots = proof.private_abi().unwrap().roots();
            let manifest = companion_manifest(&p);
            for (number, source_index) in [roots.init, roots.step, roots.finish]
                .into_iter()
                .enumerate()
            {
                assert_eq!(
                    manifest[&format!("rable_fn_{number}")],
                    Identity {
                        namespace: Namespace::Fold,
                        source_index
                    }
                );
            }
            let Observer::Fold(f) = &p.observer else {
                panic!("fold descriptor");
            };
            assert_eq!(f.slot_offset, p.caller.abi.frame.slot_offset);
            assert_eq!(f.frame_size, p.caller.abi.frame.frame_bytes);
            assert_eq!(f.step_site.is_some(), n > 0);
            assert_eq!(f.read_site.is_some(), n > 0);
            assert_eq!(
                p.caller_relocations.iter().filter(|r| r.local).count(),
                if n == 0 { 2 } else { 3 }
            );
            assert!(p.runtime.contains(Runtime::Read.signature().0) == (n > 0));
            assert!(p.require_own_companion().is_err());
        }
    }
    #[test]
    fn formatter_namespace_and_exact_report_site_independent() {
        let text = format!(
            "{SOURCE}\nstruct Report{{lo:u64,hi:u64,used:u64}}\n#[verified] #[total] fn fold_report(s:State)->Report{{return new Report{{lo:0,hi:0,used:0}};}}"
        );
        let pure = rable_mir::pure_file_fold::lower_report_standalone(
            &rable_syntax::parse(&text).unwrap(),
        )
        .unwrap();
        let proof = verify_fixed_file_fold_report(&pure, 17).unwrap();
        let p = plan_report(&proof).unwrap();
        let manifest = companion_manifest(&p);
        assert_eq!(
            manifest["rable_format_fn_0"],
            Identity {
                namespace: Namespace::Format,
                source_index: proof.private_abi().unwrap().formatter_index()
            }
        );
        let Observer::Report(f) = &p.observer else {
            panic!("report descriptor");
        };
        let format = p
            .caller_relocations
            .iter()
            .find(|r| r.symbol == "rable_format_fn_0")
            .unwrap();
        let write = p
            .caller_relocations
            .iter()
            .find(|r| r.symbol == Runtime::Write.signature().0)
            .unwrap();
        assert_eq!(f.formatter_site, format.capture.opcode as u32);
        assert_eq!(f.write_site, write.capture.opcode as u32);
        assert!(format.local && !write.local);
        assert_eq!(format.addend, -4);
        assert_eq!(format.displacement, format.capture.opcode + 1);
        assert!(p.require_own_companion().is_err());
    }
}

//! Own O0 repeated stream link/model handoff. Exact original proof, actual
//! caller bytes, local function identity and independent source corpus are
//! retained together. No helper machine bytes, object, ELF, or model success
//! can be supplied here; the checked conditional aggregate companion is
//! still unavailable and linking remains explicitly refused.
use super::{
    stream_callback_plan as callback, stream_model_corpus as corpus,
    stream_report_emit::{self as emitter, Capture, Emission, Target},
};
use rable_logic::VerifiedStreamTransition;
use rable_mir::{Function, Ty};
use rable_semantics::{RepeatedStreamFixtureFrame, StreamFixtureScalar};
#[cfg(test)]
use std::collections::BTreeMap;
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(reason: &str) -> String {
    format!("private own repeated stream link plan: {reason}")
}
pub(super) const CALLER: &str = "rable_main";
pub(super) const READ: &str = "rable_io_read_byte";
pub(super) const WRITE: &str = "rable_io_write_byte";

#[derive(Debug)]
pub(super) struct Definition<'p> {
    pub(super) identity: callback::Identity,
    pub(super) name: String,
    pub(super) body: &'p Function,
    /// Original independent x86 observer requires local STT_FUNC (info=2),
    /// not a global definition imported from a separate object.
    pub(super) local: bool,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Relocation {
    pub(super) source: Capture,
    pub(super) symbol: String,
    pub(super) displacement: usize,
    pub(super) addend: i64,
    pub(super) local: bool,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ModelBounds {
    pub(super) per_case_fuel: u64,
    pub(super) total_work: u64,
    pub(super) original_base: usize,
    pub(super) max_cases: usize,
    pub(super) deadline_secs: u64,
}
#[derive(Debug)]
pub(super) struct Plan<'p> {
    pub(super) proof: &'p VerifiedStreamTransition,
    pub(super) caller: Emission<'p>,
    pub(super) callback: callback::Plan<'p>,
    pub(super) definitions: Vec<Definition<'p>>,
    pub(super) relocations: Vec<Relocation>,
    pub(super) imports: BTreeSet<&'static str>,
    pub(super) observer: RepeatedStreamFixtureFrame,
    pub(super) corpus: corpus::Corpus<'p>,
    pub(super) bounds: ModelBounds,
}
#[cfg(test)]
impl Plan<'_> {
    pub(super) fn helper_manifest(&self) -> BTreeMap<String, callback::Identity> {
        self.definitions
            .iter()
            .map(|d| (d.name.clone(), d.identity))
            .collect()
    }
    pub(super) fn require_own_companion(&self) -> R<()> {
        self.callback.require_own_companion()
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
        _ => return Err(err("non-scalar original state lane")),
    })
}
fn bind(caller: &Emission<'_>, callback: &callback::Plan<'_>) -> R<Vec<Relocation>> {
    if !std::ptr::eq(caller.plan.proof, callback.caller.proof)
        || !std::ptr::eq(caller.plan.abi.program(), callback.caller.abi.program())
        || caller.plan.local_symbols != callback.caller.local_symbols
        || !std::ptr::eq(caller.plan.state_type, callback.caller.state_type)
        || !std::ptr::eq(caller.plan.result_type, callback.caller.result_type)
        || caller.plan.state != callback.caller.state
        || caller.plan.frame.layout != callback.caller.frame.layout
        || caller.plan.frame.frame_size != callback.caller.frame.frame_size
        || caller.plan.frame.slot_size != callback.caller.frame.slot_size
        || caller.plan.frame.slot_offset != callback.caller.frame.slot_offset
        || caller.descriptor.frame_size != caller.plan.frame.frame_size
        || caller.descriptor.slot_offset != caller.plan.frame.slot_offset
        || caller.descriptor.slot_size != caller.plan.frame.slot_size
        || caller.descriptor.state_types
            != caller
                .plan
                .abi
                .state_fields()
                .iter()
                .map(|(_, ty)| scalar(ty))
                .collect::<R<Vec<_>>>()?
    {
        return Err(err(
            "detached conditional callback or original caller observer shape",
        ));
    }
    let expected = std::iter::once(Target::Init {
        source: callback.roots[0].source,
    })
    .chain((0..17).map(|stage| Target::Read { stage }))
    .chain([Target::Step {
        source: callback.roots[1].source,
    }])
    .chain((0..16).map(|stage| Target::Write { stage }))
    .collect::<Vec<_>>();
    if caller.calls.iter().map(|c| c.target).collect::<Vec<_>>() != expected {
        return Err(err("original ordered static call manifest differs"));
    }
    let mut previous = 0;
    let mut result = vec![];
    for (i, &c) in caller.calls.iter().enumerate() {
        if c.next
            != c.opcode
                .checked_add(5)
                .ok_or_else(|| err("call extent overflow"))?
            || c.opcode < previous
            || caller.bytes.get(c.opcode..c.next) != Some(&[0xe8, 0, 0, 0, 0])
        {
            return Err(err("exact nonoverlapping actual caller E8 bytes differ"));
        }
        let (symbol, local, observer) = match c.target {
            Target::Init { source } => {
                let root = callback.roots[0];
                if source != root.source {
                    return Err(err("init source identity differs"));
                }
                (root.symbol(), true, caller.descriptor.init_site)
            }
            Target::Step { source } => {
                let root = callback.roots[1];
                if source != root.source {
                    return Err(err("step source identity differs"));
                }
                (root.symbol(), true, caller.descriptor.step_site)
            }
            Target::Read { stage } => (
                READ.to_owned(),
                false,
                *caller
                    .descriptor
                    .read_sites
                    .get(stage)
                    .ok_or_else(|| err("read site outside original catalogue"))?,
            ),
            Target::Write { stage } => (
                WRITE.to_owned(),
                false,
                *caller
                    .descriptor
                    .write_sites
                    .get(stage)
                    .ok_or_else(|| err("write site outside original catalogue"))?,
            ),
        };
        if usize::try_from(observer).ok() != Some(c.opcode) || (i == 0 || i == 18) != local {
            return Err(err("actual call placement differs from original observer"));
        }
        result.push(Relocation {
            source: c,
            symbol,
            displacement: c.opcode + 1,
            addend: -4,
            local,
        });
        previous = c.next;
    }
    Ok(result)
}
pub(super) fn prepare(proof: &VerifiedStreamTransition) -> R<Plan<'_>> {
    let caller = emitter::emit(proof)?;
    let callback = callback::prepare(proof)?;
    let relocations = bind(&caller, &callback)?;
    let mut definitions = vec![];
    let mut seen = BTreeSet::new();
    for (source, name) in &caller.plan.local_symbols {
        let f = callback
            .frames
            .get(source)
            .ok_or_else(|| err("original helper definition absent"))?;
        if f.identity.symbol() != *name
            || !seen.insert(name.as_str())
            || name == CALLER
            || name == READ
            || name == WRITE
            || !std::ptr::eq(f.source, &caller.plan.abi.program().functions[*source])
        {
            return Err(err("original local helper definition identity differs"));
        }
        definitions.push(Definition {
            identity: f.identity,
            name: name.clone(),
            body: f.source,
            local: true,
        });
    }
    if definitions.len() != callback.frames.len()
        || definitions.get(0..2).is_none_or(|d| {
            d[0].identity != callback.roots[0] || d[1].identity != callback.roots[1]
        })
    {
        return Err(err("exact root-first local helper inventory differs"));
    }
    let imports = relocations
        .iter()
        .filter(|r| !r.local)
        .map(|r| match r.symbol.as_str() {
            READ => Ok(READ),
            WRITE => Ok(WRITE),
            _ => Err(err("unexpected original runtime import")),
        })
        .collect::<R<BTreeSet<_>>>()?;
    if imports != BTreeSet::from([READ, WRITE]) {
        return Err(err("missing original read/write runtime import"));
    }
    let observer = caller.descriptor.clone();
    let corpus = corpus::prepare(proof)?;
    if !std::ptr::eq(corpus.proof, proof) {
        return Err(err("source corpus detached"));
    }
    Ok(Plan {
        proof,
        caller,
        callback,
        definitions,
        relocations,
        imports,
        observer,
        corpus,
        bounds: ModelBounds {
            per_case_fuel: corpus::MODEL_FUEL_CHARGE,
            total_work: corpus::TOTAL_MODEL_WORK,
            original_base: corpus::BASE_CASES,
            max_cases: corpus::MAX_CASES,
            deadline_secs: corpus::VALIDATION_SECONDS,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_stream_transition;
    use rable_mir::{RawModuleUnit, pure_stream_transition};
    use rable_semantics::bounded_multi_line_reference::Stop;
    const SOURCE: &str = r#"
struct State{count:u8,tag:i8,small:i16,medium:i32,wide:i64,mark:u16,top:u64,flag:bool}
struct Report{lo:u64,hi:u64,used:u64}
struct Step{next:State,report:Report,status:u8,stop:bool}
#[verified] #[total] fn ordinary_peer(a:u8)->u8 ensures{result==a}{return a;}
#[verified] #[total] fn stream_init()->State ensures{result.count==0}{return new State{count:0,tag:-128,small:-32768,medium:-2147483648,wide:-9223372036854775808,mark:65535,top:18446744073709551615,flag:true};}
#[verified] #[total] fn stream_step(s:State,lo:u64,hi:u64,used:u64,kind:u8)->Step requires{s.count<=32} requires{used<=16&&kind<=4} ensures{result.next.count<=32}{
    let mut count:u8=s.count;if count<32{count=count+1;}
    let mut next=s; next.count=count;next.flag=!s.flag;
    return new Step{next,report:new Report{lo,hi,used},status:255,stop:kind==0&&used==1&&lo==88};
}
"#;
    fn proof() -> VerifiedStreamTransition {
        let units = vec![RawModuleUnit {
            path: vec![],
            offset: 0,
            file: rable_syntax::parse_project_module(SOURCE).unwrap(),
        }];
        verify_pure_stream_transition(&pure_stream_transition::lower_project(units).unwrap())
            .unwrap()
    }
    #[test]
    fn exact_local_definition_and_relocation_manifest_full_source_corpus() {
        let proof = proof();
        let p = prepare(&proof).unwrap();
        assert!(p.require_own_companion().is_err());
        assert!(std::ptr::eq(p.proof, &proof));
        assert!(std::ptr::eq(p.corpus.proof, &proof));
        assert!(corpus::deadline(p.corpus.started).is_ok());
        let manifest = p.helper_manifest();
        assert_eq!(manifest.len(), 3);
        assert!(
            p.definitions.iter().all(|d| d.local
                && std::ptr::eq(d.body, &proof.projection().functions[d.identity.source]))
        );
        assert_eq!(manifest["rable_fn_0"], p.callback.roots[0]);
        assert_eq!(manifest["rable_fn_1"], p.callback.roots[1]);
        assert_eq!(p.imports, BTreeSet::from([READ, WRITE]));
        assert_eq!(p.relocations.len(), 35);
        assert_eq!(p.observer, p.caller.descriptor);
        assert_eq!(
            p.bounds,
            ModelBounds {
                per_case_fuel: 5_000_000,
                total_work: 500_000_000,
                original_base: 55,
                max_cases: 210,
                deadline_secs: 240
            }
        );
        for r in &p.relocations {
            assert_eq!(r.addend, -4);
            assert_eq!(r.displacement, r.source.opcode + 1);
            assert_eq!(
                &p.caller.bytes[r.source.opcode..r.source.next],
                &[0xe8, 0, 0, 0, 0]
            );
            assert_eq!(r.local, manifest.contains_key(&r.symbol));
        }
        let cases = &p.corpus.cases;
        assert!((56..=210).contains(&cases.len()));
        assert!(
            cases[..55]
                .iter()
                .all(|c| c.name.starts_with("base stream "))
        );
        assert!(
            cases[55..]
                .iter()
                .all(|c| c.name.starts_with("stream extent "))
        );
        for stop in [
            Stop::EmptyEof,
            Stop::PartialEof,
            Stop::Overflow,
            Stop::ReadError,
            Stop::ApplicationStop,
            Stop::LineLimit,
            Stop::ZeroProgress,
            Stop::WriteError,
            Stop::IncompleteRead,
            Stop::IncompleteWrite,
        ] {
            assert!(cases.iter().any(|c| c.stop == stop), "{stop:?}");
        }
        for c in cases {
            let r = proof
                .interpret(&c.schedule.reads, &c.schedule.writes)
                .unwrap();
            assert_eq!(
                (r.stop, r.read_attempts, r.write_attempts),
                (c.stop, c.reads, c.writes)
            );
        }
    }
    #[test]
    fn detached_callback_and_actual_call_carriers_fail_closed() {
        let a = proof();
        let b = proof();
        let callback = callback::prepare(&a).unwrap();
        assert!(bind(&emitter::emit(&b).unwrap(), &callback).is_err());
        let mut caller = emitter::emit(&a).unwrap();
        assert!(bind(&caller, &callback).is_ok());
        caller.descriptor.read_sites[4] += 1;
        assert!(bind(&caller, &callback).is_err());
        let mut caller = emitter::emit(&a).unwrap();
        caller.bytes[caller.calls[7].opcode + 1] = 1;
        assert!(bind(&caller, &callback).is_err());
        let mut caller = emitter::emit(&a).unwrap();
        caller.calls.swap(3, 4);
        assert!(bind(&caller, &callback).is_err());
        let mut caller = emitter::emit(&a).unwrap();
        caller.descriptor.state_types[1] = rable_semantics::StreamFixtureScalar::U8;
        assert!(bind(&caller, &callback).is_err());
    }
}

// Separate test-only mixed nominal + nonempty fixed by-value aggregate ABI.
// First envelope: real stack packet 7..13 words, original scalar root,
// no shared/exclusive references, dynamic indices, partial writes or widening
// of any existing local-only nominal, register or Stack32 route.
use super::*;
use crate::o0::ordinary_nominal_source_model::model_experimental_own_o0_nominal_call_source;

fn signature(f: &Function) -> Result<usize, String> {
    let width = |t: &Ty| -> Result<usize, String> {
        if matches!(t,Ty::Array(elem,n) if WordKind::from_ty(elem).is_ok() && *n>16) {
            return Err(err("mixed by-value scalar array outside original ABI"));
        }
        Ok(LocalMode::CopyLocals.shape(t)?.words)
    };
    width(&f.ret)?;
    let mut total = usize::from(matches!(
        f.ret,
        Ty::Sum { .. } | Ty::Array(..) | Ty::Record { .. }
    ));
    let mut formals = BTreeSet::new();
    for &p in &f.params {
        let local = f
            .locals
            .get(p)
            .ok_or_else(|| err("mixed by-value original formal absent"))?;
        if local.mutable || !formals.insert(p) {
            return Err(err("mixed by-value original formal mode/identity"));
        }
        total = total
            .checked_add(width(&local.ty)?)
            .filter(|n| *n <= 13)
            .ok_or_else(|| err("mixed by-value original Stack13 width exceeded"))?;
    }
    if total != crate::signature_words(f)? {
        return Err(err("mixed by-value source/legacy signature width differs"));
    }
    Ok(total)
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct Selected {
    widths: Vec<usize>,
    live: Vec<(usize, usize, usize, usize, usize)>,
}
fn select(proof: &VerifiedProgram) -> Result<Selected, String> {
    // Test-only original admission cross-check: this profile must not claim
    // original native coverage for a verified but native-rejected contract
    // (notably whole-record ValueEq). No legacy code generation here.
    crate::graph(proof.program())?;
    let widths = proof
        .program()
        .functions
        .iter()
        .map(signature)
        .collect::<Result<Vec<_>, _>>()?;
    for f in &proof.program().functions {
        for local in &f.locals {
            LocalMode::CopyLocals.shape(&local.ty)?;
        }
    }
    let source =
        model_experimental_own_o0_nominal_call_source(proof).map_err(|why| format!("{why:?}"))?;
    let mut live = vec![];
    for call in source.calls() {
        let words = usize::from(matches!(
            call.result.ty,
            Ty::Sum { .. } | Ty::Array(..) | Ty::Record { .. }
        )) + call
            .arguments
            .iter()
            .map(|arg| arg.words.len())
            .sum::<usize>();
        if widths.get(call.callee) != Some(&words) {
            return Err(err("mixed by-value source call width differs"));
        }
        let nominal = call
            .arguments
            .iter()
            .any(|a| matches!(a.ty, Ty::Enum { .. } | Ty::Sum { .. }));
        let copy = call.arguments.iter().any(|a| is_copy_aggregate(&a.ty));
        if nominal && copy && is_copy_aggregate(&call.result.ty) && (7..=13).contains(&words) {
            // Exact executed original call site and width; not a dead larger
            // declaration or a different scalar-only wide packet.
            live.push((call.caller, call.callee, call.block, call.statement, words));
        }
    }
    if live.is_empty() || live.iter().map(|s| s.4).max() != widths.iter().copied().max() {
        return Err(err(
            "mixed by-value requires live mixed aggregate-return Stack13 call",
        ));
    }
    Ok(Selected { widths, live })
}
// Check the selected source's exact physical ingress, all stored call packets,
// and independent mixed facts before emitting any body and on retained replay.
pub(super) fn validate(
    catalog: &NominalCatalog<'_>,
    proof: &VerifiedProgram,
) -> Result<(), String> {
    let selected = select(proof)?;
    catalog.check(proof)?;
    for (i, f) in proof.program().functions.iter().enumerate() {
        let frame = catalog.frame(i);
        let ingress = Ingress::from_frame(frame)?;
        let width = selected.widths[i];
        if !std::ptr::eq(f, frame.source())
            || !ingress
                .register_ordinals
                .iter()
                .copied()
                .eq(0..width.min(6))
            || !ingress.stack_ordinals.iter().copied().eq(6..width)
        {
            return Err(err("mixed by-value original ingress/width differs"));
        }
    }
    for s in catalog.sites() {
        let caller = catalog.frame(s.caller);
        let callee = catalog.frame(s.callee);
        let packet = Packet::from_site(caller, callee, s)?;
        let original = &caller.source().blocks[s.block].statements[s.statement];
        if !std::ptr::eq(packet.source, original)
            || packet.wire_words != selected.widths[s.callee]
            || !packet
                .register_install
                .iter()
                .copied()
                .eq(0..packet.wire_words.min(6))
            || !packet
                .stack_install
                .iter()
                .copied()
                .eq(6..packet.wire_words)
        {
            return Err(err("mixed by-value original caller/packet differs"));
        }
    }
    for (caller, callee, block, statement, words) in selected.live {
        let s = catalog
            .sites()
            .iter()
            .find(|s| {
                (s.caller, s.callee, s.block, s.statement) == (caller, callee, block, statement)
            })
            .ok_or_else(|| err("mixed by-value original live site absent"))?;
        if s.wire_words != words
            || !matches!(&s.result,SiteResult::Hidden(h) if is_copy_aggregate(h.shape.ty()))
        {
            return Err(err(
                "mixed by-value original hidden aggregate result differs",
            ));
        }
    }
    Ok(())
}
struct Mixed<'p> {
    candidate: Candidate<'p>,
    selection: Selected,
    seal: Vec<u8>,
}
impl<'p> Mixed<'p> {
    fn capture(proof: &'p VerifiedProgram) -> Result<Self, String> {
        let selection = select(proof)?;
        let candidate = Candidate::new_modes_with_boundary(
            proof,
            PacketMode::Narrow,
            LocalMode::CopyLocals,
            CopyBoundary::MixedByValue,
        )?;
        let seal = candidate.image.clone();
        let c = Self {
            candidate,
            selection,
            seal,
        };
        c.observe(proof)?;
        Ok(c)
    }
    fn observe(
        &self,
        proof: &VerifiedProgram,
    ) -> Result<rable_semantics::OrdinaryStackCopyObservation, String> {
        if self.candidate.image != self.seal || select(proof)? != self.selection {
            return Err(err("mixed by-value retained image/selection differs"));
        }
        let mut plan = self
            .candidate
            .geometry_with_boundary(proof, CopyBoundary::MixedByValue)?;
        let (full, expected, traffic) = required(&self.candidate, &mut plan)?;
        compare(&self.seal, &plan, full, &expected, &traffic)
    }
}
const RECORD: &str = r#"
enum M { Empty, Signed(i16), Flag(bool) }
struct Pair { x:i16, peer:i16 }
#[verified] #[total] fn mix(v:M,p0:u64,p:Pair)->Pair ensures{result.x==old(p).x && result.peer==old(p).peer}{return p;}
#[verified] #[total] fn main()->i16 ensures{result==-32768}{
 let m:M=M::Signed(123);let p:Pair=new Pair{x:-32768,peer:77};
 let q:Pair=mix(m,100,p);return q.x;
}
"#;
const ARRAY: &str = r#"
enum M { Empty, Signed(i16), Flag(bool) }
#[verified] #[total] fn mix(v:M,p0:u64,p1:u64,p2:u64,p3:u64,p4:u64,p5:u64,p6:u64,a:[i16;2])->[i16;2] ensures{result[0]==old(a)[0] && result[1]==old(a)[1]}{return a;}
#[verified] #[total] fn main()->i16 ensures{result==-12345}{
 let m:M=M::Flag(true);let a:[i16;2]=[-12345,88];
 let b:[i16;2]=mix(m,100,101,102,103,104,105,106,a);return b[0];
}
"#;
#[test]
fn exact_mixed_byvalue_record_and_array_caller_hidden_result_source_cpu_no_launch() {
    for (src, width, full, peer, nominal) in [
        (RECORD, 7, (-32768i64) as u64, 77, [1, 123, 0]),
        (ARRAY, 13, (-12345i64) as u64, 88, [2, 0, 1]),
    ] {
        let p = proof(src);
        let c = Mixed::capture(&p).unwrap();
        let obs = c.observe(&p).unwrap();
        let call = &c.candidate.catalog.source_model().calls()[0];
        assert_eq!(call.arguments[0].words, nominal);
        assert_eq!(call.arguments.last().unwrap().words, [full, peer]);
        assert_eq!(call.result.words, [full, peer]);
        assert!(is_copy_aggregate(&call.result.ty));
        assert_eq!(call.result.ty, call.arguments.last().unwrap().ty);
        assert_eq!(obs.ordinary.elf.exit_arg, full);
        assert_eq!(obs.stack_words.len(), 2 * (width - 6));
        assert_eq!(
            obs.ordinary
                .events
                .iter()
                .filter(|e| matches!(e, Actual::HiddenStore { .. }))
                .count(),
            2
        );
        assert!(
            obs.ordinary
                .events
                .iter()
                .any(|e| matches!(e,Actual::Destination{words,..} if words==&[full,peer]))
        );
        assert_eq!(c.selection.live[0].4, width);
        assert_eq!(c.selection.widths.iter().copied().max(), Some(width));
        // Independent legacy source graph and existing object producer admit
        // these real original signatures. The result is only test evidence.
        let graph = crate::graph(p.program()).unwrap();
        let old = crate::object_for_graph(
            p.program(),
            graph,
            crate::NativeTarget::Linux,
            |name, id| p.check_proved(name, id),
            |name, block| p.block_unreachable(name, block),
        )
        .unwrap();
        assert_eq!(&old[..4], b"\x7fELF");
        assert!(c.observe(&proof(src)).is_err());
        assert!(c.candidate.geometry(&p).is_err());
        assert!(Candidate::new_modes(&p, PacketMode::Narrow, LocalMode::CopyLocals).is_err());
    }
}
#[test]
fn exact_mixed_byvalue_peer_stack_mutations_same_full_result_and_unsupported_shapes() {
    for (src, width) in [(RECORD, 7), (ARRAY, 13)] {
        let p = proof(src);
        let mut h = Mixed::capture(&p).unwrap();
        let c = &mut h.candidate;
        let mut plan = c
            .geometry_with_boundary(&p, CopyBoundary::MixedByValue)
            .unwrap();
        let (full, expected, traffic) = required(c, &mut plan).unwrap();
        compare(&c.image, &plan, full, &expected, &traffic).unwrap();
        let site = c
            .catalog
            .sites()
            .iter()
            .find(|s| s.wire_words == width)
            .unwrap();
        let call = &c.frames[site.caller].calls[&(site.block, site.statement)];
        let range = c
            .ranges
            .iter()
            .find(|r| r.function.index() == site.caller)
            .unwrap();
        let f = c.catalog.frame(site.caller);
        let ordinal = width - 1;
        let at = range.start + call.opcode - 42 - 14 * (width - ordinal);
        let original = f.staging(ordinal).unwrap().displacement();
        let replacement = f.staging(ordinal - 1).unwrap().displacement();
        let mut raw = c.text.bytes.clone();
        assert_eq!(&raw[at..at + 3], &[0x48, 0x8b, 0x85]);
        assert_eq!(&raw[at + 3..at + 7], &original.to_le_bytes());
        raw[at + 3..at + 7].copy_from_slice(&replacement.to_le_bytes());
        c.text = Text::new(raw, 0).unwrap();
        c.image = image(&c.text).unwrap();
        h.seal = c.image.clone();
        assert_eq!(
            rable_semantics::model_linux_elf(&h.seal, FUEL)
                .unwrap()
                .exit_arg,
            full
        );
        assert!(
            c.geometry_with_boundary(&p, CopyBoundary::MixedByValue)
                .is_ok()
        );
        assert!(compare(&h.seal, &plan, full, &expected, &traffic).is_err());
        assert!(h.observe(&p).is_err());
    }
    // Real original proved out-of-scope sources, no attempt to widen local
    // access or fabricate a reference as a Copy word.
    let empty = RECORD.replace(
        "let m:M=M::Signed(123);",
        "let empty:[i16;0]=[];let m:M=M::Signed(123);",
    );
    assert!(Mixed::capture(&proof(&empty)).is_err());
    let partial = RECORD.replace(
        "let p:Pair=new Pair{x:-32768,peer:77};",
        "let mut p:Pair=new Pair{x:-32768,peer:77};p.peer=78;",
    );
    assert!(Mixed::capture(&proof(&partial)).is_err());
    let dynamic = ARRAY.replace("return b[0];", "let i:u64=0;return b[i];");
    assert!(Mixed::capture(&proof(&dynamic)).is_err());
    let borrowed=ARRAY.replace("#[verified] #[total] fn main()", "#[verified] #[total] fn read(a:&[i16;2])->i16 ensures{result==old(*a)[0]}{return (*a)[0];} #[verified] #[total] fn main()").replace("return b[0];","return read(&b);");
    assert!(Mixed::capture(&proof(&borrowed)).is_err());
    let owned_equality = RECORD.replace(
        "ensures{result.x==old(p).x && result.peer==old(p).peer}",
        "ensures{result==old(p)}",
    );
    let p = proof(&owned_equality);
    assert!(crate::graph(p.program()).is_err());
    assert!(
        Mixed::capture(&p)
            .err()
            .unwrap()
            .contains("owned value equality is proof-only")
    );
    let array_equality = ARRAY.replace(
        "ensures{result[0]==old(a)[0] && result[1]==old(a)[1]}",
        "ensures{result==old(a)}",
    );
    let diagnostics = rable_mir::lower(&rable_syntax::parse(&array_equality).unwrap()).unwrap_err();
    assert!(diagnostics.iter().any(|d| {
        d.message
            .contains("Eq cannot compare or compute values of type Array")
    }));
    assert!(Mixed::capture(&proof(SOURCE)).is_err());
    // The identical live mixed packet without a true stack lane is outside
    // this first private envelope, not rerouted to the old register model.
    let register = RECORD
        .replace(",p0:u64,p:Pair", ",p:Pair")
        .replace("mix(m,100,p)", "mix(m,p)");
    assert!(Mixed::capture(&proof(&register)).is_err());
}

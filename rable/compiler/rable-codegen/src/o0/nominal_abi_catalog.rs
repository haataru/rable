//! Private nominal call ABI prerequisite. Reuse the real ordinary frame
//! allocator and stack packet checker under a distinct sealed shape mode.
//! No machine bytes: expression scratch is deliberately zero in this
//! transport-only catalog, and a future body lowerer must rederive its frame.
use super::{
    stack_packet::{Ingress, Packet},
    *,
};
use crate::o0::ordinary_nominal_source_model::{
    NominalSourceCall, OwnO0NominalCallSourceModel, model_experimental_own_o0_nominal_call_source,
};

#[derive(Clone, Debug, Eq, PartialEq)]
struct LaneFact {
    ordinal: usize,
    ty: Ty,
    projection: usize,
    word: u64,
    position: WirePosition,
    stage: i32,
    outgoing: Option<i32>,
    home: i32,
}
#[derive(Clone, Debug, Eq, PartialEq)]
enum ReturnFact {
    Scalar {
        ty: Ty,
        word: u64,
        destination: i32,
    },
    Hidden {
        ty: Ty,
        words: Vec<u64>,
        pointer_stage: i32,
        pointer_spill: i32,
        base: i32,
        buffer: Vec<i32>,
        capture: Vec<i32>,
        destination: Vec<i32>,
    },
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct ObservedPacket {
    original: NominalSourceCall,
    wire_words: usize,
    caller_frame: u32,
    callee_frame: u32,
    lanes: Vec<LaneFact>,
    register_order: Vec<usize>,
    stack_order: Vec<usize>,
    result: ReturnFact,
}
fn packet(c: &Catalog<'_>, source: &NominalSourceCall) -> Result<ObservedPacket, String> {
    let mut sites = c.sites.iter().filter(|s| {
        (s.caller, s.callee, s.block, s.statement)
            == (source.caller, source.callee, source.block, source.statement)
    });
    let site = sites
        .next()
        .ok_or_else(|| err("nominal original call site absent"))?;
    if sites.next().is_some() {
        return Err(err("duplicate nominal original call site"));
    }
    let caller = &c.frames[site.caller];
    let callee = &c.frames[site.callee];
    let actual = Packet::from_site(caller, callee, site)?;
    let ingress = Ingress::from_frame(callee)?;
    if !std::ptr::eq(actual.caller, caller.source())
        || !std::ptr::eq(actual.callee, callee.source())
        || !std::ptr::eq(ingress.source, callee.source())
        || source.arguments.len() != site.arguments.len()
    {
        return Err(err("nominal packet source identity"));
    }
    let mut lanes = Vec::new();
    let first = usize::from(actual.hidden.is_some());
    let mut ordinal = first;
    for (a, value) in site.arguments.iter().zip(&source.arguments) {
        if a.shape.ty() != &value.ty || a.first_wire != ordinal {
            return Err(err("nominal argument source type/ordinal"));
        }
        a.shape.require_nominal_words(&value.words)?;
        for (i, &word) in value.words.iter().enumerate() {
            let t = actual
                .transfers
                .get(ordinal - first)
                .ok_or_else(|| err("nominal original transfer absent"))?;
            let pos = if ordinal < 6 {
                WirePosition::Register(ordinal)
            } else {
                WirePosition::Stack {
                    caller_rsp_offset: 8 * (ordinal - 6),
                    callee_rbp_offset: 16 + 8 * (ordinal - 6),
                }
            };
            let home = callee.local_word(a.formal, i)?;
            if t.incoming.ordinal != ordinal
                || t.incoming.kind != a.shape.lanes()[i]
                || t.incoming.position != pos
                || t.incoming.home != home
                || t.stage != caller.staging(ordinal)?
                || t.outgoing
                    != if ordinal < 6 {
                        None
                    } else {
                        Some(caller.outgoing_word(ordinal)?)
                    }
            {
                return Err(err("nominal original physical transfer differs"));
            }
            lanes.push(LaneFact {
                ordinal,
                ty: value.ty.clone(),
                projection: i,
                word,
                position: pos,
                stage: t.stage.displacement(),
                outgoing: t.outgoing.map(|s| s.displacement()),
                home: home.displacement(),
            });
            ordinal += 1;
        }
    }
    if ordinal != actual.wire_words
        || actual.transfers.len() != ordinal - first
        || actual.register_install != (0..ordinal.min(6)).collect::<Vec<_>>()
        || actual.stack_install != (6..ordinal).collect::<Vec<_>>()
    {
        return Err(err("nominal original complete register/stack chronology"));
    }
    let expected = &source.result;
    if expected.ty != callee.source.ret
        || caller.local_shape(site.destination)?.ty() != &expected.ty
    {
        return Err(err("nominal return exact source type"));
    }
    CopyShape::new_nominal_boundary(&expected.ty)?.require_nominal_words(&expected.words)?;
    let result = match (&actual.hidden, &actual.scalar) {
        (None, Some((_, dest))) if expected.words.len() == 1 => ReturnFact::Scalar {
            ty: expected.ty.clone(),
            word: expected.words[0],
            destination: dest.displacement(),
        },
        (Some(h), None)
            if h.shape.ty() == &expected.ty
                && h.buffer.len() == expected.words.len()
                && h.capture.len() == expected.words.len()
                && h.destination.len() == expected.words.len() =>
        {
            ReturnFact::Hidden {
                ty: expected.ty.clone(),
                words: expected.words.clone(),
                pointer_stage: h.pointer_stage.displacement(),
                pointer_spill: h.pointer_spill.displacement(),
                base: h.base.displacement(),
                buffer: h.buffer.iter().map(|s| s.displacement()).collect(),
                capture: h.capture.iter().map(|s| s.displacement()).collect(),
                destination: h.destination.iter().map(|s| s.displacement()).collect(),
            }
        }
        _ => return Err(err("nominal return carrier shape")),
    };
    Ok(ObservedPacket {
        original: source.clone(),
        wire_words: ordinal,
        caller_frame: caller.layout().frame_bytes(),
        callee_frame: callee.layout().frame_bytes(),
        lanes,
        register_order: actual.register_install,
        stack_order: actual.stack_install,
        result,
    })
}
pub(in crate::o0) struct NominalCatalog<'p> {
    proof: &'p VerifiedProgram,
    source: OwnO0NominalCallSourceModel<'p>,
    geometry: Catalog<'p>,
    packets: Vec<ObservedPacket>,
    scratch: Vec<usize>,
}
impl<'p> NominalCatalog<'p> {
    #[cfg(test)]
    fn new(proof: &'p VerifiedProgram) -> Result<Self, String> {
        Self::new_with_scratch(proof, &vec![0; proof.program().functions.len()])
    }
    pub(in crate::o0) fn new_with_scratch(
        proof: &'p VerifiedProgram,
        scratch: &[usize],
    ) -> Result<Self, String> {
        let source = model_experimental_own_o0_nominal_call_source(proof)
            .map_err(|why| format!("{why:?}"))?;
        let geometry = catalog_mode(proof.program(), scratch, ShapeMode::Nominal)?;
        // Static packet and ingress bind every stored site, including dead.
        for f in &geometry.frames {
            Ingress::from_frame(f)?;
        }
        for s in &geometry.sites {
            Packet::from_site(&geometry.frames[s.caller], &geometry.frames[s.callee], s)?;
        }
        let packets = source
            .calls()
            .iter()
            .map(|s| packet(&geometry, s))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            proof,
            source,
            geometry,
            packets,
            scratch: scratch.to_vec(),
        })
    }
    pub(in crate::o0) fn check(&self, proof: &VerifiedProgram) -> Result<(), String> {
        if !std::ptr::eq(self.proof, proof) {
            return Err(err("detached original nominal ABI proof"));
        }
        self.source
            .check_binding(proof)
            .map_err(|why| format!("{why:?}"))?;
        for f in &self.geometry.frames {
            Ingress::from_frame(f)?;
        }
        for s in &self.geometry.sites {
            Packet::from_site(
                &self.geometry.frames[s.caller],
                &self.geometry.frames[s.callee],
                s,
            )?;
        }
        let fresh = NominalCatalog::new_with_scratch(proof, &self.scratch)?;
        let held = self
            .source
            .calls()
            .iter()
            .map(|s| packet(&self.geometry, s))
            .collect::<Result<Vec<_>, _>>()?;
        if self.packets != fresh.packets || self.packets != held {
            return Err(err("nominal ABI fresh exact packet differs"));
        }
        Ok(())
    }
    #[cfg(feature = "own-o0-nominal-call-emit")]
    pub(in crate::o0) fn frame(&self, id: usize) -> &CopyCallFrame<'p> {
        &self.geometry.frames[id]
    }
    #[cfg(feature = "own-o0-nominal-call-emit")]
    pub(in crate::o0) fn sites(&self) -> &[CallSite<'p>] {
        &self.geometry.sites
    }
    #[cfg(feature = "own-o0-nominal-call-emit")]
    pub(in crate::o0) fn entry(&self) -> usize {
        self.geometry.entry
    }
    #[cfg(feature = "own-o0-nominal-call-emit")]
    pub(in crate::o0) fn source_model(&self) -> &OwnO0NominalCallSourceModel<'p> {
        &self.source
    }
}

#[cfg(test)]
pub(in crate::o0) const SOURCE: &str = r#"
enum M { Empty, Signed(i16), Flag(bool) }
enum N { Empty, Signed(i16), Flag(bool) }
enum Color { Red, Blue }
#[verified] #[total] fn echo(a:M,b:N,c:u64,d:Color)->M {return a;}
#[verified] #[total] fn color(c:Color)->Color{return c;}
#[verified] #[total] fn main()->u8 ensures{result==42}{
 let a:M=M::Signed(-32768);let b:N=N::Flag(true);let c:Color=Color::Blue;
 let a2:M=echo(a,b,0,c);let c2:Color=color(c);return 42;
}
"#;
#[test]
fn exact_nominal_call_catalog_reg_stack_hidden_active_words_no_emission() {
    let p = rable_mir::lower(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let proof = rable_logic::verify(&p).verified.unwrap();
    let c = NominalCatalog::new(&proof).unwrap();
    c.check(&proof).unwrap();
    assert!(CopyCallPlan::from_proof(&proof, &[0, 0, 0]).is_err());
    let site = &c.packets[0];
    assert_eq!(site.wire_words, 9);
    assert_eq!(site.register_order, [0, 1, 2, 3, 4, 5]);
    assert_eq!(site.stack_order, [6, 7, 8]);
    assert_eq!(
        site.lanes.iter().map(|l| l.word).collect::<Vec<_>>(),
        [1, (-32768i64) as u64, 0, 2, 0, 1, 0, 1]
    );
    assert_ne!(site.lanes[0].ty, site.lanes[3].ty);
    assert!(matches!(&site.result,ReturnFact::Hidden{words,..} if words==&[1,(-32768i64)as u64,0]));
    assert!(matches!(
        &c.packets[1].result,
        ReturnFact::Scalar { word: 1, .. }
    ));
    let detached = rable_logic::verify(&p).verified.unwrap();
    assert!(c.check(&detached).is_err());
}
#[test]
fn exact_nominal_call_catalog_refuses_wrong_tag_inactive_type_and_slot_no_emission() {
    let p = rable_mir::lower(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
    let proof = rable_logic::verify(&p).verified.unwrap();
    let mut c = NominalCatalog::new(&proof).unwrap();
    let call = &c.source.calls()[0];
    for (lane, word) in [(0, 9), (2, 1)] {
        let mut bad = call.clone();
        bad.arguments[0].words[lane] = word;
        assert!(packet(&c.geometry, &bad).is_err());
    }
    let mut bad = call.clone();
    bad.arguments[0].ty = call.arguments[1].ty.clone();
    assert!(packet(&c.geometry, &bad).is_err());
    let index = c
        .geometry
        .sites
        .iter()
        .position(|s| s.caller == call.caller && s.callee == call.callee)
        .unwrap();
    let s = &mut c.geometry.sites[index];
    let lane = &mut s.arguments[2].lanes[0];
    lane.outgoing = None;
    assert!(c.check(&proof).is_err());
}

//! Original verified one-byte stdio source plan for own O0. No native
//! object, synthetic canonical resource graph, generated host process,
//! lookup-table callback or new public effect admission.
use super::{
    asm::{FrameLayout, StackSlot},
    wide_call_catalog::selected_ids,
};
use rable_logic::{
    ProofNormalObservation, ProofReadOutcome, ProofValue, ProofWriteObservation, VerifiedProgram,
    VerifiedPureByteIo,
};
use rable_mir::{
    Function, Statement, Ty,
    byte_buffer::{Exit, LocalType, Operand},
    pure_byte_io::{MAX_PATH_STEPS, Op, PureByteIo},
};
use rable_semantics::{Outcome, Value, byte_buffer_cfg as ref_cfg, execute, pure_byte_io::observe};
use std::collections::{BTreeMap, BTreeSet};

type R<T> = Result<T, String>;
fn err(why: &str) -> String {
    format!("private byte stdio O0 source plan: {why}")
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Site {
    pub(super) block: usize,
    pub(super) operation: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum EffectSite {
    /// Actual fixed runtime reply RAX in 0..257 inclusive.
    Read {
        site: Site,
        byte: usize,
        status: usize,
    },
    /// Actual selected original ordinary callback, full RAX status and RDX value.
    Callback {
        site: Site,
        input: usize,
        dest: usize,
        helper: usize,
    },
    /// Actual runtime status RAX 0 or -1; no write on EOF/error path.
    Write {
        site: Site,
        byte: usize,
        success: usize,
    },
}
impl EffectSite {
    pub(super) fn signature(self) -> (&'static str, usize, usize) {
        match self {
            Self::Read { .. } => ("rable_io_read_byte", 0, 1),
            Self::Callback { .. } => ("rable_entry_scalar", 1, 2),
            Self::Write { .. } => ("rable_io_write_byte", 1, 1),
        }
    }
}
/// Runtime domains only. These helpers never perform an actual I/O or call.
pub(super) fn decode_read(raw: u64) -> R<(u8, u8)> {
    match raw {
        0..=255 => Ok((raw as u8, 0)),
        256 => Ok((0, 1)),
        257 => Ok((0, 2)),
        _ => Err(err("unexpected full-word read status")),
    }
}
pub(super) fn decode_callback(status: u64, value: u64) -> R<u8> {
    if status != 0 {
        return Err(err("checked helper failed"));
    }
    u8::try_from(value).map_err(|_| err("noncanonical full helper byte"))
}
pub(super) fn decode_write(raw: u64) -> R<bool> {
    match raw {
        0 => Ok(true),
        u64::MAX => Ok(false),
        _ => Err(err("unexpected full-word write status")),
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct OrdinarySite {
    pub(super) caller: usize,
    pub(super) block: usize,
    pub(super) statement: usize,
    pub(super) callee: usize,
    pub(super) destination: usize,
}
#[derive(Debug)]
pub(super) struct Callback<'p> {
    proof: &'p VerifiedProgram,
    selected: usize,
    function: &'p Function,
    closure: BTreeSet<usize>,
    calls: Vec<OrdinarySite>,
}
impl<'p> Callback<'p> {
    pub(super) fn proof(&self) -> &'p VerifiedProgram {
        self.proof
    }
    pub(super) fn selected(&self) -> usize {
        self.selected
    }
    pub(super) fn function(&self) -> &'p Function {
        self.function
    }
    pub(super) fn closure(&self) -> &BTreeSet<usize> {
        &self.closure
    }
    pub(super) fn calls(&self) -> &[OrdinarySite] {
        &self.calls
    }
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct ByteTrace {
    pub(super) observation: ProofNormalObservation,
    pub(super) path: Vec<Site>,
    pub(super) effects: Vec<EffectSite>,
}
#[derive(Debug)]
pub(super) struct ByteStdioPlan<'p> {
    proof: &'p VerifiedPureByteIo,
    callback: Callback<'p>,
    layout: FrameLayout,
    order: Vec<usize>,
    effects: Vec<EffectSite>,
    traces: Vec<ByteTrace>,
}
impl<'p> ByteStdioPlan<'p> {
    pub(super) fn proof(&self) -> &'p VerifiedPureByteIo {
        self.proof
    }
    pub(super) fn body(&self) -> &'p PureByteIo {
        self.proof.plan()
    }
    pub(super) fn callback(&self) -> &Callback<'p> {
        &self.callback
    }
    pub(super) fn layout(&self) -> FrameLayout {
        self.layout
    }
    pub(super) fn order(&self) -> &[usize] {
        &self.order
    }
    pub(super) fn effects(&self) -> &[EffectSite] {
        &self.effects
    }
    pub(super) fn traces(&self) -> &[ByteTrace] {
        &self.traces
    }
    pub(super) fn role(&self, id: usize) -> R<StackSlot> {
        if id >= self.body().locals().len() {
            return Err(err("original local outside frame"));
        }
        self.layout.slot(id).map_err(|why| format!("{why:?}"))
    }
    pub(super) fn scratch(&self) -> StackSlot {
        self.layout
            .slot(self.body().locals().len())
            .expect("validated frame scratch")
    }
}
fn successors(exit: &Exit) -> R<Vec<usize>> {
    Ok(match *exit {
        Exit::Goto(n) => vec![n],
        Exit::Branch {
            then_block,
            else_block,
            ..
        } if then_block == else_block => vec![then_block],
        Exit::Branch {
            then_block,
            else_block,
            ..
        } => vec![then_block, else_block],
        Exit::Return(Some(_)) => vec![],
        _ => return Err(err("unsupported source exit")),
    })
}
fn order(body: &PureByteIo) -> R<Vec<usize>> {
    fn visit(body: &PureByteIo, b: usize, state: &mut [u8], post: &mut Vec<usize>) -> R<()> {
        match state.get(b) {
            Some(2) => return Ok(()),
            Some(0) => {}
            _ => return Err(err("invalid/cyclic original CFG")),
        }
        state[b] = 1;
        for n in successors(&body.blocks()[b].exit)? {
            visit(body, n, state, post)?;
        }
        state[b] = 2;
        post.push(b);
        Ok(())
    }
    let mut state = vec![0; body.blocks().len()];
    let mut post = vec![];
    visit(body, body.entry(), &mut state, &mut post)?;
    for b in 0..state.len() {
        if state[b] == 0 {
            visit(body, b, &mut state, &mut vec![])?;
        }
    }
    post.reverse();
    Ok(post)
}
fn local(body: &PureByteIo, id: usize) -> R<LocalType> {
    body.locals()
        .get(id)
        .copied()
        .ok_or_else(|| err("source local absent"))
}
fn operand(body: &PureByteIo, v: Operand) -> R<LocalType> {
    Ok(match v {
        Operand::Local(id) => local(body, id)?,
        Operand::U8(_) => LocalType::U8,
        Operand::U64(_) => LocalType::U64,
        Operand::Bool(_) => LocalType::Bool,
    })
}
fn effects(body: &PureByteIo, order: &[usize]) -> R<Vec<EffectSite>> {
    let mut sites = vec![];
    let mut seen = BTreeSet::new();
    for (block, b) in body.blocks().iter().enumerate() {
        for (operation, op) in b.ops.iter().enumerate() {
            let site = Site { block, operation };
            let effect = match *op {
                Op::Assign { dest, value } if local(body, dest)? == operand(body, value)? => None,
                Op::Eq { dest, left, right }
                    if local(body, dest)? == LocalType::Bool
                        && operand(body, left)? == operand(body, right)? =>
                {
                    None
                }
                Op::Read { byte, status }
                    if byte != status
                        && local(body, byte)? == LocalType::U8
                        && local(body, status)? == LocalType::U8 =>
                {
                    Some((0, EffectSite::Read { site, byte, status }))
                }
                Op::Call {
                    dest,
                    input,
                    helper,
                } if helper == body.helper_index()
                    && local(body, dest)? == LocalType::U8
                    && local(body, input)? == LocalType::U8 =>
                {
                    Some((
                        1,
                        EffectSite::Callback {
                            site,
                            input,
                            dest,
                            helper,
                        },
                    ))
                }
                Op::Write { byte, success }
                    if local(body, byte)? == LocalType::U8
                        && local(body, success)? == LocalType::Bool =>
                {
                    Some((
                        2,
                        EffectSite::Write {
                            site,
                            byte,
                            success,
                        },
                    ))
                }
                _ => return Err(err("original scalar/effect operation role type differs")),
            };
            if let Some((kind, effect)) = effect {
                if !order.contains(&block) || !seen.insert(kind) {
                    return Err(err("duplicate/dead original effect"));
                }
                sites.push(effect);
            }
        }
        match b.exit {
            Exit::Branch { condition, .. } if operand(body, condition)? == LocalType::Bool => {}
            Exit::Goto(_) => {}
            Exit::Return(Some(v)) if operand(body, v)? == LocalType::U8 => {}
            _ => return Err(err("original branch/return type differs")),
        }
    }
    if seen != [0, 1, 2].into() {
        return Err(err("exact one read, callback and write required"));
    }
    Ok(sites)
}
fn scalar_ty(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Bool | Ty::U8 | Ty::U16 | Ty::U32 | Ty::U64 | Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64
    )
}
fn callback(proof: &VerifiedPureByteIo) -> R<Callback<'_>> {
    let body = proof.plan();
    let ordinary = proof.ordinary_proof();
    if ordinary.program() != body.ordinary() {
        return Err(err("exact ordinary proof differs from sealed source"));
    }
    let selected = body.helper_index();
    let checked = body.checked_helper()?;
    let function = &ordinary.program().functions[selected];
    if checked != function
        || function.params.len() != 1
        || function.ret != Ty::U8
        || function.locals[function.params[0]].ty != Ty::U8
    {
        return Err(err("selected exact callback u8->u8 identity differs"));
    }
    let closure = selected_ids(ordinary, selected)?;
    let names = ordinary
        .program()
        .functions
        .iter()
        .enumerate()
        .map(|(i, f)| (f.name.as_str(), i))
        .collect::<BTreeMap<_, _>>();
    let mut calls = vec![];
    let mut edges = BTreeMap::<usize, BTreeSet<usize>>::new();
    for &id in &closure {
        let f = &ordinary.program().functions[id];
        if !f.verified
            || !f.total
            || !scalar_ty(&f.ret)
            || f.locals.iter().any(|l| !scalar_ty(&l.ty))
        {
            return Err(err(
                "selected ordinary scalar closure outside first O0 callback scope",
            ));
        }
        for (block, b) in f.blocks.iter().enumerate() {
            for (statement, s) in b.statements.iter().enumerate() {
                match s {
                    Statement::Call {
                        function: name,
                        args,
                        dest,
                    } => {
                        let callee = *names
                            .get(name.as_str())
                            .ok_or_else(|| err("selected original callee absent"))?;
                        let target = &ordinary.program().functions[callee];
                        if !closure.contains(&callee)
                            || args.len() != target.params.len()
                            || args.len() > 6
                            || f.locals.get(*dest).is_none_or(|l| l.ty != target.ret)
                            || args
                                .iter()
                                .zip(&target.params)
                                .any(|(a, &p)| target.locals.get(p).is_none_or(|l| l.ty != a.ty))
                        {
                            return Err(err(
                                "selected callback original argument/return type differs",
                            ));
                        }
                        edges.entry(id).or_default().insert(callee);
                        calls.push(OrdinarySite {
                            caller: id,
                            block,
                            statement,
                            callee,
                            destination: *dest,
                        });
                    }
                    Statement::Check { id: check, .. }
                        if !ordinary.check_proved(&f.name, *check)
                            && !ordinary.block_unreachable(&f.name, block) =>
                    {
                        return Err(err("unproved original callback check"));
                    }
                    _ => {}
                }
            }
        }
    }
    fn visit(
        id: usize,
        edges: &BTreeMap<usize, BTreeSet<usize>>,
        active: &mut BTreeSet<usize>,
        done: &mut BTreeSet<usize>,
    ) -> R<()> {
        if done.contains(&id) {
            return Ok(());
        }
        if !active.insert(id) {
            return Err(err(
                "recursive original callback closure outside first O0 route",
            ));
        }
        if let Some(children) = edges.get(&id) {
            for &c in children {
                visit(c, edges, active, done)?;
            }
        }
        active.remove(&id);
        done.insert(id);
        Ok(())
    }
    visit(selected, &edges, &mut BTreeSet::new(), &mut BTreeSet::new())?;
    Ok(Callback {
        proof: ordinary,
        selected,
        function,
        closure,
        calls,
    })
}
fn trace(
    body: &PureByteIo,
    cb: &Callback<'_>,
    input: ProofReadOutcome,
    write_success: bool,
) -> R<ByteTrace> {
    fn value(state: &[Option<Operand>], v: Operand) -> R<Operand> {
        if let Operand::Local(id) = v {
            state
                .get(id)
                .copied()
                .flatten()
                .ok_or_else(|| err("read uninitialized exact scalar local"))
        } else {
            Ok(v)
        }
    }
    let mut state = vec![None; body.locals().len()];
    let mut block = body.entry();
    let mut fuel = MAX_PATH_STEPS;
    let mut used = vec![];
    let mut path = vec![];
    let mut read = None;
    let mut mapped = None;
    let mut write = None;
    loop {
        let b = body
            .blocks()
            .get(block)
            .ok_or_else(|| err("path outside original CFG"))?;
        for (operation, op) in b.ops.iter().enumerate() {
            fuel = fuel
                .checked_sub(1)
                .ok_or_else(|| err("original finite path budget"))?;
            let site = Site { block, operation };
            path.push(site);
            match *op {
                Op::Assign { dest, value: v } => state[dest] = Some(value(&state, v)?),
                Op::Eq { dest, left, right } => {
                    state[dest] = Some(Operand::Bool(value(&state, left)? == value(&state, right)?))
                }
                Op::Read { byte, status } => {
                    if read.replace(input).is_some() {
                        return Err(err("repeated original read"));
                    }
                    let (data, code) = decode_read(match input {
                        ProofReadOutcome::Byte(n) => u64::from(n),
                        ProofReadOutcome::Eof => 256,
                        ProofReadOutcome::Error => 257,
                    })?;
                    state[byte] = Some(Operand::U8(data));
                    state[status] = Some(Operand::U8(code));
                    used.push(EffectSite::Read { site, byte, status });
                }
                Op::Call {
                    dest,
                    input: source_local,
                    helper,
                } => {
                    let Operand::U8(n) = value(&state, Operand::Local(source_local))? else {
                        return Err(err("callback actual local not byte"));
                    };
                    if helper != cb.selected()
                        || read != Some(ProofReadOutcome::Byte(n))
                        || mapped.is_some()
                        || write.is_some()
                    {
                        return Err(err("callback not tied to actual read"));
                    }
                    let Outcome::Returned(Value::U8(out)) = execute(
                        cb.proof().program(),
                        &cb.function().name,
                        &[Value::U8(n)],
                        100_000,
                    ) else {
                        return Err(err("actual ordinary callback did not return byte"));
                    };
                    let out = decode_callback(0, u64::from(out))?;
                    mapped = Some(out);
                    state[dest] = Some(Operand::U8(out));
                    used.push(EffectSite::Callback {
                        site,
                        input: source_local,
                        dest,
                        helper,
                    });
                }
                Op::Write { byte, success } => {
                    let Operand::U8(n) = value(&state, Operand::Local(byte))? else {
                        return Err(err("write actual local not byte"));
                    };
                    if mapped != Some(n) || write.is_some() {
                        return Err(err("write not actual callback result"));
                    }
                    let success_value = decode_write(if write_success { 0 } else { u64::MAX })?;
                    write = Some(ProofWriteObservation {
                        byte: n,
                        success: success_value,
                    });
                    state[success] = Some(Operand::Bool(success_value));
                    used.push(EffectSite::Write {
                        site,
                        byte,
                        success,
                    });
                }
            }
        }
        fuel = fuel
            .checked_sub(1)
            .ok_or_else(|| err("original finite path budget"))?;
        block = match b.exit {
            Exit::Goto(next) => next,
            Exit::Branch {
                condition,
                then_block,
                else_block,
            } => match value(&state, condition)? {
                Operand::Bool(true) => then_block,
                Operand::Bool(false) => else_block,
                _ => return Err(err("branch noncanonical")),
            },
            Exit::Return(Some(v)) => {
                let Operand::U8(ret) = value(&state, v)? else {
                    return Err(err("return noncanonical"));
                };
                let expected = match input {
                    ProofReadOutcome::Byte(_) => {
                        if write_success {
                            0
                        } else {
                            3
                        }
                    }
                    ProofReadOutcome::Eof => 1,
                    ProofReadOutcome::Error => 2,
                };
                if read != Some(input)
                    || ret != expected
                    || !body.allowed_returns().contains(&Some(Operand::U8(ret)))
                    || match input {
                        ProofReadOutcome::Byte(_) => {
                            mapped.is_none() || write.is_none() || used.len() != 3
                        }
                        _ => mapped.is_some() || write.is_some() || used.len() != 1,
                    }
                {
                    return Err(err(
                        "completed source path violates original effect relation",
                    ));
                }
                return Ok(ByteTrace {
                    observation: ProofNormalObservation {
                        read,
                        write,
                        return_value: ProofValue::U8(ret),
                    },
                    path,
                    effects: used,
                });
            }
            _ => return Err(err("unsupported source path exit")),
        };
    }
}
pub(super) fn plan_byte_stdio(proof: &VerifiedPureByteIo) -> R<ByteStdioPlan<'_>> {
    let body = proof.plan();
    if body.locals().is_empty()
        || body.locals().len() > 256
        || body.blocks().is_empty()
        || body.blocks().len() > 256
        || body
            .locals()
            .iter()
            .any(|t| !matches!(t, LocalType::U8 | LocalType::U64 | LocalType::Bool))
        || body.blocks().iter().map(|b| b.ops.len()).sum::<usize>() > 4096
        || proof.normal_paths() != 514
    {
        return Err(err("outside original closed one-byte proof extent"));
    }
    let callback = callback(proof)?;
    let order = order(body)?;
    let effects = effects(body, &order)?;
    let layout = FrameLayout::new(body.locals().len() + 1).map_err(|why| format!("{why:?}"))?;
    let cases = (u8::MIN..=u8::MAX)
        .flat_map(|x| {
            [true, false]
                .into_iter()
                .map(move |ok| (ProofReadOutcome::Byte(x), ok))
        })
        .chain([
            (ProofReadOutcome::Eof, false),
            (ProofReadOutcome::Error, false),
        ]);
    let mut traces = vec![];
    for (input, ok) in cases {
        let t = trace(body, &callback, input, ok)?;
        let ref_input = match input {
            ProofReadOutcome::Byte(x) => ref_cfg::ReadOutcome::Byte(x),
            ProofReadOutcome::Eof => ref_cfg::ReadOutcome::Eof,
            ProofReadOutcome::Error => ref_cfg::ReadOutcome::Error,
        };
        let r = observe(body, ref_input, ok).map_err(|why| format!("{why:?}"))?;
        let ProofValue::U8(ret) = t.observation.return_value else {
            return Err(err("source trace result not byte"));
        };
        let actual_write = t.observation.write.map(|w| ref_cfg::WriteObservation {
            byte: w.byte,
            success: w.success,
        });
        if r.read != Some(ref_input)
            || r.write != actual_write
            || r.return_value != ref_cfg::Value::U8(ret)
            || proof
                .observations()
                .iter()
                .filter(|o| **o == t.observation)
                .count()
                != 1
            || t.effects.iter().any(|s| !effects.contains(s))
        {
            return Err(err("original proof/reference/trace observation disagrees"));
        }
        traces.push(t);
    }
    let observed = traces
        .iter()
        .map(|t| t.observation)
        .collect::<BTreeSet<_>>();
    if observed.len() != 514 || observed != proof.observations().iter().copied().collect() {
        return Err(err("incomplete original 514 observations"));
    }
    Ok(ByteStdioPlan {
        proof,
        callback,
        layout,
        order,
        effects,
        traces,
    })
}
#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::verify_pure_byte_io;
    use rable_mir::{
        RawModuleUnit,
        pure_byte_io::{lower_project, lower_source},
    };
    const SOURCE: &str = include_str!("../../../../examples/pure-byte-stdio/main.rb");
    const ROOT: &str = include_str!("../../../../library/uppercase_stdio_example.rb");
    #[test]
    fn exact_existing_source_read_callback_write_and_all_outcomes() {
        let body = lower_source(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
        let proof = verify_pure_byte_io(&body).unwrap();
        let p = plan_byte_stdio(&proof).unwrap();
        assert!(std::ptr::eq(p.proof(), &proof));
        assert!(std::ptr::eq(p.callback().proof(), proof.ordinary_proof()));
        assert_eq!(p.callback().selected(), proof.plan().helper_index());
        assert_eq!(p.callback().function().name, "uppercase_ascii");
        assert_eq!(p.callback().closure(), &[p.callback().selected()].into());
        assert!(p.callback().calls().is_empty());
        assert_eq!(p.order()[0], p.body().entry());
        assert_eq!(p.effects().len(), 3);
        assert!(p.layout().frame_bytes().is_multiple_of(16));
        assert_ne!(p.role(0).unwrap(), p.scratch());
        assert_eq!(p.traces().len(), 514);
        assert_eq!(
            p.traces().iter().filter(|t| t.effects.len() == 3).count(),
            512
        );
        assert_eq!(
            p.traces().iter().filter(|t| t.effects.len() == 1).count(),
            2
        );
    }
    #[test]
    fn modular_callback_uses_original_selected_closure_not_matching_name() {
        let root = ROOT.replace("mod ascii_case;", "mod ascii_case;\nmod other;");
        let helper = r#"#[verified] #[total] fn private_map(x:u8)->u8 ensures{result==255-x}{return 255-x;}
#[verified] #[total] pub fn uppercase_ascii(x:u8)->u8 ensures{result==255-x}{return private_map(x);}"#;
        let other =
            "#[verified] #[total] pub fn uppercase_ascii(x:u8)->u8 ensures{result==x}{return x;}";
        let unit = |path: Vec<String>, source: &str, offset| RawModuleUnit {
            path,
            file: rable_syntax::parse_project_module(source).unwrap(),
            offset,
        };
        let body = lower_project(vec![
            unit(vec![], &root, 0),
            unit(vec!["ascii_case".into()], helper, 10000),
            unit(vec!["other".into()], other, 20000),
        ])
        .unwrap();
        let proof = verify_pure_byte_io(&body).unwrap();
        let p = plan_byte_stdio(&proof).unwrap();
        assert_eq!(p.callback().closure().len(), 2);
        assert_eq!(p.callback().calls().len(), 1);
        assert!(p.callback().function().name.contains("ascii_case"));
        assert_eq!(
            p.traces()
                .iter()
                .find(|t| t.observation.read == Some(ProofReadOutcome::Byte(97))
                    && t.observation.write.is_some_and(|w| w.success))
                .unwrap()
                .observation
                .write
                .unwrap()
                .byte,
            158
        );
    }
    #[test]
    fn runtime_domains_full_word_no_truncation() {
        assert_eq!(decode_read(255).unwrap(), (255, 0));
        assert_eq!(decode_read(256).unwrap(), (0, 1));
        assert_eq!(decode_read(257).unwrap(), (0, 2));
        assert!(decode_read(258).is_err());
        assert!(decode_callback(1, 0).is_err());
        assert!(decode_callback(0, 256).is_err());
        assert!(decode_write(1).is_err());
        assert_eq!(
            EffectSite::Read {
                site: Site {
                    block: 0,
                    operation: 0
                },
                byte: 0,
                status: 1
            }
            .signature(),
            ("rable_io_read_byte", 0, 1)
        );
    }
}

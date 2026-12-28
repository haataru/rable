//! Original conditional aggregate FileFold ingress. Only the exact private
//! scoped proof, original requires and flattened nominal formal homes are
//! accepted. No ordinary VerifiedProgram is created and no body is executed
//! here. Hidden-result transport remains a separate caller/ABI obligation.
use super::{
    asm::{Assembler, Condition as C, Label, Register as G, StackSlot},
    copy_call_abi::{ReturnKind, WirePosition},
    copy_lower::selected::fold,
    file_fold_callback_plan as fc,
    line_contract_emit::condition,
    word_width::{MathValue, Signedness, Width, WordKind},
};
use std::collections::BTreeSet;

type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private conditional fold ingress: {s}")
}
fn asm<T>(r: Result<T, super::asm::AsmError>) -> R<T> {
    r.map_err(|why| format!("{why:?}"))
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum GuardKind {
    Canonical {
        formal: usize,
        lane: usize,
        source_word: usize,
        kind: WordKind,
    },
    Requires {
        index: usize,
    },
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Guard {
    pub(super) kind: GuardKind,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) failure: usize,
}
#[derive(Debug, Eq, PartialEq)]
pub(super) struct FoldContractEmission {
    pub(super) identity: fc::Identity,
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) guards: Vec<Guard>,
}
#[derive(Clone, Copy)]
struct Home {
    formal: usize,
    lane: usize,
    source_word: usize,
    kind: WordKind,
    slot: StackSlot,
}
struct Homes<'a, 'p> {
    formals: &'a [fc::Formal<'p>],
    words: Vec<Home>,
    scratch: Vec<StackSlot>,
}
impl Homes<'_, '_> {
    fn scratch(&self, n: usize) -> R<StackSlot> {
        self.scratch
            .get(n)
            .copied()
            .ok_or_else(|| err("requires evaluation exceeds reserved scratch"))
    }
    fn projected(
        &self,
        formal: usize,
        path: &[usize],
        source_word: usize,
        kind: WordKind,
    ) -> R<StackSlot> {
        let f = self
            .formals
            .get(formal)
            .ok_or_else(|| err("original predicate formal absent"))?;
        let mut shape = f.shape.clone();
        let mut offset = 0usize;
        for &field in path {
            let p = shape.field(field)?;
            offset = offset
                .checked_add(p.offset)
                .ok_or_else(|| err("original nominal field offset overflow"))?;
            shape = p.shape;
        }
        let home = self
            .words
            .get(source_word)
            .ok_or_else(|| err("original predicate lane absent"))?;
        if f.position != formal
            || f.source_start.checked_add(offset) != Some(source_word)
            || shape.lanes() != [kind]
            || home.formal != formal
            || home.lane != offset
            || home.source_word != source_word
            || home.kind != kind
        {
            return Err(err("original nominal predicate path/lane differs"));
        }
        Ok(home.slot)
    }
}
fn expression(
    a: &mut Assembler,
    homes: &Homes<'_, '_>,
    predicate: &fc::Predicate,
    depth: usize,
) -> R<()> {
    use fc::Predicate as P;
    match predicate {
        P::Lane {
            formal,
            field_path,
            source_word,
            kind,
        } => {
            asm(a.load(
                G::Rax,
                homes.projected(*formal, field_path, *source_word, *kind)?,
            ))?;
        }
        P::Constant { kind, bits } => {
            if !kind.canonical(*bits) {
                return Err(err("noncanonical original predicate literal"));
            }
            asm(a.mov_imm(G::Rax, *bits))?;
        }
        P::Compare { op, kind, lhs, rhs } => {
            expression(a, homes, lhs, depth)?;
            asm(a.store(homes.scratch(depth)?, G::Rax))?;
            expression(a, homes, rhs, depth + 1)?;
            asm(a.mov_reg(G::Rcx, G::Rax))?;
            asm(a.load(G::Rax, homes.scratch(depth)?))?;
            asm(a.cmp(G::Rax, G::Rcx))?;
            asm(a.setcc(G::Rax, condition(*op, *kind)?))?;
        }
        P::And(l, r) | P::Or(l, r) => {
            let done = asm(a.new_label())?;
            expression(a, homes, l, depth)?;
            asm(a.test(G::Rax, G::Rax))?;
            asm(a.jcc(
                if matches!(predicate, P::And(..)) {
                    C::Eq
                } else {
                    C::Ne
                },
                done,
            ))?;
            expression(a, homes, r, depth)?;
            asm(a.bind(done))?;
        }
        P::Not(x) => {
            expression(a, homes, x, depth)?;
            asm(a.test(G::Rax, G::Rax))?;
            asm(a.setcc(G::Rax, C::Eq))?;
        }
    }
    Ok(())
}
fn bound(a: &mut Assembler, trap: Label, value: u64, cmp: C) -> R<usize> {
    asm(a.mov_imm(G::Rcx, value))?;
    asm(a.cmp(G::Rax, G::Rcx))?;
    let at = a.position();
    asm(a.jcc(cmp, trap))?;
    Ok(at)
}
fn graph<'a, 'p>(plan: &'a fc::Plan<'p>, ns: fc::Namespace) -> R<&'a fc::Graph<'p>> {
    match ns {
        fc::Namespace::Fold => Ok(&plan.fold),
        fc::Namespace::Formatter => plan
            .formatter
            .as_ref()
            .ok_or_else(|| err("formatter scoped proof absent")),
    }
}
/// Emit after the exact private ABI ingress has saved all incoming source
/// words. The caller owns the one internal failure label and must bind it to
/// a trap before finalizing. No result or guard observation is a body proof.
pub(super) fn guard_fold_entry(
    a: &mut Assembler,
    plan: &fold::Plan<'_>,
    identity: fc::Identity,
    trap: Label,
) -> R<FoldContractEmission> {
    let rebound = fc::prepare(plan.original.source)?;
    let source_graph = graph(&rebound, identity.namespace)?;
    let retained_graph = graph(&plan.original, identity.namespace)?;
    let scoped = match identity.namespace {
        fc::Namespace::Fold => &plan.fold,
        fc::Namespace::Formatter => plan
            .formatter
            .as_ref()
            .ok_or_else(|| err("formatter body scope absent"))?,
    };
    let id = identity.source;
    let original = source_graph
        .frames
        .get(&id)
        .ok_or_else(|| err("original scoped guard source absent"))?;
    let retained = retained_graph
        .frames
        .get(&id)
        .ok_or_else(|| err("retained scoped guard source absent"))?;
    let body = scoped
        .bodies
        .get(&id)
        .ok_or_else(|| err("retained scoped body absent"))?;
    let frame = scoped
        .abi
        .frames
        .get(&id)
        .ok_or_else(|| err("retained scoped Copy frame absent"))?;
    if !std::ptr::eq(source_graph.program, retained_graph.program)
        || source_graph.roots != retained_graph.roots
        || original.identity != identity
        || retained.identity != identity
        || body.identity != identity
        || scoped.abi.namespace != identity.namespace
        || !std::ptr::eq(original.source, retained.source)
        || !std::ptr::eq(original.source, body.source)
        || !std::ptr::eq(original.source, frame.source())
        || original.contracts.len() != original.source.requires.len()
        || original.contracts.len() != retained.contracts.len()
        || original
            .contracts
            .iter()
            .zip(&retained.contracts)
            .enumerate()
            .any(|(i, (l, r))| {
                !std::ptr::eq(l.source, r.source)
                    || !std::ptr::eq(l.source, &original.source.requires[i])
                    || l.predicate.is_none()
                    || l.predicate != r.predicate
            })
        || original.formals.len() != frame.parameters().len()
        || original.formals.len() != original.source.params.len()
        || original.formals.len() != retained.formals.len()
        || original.wire_words != retained.wire_words
    {
        return Err(err("exact original proof/body/contract identity differs"));
    }
    let hidden = match (&original.result, frame.result_kind()) {
        (fc::Return::Scalar(a), ReturnKind::Scalar(b)) if a == b => 0,
        (
            fc::Return::Hidden {
                shape,
                ordinal: 0,
                position: fc::WirePosition::Register(0),
                sentinel: 0,
            },
            ReturnKind::Hidden(actual),
        ) if shape.ty() == actual.ty() && shape.lanes() == actual.lanes() => 1,
        _ => return Err(err("original result ABI differs")),
    };
    let mut offsets = BTreeSet::new();
    for (id, local) in original.locals.iter().enumerate() {
        let actual = frame.local_shape(id)?;
        if local.ty() != actual.ty()
            || local.lanes() != actual.lanes()
            || frame.local_bank(id)?.count() != local.word_count()
        {
            return Err(err("original local nominal geometry differs"));
        }
        for lane in 0..local.word_count() {
            if !offsets.insert(frame.local_word(id, lane)?.displacement()) {
                return Err(err("original local homes alias"));
            }
        }
    }
    if hidden == 1 && !offsets.insert(frame.returned_pointer()?.displacement()) {
        return Err(err("hidden result home aliases any source local"));
    }
    let mut words = vec![];
    for (position, ((formal, retained), actual)) in original
        .formals
        .iter()
        .zip(&retained.formals)
        .zip(frame.parameters())
        .enumerate()
    {
        let local = original.source.params[position];
        if formal.position != position
            || formal.local != local
            || formal.source_start != words.len()
            || formal.shape.ty() != actual.shape.ty()
            || formal.shape.lanes() != actual.shape.lanes()
            || actual.formal != local
            || actual.first_wire != hidden + words.len()
            || formal.lanes.len() != actual.lanes.len()
            || formal.shape.word_count() != formal.lanes.len()
            || formal.position != retained.position
            || formal.local != retained.local
            || formal.source_start != retained.source_start
            || formal.shape.ty() != retained.shape.ty()
            || formal.shape.lanes() != retained.shape.lanes()
            || formal.lanes != retained.lanes
        {
            return Err(err("original nominal formal identity/extent differs"));
        }
        for (i, (lane, actual)) in formal.lanes.iter().zip(&actual.lanes).enumerate() {
            let source_word = words.len();
            let ordinal = hidden + source_word;
            let position_ok = match (lane.position, actual.position) {
                (fc::WirePosition::Register(a), WirePosition::Register(b)) => {
                    a == b && a == ordinal && a < 6
                }
                (
                    fc::WirePosition::Stack {
                        outgoing_bytes,
                        incoming_rbp_bytes,
                    },
                    WirePosition::Stack {
                        caller_rsp_offset,
                        callee_rbp_offset,
                    },
                ) => {
                    ordinal >= 6
                        && outgoing_bytes == (ordinal - 6) * 8
                        && incoming_rbp_bytes == outgoing_bytes + 16
                        && outgoing_bytes == caller_rsp_offset
                        && incoming_rbp_bytes == callee_rbp_offset
                }
                _ => false,
            };
            if lane.formal != position
                || lane.local != local
                || lane.lane != i
                || lane.source_word != source_word
                || lane.ordinal != ordinal
                || actual.ordinal != ordinal
                || !position_ok
                || lane.kind != actual.kind
                || lane.kind != formal.shape.lanes()[i]
                || actual.received_in != frame.local_word(local, i)?
            {
                return Err(err("exact original full-word formal transport differs"));
            }
            words.push(Home {
                formal: position,
                lane: i,
                source_word,
                kind: lane.kind,
                slot: actual.received_in,
            });
        }
    }
    if hidden + words.len() != original.wire_words {
        return Err(err("original scoped argument count differs"));
    }
    for i in 0..body.stage_words {
        if !offsets.insert(frame.scratch(i)?.displacement()) {
            return Err(err("complete stage aliases local or hidden pointer"));
        }
    }
    let mut scratch = vec![];
    for i in 0..body.scalar_words {
        let slot = frame.scratch(
            body.stage_words
                .checked_add(i)
                .ok_or_else(|| err("contract scratch overflow"))?,
        )?;
        if !offsets.insert(slot.displacement()) {
            return Err(err("contract scratch aliases local, pointer or stage"));
        }
        scratch.push(slot);
    }
    let homes = Homes {
        formals: &original.formals,
        words,
        scratch,
    };
    let start = a.position();
    let mut guards = vec![];
    for home in &homes.words {
        if matches!(
            home.kind,
            WordKind::Integer {
                width: Width::W64,
                ..
            }
        ) {
            continue;
        }
        let begin = a.position();
        asm(a.load(G::Rax, home.slot))?;
        let kind = GuardKind::Canonical {
            formal: home.formal,
            lane: home.lane,
            source_word: home.source_word,
            kind: home.kind,
        };
        let checks = match home.kind {
            WordKind::Bool => vec![(1, C::Above)],
            WordKind::Integer { sign, .. } => {
                let (min, max) = home.kind.bounds().map_err(|why| format!("{why:?}"))?;
                let encode = |v| {
                    home.kind
                        .encode(MathValue::Integer(v))
                        .map_err(|why| format!("{why:?}"))
                };
                if sign == Signedness::Signed {
                    vec![(encode(min)?, C::Less), (encode(max)?, C::Greater)]
                } else {
                    vec![(encode(max)?, C::Above)]
                }
            }
        };
        let mut begin = begin;
        for (value, cmp) in checks {
            let failure = bound(a, trap, value, cmp)?;
            let end = a.position();
            guards.push(Guard {
                kind,
                start: begin,
                end,
                failure,
            });
            begin = end;
        }
    }
    for (index, clause) in original.contracts.iter().enumerate() {
        let predicate = clause
            .predicate
            .as_ref()
            .ok_or_else(|| err("unsupported original scoped requires"))?;
        let begin = a.position();
        expression(a, &homes, predicate, 0)?;
        asm(a.test(G::Rax, G::Rax))?;
        let failure = a.position();
        asm(a.jcc(C::Eq, trap))?;
        guards.push(Guard {
            kind: GuardKind::Requires { index },
            start: begin,
            end: a.position(),
            failure,
        });
    }
    Ok(FoldContractEmission {
        identity,
        start,
        end: a.position(),
        guards,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use rable_logic::file_fold::{verify_fixed_file_fold, verify_fixed_file_fold_report};
    use rable_mir::pure_file_fold::{lower_report_standalone, lower_standalone};
    use rable_semantics::model_linux_elf;
    const SOURCE: &str = include_str!("../../../../examples/bounded-file-fold/main.rb");
    const FORMATTER: &str = r#"struct Report{lo:u64,hi:u64,used:u64}
#[verified] #[total] fn report_digit(check:u64)->u64 ensures{result<=9}{return check%10;}
#[verified] #[total] fn fold_report(s:State)->Report {let lo:u64=2322221545502373235;let hi:u64=729628681037160496+report_digit(s.check);if s.count==0{return new Report{lo:lo,hi:hi,used:0};}if s.count>256{return new Report{lo:lo,hi:hi,used:9};}return new Report{lo:lo,hi:hi,used:16};}"#;
    // A diagnostic guard-only fixture. The continuation sentinel deliberately
    // is not the original function result; no source body claim is made.
    fn diagnostic(plan: &fold::Plan<'_>, id: fc::Identity) -> (Vec<u8>, FoldContractEmission) {
        let scoped = match id.namespace {
            fc::Namespace::Fold => &plan.fold,
            fc::Namespace::Formatter => plan.formatter.as_ref().unwrap(),
        };
        let frame = &scoped.abi.frames[&id.source];
        let mut a = Assembler::new();
        a.prologue(frame.layout()).unwrap();
        if matches!(frame.result_kind(), ReturnKind::Hidden(_)) {
            a.spill_hidden_ingress(frame).unwrap();
        }
        for lane in frame.parameters().iter().flat_map(|p| &p.lanes) {
            match lane.position {
                WirePosition::Register(i) => a
                    .store(lane.received_in, G::sysv_argument(i).unwrap())
                    .unwrap(),
                WirePosition::Stack { .. } => {
                    a.load_external_stack_word(lane.ordinal).unwrap();
                    a.store(lane.received_in, G::Rax).unwrap();
                }
            }
        }
        let trap = a.new_label().unwrap();
        let metadata = guard_fold_entry(&mut a, plan, id, trap).unwrap();
        a.mov_imm(G::Rax, 73).unwrap();
        a.mov_reg(G::Rdx, G::Rax).unwrap();
        a.mov_imm(G::Rax, 0).unwrap();
        a.epilogue().unwrap();
        let offset = a.position();
        a.bind(trap).unwrap();
        a.trap().unwrap();
        let bytes = a.finish().unwrap();
        for guard in &metadata.guards {
            let at = guard.failure;
            assert!(
                metadata.start <= guard.start
                    && guard.start <= at
                    && at + 6 <= guard.end
                    && guard.end <= metadata.end
            );
            assert_eq!(bytes[at], 0x0f);
            let d = i32::from_le_bytes(bytes[at + 2..at + 6].try_into().unwrap());
            assert_eq!((at + 6) as i64 + i64::from(d), offset as i64);
        }
        assert_eq!(&bytes[offset..], &[0x0f, 0x0b]);
        (bytes, metadata)
    }
    fn observe(plan: &fold::Plan<'_>, id: fc::Identity, args: &[&[u64]]) {
        let (bytes, metadata) = diagnostic(plan, id);
        assert_eq!(metadata.identity, id);
        let source = &graph(&plan.original, id.namespace).unwrap().frames[&id.source];
        assert_eq!(
            metadata
                .guards
                .iter()
                .filter(|g| matches!(g.kind, GuardKind::Requires { .. }))
                .count(),
            source.contracts.len()
        );
        for words in args {
            let mut raw = vec![];
            if matches!(source.result, fc::Return::Hidden { .. }) {
                // Ingress stores the hidden pointer, but these guard-only
                // instructions cannot read it or write through it.
                raw.push(0x1234);
            }
            raw.extend(*words);
            let want = source.domain(words).unwrap_or(false);
            let image = super::super::scalar_object::model_image(&bytes, &raw, 0).unwrap();
            let result = model_linux_elf(&image, 100_000);
            if want {
                assert_eq!(result.unwrap().exit_arg, 73);
            } else {
                let why = result.unwrap_err();
                assert!(why.contains("Ud2"), "unexpected invalid guard path: {why}");
            }
        }
    }
    #[test]
    fn exact_original_state_projection_and_scalar_contract_machine_guard_model() {
        let pure = lower_standalone(&rable_syntax::parse(SOURCE).unwrap()).unwrap();
        let proof = verify_fixed_file_fold(&pure, 4096).unwrap();
        let plan = fold::prepare(fc::Source::Fold(&proof)).unwrap();
        let roots = plan.original.fold_abi().roots();
        let step = plan.original.fold.frames[&roots.step].identity;
        observe(
            &plan,
            step,
            &[
                &[0, 0, 0, 0, 1],
                &[4096, 127, u64::MAX, u64::MAX, 16],
                &[4097, 127, 0, 0, 16],
                &[0, 128, 0, 0, 1],
                &[0, 0, 0, 0, 0],
                &[0, 0, 0, 0, 17],
                &[u64::MAX, 0, 0, 0, 1],
                &[0, u64::MAX, 0, 0, 1],
            ],
        );
        let finish = plan.original.fold.frames[&roots.finish].identity;
        observe(
            &plan,
            finish,
            &[&[0, 127], &[u64::MAX, 0], &[0, 128], &[0, u64::MAX]],
        );
        let helper = plan
            .original
            .fold
            .frames
            .values()
            .find(|f| f.source.name == "add_word")
            .unwrap()
            .identity;
        observe(
            &plan,
            helper,
            &[&[127, u64::MAX, 8], &[0, 0, 0], &[128, 0, 8], &[0, 0, 9]],
        );
    }
    #[test]
    fn separate_formatter_root_nominal_state_requires_and_detached_lane_reject() {
        let src = format!("{SOURCE}\n{FORMATTER}");
        let pure = lower_report_standalone(&rable_syntax::parse(&src).unwrap()).unwrap();
        let proof = verify_fixed_file_fold_report(&pure, 4096).unwrap();
        let mut plan = fold::prepare(fc::Source::Report(&proof)).unwrap();
        let formatter = plan.original.formatter.as_ref().unwrap().roots[0].1;
        observe(
            &plan,
            formatter,
            &[&[4096, 127], &[0, 0], &[4097, 0], &[0, 128]],
        );
        // Same source pointer but altered projected lane must not be usable.
        let frame = plan
            .original
            .formatter
            .as_mut()
            .unwrap()
            .frames
            .get_mut(&formatter.source)
            .unwrap();
        fn alter(p: &mut fc::Predicate) -> bool {
            match p {
                fc::Predicate::Lane { source_word, .. } => {
                    *source_word ^= 1;
                    true
                }
                fc::Predicate::Compare { lhs, rhs, .. }
                | fc::Predicate::And(lhs, rhs)
                | fc::Predicate::Or(lhs, rhs) => alter(lhs) || alter(rhs),
                fc::Predicate::Not(x) => alter(x),
                fc::Predicate::Constant { .. } => false,
            }
        }
        assert!(
            frame
                .contracts
                .iter_mut()
                .filter_map(|c| c.predicate.as_mut())
                .any(alter)
        );
        let mut a = Assembler::new();
        let frame = &plan.formatter.as_ref().unwrap().abi.frames[&formatter.source];
        a.prologue(frame.layout()).unwrap();
        let trap = a.new_label().unwrap();
        let before = a.position();
        assert!(guard_fold_entry(&mut a, &plan, formatter, trap).is_err());
        assert_eq!(a.position(), before);
    }
}

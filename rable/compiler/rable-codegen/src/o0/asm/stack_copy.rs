//! First scoped aggregate stack packet encoding, bounded to 13 wire words.
//! Rebind exact proof-derived frame/formal and call witness before any bytes;
//! no arbitrary positive RBP displacement or source pointer is accepted.
use super::*;
use crate::o0::copy_call_abi::{
    CallSite, CopyCallFrame, WirePosition,
    stack_packet::{Ingress, Packet},
};
use crate::o0::word_width::WordKind;
type R<T> = Result<T, String>;
fn err(s: &str) -> String {
    format!("private aggregate stack packet encoding: {s}")
}
fn asm<T>(r: Result<T, AsmError>) -> R<T> {
    r.map_err(|e| err(&e.to_string()))
}
const MAX_WIRES: usize = 13;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct StackIngressCapture {
    pub(in super::super) formal: usize,
    pub(in super::super) projection: usize,
    pub(in super::super) ordinal: usize,
    pub(in super::super) kind: WordKind,
    pub(in super::super) incoming_offset: usize,
    pub(in super::super) home: StackSlot,
    pub(in super::super) load: usize,
    pub(in super::super) store: usize,
    pub(in super::super) end: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in super::super) struct StackInstallCapture {
    pub(in super::super) ordinal: usize,
    pub(in super::super) kind: WordKind,
    pub(in super::super) stage: StackSlot,
    pub(in super::super) outgoing: StackSlot,
    pub(in super::super) caller_rsp_offset: usize,
    pub(in super::super) load: usize,
    pub(in super::super) store: usize,
    pub(in super::super) end: usize,
}
impl Assembler {
    /// This capability is not the selected external scalar stack accessor.
    /// The positive word exists only as a checked original aggregate formal.
    pub(in super::super) fn spill_stack_formal(
        &mut self,
        frame: &CopyCallFrame<'_>,
        formal: usize,
        projection: usize,
        ordinal: usize,
    ) -> R<StackIngressCapture> {
        let ingress = Ingress::from_frame(frame)?;
        if self.frame != Some(frame.layout())
            || ingress.layout != frame.layout()
            || !std::ptr::eq(ingress.source, frame.source())
            || ingress.register_ordinals.len() + ingress.stack_ordinals.len() > MAX_WIRES
            || !ingress.stack_ordinals.contains(&ordinal)
        {
            return Err(err("incoming exact frame/ordinal envelope"));
        }
        let l = ingress.lane(ordinal)?;
        let WirePosition::Stack {
            caller_rsp_offset,
            callee_rbp_offset,
        } = l.position
        else {
            return Err(err("incoming original lane not stack"));
        };
        if l.formal != formal
            || l.projection != projection
            || l.ordinal != ordinal
            || l.home != frame.local_word(formal, projection)?
            || ordinal < 6
            || ordinal >= MAX_WIRES
            || caller_rsp_offset != 8 * (ordinal - 6)
            || callee_rbp_offset != 16 + caller_rsp_offset
        {
            return Err(err("incoming exact source/nominal/home/positive offset"));
        }
        let disp = i32::try_from(callee_rbp_offset)
            .map_err(|_| err("incoming displacement"))?
            .to_le_bytes();
        let home_disp = asm(self.frame_disp(l.home))?;
        let load = self.position();
        // Atomic capacity check for both exact full-word instructions:
        // mov rax,[rbp+disp32], mov [rbp-negative home],rax.
        asm(self.emit(&[
            0x48,
            0x8b,
            0x85,
            disp[0],
            disp[1],
            disp[2],
            disp[3],
            0x48,
            0x89,
            0x85,
            home_disp[0],
            home_disp[1],
            home_disp[2],
            home_disp[3],
        ]))?;
        Ok(StackIngressCapture {
            formal,
            projection,
            ordinal,
            kind: l.kind,
            incoming_offset: callee_rbp_offset,
            home: l.home,
            load,
            store: load + 7,
            end: load + 14,
        })
    }
    /// Reconstruct packet from the exact original caller/callee/site. No
    /// detached Transfer record is accepted as machine address authority.
    pub(in super::super) fn install_copy_stack_word(
        &mut self,
        caller: &CopyCallFrame<'_>,
        callee: &CopyCallFrame<'_>,
        site: &CallSite<'_>,
        ordinal: usize,
    ) -> R<StackInstallCapture> {
        let packet = Packet::from_site(caller, callee, site)?;
        if self.frame != Some(caller.layout())
            || !std::ptr::eq(packet.caller, caller.source())
            || !std::ptr::eq(packet.callee, callee.source())
            || packet.wire_words > MAX_WIRES
            || !packet.stack_install.contains(&ordinal)
        {
            return Err(err("outgoing exact caller/callee/site envelope"));
        }
        let t = packet
            .transfers
            .iter()
            .find(|t| t.incoming.ordinal == ordinal)
            .ok_or_else(|| err("outgoing exact source ordinal absent"))?;
        let WirePosition::Stack {
            caller_rsp_offset,
            callee_rbp_offset,
        } = t.incoming.position
        else {
            return Err(err("outgoing original lane not stack"));
        };
        let outgoing = t
            .outgoing
            .ok_or_else(|| err("outgoing exact slot absent"))?;
        if ordinal < 6
            || ordinal >= MAX_WIRES
            || caller_rsp_offset != 8 * (ordinal - 6)
            || callee_rbp_offset != 16 + caller_rsp_offset
            || t.stage != caller.staging(ordinal)?
            || outgoing != caller.outgoing_word(ordinal)?
            || outgoing == t.stage
            || outgoing.displacement()
                != -(caller.layout().frame_bytes() as i32) + caller_rsp_offset as i32
        {
            return Err(err("outgoing exact stage/address/nominal wire differs"));
        }
        let src = asm(self.frame_disp(t.stage))?;
        let dst = asm(self.frame_disp(outgoing))?;
        let load = self.position();
        asm(self.emit(&[
            0x48, 0x8b, 0x85, src[0], src[1], src[2], src[3], 0x48, 0x89, 0x85, dst[0], dst[1],
            dst[2], dst[3],
        ]))?;
        Ok(StackInstallCapture {
            ordinal,
            kind: t.incoming.kind,
            stage: t.stage,
            outgoing,
            caller_rsp_offset,
            load,
            store: load + 7,
            end: load + 14,
        })
    }
}

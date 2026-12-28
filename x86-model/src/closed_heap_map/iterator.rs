//! Opt-in borrowed-map observer. The legacy map/set plan cannot express these
//! operations or authorize the additional control extent / helper output cells.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HeapMapIteratorScalarKind {
    Bool,
    U8,
    I16,
    U64,
}
impl HeapMapIteratorScalarKind {
    fn accepts(self, v: u64) -> bool {
        match self {
            Self::Bool => v <= 1,
            Self::U8 => v <= 255,
            Self::I16 => v <= 65535,
            Self::U64 => true,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HeapMapIteratorOperation {
    Map(HeapMapOperation),
    Begin,
    Next,
    End,
}
use HeapMapIteratorOperation as I;
use HeapMapOperation as O;
impl I {
    fn index(self) -> Option<usize> {
        match self {
            I::Map(O::SetInsert) => None,
            I::Map(m) => m.index(),
            I::Begin => Some(8),
            I::Next => Some(9),
            I::End => Some(10),
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HeapMapIteratorSite {
    pub offset: u32,
    pub operation: I,
    pub owner: Option<u16>,
    pub cursor: Option<u16>,
    pub dest: Option<u16>,
    pub status: Option<u16>,
    pub key: Option<u16>,
    pub value: Option<u16>,
    pub marker: HeapMapMarker,
}
impl HeapMapIteratorSite {
    fn raw(self) -> Result<HeapMapSite, String> {
        let I::Map(operation) = self.operation else {
            return err("not a raw map operation");
        };
        Ok(HeapMapSite {
            offset: self.offset,
            operation,
            owner: self.owner.ok_or("map owner absent")?,
            dest: self.dest,
            status: self.status,
            value: self.value,
            marker: self.marker,
        })
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapMapIteratorPlan {
    pub frame_size: u32,
    pub slot_offset: u32,
    pub slot_words: u16,
    pub owner_slots: Vec<u16>,
    pub owner_types: Vec<(HeapMapIteratorScalarKind, HeapMapIteratorScalarKind)>,
    pub cursor_slots: Vec<u16>,
    pub marker_slot: u16,
    pub sites: Vec<HeapMapIteratorSite>,
}
impl HeapMapIteratorPlan {
    fn raw(&self) -> HeapMapPlan {
        HeapMapPlan {
            frame_size: self.frame_size,
            slot_offset: self.slot_offset,
            slot_words: self.slot_words,
            owner_slots: self.owner_slots.clone(),
            marker_slot: self.marker_slot,
            sites: vec![],
        }
    }
    fn kinds(
        &self,
        slot: u16,
    ) -> Result<(HeapMapIteratorScalarKind, HeapMapIteratorScalarKind), String> {
        let index = self
            .owner_slots
            .iter()
            .position(|&s| s == slot)
            .ok_or("iterator owner not catalogued")?;
        self.owner_types
            .get(index)
            .copied()
            .ok_or("iterator owner type absent".into())
    }
    fn validate(&self, image: &Image<'_>, funcs: &[(u64, u64); 11]) -> Result<(), String> {
        let main = funcs[1];
        let n = self.owner_slots.len();
        let c = self.cursor_slots.len();
        if self.frame_size == 0
            || self.frame_size > 4096
            || !self.frame_size.is_multiple_of(16)
            || !self.slot_offset.is_multiple_of(8)
            || self.slot_words > 256
            || self.marker_slot.checked_add(1) != Some(self.slot_words)
            || u64::from(self.slot_offset) + 8 * u64::from(self.slot_words)
                > u64::from(self.frame_size)
            || n == 0
            || n > 64
            || n != self.owner_types.len()
            || !(1..=2).contains(&c)
            || self.owner_slots.iter().copied().ne(0..n as u16)
            || self
                .cursor_slots
                .iter()
                .copied()
                .ne(n as u16..(n + c) as u16)
            || self.sites.is_empty()
            || self.sites.len() > 64
        {
            return err("iterator role/frame extent differs");
        }
        let mut live = BTreeSet::new();
        let mut owner_frontier = 0u16;
        let mut cursor_frontier = n as u16;
        let mut result_frontier = (n + c) as u16;
        let mut active: Option<(u16, u16, usize)> = None;
        let mut previous_end = 0;
        for (index, s) in self.sites.iter().copied().enumerate() {
            if s.marker.value != index as u16 + 1
                || s.offset < previous_end
                || s.offset >= s.marker.start
                || s.marker.start >= s.marker.end
                || u64::from(s.marker.end) > main.1 - main.0
            {
                return err("iterator exact site order differs");
            }
            previous_end = s.marker.end;
            let direct_owner =
                |owner: u16| live.contains(&owner) && active.is_none_or(|(_, l, _)| l != owner);
            let mut has_result = false;
            match s.operation {
                I::Map(op) => {
                    let r = s.raw()?;
                    self.kinds(r.owner)?;
                    if s.cursor.is_some() || s.key.is_some() {
                        return err("map uses iterator-only cells");
                    }
                    match op {
                        O::SetInsert => return err("SetInsert outside iterator mode"),
                        O::Create => {
                            if r.owner != owner_frontier
                                || r.dest.is_some()
                                || r.status.is_some()
                                || r.value.is_some()
                                || !live.insert(r.owner)
                            {
                                return err("iterator map create role differs");
                            }
                            owner_frontier += 1;
                        }
                        O::Move => {
                            let dest = r.dest.ok_or("iterator move destination")?;
                            if !direct_owner(r.owner)
                                || dest != owner_frontier
                                || self.kinds(dest)? != self.kinds(r.owner)?
                                || r.status.is_some()
                                || r.value.is_some()
                            {
                                return err("iterator map move role differs");
                            }
                            live.remove(&r.owner);
                            live.insert(dest);
                            owner_frontier += 1;
                        }
                        O::Drop => {
                            if !direct_owner(r.owner)
                                || r.dest.is_some()
                                || r.status.is_some()
                                || r.value.is_some()
                            {
                                return err("iterator map drop role differs");
                            }
                            live.remove(&r.owner);
                        }
                        O::Reserve | O::Put | O::Get | O::Remove => {
                            if !direct_owner(r.owner)
                                || r.dest.is_some()
                                || r.status != Some(result_frontier)
                                || r.value != (op != O::Reserve).then_some(result_frontier + 2)
                            {
                                return err("iterator map result role differs");
                            }
                            has_result = true;
                        }
                    }
                }
                I::Begin => {
                    let owner = s.owner.ok_or("iterator begin lender absent")?;
                    let cursor = s.cursor.ok_or("iterator begin cursor absent")?;
                    if !direct_owner(owner)
                        || active.is_some()
                        || cursor != cursor_frontier
                        || !self.cursor_slots.contains(&cursor)
                        || s.dest.is_some()
                        || s.status.is_some()
                        || s.key.is_some()
                        || s.value.is_some()
                    {
                        return err("iterator begin role differs");
                    }
                    active = Some((cursor, owner, 0));
                    cursor_frontier += 1;
                }
                I::Next => {
                    let (cursor, owner, calls) = active.ok_or("iterator next without begin")?;
                    if s.cursor != Some(cursor)
                        || s.owner.is_some()
                        || s.dest.is_some()
                        || calls >= 10
                        || s.status != Some(result_frontier)
                        || s.key != Some(result_frontier + 1)
                        || s.value != Some(result_frontier + 2)
                    {
                        return err("iterator next role differs");
                    }
                    active = Some((cursor, owner, calls + 1));
                    has_result = true;
                }
                I::End => {
                    if active.is_none_or(|(cur, _, _)| Some(cur) != s.cursor)
                        || s.owner.is_some()
                        || s.dest.is_some()
                        || s.status.is_some()
                        || s.key.is_some()
                        || s.value.is_some()
                    {
                        return err("iterator end role differs");
                    }
                    active = None;
                }
            }
            if live.len() > 2 {
                return err("iterator live map bound");
            }
            if has_result {
                result_frontier = result_frontier
                    .checked_add(3)
                    .ok_or("iterator result slots overflow")?;
            }
            if result_frontier > self.marker_slot {
                return err("iterator result frame extent differs");
            }
            let i = image.instr(main.0 + u64::from(s.offset))?;
            if let Some(idx) = s.operation.index()
                && (!direct(&i, funcs[idx].0) || i.next_ip() > main.0 + u64::from(s.marker.start))
            {
                return err("iterator actual call capture differs");
            }
        }
        if !live.is_empty()
            || active.is_some()
            || owner_frontier != n as u16
            || cursor_frontier != (n + c) as u16
            || result_frontier != self.marker_slot
        {
            return err("iterator catalog not complete");
        }
        Ok(())
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HeapMapIteratorCursor {
    pub token: u64,
    pub owner: u64,
    pub base: u64,
    pub capacity_bytes: u64,
    pub revision: u64,
    pub position: u64,
}
#[derive(Clone, Debug, Eq, PartialEq)]
struct Sidecar {
    revisions: [u64; 16],
    next: u64,
    active: Option<HeapMapIteratorCursor>,
}
impl Sidecar {
    fn read(memory: &Memory, control: &Control) -> Result<Self, String> {
        let b = memory.heap_map_iter_control()?;
        if b.len() != 184 {
            return err("iterator control extent differs");
        }
        let mut revisions = [0; 16];
        for (i, v) in revisions.iter_mut().enumerate() {
            *v = word(&b, 8 * i, 8)?;
            if *v > 64 || (*v != 0 && !control.rows.values().any(|(idx, _)| *idx == i)) {
                return err("iterator retired or invalid revision");
            }
        }
        let next = word(&b, 128, 8)?;
        if !(1..=3).contains(&next) {
            return err("iterator token frontier exceeded");
        }
        let vals = (17..23)
            .map(|i| word(&b, i * 8, 8))
            .collect::<Result<Vec<_>, _>>()?;
        let active = if vals[0] == 0 {
            if vals.iter().any(|&v| v != 0) {
                return err("iterator retired cursor not cleared");
            }
            None
        } else {
            let c = HeapMapIteratorCursor {
                token: vals[0],
                owner: vals[1],
                base: vals[2],
                capacity_bytes: vals[3],
                revision: vals[4],
                position: vals[5],
            };
            let &(idx, t) = control
                .rows
                .get(&c.owner)
                .ok_or("iterator cursor lender absent")?;
            if c.token.checked_add(1) != Some(next)
                || c.base != t.base
                || c.capacity_bytes != t.capacity_bytes
                || c.revision != revisions[idx]
                || c.position > c.capacity_bytes / 24
            {
                return err("iterator active witness differs from owner");
            }
            Some(c)
        };
        Ok(Self {
            revisions,
            next,
            active,
        })
    }
    fn initial() -> Self {
        Self {
            revisions: [0; 16],
            next: 1,
            active: None,
        }
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapMapIteratorOperationObservation {
    pub site: u32,
    pub offset: u32,
    pub kind: I,
    pub args: [u64; 4],
    pub result: [u64; 3],
    pub before: Vec<HeapMapMapping>,
    pub after: Vec<HeapMapMapping>,
    pub events: Vec<HeapMapEvent>,
    pub owners_before: Vec<(u16, u64)>,
    pub owners_after: Vec<(u16, u64)>,
    pub table_before: Vec<HeapMapTableState>,
    pub table_after: Vec<HeapMapTableState>,
    pub descriptor_writes: Vec<u16>,
    pub cursor_before: Option<HeapMapIteratorCursor>,
    pub cursor_after: Option<HeapMapIteratorCursor>,
    pub revisions_before: [u64; 16],
    pub revisions_after: [u64; 16],
    pub sidecar_writes: Vec<u16>,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapMapIteratorObservation {
    pub elf: ElfObservation,
    pub operations: Vec<HeapMapIteratorOperationObservation>,
    pub allocations_consumed: usize,
    pub unused_allocations: usize,
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HeapMapIteratorMissingResponse {
    pub site: u32,
    pub offset: u32,
    pub args: [u64; 4],
    pub operations: Vec<HeapMapIteratorOperationObservation>,
    pub allocations_consumed: usize,
    pub requested_bytes: u64,
    pub owners: Vec<(u16, u64)>,
    pub tables: Vec<HeapMapTableState>,
    pub mappings: Vec<HeapMapMapping>,
    pub cursor: Option<HeapMapIteratorCursor>,
    pub revisions: [u64; 16],
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum HeapMapIteratorModelRun {
    Complete(HeapMapIteratorObservation),
    MissingResponse(Box<HeapMapIteratorMissingResponse>),
}
fn cursor_binding(plan: &HeapMapIteratorPlan, words: &[u64], side: &Sidecar) -> Result<(), String> {
    let active = plan
        .cursor_slots
        .iter()
        .filter_map(|&slot| {
            let v = words[usize::from(slot)];
            (v != 0).then_some((slot, v))
        })
        .collect::<Vec<_>>();
    match side.active {
        None if active.is_empty() => Ok(()),
        Some(c)
            if active.len() == 1
                && active[0].1 == c.token
                && c.token
                    .checked_sub(1)
                    .and_then(|n| plan.cursor_slots.get(n as usize))
                    == Some(&active[0].0) =>
        {
            Ok(())
        }
        _ => err("caller cursor token/role differs"),
    }
}
fn canonical(
    plan: &HeapMapIteratorPlan,
    owners: &[(u16, u64)],
    control: &Control,
    maps: &[HeapMapMapping],
) -> Result<(), String> {
    owner_binding(owners, control)?;
    for &(slot, token) in owners {
        let (key, value) = plan.kinds(slot)?;
        let (_, t) = control
            .rows
            .get(&token)
            .ok_or("typed iterator owner missing")?;
        if let Some(m) = selected_map(maps, *t) {
            for s in m.bytes.as_chunks::<24>().0 {
                if !key.accepts(word(s, 8, 8)?) || !value.accepts(word(s, 16, 8)?) {
                    return err("noncanonical iterator backing lane");
                }
            }
        }
    }
    Ok(())
}
fn lane_reads(
    events: &mut Vec<HeapMapEvent>,
    m: &HeapMapMapping,
    offset: usize,
) -> Result<u64, String> {
    let n = word(&m.bytes, offset, 8)?;
    for (i, byte) in n.to_le_bytes().iter().copied().enumerate() {
        events.push(HeapMapEvent::Access {
            address: m.base + offset as u64 + i as u64,
            byte,
            write: false,
        });
    }
    Ok(n)
}
/// Independent expected cursor scan: read every tag from old position, stop
/// at first occupied slot; read key/value only for hit, no read at repeated EOF.
fn expected_next(
    c: HeapMapIteratorCursor,
    maps: &[HeapMapMapping],
) -> Result<([u64; 3], u64, Vec<HeapMapEvent>), String> {
    let n = c.capacity_bytes / 24;
    let mut events = vec![];
    if c.position > n {
        return err("iterator position outside capacity");
    }
    if c.position == n {
        return Ok(([0; 3], n, events));
    }
    let m = maps
        .iter()
        .find(|m| m.base == c.base && m.bytes.len() as u64 == c.capacity_bytes)
        .ok_or("iterator backing absent")?;
    for p in c.position..n {
        let off = (24 * p) as usize;
        match lane_reads(&mut events, m, off)? {
            0 => (),
            1 => {
                let key = lane_reads(&mut events, m, off + 8)?;
                let value = lane_reads(&mut events, m, off + 16)?;
                return Ok(([1, key, value], p + 1, events));
            }
            _ => return err("iterator noncanonical tag"),
        }
    }
    Ok(([0; 3], n, events))
}
fn write_bytes(offsets: &[u16]) -> Vec<u16> {
    offsets.iter().flat_map(|&o| o..o + 8).collect()
}
struct IterPending {
    site: HeapMapIteratorSite,
    args: [u64; 4],
    raw: Option<Pending>,
    before: Vec<HeapMapMapping>,
    control: Control,
    side: Sidecar,
    before_words: Vec<u64>,
    owners: Vec<(u16, u64)>,
    result: Option<[u64; 3]>,
    after: Option<Vec<HeapMapMapping>>,
    after_control: Option<Control>,
    after_side: Option<Sidecar>,
    events: Vec<HeapMapEvent>,
    descriptor_writes: Vec<u16>,
    sidecar_writes: Vec<u16>,
    written: BTreeSet<u16>,
    helper_stores: Vec<u16>,
    return_ip: u64,
    entry_sp: u64,
    saved: [u64; 5],
    rbp: u64,
}
impl IterPending {
    fn new(
        cpu: &Cpu<'_>,
        slot: u64,
        plan: &HeapMapIteratorPlan,
        site: HeapMapIteratorSite,
        i: &Instruction,
    ) -> Result<Self, String> {
        let raw_plan = plan.raw();
        let before = mem(cpu).heap_map_snapshot()?;
        let control = Control::read(mem(cpu), &before)?;
        let side = Sidecar::read(mem(cpu), &control)?;
        let words = snapshot_words(cpu, slot, &raw_plan)?;
        let owners = owner_words(&raw_plan, &words)?;
        canonical(plan, &owners, &control, &before)?;
        cursor_binding(plan, &words, &side)?;
        let mut args = [0; 4];
        let mut raw = None;
        let mut result = None;
        match site.operation {
            I::Map(op) => {
                let p = fresh_pending(cpu, slot, &raw_plan, site.raw()?, i)?;
                args = p.args;
                if side
                    .active
                    .is_some_and(|c| c.owner == args[0] && op != O::Create)
                {
                    return err("actual direct call to frozen iterator lender");
                }
                let (key, value) = plan.kinds(p.site.owner)?;
                if matches!(op, O::Put | O::Get | O::Remove) && !key.accepts(args[1])
                    || op == O::Put && !value.accepts(args[2])
                {
                    return err("iterator map argument lane not canonical");
                }
                if op == O::Move {
                    result = Some([args[0], 0, 0]);
                }
                raw = Some(p);
            }
            I::Begin => {
                let owner = site.owner.ok_or("iterator lender role absent")?;
                let cur = site.cursor.ok_or("iterator cursor role absent")?;
                args[0] = cpu.reg(R::RDI)?;
                if words[usize::from(owner)] != args[0]
                    || args[0] == 0
                    || side.active.is_some()
                    || words[usize::from(cur)] != 0
                    || plan.cursor_slots.get(side.next as usize - 1) != Some(&cur)
                {
                    return err("iterator actual begin binding differs");
                }
            }
            I::Next | I::End => {
                let cur = site.cursor.ok_or("iterator cursor role absent")?;
                let c = side.active.ok_or("iterator active cursor absent")?;
                args[0] = cpu.reg(R::RDI)?;
                if args[0] != c.token || words[usize::from(cur)] != c.token {
                    return err("iterator actual cursor arg differs");
                }
                if site.operation == I::Next {
                    args[1] = cpu.reg(R::RSI)?;
                    let key = site.key.ok_or("iterator output key slot absent")?;
                    let value = site.value.ok_or("iterator output value slot absent")?;
                    if key.checked_add(1) != Some(value)
                        || args[1] != slot + 8 * u64::from(key)
                        || words[usize::from(key)] != 0
                        || words[usize::from(value)] != 0
                    {
                        return err("iterator actual output window differs");
                    }
                    Cpu::stack_range(args[1], 8)?;
                    Cpu::stack_range(args[1] + 8, 8)?;
                }
            }
        }
        let (after, after_control, after_side) = if result.is_some() {
            (
                Some(before.clone()),
                Some(control.clone()),
                Some(side.clone()),
            )
        } else {
            (None, None, None)
        };
        Ok(Self {
            site,
            args,
            raw,
            before,
            control,
            side,
            before_words: words,
            owners,
            result,
            after,
            after_control,
            after_side,
            events: vec![],
            descriptor_writes: vec![],
            sidecar_writes: vec![],
            written: BTreeSet::new(),
            helper_stores: vec![],
            return_ip: i.next_ip(),
            entry_sp: cpu
                .reg(R::RSP)?
                .checked_sub(8)
                .ok_or("iterator helper SP")?,
            saved: saved(cpu)?,
            rbp: cpu.reg(R::RBP)?,
        })
    }
    fn helper_writes(
        &mut self,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
        slot: u64,
    ) -> Result<(), String> {
        let masks = cpu.resource_frames[0].heap_map_take_writes();
        let writes = masks
            .iter()
            .enumerate()
            .filter(|(_, m)| **m != 0)
            .collect::<Vec<_>>();
        if writes.is_empty() {
            return Ok(());
        }
        let [(at, mask)] = writes.as_slice() else {
            return err("iterator helper wrote multiple role cells");
        };
        if self.site.operation != I::Next
            || **mask != 255
            || self.helper_stores.len() >= 2
            || [self.site.key, self.site.value][self.helper_stores.len()] != Some(*at as u16)
            || i.mnemonic() != M::Mov
            || i.op0_kind() != K::Memory
            || i.memory_size().size() != 8
            || cpu.addr(i)? != slot + 8 * (*at as u64)
        {
            return err("iterator helper store outside exact output window/order");
        }
        self.helper_stores.push(*at as u16);
        Ok(())
    }
    fn observe_return(
        &mut self,
        cpu: &mut Cpu<'_>,
        slot: u64,
        plan: &HeapMapIteratorPlan,
    ) -> Result<(), String> {
        let [status, payload] = [
            cpu.reg(R::RAX)?,
            if matches!(self.site.operation, I::Map(O::Put | O::Get | O::Remove)) {
                cpu.reg(R::RDX)?
            } else {
                0
            },
        ];
        let result = if self.site.operation == I::Next {
            if self.helper_stores
                != [
                    self.site.key.ok_or("key role absent")?,
                    self.site.value.ok_or("value role absent")?,
                ]
            {
                return err("iterator helper incomplete output writes");
            }
            [
                status,
                cpu.mem(slot + 8 * u64::from(self.helper_stores[0]), 8)?,
                cpu.mem(slot + 8 * u64::from(self.helper_stores[1]), 8)?,
            ]
        } else {
            [status, payload, 0]
        };
        let events = mem_mut(cpu).finish_heap_map_events()?;
        let descriptor_writes = mem_mut(cpu).take_heap_map_control_writes()?;
        let sidecar_writes = mem_mut(cpu).take_heap_map_iter_writes()?;
        let after = mem(cpu).heap_map_snapshot()?;
        let control = Control::read(mem(cpu), &after)?;
        let side = Sidecar::read(mem(cpu), &control)?;
        self.verify_effects(
            plan,
            result,
            &events,
            &descriptor_writes,
            &sidecar_writes,
            &after,
            &control,
            &side,
        )?;
        self.result = Some(result);
        self.after = Some(after);
        self.after_control = Some(control);
        self.after_side = Some(side);
        self.events = events;
        self.descriptor_writes = descriptor_writes;
        self.sidecar_writes = sidecar_writes;
        Ok(())
    }
    #[allow(clippy::too_many_arguments)]
    fn verify_effects(
        &self,
        plan: &HeapMapIteratorPlan,
        result: [u64; 3],
        events: &[HeapMapEvent],
        descriptor: &[u16],
        writes: &[u16],
        maps: &[HeapMapMapping],
        after: &Control,
        side: &Sidecar,
    ) -> Result<(), String> {
        let mut want = self.side.clone();
        let offsets: Vec<u16> = match self.site.operation {
            I::Map(op) => {
                let p = self.raw.as_ref().ok_or("iterator raw pending absent")?;
                verify_runtime(p, after, maps, [result[0], result[1]], events, descriptor)?;
                let token = if op == O::Create {
                    result[0]
                } else {
                    p.args[0]
                };
                let idx = self
                    .control
                    .rows
                    .get(&token)
                    .or_else(|| after.rows.get(&token))
                    .ok_or("iterator touched map identity absent")?
                    .0;
                let (_, value) = plan.kinds(p.site.owner)?;
                if matches!(op, O::Put | O::Get | O::Remove) && !value.accepts(result[1]) {
                    return err("iterator map result not canonical");
                }
                let changed = match op {
                    O::Create => {
                        if want.revisions[idx] != 0 {
                            return err("iterator create stale revision");
                        }
                        false
                    }
                    O::Drop => {
                        want.revisions[idx] = 0;
                        true
                    }
                    O::Reserve if result[0] == 1 => true,
                    O::Put if matches!(result[0], 0 | 1) => true,
                    O::Remove if result[0] == 1 => true,
                    _ => false,
                };
                if changed && op != O::Drop {
                    want.revisions[idx] = want.revisions[idx]
                        .checked_add(1)
                        .ok_or("iterator revision overflow")?;
                }
                if changed {
                    vec![(idx * 8) as u16]
                } else {
                    vec![]
                }
            }
            I::Begin | I::Next | I::End => {
                if self.control.rows != after.rows
                    || self.control.frontier != after.frontier
                    || self.before != maps
                    || !descriptor.is_empty()
                {
                    return err("iterator helper mutated owner/descriptor");
                }
                match self.site.operation {
                    I::Begin => {
                        let &(idx, t) = self
                            .control
                            .rows
                            .get(&self.args[0])
                            .ok_or("iterator begin owner absent")?;
                        if !events.is_empty() || result != [want.next, 0, 0] {
                            return err("iterator begin result/heap effects differ");
                        }
                        want.active = Some(HeapMapIteratorCursor {
                            token: want.next,
                            owner: t.token,
                            base: t.base,
                            capacity_bytes: t.capacity_bytes,
                            revision: want.revisions[idx],
                            position: 0,
                        });
                        want.next += 1;
                        vec![144, 152, 160, 168, 176, 136, 128]
                    }
                    I::Next => {
                        let mut cur = want.active.ok_or("iterator next inactive")?;
                        let (expected, pos, reads) = expected_next(cur, &self.before)?;
                        let owner = self
                            .owners
                            .iter()
                            .find(|(_, id)| *id == cur.owner)
                            .ok_or("iterator lender role missing")?
                            .0;
                        let (key, value) = plan.kinds(owner)?;
                        if expected != result
                            || reads != events
                            || !key.accepts(result[1])
                            || !value.accepts(result[2])
                        {
                            return err("iterator next exact ordered reads/result differ");
                        }
                        let changed = cur.position != pos;
                        cur.position = pos;
                        want.active = Some(cur);
                        if changed { vec![176] } else { vec![] }
                    }
                    I::End => {
                        if result != [0; 3] || !events.is_empty() {
                            return err("iterator end result/heap effects differ");
                        }
                        want.active = None;
                        vec![136, 144, 152, 160, 168, 176]
                    }
                    _ => unreachable!(),
                }
            }
        };
        if *side != want || writes != write_bytes(&offsets) {
            return err("iterator exact sidecar write order/state differs");
        }
        Ok(())
    }
    fn expected(&self, marker: u16) -> Result<BTreeMap<u16, u64>, String> {
        let r = self
            .result
            .ok_or("iterator caller store before helper return")?;
        let mut out = BTreeMap::new();
        let owner = || self.site.owner.ok_or("iterator map owner role missing");
        let cursor = || self.site.cursor.ok_or("iterator cursor role missing");
        match self.site.operation {
            I::Map(O::Create) => {
                out.insert(owner()?, r[0]);
            }
            I::Map(O::Drop) => {
                out.insert(owner()?, 0);
            }
            I::Map(O::Move) => {
                out.insert(owner()?, 0);
                out.insert(self.site.dest.ok_or("iterator move dest absent")?, r[0]);
            }
            I::Map(_) => {
                out.insert(self.site.status.ok_or("iterator map status absent")?, r[0]);
                if let Some(v) = self.site.value {
                    out.insert(v, r[1]);
                }
            }
            I::Begin => {
                out.insert(cursor()?, r[0]);
            }
            I::End => {
                out.insert(cursor()?, 0);
            }
            I::Next => {
                out.insert(
                    self.site.status.ok_or("iterator present slot absent")?,
                    r[0],
                );
            }
        }
        out.insert(marker, u64::from(self.site.marker.value));
        Ok(out)
    }
    fn main_writes(
        &mut self,
        cpu: &mut Cpu<'_>,
        i: &Instruction,
        main: u64,
        slot: u64,
        plan: &HeapMapIteratorPlan,
    ) -> Result<bool, String> {
        let masks = cpu.resource_frames[0].heap_map_take_writes();
        let writes = masks
            .iter()
            .enumerate()
            .filter(|(_, m)| **m != 0)
            .collect::<Vec<_>>();
        if writes.is_empty() {
            return Ok(false);
        }
        let [(at, mask)] = writes.as_slice() else {
            return err("iterator multiple caller role stores");
        };
        let at = *at as u16;
        let expected = self.expected(plan.marker_slot)?;
        if **mask != 255
            || !self.written.insert(at)
            || expected.get(&at).copied() != Some(cpu.mem(slot + 8 * u64::from(at), 8)?)
        {
            return err("iterator caller unexpected/duplicate role store");
        }
        if self.site.operation == I::Map(O::Move)
            && self.site.dest == Some(at)
            && !self.written.contains(&self.site.owner.ok_or("move owner")?)
        {
            return err("iterator move wrote destination before clear");
        }
        if at == plan.marker_slot {
            if i.mnemonic() != M::Mov
                || i.op0_kind() != K::Memory
                || i.memory_size().size() != 8
                || cpu.addr(i)? != slot + 8 * u64::from(at)
                || i.ip() - main < u64::from(self.site.marker.start)
                || i.next_ip() - main > u64::from(self.site.marker.end)
                || self.written.len() != expected.len()
            {
                return err("iterator final marker differs");
            }
            return Ok(true);
        }
        Ok(false)
    }
    fn finish(
        self,
        cpu: &Cpu<'_>,
        slot: u64,
        plan: &HeapMapIteratorPlan,
    ) -> Result<HeapMapIteratorOperationObservation, String> {
        let mut expect = self.expected(plan.marker_slot)?;
        let result = self.result.ok_or("iterator result missing")?;
        if self.written != expect.keys().copied().collect() {
            return err("iterator caller role set incomplete");
        }
        if self.site.operation == I::Next {
            expect.insert(self.site.key.ok_or("iterator key role missing")?, result[1]);
            expect.insert(
                self.site.value.ok_or("iterator value role missing")?,
                result[2],
            );
        }
        let words = snapshot_words(cpu, slot, &plan.raw())?;
        if words.iter().enumerate().any(|(i, &v)| {
            v != expect
                .get(&(i as u16))
                .copied()
                .unwrap_or(self.before_words[i])
        }) {
            return err("iterator caller role changed outside exact stores");
        }
        let owners_after = owner_words(&plan.raw(), &words)?;
        let after = self.after.ok_or("iterator backing observation missing")?;
        let control = self
            .after_control
            .ok_or("iterator control observation missing")?;
        let side = self
            .after_side
            .ok_or("iterator sidecar observation missing")?;
        canonical(plan, &owners_after, &control, &after)?;
        cursor_binding(plan, &words, &side)?;
        Ok(HeapMapIteratorOperationObservation {
            site: u32::from(self.site.marker.value) - 1,
            offset: self.site.offset,
            kind: self.site.operation,
            args: self.args,
            result,
            before: self.before,
            after,
            events: self.events,
            owners_before: self.owners,
            owners_after,
            table_before: self.control.visible(),
            table_after: control.visible(),
            descriptor_writes: self.descriptor_writes,
            cursor_before: self.side.active,
            cursor_after: side.active,
            revisions_before: self.side.revisions,
            revisions_after: side.revisions,
            sidecar_writes: self.sidecar_writes,
        })
    }
}
fn no_extra_frame_writes(cpu: &mut Cpu<'_>, plan: &HeapMapIteratorPlan) -> Result<(), String> {
    let first = (plan.slot_offset / 8) as usize;
    let last = first + usize::from(plan.slot_words);
    if cpu.resource_frames[1]
        .heap_map_take_writes()
        .iter()
        .enumerate()
        .any(|(i, &m)| m != 0 && !(first..last).contains(&i))
    {
        return err("iterator write to caller frame padding/saved return");
    }
    Ok(())
}
/// Independently execute only the bounded decoder; never a host process.
/// The explicit iterator catalog and exact marker/state prevent use as
/// ordinary raw Map, Set or general pointer admission.
pub fn model_closed_heap_map_iterator_elf_checked(
    bytes: &[u8],
    fuel: u64,
    plan: &HeapMapIteratorPlan,
    choices: &[ResourceFixtureAllocation],
) -> Result<HeapMapIteratorModelRun, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel == 0 || fuel > 5_000_000 || choices.len() > 3 {
        return err("iterator model work bound exceeded");
    }
    let mut memory = Memory::new_heap_map_fixture(choices)?;
    let image = Image::new(bytes, Some(&mut memory))?;
    let funcs = fixed_fixture_symbols(
        bytes,
        [
            (b"_start\0", 0x12),
            (b"rable_main\0", 0x12),
            (b"rable_map_create\0", 0x12),
            (b"rable_map_try_reserve\0", 0x12),
            (b"rable_map_put\0", 0x12),
            (b"rable_map_get\0", 0x12),
            (b"rable_map_remove\0", 0x12),
            (b"rable_map_drop\0", 0x12),
            (b"rable_map_iter_begin\0", 0x12),
            (b"rable_map_iter_next\0", 0x12),
            (b"rable_map_iter_end\0", 0x12),
        ],
    )?;
    let start = funcs[0];
    let main = funcs[1];
    if image.entry != start.0 {
        return err("iterator startup entry differs");
    }
    plan.validate(&image, &funcs)?;
    let (state, side) =
        state_addresses(bytes, &image, HeapMapTier::Slots8, HeapMapMode::Map, true)?;
    memory.bind_heap_map_control(state, CONTROL_BYTES)?;
    memory.bind_heap_map_iter_control(side.ok_or("iterator static state missing")?)?;
    let initial = Control::read(&memory, &[])?;
    if initial.frontier != 1
        || !initial.rows.is_empty()
        || Sidecar::read(&memory, &initial)? != Sidecar::initial()
    {
        return err("iterator initial control differs");
    }
    let mut cpu = Cpu {
        r: [Default::default(); 16],
        stack: BTreeMap::new(),
        file_fold_window: None,
        mini_stack: None,
        fixture_result: None,
        repeated_state_slot: None,
        resource_frames: vec![],
        memory: Some(memory),
        stdio: None,
        stream: None,
        bulk: None,
        file: None,
        xmm: [None; 16],
        flags: Default::default(),
        ip: image.entry,
        image,
    };
    cpu.setreg(R::RSP, STACK_TOP)?;
    cpu.setreg(R::RBP, 0)?;
    for r in SAVED {
        cpu.setreg(r, 0)?;
    }
    let mut phase = 0u8;
    let mut prologue = 0usize;
    let mut closing = 0usize;
    let mut slot = 0;
    let mut base = 0;
    let mut frame_rbp = 0;
    let mut pending: Option<IterPending> = None;
    let mut operations = vec![];
    let mut ready = false;
    let mut return_ip = 0;
    let mut observed_return = None;
    let mut positive_reserves = 0;
    let raw_plan = plan.raw();
    for steps in 0..fuel {
        let i = cpu.image.instr(cpu.ip)?;
        match phase {
            0 => {
                if i.ip() != start.0 || !direct(&i, main.0) {
                    return err("iterator startup call differs");
                }
                return_ip = i.next_ip();
                step(&mut cpu, &i)?;
                phase = 1;
            }
            1 => {
                if !range(i.ip(), main)
                    || !match prologue {
                        0 => regone(&i, M::Push, R::RBP),
                        1 => regpair(&i, M::Mov, R::RBP, R::RSP),
                        2 => adjust(&i, M::Sub, u64::from(plan.frame_size)),
                        _ => false,
                    }
                {
                    return err("iterator main frame prologue differs");
                }
                step(&mut cpu, &i)?;
                prologue += 1;
                if prologue == 3 {
                    frame_rbp = cpu.reg(R::RBP)?;
                    base = cpu.reg(R::RSP)?;
                    if frame_rbp.checked_sub(u64::from(plan.frame_size)) != Some(base)
                        || frame_rbp != STACK_TOP - 16
                    {
                        return err("iterator exact caller frame differs");
                    }
                    slot = base + u64::from(plan.slot_offset);
                    Cpu::stack_range(slot, 8)?;
                    Cpu::stack_range(slot + 8 * u64::from(plan.slot_words - 1), 8)?;
                    cpu.resource_frames
                        .push(RoleWrites::heap_map_frame(slot, plan.slot_words as usize));
                    cpu.resource_frames.push(RoleWrites::heap_map_frame(
                        base,
                        plan.frame_size as usize / 8 + 2,
                    ));
                    phase = 2;
                }
            }
            2 => {
                if let Some(p) = pending.as_mut()
                    && p.result.is_none()
                {
                    let target = funcs[p
                        .site
                        .operation
                        .index()
                        .ok_or("iterator move called runtime")?];
                    if !range(i.ip(), target) || i.mnemonic() == M::Call {
                        return err("iterator helper escaped exact symbol");
                    }
                    if i.mnemonic() == M::Syscall {
                        let number = cpu.reg(R::RAX)?;
                        if !matches!(
                            (p.site.operation, number),
                            (I::Map(O::Reserve), 9 | 11) | (I::Map(O::Drop), 11)
                        ) {
                            return err("unexpected iterator runtime syscall");
                        }
                        if number == 9 && mem(&cpu).heap_map_consumed()? == choices.len() {
                            let requested = p.args[1] * ENTRY_BYTES;
                            let args = [
                                cpu.reg(R::RDI)?,
                                cpu.reg(R::RSI)?,
                                cpu.reg(R::RDX)?,
                                cpu.reg(R::R10)?,
                                cpu.reg(R::R8)?,
                                cpu.reg(R::R9)?,
                            ];
                            let old = p
                                .control
                                .rows
                                .get(&p.args[0])
                                .ok_or("iterator missing reserve owner")?
                                .1;
                            let control = Control::read(mem(&cpu), &p.before)?;
                            if args != [0, requested, 3, 0x22, u64::MAX, 0]
                                || requested <= old.capacity_bytes
                                || mem(&cpu).heap_map_snapshot()? != p.before
                                || control.rows != p.control.rows
                                || control.frontier != p.control.frontier
                                || Sidecar::read(mem(&cpu), &control)? != p.side
                                || !mem_mut(&mut cpu).finish_heap_map_events()?.is_empty()
                                || !mem_mut(&mut cpu).take_heap_map_control_writes()?.is_empty()
                                || !mem_mut(&mut cpu).take_heap_map_iter_writes()?.is_empty()
                                || snapshot_words(&cpu, slot, &raw_plan)? != p.before_words
                            {
                                return err(
                                    "iterator missing response after unexpected mutation/request",
                                );
                            }
                            no_role_writes(&mut cpu)?;
                            no_extra_frame_writes(&mut cpu, plan)?;
                            return Ok(HeapMapIteratorModelRun::MissingResponse(Box::new(
                                HeapMapIteratorMissingResponse {
                                    site: u32::from(p.site.marker.value) - 1,
                                    offset: p.site.offset,
                                    args: p.args,
                                    operations,
                                    allocations_consumed: choices.len(),
                                    requested_bytes: requested,
                                    owners: p.owners.clone(),
                                    tables: p.control.visible(),
                                    mappings: p.before.clone(),
                                    cursor: p.side.active,
                                    revisions: p.side.revisions,
                                },
                            )));
                        }
                    }
                    if i.mnemonic() == M::Ret {
                        if i.op_count() != 0
                            || cpu.reg(R::RSP)? != p.entry_sp
                            || cpu.mem(p.entry_sp, 8)? != p.return_ip
                            || cpu.reg(R::RBP)? != p.rbp
                            || saved(&cpu)? != p.saved
                        {
                            return err("iterator helper return ABI differs");
                        }
                        step(&mut cpu, &i)?;
                        no_role_writes(&mut cpu)?;
                        no_extra_frame_writes(&mut cpu, plan)?;
                        if cpu.ip != p.return_ip || cpu.reg(R::RSP)? != base {
                            return err("iterator actual return site differs");
                        }
                        p.observe_return(&mut cpu, slot, plan)?;
                    } else {
                        if step(&mut cpu, &i)?.is_some() {
                            return err("iterator helper exited process");
                        }
                        p.helper_writes(&mut cpu, &i, slot)?;
                        no_extra_frame_writes(&mut cpu, plan)?;
                    }
                    continue;
                }
                if !range(i.ip(), main) || cpu.reg(R::RSP)? != base || cpu.reg(R::RBP)? != frame_rbp
                {
                    return err("iterator caller escaped exact frame");
                }
                let offset = u32::try_from(i.ip() - main.0)
                    .map_err(|_| "iterator caller PC outside catalog")?;
                if let Some(site) = plan.sites.iter().find(|s| s.offset == offset).copied() {
                    if pending.is_some() || plan.sites.get(operations.len()) != Some(&site) {
                        return err("iterator site repeated/skipped/reordered");
                    }
                    if !ready {
                        if !cpu.resource_frames[0].heap_map_initialized()
                            || snapshot_words(&cpu, slot, &raw_plan)?
                                .iter()
                                .any(|&v| v != 0)
                        {
                            return err("iterator caller role initialization differs");
                        }
                        let _ = cpu.resource_frames[0].heap_map_take_writes();
                        ready = true;
                    }
                    let p = IterPending::new(&cpu, slot, plan, site, &i)?;
                    if site.operation == I::Map(O::Reserve) && p.args[1] > 0 {
                        positive_reserves += 1;
                        if positive_reserves > 3 {
                            return err("iterator reserve site bound exceeded");
                        }
                    }
                    if let Some(idx) = site.operation.index() {
                        if !direct(&i, funcs[idx].0) {
                            return err("iterator actual call target differs");
                        }
                        mem_mut(&mut cpu).begin_heap_map_events()?;
                        step(&mut cpu, &i)?;
                        no_role_writes(&mut cpu)?;
                        no_extra_frame_writes(&mut cpu, plan)?;
                        if cpu.ip != funcs[idx].0 || cpu.reg(R::RSP)? != p.entry_sp {
                            return err("iterator actual helper entry differs");
                        }
                        pending = Some(p);
                        continue;
                    }
                    pending = Some(p);
                }
                if i.mnemonic() == M::Call || i.mnemonic() == M::Syscall {
                    return err("uncatalogued iterator caller effect");
                }
                if adjust(&i, M::Add, u64::from(plan.frame_size)) {
                    let control = Control::read(mem(&cpu), &[])?;
                    let side = Sidecar::read(mem(&cpu), &control)?;
                    let words = snapshot_words(&cpu, slot, &raw_plan)?;
                    if pending.is_some()
                        || !ready
                        || operations.len() != plan.sites.len()
                        || !owner_words(&raw_plan, &words)?.is_empty()
                        || !mem(&cpu).heap_map_snapshot()?.is_empty()
                        || !control.rows.is_empty()
                        || side.active.is_some()
                        || side.revisions != [0; 16]
                    {
                        return err(
                            "iterator caller returned with live/incomplete owners or cursor",
                        );
                    }
                    cursor_binding(plan, &words, &side)?;
                    observed_return = Some(cpu.reg(R::RAX)?);
                    no_role_writes(&mut cpu)?;
                    no_extra_frame_writes(&mut cpu, plan)?;
                    step(&mut cpu, &i)?;
                    cpu.resource_frames.clear();
                    phase = 3;
                    continue;
                }
                if i.mnemonic() == M::Ret {
                    return err("iterator missing exact frame close");
                }
                if step(&mut cpu, &i)?.is_some() {
                    return err("iterator caller exited process");
                }
                no_extra_frame_writes(&mut cpu, plan)?;
                if let Some(p) = pending.as_mut() {
                    if p.main_writes(&mut cpu, &i, main.0, slot, plan)? {
                        operations.push(
                            pending
                                .take()
                                .expect("marked iterator operation")
                                .finish(&cpu, slot, plan)?,
                        );
                    }
                } else if ready {
                    no_role_writes(&mut cpu)?;
                }
            }
            3 => {
                if !range(i.ip(), main)
                    || !match closing {
                        0 => regpair(&i, M::Mov, R::RSP, R::RBP),
                        1 => regone(&i, M::Pop, R::RBP),
                        2 => i.mnemonic() == M::Ret && i.op_count() == 0,
                        _ => false,
                    }
                {
                    return err("iterator exact frame epilogue differs");
                }
                if closing == 2
                    && (cpu.reg(R::RSP)? != STACK_TOP - 8
                        || cpu.mem(STACK_TOP - 8, 8)? != return_ip
                        || cpu.reg(R::RBP)? != 0
                        || saved(&cpu)? != [0; 5]
                        || cpu.reg(R::RAX)? != observed_return.ok_or("iterator return absent")?)
                {
                    return err("iterator caller return ABI differs");
                }
                step(&mut cpu, &i)?;
                closing += 1;
                if closing == 3 {
                    if cpu.ip != return_ip || cpu.reg(R::RSP)? != STACK_TOP {
                        return err("iterator actual startup return differs");
                    }
                    phase = 4;
                }
            }
            4 => {
                if i.ip() != return_ip || !regpair(&i, M::Mov, R::RDI, R::RAX) {
                    return err("iterator startup exit transfer differs");
                }
                step(&mut cpu, &i)?;
                phase = 5;
            }
            5 => {
                if !range(i.ip(), start)
                    || i.mnemonic() != M::Mov
                    || i.op0_kind() != K::Register
                    || i.op0_register() != R::EAX
                    || i.op1_kind() != K::Immediate32
                    || i.immediate32() != 60
                {
                    return err("iterator exit syscall number differs");
                }
                step(&mut cpu, &i)?;
                phase = 6;
            }
            6 => {
                if !range(i.ip(), start)
                    || i.mnemonic() != M::Syscall
                    || cpu.reg(R::RAX)? != 60
                    || cpu.reg(R::RDI)? != observed_return.ok_or("iterator return missing")?
                {
                    return err("iterator final syscall differs");
                }
                let exit = step(&mut cpu, &i)?.ok_or("iterator no final exit")?;
                let consumed = mem(&cpu).heap_map_consumed()?;
                return Ok(HeapMapIteratorModelRun::Complete(
                    HeapMapIteratorObservation {
                        elf: ElfObservation {
                            exit: exit as u8,
                            exit_arg: exit,
                            instructions: steps + 1,
                        },
                        operations,
                        allocations_consumed: consumed,
                        unused_allocations: choices
                            .len()
                            .checked_sub(consumed)
                            .ok_or("iterator response extent differs")?,
                    },
                ));
            }
            _ => return err("invalid iterator model phase"),
        }
    }
    err("iterator x86 instruction budget exhausted (inconclusive)")
}

#[cfg(test)]
mod tests {
    use super::*;
    fn row(tag: u64, key: u64, value: u64) -> Vec<u8> {
        [tag, key, value]
            .into_iter()
            .flat_map(u64::to_le_bytes)
            .collect()
    }
    fn map(base: u64, rows: &[(u64, u64, u64)]) -> HeapMapMapping {
        HeapMapMapping {
            base,
            bytes: rows
                .iter()
                .flat_map(|&(tag, k, v)| row(tag, k, v))
                .collect(),
        }
    }
    fn cursor(base: u64, position: u64) -> HeapMapIteratorCursor {
        HeapMapIteratorCursor {
            token: 1,
            owner: 7,
            base,
            capacity_bytes: 96,
            revision: 3,
            position,
        }
    }
    fn plan() -> HeapMapIteratorPlan {
        HeapMapIteratorPlan {
            frame_size: 80,
            slot_offset: 0,
            slot_words: 8,
            owner_slots: vec![0, 1],
            owner_types: vec![
                (
                    HeapMapIteratorScalarKind::U8,
                    HeapMapIteratorScalarKind::I16,
                ),
                (
                    HeapMapIteratorScalarKind::Bool,
                    HeapMapIteratorScalarKind::U64,
                ),
            ],
            cursor_slots: vec![2, 3],
            marker_slot: 7,
            sites: vec![],
        }
    }
    #[test]
    fn exact_next_order_stale_lanes_and_stable_eof() {
        let maps = vec![
            map(
                0x1000,
                &[(0, 99, 65535), (1, 3, 32768), (0, 9, 123), (0, 0, 0)],
            ),
            map(0x2000, &[(1, 1, 77), (0, 0, 0)]),
        ];
        let (r, p, e) = expected_next(cursor(0x1000, 0), &maps).unwrap();
        assert_eq!((r, p), ([1, 3, 32768], 2));
        let addresses = e
            .as_chunks::<8>()
            .0
            .iter()
            .map(|c| match c[0] {
                HeapMapEvent::Access {
                    address,
                    write: false,
                    ..
                } => address,
                _ => panic!("read expected"),
            })
            .collect::<Vec<_>>();
        assert_eq!(addresses, [0x1000, 0x1018, 0x1020, 0x1028]);
        let (r, p, e) = expected_next(cursor(0x1000, 2), &maps).unwrap();
        assert_eq!((r, p, e.len()), ([0; 3], 4, 16));
        assert_eq!(
            expected_next(cursor(0x1000, 4), &maps).unwrap(),
            ([0; 3], 4, vec![])
        );
        assert!(expected_next(cursor(0x1000, 5), &maps).is_err());
    }
    fn pending() -> IterPending {
        let maps = vec![
            map(
                0x1000,
                &[(0, 99, 65535), (1, 3, 32768), (0, 9, 123), (0, 0, 0)],
            ),
            map(0x2000, &[(1, 1, 77), (0, 0, 0)]),
        ];
        let control = Control {
            frontier: 9,
            rows: [
                (
                    7,
                    (
                        0,
                        HeapMapTableState {
                            token: 7,
                            base: 0x1000,
                            capacity_bytes: 96,
                            initialized_bytes: 96,
                        },
                    ),
                ),
                (
                    8,
                    (
                        1,
                        HeapMapTableState {
                            token: 8,
                            base: 0x2000,
                            capacity_bytes: 48,
                            initialized_bytes: 48,
                        },
                    ),
                ),
            ]
            .into_iter()
            .collect(),
        };
        let mut side = Sidecar::initial();
        side.next = 2;
        side.revisions[0] = 3;
        side.revisions[1] = 2;
        side.active = Some(cursor(0x1000, 0));
        IterPending {
            site: HeapMapIteratorSite {
                offset: 10,
                operation: I::Next,
                owner: None,
                cursor: Some(2),
                dest: None,
                status: Some(4),
                key: Some(5),
                value: Some(6),
                marker: HeapMapMarker {
                    start: 20,
                    end: 24,
                    value: 1,
                },
            },
            args: [1, 0x3000, 0, 0],
            raw: None,
            before: maps,
            control,
            side,
            before_words: vec![7, 8, 1, 0, 0, 0, 0, 0],
            owners: vec![(0, 7), (1, 8)],
            result: None,
            after: None,
            after_control: None,
            after_side: None,
            events: vec![],
            descriptor_writes: vec![],
            sidecar_writes: vec![],
            written: BTreeSet::new(),
            helper_stores: vec![],
            return_ip: 0,
            entry_sp: 0,
            saved: [0; 5],
            rbp: 0,
        }
    }
    #[test]
    fn exact_cursor_result_reads_and_revision_reject_same_value_writes() {
        let p = pending();
        let plan = plan();
        canonical(&plan, &p.owners, &p.control, &p.before).unwrap();
        cursor_binding(&plan, &p.before_words, &p.side).unwrap();
        let (r, pos, e) = expected_next(p.side.active.unwrap(), &p.before).unwrap();
        let mut side = p.side.clone();
        side.active.as_mut().unwrap().position = pos;
        let writes = write_bytes(&[176]);
        let verify =
            |r, events: &[HeapMapEvent], w: &[u16], maps: &[HeapMapMapping], after: &Sidecar| {
                p.verify_effects(&plan, r, events, &[], w, maps, &p.control, after)
            };
        verify(r, &e, &writes, &p.before, &side).unwrap();
        let mut wrong = e.clone();
        wrong[0] = HeapMapEvent::Access {
            address: 0x1030,
            byte: 0,
            write: false,
        };
        assert!(verify(r, &wrong, &writes, &p.before, &side).is_err());
        let mut wrong = e.clone();
        wrong.push(HeapMapEvent::Access {
            address: 0x2000,
            byte: 1,
            write: true,
        });
        assert!(verify(r, &wrong, &writes, &p.before, &side).is_err());
        let mut wrong = side.clone();
        wrong.revisions[1] += 1;
        assert!(verify(r, &e, &writes, &p.before, &wrong).is_err());
        assert!(verify(r, &e, &write_bytes(&[176, 8]), &p.before, &side).is_err());
        let mut wrong = p.before.clone();
        wrong[1].bytes[16] ^= 1;
        assert!(verify(r, &e, &writes, &wrong, &side).is_err());
        assert!(verify([1, 3, 32769], &e, &writes, &p.before, &side).is_err());
        let mut wrong = p.before.clone();
        wrong[0].bytes[10] = 1; // noncanonical stale u8
        assert!(canonical(&plan, &p.owners, &p.control, &wrong).is_err());
        let mut words = p.before_words.clone();
        words[2] = 0;
        words[3] = 1;
        assert!(cursor_binding(&plan, &words, &p.side).is_err());
    }
    #[test]
    fn sidecar_exact_opt_in_extent_writes_and_retirement() {
        let mut memory = Memory::new_heap_map_fixture(&[]).unwrap();
        let mut desc = vec![0; 520];
        desc[512] = 1;
        let mut side = vec![0; 184];
        side[128] = 1;
        memory.static_segment(0x1000, &desc, 520).unwrap();
        memory.static_segment(0x2000, &side, 184).unwrap();
        memory.bind_heap_map_control(0x1000, 520).unwrap();
        memory.begin_heap_map_events().unwrap();
        assert!(!memory.write(0x2000, &[0; 8]));
        assert!(memory.finish_heap_map_events().unwrap().is_empty());
        assert!(memory.bind_heap_map_iter_control(0x1000).is_err());
        memory.bind_heap_map_iter_control(0x2000).unwrap();
        assert!(memory.bind_heap_map_iter_control(0x2000).is_err());
        let control = Control::read(&memory, &[]).unwrap();
        assert_eq!(
            Sidecar::read(&memory, &control).unwrap(),
            Sidecar::initial()
        );
        assert!(!memory.write(0x2000, &[0; 8]));
        memory.begin_heap_map_events().unwrap();
        assert!(memory.write(0x2088, &[0; 8]));
        assert!(memory.write(0x2080, &[1, 0, 0, 0, 0, 0, 0, 0]));
        assert!(!memory.write(0x2081, &[0; 8]));
        assert!(!memory.write(0x20b8, &[0; 8]));
        assert!(memory.finish_heap_map_events().unwrap().is_empty());
        assert_eq!(
            memory.take_heap_map_iter_writes().unwrap(),
            write_bytes(&[136, 128])
        );
        assert!(memory.take_heap_map_control_writes().unwrap().is_empty());
        memory.begin_heap_map_events().unwrap();
        assert!(memory.write(0x2090, &[1, 0, 0, 0, 0, 0, 0, 0]));
        assert!(Sidecar::read(&memory, &control).is_err()); // retired cursor not neutral
    }
}

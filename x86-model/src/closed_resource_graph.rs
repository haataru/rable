//! Separate finite decoded observation for compiler-bound numeric resource
//! function identities. The old fixed fixture and typed Sample keep their
//! own descriptor checks and public observations. No host execution or
//! new machine operation, capability, address authority or admission.
use super::*;

const GRAPH_FUNCTION_LIMIT: usize = 64;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResourceGraphTarget {
    Function(u16),
    Primitive(ResourceFixturePrimitive),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResourceGraphResult {
    Unit,
    Scalar(ResourceFixtureRole),
    Owner,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResourceGraphReturnOrigin {
    Fresh,
    TransferParam(u16),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResourceGraphSite {
    pub offset: u32,
    pub target: ResourceGraphTarget,
    pub owner: Option<u16>,
    pub block: u16,
    pub instruction: u16,
    pub arguments: Vec<ResourceFixtureArgument>,
    pub owner_result: Option<u16>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResourceGraphFrame {
    pub function: u16,
    pub frame_size: u32,
    pub slot_offset: u32,
    pub slot_words: u16,
    pub roles: Vec<ResourceFixtureRole>,
    pub calls: Vec<ResourceGraphSite>,
    pub parameter_slots: Vec<u16>,
    pub result: ResourceGraphResult,
    pub return_owner: Option<u16>,
    pub return_origin: Option<ResourceGraphReturnOrigin>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResourceGraphValue {
    Unit,
    Scalar(u64),
    Owner(u64),
    Shared(u64),
    Exclusive(u64),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ResourceGraphEvent {
    Enter {
        activation: u64,
        function: u16,
        arguments: Vec<ResourceGraphValue>,
        state: Vec<ResourceFixtureSnapshot>,
    },
    Return {
        activation: u64,
        function: u16,
        result: ResourceGraphValue,
        state: Vec<ResourceFixtureSnapshot>,
    },
    Primitive {
        operation: ResourceFixturePrimitive,
        owner: u64,
        argument: Option<u64>,
        result: i64,
        before: Vec<ResourceFixtureSnapshot>,
        after: Vec<ResourceFixtureSnapshot>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResourceGraphObservation {
    pub elf: ElfObservation,
    pub events: Vec<ResourceGraphEvent>,
    pub allocations_consumed: usize,
    pub unused_allocations: usize,
    pub retired: Vec<u64>,
}

// Fixed fixture conversion only after its original descriptor validator has
// succeeded. Its old enum, explicit signatures, result constraints and
// observation types remain unchanged. Unit and generic IDs are not added to
// those APIs. The typed Sample uses the same fixed-main conversion.
pub(super) fn fixed_id(f: ResourceFixtureFunction) -> u16 {
    FUNCTIONS
        .iter()
        .position(|&x| x == f)
        .expect("fixed fixture identity") as u16
}

pub(super) fn fixed_frame(frame: &ResourceFixtureFrame) -> ResourceGraphFrame {
    let (_, sig) = signature(frame.function);
    ResourceGraphFrame {
        function: fixed_id(frame.function),
        frame_size: frame.frame_size,
        slot_offset: frame.slot_offset,
        slot_words: frame.slot_words,
        roles: frame.roles.clone(),
        calls: frame
            .calls
            .iter()
            .map(|s| ResourceGraphSite {
                offset: s.offset,
                target: match s.target {
                    ResourceFixtureTarget::Function(f) => {
                        ResourceGraphTarget::Function(fixed_id(f))
                    }
                    ResourceFixtureTarget::Primitive(p) => ResourceGraphTarget::Primitive(p),
                },
                owner: s.owner,
                block: s.block,
                instruction: s.instruction,
                arguments: s.arguments.clone(),
                owner_result: s.owner_result,
            })
            .collect(),
        parameter_slots: frame.parameter_slots.clone(),
        result: if sig == ResourceFixtureRole::Owner {
            ResourceGraphResult::Owner
        } else {
            ResourceGraphResult::Scalar(sig)
        },
        return_owner: frame.return_owner,
        // Existing fixed Identity check stays exactly in its prior branch.
        return_origin: None,
    }
}

pub(super) fn fixed_event(event: ResourceGraphEvent) -> Result<ResourceFixtureEvent, String> {
    fn function(id: u16) -> Result<ResourceFixtureFunction, String> {
        FUNCTIONS
            .get(usize::from(id))
            .copied()
            .ok_or("non-fixed observed function".into())
    }
    fn value(v: ResourceGraphValue) -> Result<ResourceFixtureValue, String> {
        Ok(match v {
            ResourceGraphValue::Scalar(v) => ResourceFixtureValue::Scalar(v),
            ResourceGraphValue::Owner(v) => ResourceFixtureValue::Owner(v),
            ResourceGraphValue::Shared(v) => ResourceFixtureValue::Shared(v),
            ResourceGraphValue::Exclusive(v) => ResourceFixtureValue::Exclusive(v),
            ResourceGraphValue::Unit => return err("unexpected fixed unit result"),
        })
    }
    Ok(match event {
        ResourceGraphEvent::Enter {
            activation,
            function: id,
            arguments,
            state,
        } => ResourceFixtureEvent::Enter {
            activation,
            function: function(id)?,
            arguments: arguments
                .into_iter()
                .map(value)
                .collect::<Result<Vec<_>, _>>()?,
            state,
        },
        ResourceGraphEvent::Return {
            activation,
            function: id,
            result,
            state,
        } => ResourceFixtureEvent::Return {
            activation,
            function: function(id)?,
            result: value(result)?,
            state,
        },
        ResourceGraphEvent::Primitive {
            operation,
            owner,
            argument,
            result,
            before,
            after,
        } => ResourceFixtureEvent::Primitive {
            operation,
            owner,
            argument,
            result,
            before,
            after,
        },
    })
}

// Validate only the freshly cleared actual return word's provenance.
// Caller/owner coverage and actual handle lookup are still checked by Watch.
pub(super) fn check_return_origin(
    desc: &ResourceGraphFrame,
    args: &[u64],
    fresh_floor: u64,
    raw: u64,
    id: u64,
) -> Result<(), String> {
    match desc.return_origin {
        Some(ResourceGraphReturnOrigin::Fresh) if id >= fresh_floor => Ok(()),
        Some(ResourceGraphReturnOrigin::Fresh) => {
            err("resource graph fresh return predates actual activation")
        }
        Some(ResourceGraphReturnOrigin::TransferParam(formal)) => {
            let index = desc
                .parameter_slots
                .iter()
                .position(|&s| s == formal)
                .ok_or("missing returned resource graph parameter")?;
            if desc.role(formal)? != ResourceFixtureRole::Owner || args.get(index) != Some(&raw) {
                return err("resource graph transferred return differs from exact taken argument");
            }
            Ok(())
        }
        None => err("missing resource graph return provenance"),
    }
}

impl ResourceGraphFrame {
    pub(super) fn role(&self, slot: u16) -> Result<ResourceFixtureRole, String> {
        self.roles
            .get(usize::from(slot))
            .copied()
            .ok_or("resource graph role out of range".into())
    }

    fn validate_geometry(&self, size: u64) -> Result<(), String> {
        if usize::from(self.function) >= GRAPH_FUNCTION_LIMIT
            || self.roles.len() != usize::from(self.slot_words)
            || self.roles.is_empty()
            || self.roles.len() > 256
            || self.frame_size > 4096
            || !self.frame_size.is_multiple_of(16)
            || !self.slot_offset.is_multiple_of(8)
            || u64::from(self.slot_offset) + 8 * u64::from(self.slot_words)
                > u64::from(self.frame_size)
            || self.parameter_slots.len() > 2
            || self.calls.len() > MAX_EVENTS
        {
            return err("unsupported resource graph frame descriptor");
        }
        let mut offsets = self.calls.iter().map(|s| s.offset).collect::<Vec<_>>();
        offsets.sort_unstable();
        if offsets.iter().any(|&v| u64::from(v) + 5 > size)
            || offsets
                .windows(2)
                .any(|p| u64::from(p[0]) + 5 > u64::from(p[1]))
        {
            return err("resource graph call sites overlap or exceed extent");
        }
        if self
            .parameter_slots
            .iter()
            .enumerate()
            .any(|(i, &s)| self.role(s).is_err() || self.parameter_slots[..i].contains(&s))
        {
            return err("resource graph parameter role is invalid");
        }
        match (self.result, self.return_owner, self.return_origin) {
            (ResourceGraphResult::Unit, None, None) => (),
            (ResourceGraphResult::Scalar(role), None, None) if !role.handle() => (),
            (ResourceGraphResult::Owner, Some(slot), Some(origin))
                if self.role(slot)? == ResourceFixtureRole::Owner =>
            {
                if let ResourceGraphReturnOrigin::TransferParam(formal) = origin
                    && (!self.parameter_slots.contains(&formal)
                        || self.role(formal)? != ResourceFixtureRole::Owner)
                {
                    return err("resource graph transfer origin is not an exact taken parameter");
                }
            }
            _ => return err("resource graph return role/origin mismatch"),
        }
        Ok(())
    }

    fn validate_sites(
        &self,
        entry: u16,
        frames: &BTreeMap<u16, ResourceGraphFrame>,
    ) -> Result<(), String> {
        for site in &self.calls {
            match site.target {
                ResourceGraphTarget::Function(target) => {
                    let callee = frames
                        .get(&target)
                        .ok_or("resource graph call names unknown function")?;
                    if target == entry
                        || site.owner.is_some()
                        || site.arguments.len() != callee.parameter_slots.len()
                        || site.owner_result.is_some()
                            != (callee.result == ResourceGraphResult::Owner)
                        || site
                            .owner_result
                            .is_some_and(|s| self.role(s).ok() != Some(ResourceFixtureRole::Owner))
                    {
                        return err("resource graph call target or result role mismatch");
                    }
                    for (&actual, &formal) in site.arguments.iter().zip(&callee.parameter_slots) {
                        let want = callee.role(formal)?;
                        let valid = match actual {
                            ResourceFixtureArgument::ScalarSlot(slot) => {
                                !want.handle() && self.role(slot)? == want
                            }
                            ResourceFixtureArgument::ScalarLiteral(v) => {
                                !want.handle() && want.canonical(v)
                            }
                            ResourceFixtureArgument::Take(slot) => {
                                want == ResourceFixtureRole::Owner
                                    && self.role(slot)? == ResourceFixtureRole::Owner
                            }
                            ResourceFixtureArgument::Share(slot) => {
                                want == ResourceFixtureRole::Shared
                                    && self.role(slot)? == ResourceFixtureRole::Owner
                            }
                            ResourceFixtureArgument::Mut(slot) => {
                                want == ResourceFixtureRole::Exclusive
                                    && self.role(slot)? == ResourceFixtureRole::Owner
                            }
                        };
                        if !valid {
                            return err("resource graph actual/formal call argument mismatch");
                        }
                    }
                }
                ResourceGraphTarget::Primitive(op) => {
                    let role = self.role(
                        site.owner
                            .ok_or("resource graph primitive lacks owner role")?,
                    )?;
                    if !site.arguments.is_empty()
                        || site.owner_result.is_some()
                        || match op {
                            ResourceFixturePrimitive::New | ResourceFixturePrimitive::Release => {
                                role != ResourceFixtureRole::Owner
                            }
                            ResourceFixturePrimitive::Grow | ResourceFixturePrimitive::Push => {
                                !matches!(
                                    role,
                                    ResourceFixtureRole::Owner | ResourceFixtureRole::Exclusive
                                )
                            }
                            _ => !role.handle(),
                        }
                    {
                        return err("resource graph primitive role mismatch");
                    }
                }
            }
        }
        Ok(())
    }
}

fn visit(
    id: u16,
    frames: &BTreeMap<u16, ResourceGraphFrame>,
    active: &mut BTreeSet<u16>,
    done: &mut BTreeMap<u16, usize>,
    depth: usize,
) -> Result<usize, String> {
    if depth > MAX_DEPTH || active.contains(&id) {
        return err("resource graph descriptor cycle or depth exceeds bound");
    }
    if let Some(&known) = done.get(&id) {
        if depth.checked_add(known - 1).is_none_or(|d| d > MAX_DEPTH) {
            return err("resource graph descriptor depth exceeds bound");
        }
        return Ok(known);
    }
    let frame = frames.get(&id).ok_or("missing resource graph frame")?;
    active.insert(id);
    let mut longest = 1;
    for site in &frame.calls {
        if let ResourceGraphTarget::Function(next) = site.target {
            longest = longest.max(1 + visit(next, frames, active, done, depth + 1)?);
        }
    }
    active.remove(&id);
    done.insert(id, longest);
    Ok(longest)
}

// Every name is derived solely from the bounded numeric function catalog;
// callers cannot select an arbitrary machine symbol/address. Private
// helpers are local text symbols, root and fixed runtime ABI global.
pub(super) type GraphCatalog = (
    BTreeMap<u16, ResourceGraphFrame>,
    BTreeMap<u16, (u64, u64)>,
    BTreeMap<ResourceFixturePrimitive, (u64, u64)>,
);

pub(super) fn catalog(
    bytes: &[u8],
    entry: u16,
    frames: &[ResourceGraphFrame],
) -> Result<GraphCatalog, String> {
    catalog_for_root(bytes, entry, frames, ResourceFixtureRole::U8)
}

// The separately gated canonical mixed fixture has exactly one closed
// ordinary u64 root. Its model observes the whole exit argument and checks
// the private bounded status before exit. The legacy graph catalog above
// cannot select this variant or any other scalar result.
pub(super) fn catalog_mixed_u64(
    bytes: &[u8],
    frame: &ResourceGraphFrame,
) -> Result<GraphCatalog, String> {
    catalog_for_root(
        bytes,
        frame.function,
        std::slice::from_ref(frame),
        ResourceFixtureRole::U64,
    )
}

/// Separate opt-in nested canonical mixed catalog. Legacy and single-frame
/// callers cannot select this route.
pub(super) fn catalog_nested_mixed_u64(
    bytes: &[u8],
    entry: u16,
    frames: &[ResourceGraphFrame],
) -> Result<GraphCatalog, String> {
    catalog_for_root(bytes, entry, frames, ResourceFixtureRole::U64)
}
fn catalog_for_root(
    bytes: &[u8],
    entry: u16,
    frames: &[ResourceGraphFrame],
    root_role: ResourceFixtureRole,
) -> Result<GraphCatalog, String> {
    if frames.is_empty()
        || frames.len() > GRAPH_FUNCTION_LIMIT
        || usize::from(entry) >= GRAPH_FUNCTION_LIMIT
    {
        return err("resource graph function catalog exceeds bound");
    }
    let mut by_id = BTreeMap::new();
    for frame in frames {
        if usize::from(frame.function) >= GRAPH_FUNCTION_LIMIT
            || by_id.insert(frame.function, frame.clone()).is_some()
        {
            return err("resource graph duplicate or invalid numeric function id");
        }
    }
    let root = by_id.get(&entry).ok_or("missing resource graph root")?;
    if !root.parameter_slots.is_empty()
        || root.result != ResourceGraphResult::Scalar(root_role)
        || root.return_owner.is_some()
        || root.return_origin.is_some()
    {
        return err(if root_role == ResourceFixtureRole::U64 {
            "mixed resource root must be closed u64"
        } else {
            "resource graph root must be closed u8"
        });
    }
    let mut ids: Vec<_> = by_id.keys().copied().filter(|&id| id != entry).collect();
    let mut names: Vec<Vec<u8>> = ids
        .iter()
        .map(|id| format!("rable_resource_fn_{id}\0").into_bytes())
        .collect();
    let private_count = ids.len();
    ids.push(entry);
    names.push(b"rable_main\0".to_vec());
    for name in [
        b"rable_buffer_new\0".as_slice(),
        b"rable_buffer_cap\0",
        b"rable_buffer_grow\0",
        b"rable_buffer_push\0",
        b"rable_buffer_len\0",
        b"rable_buffer_read\0",
        b"rable_buffer_release\0",
    ] {
        names.push(name.to_vec());
    }
    let refs: Vec<_> = names.iter().map(Vec::as_slice).collect();
    let ranges = bounded_resource_symbols(bytes, &refs, private_count)?;
    let functions: BTreeMap<_, _> = ids
        .iter()
        .copied()
        .zip(ranges[..ids.len()].iter().copied())
        .collect();
    let primitives = PRIMITIVES
        .into_iter()
        .zip(ranges[ids.len()..].iter().copied())
        .collect();
    for (&id, frame) in &by_id {
        let (lo, hi) = functions[&id];
        frame.validate_geometry(hi - lo)?;
        frame.validate_sites(entry, &by_id)?;
    }
    let mut visited = BTreeMap::new();
    visit(entry, &by_id, &mut BTreeSet::new(), &mut visited, 1)?;
    if visited.len() != by_id.len() {
        return err("resource graph includes unreachable numeric function definitions");
    }
    Ok((by_id, functions, primitives))
}

/// Internal finite decoded diagnostic. A caller must first bind the exact
/// verified source graph to its compiler-owned relative frame/call
/// descriptor and independently compare all reference schedules. This
/// API accepts no host paths, symbols or machine addresses.
#[doc(hidden)]
pub fn model_closed_resource_graph_elf(
    bytes: &[u8],
    fuel: u64,
    entry: u16,
    frames: &[ResourceGraphFrame],
    allocations: &[ResourceFixtureAllocation],
) -> Result<ResourceGraphObservation, String> {
    if bytes.len() > 16 * 1024 * 1024 || fuel > 5_000_000 || allocations.len() > 3 {
        return err("resource graph observation budget exceeded");
    }
    let (frames, functions, primitives) = catalog(bytes, entry, frames)?;
    let mut watch = Watch {
        frames,
        functions,
        primitives,
        stack: vec![],
        runtime: None,
        handles: BTreeMap::new(),
        seen: BTreeSet::new(),
        retired: vec![],
        events: vec![],
        next_activation: 0,
        next_id: 1,
        returned: None,
        typed: None,
        composed: None,
        mutation: None,
        text: None,
        pair: None,
        root: entry,
        generic: true,
    };
    let (elf, _, _, _, _) = model_observed(
        bytes,
        fuel,
        Some(byte_memory::Memory::new_resource_fixture(allocations)?),
        None,
        None,
        None,
        None,
        Some(CallWatch::ClosedResource(&mut watch)),
    )?;
    if watch.returned != Some(elf.exit_arg)
        || !watch.stack.is_empty()
        || watch.runtime.is_some()
        || !watch.handles.is_empty()
    {
        return err("resource graph observation ended without exact cleanup");
    }
    let allocations_consumed = watch.allocation_events();
    if allocations_consumed > allocations.len() {
        return err("resource graph allocation observation exceeds policy");
    }
    Ok(ResourceGraphObservation {
        elf,
        events: watch.events,
        allocations_consumed,
        unused_allocations: allocations.len() - allocations_consumed,
        retired: watch.retired,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn frame(id: u16, result: ResourceGraphResult) -> ResourceGraphFrame {
        ResourceGraphFrame {
            function: id,
            frame_size: 16,
            slot_offset: 0,
            slot_words: 1,
            roles: vec![ResourceFixtureRole::Owner],
            calls: vec![],
            parameter_slots: vec![],
            result,
            return_owner: None,
            return_origin: None,
        }
    }
    #[test]
    fn exact_return_provenance_requires_actual_identity() {
        let mut f = frame(3, ResourceGraphResult::Owner);
        f.return_owner = Some(0);
        f.return_origin = Some(ResourceGraphReturnOrigin::Fresh);
        assert!(check_return_origin(&f, &[], 5, 100, 4).is_err());
        assert!(check_return_origin(&f, &[], 5, 100, 5).is_ok());
        f.parameter_slots.push(0);
        f.return_origin = Some(ResourceGraphReturnOrigin::TransferParam(0));
        assert!(check_return_origin(&f, &[17], 5, 18, 8).is_err());
        assert!(check_return_origin(&f, &[17], 5, 17, 1).is_ok());
        f.return_origin = None;
        assert!(check_return_origin(&f, &[17], 5, 17, 1).is_err());
    }
    #[test]
    fn exact_graph_return_origin_and_call_shapes() {
        let mut child = frame(3, ResourceGraphResult::Owner);
        child.return_owner = Some(0);
        child.return_origin = Some(ResourceGraphReturnOrigin::TransferParam(0));
        assert!(child.validate_geometry(100).is_err());
        child.parameter_slots.push(0);
        assert!(child.validate_geometry(100).is_ok());
        let mut root = frame(7, ResourceGraphResult::Scalar(ResourceFixtureRole::U8));
        root.calls.push(ResourceGraphSite {
            offset: 10,
            target: ResourceGraphTarget::Function(3),
            owner: None,
            block: 1,
            instruction: 0,
            arguments: vec![ResourceFixtureArgument::Take(0)],
            owner_result: Some(0),
        });
        let mut frames = BTreeMap::from([(root.function, root.clone()), (child.function, child)]);
        assert!(root.validate_geometry(100).is_ok());
        assert!(root.validate_sites(7, &frames).is_ok());
        let mut bad = root.clone();
        bad.calls[0].target = ResourceGraphTarget::Function(7);
        assert!(bad.validate_sites(7, &frames).is_err());
        let mut bad = root.clone();
        bad.calls[0].arguments[0] = ResourceFixtureArgument::Share(0);
        assert!(bad.validate_sites(7, &frames).is_err());
        assert_eq!(
            visit(7, &frames, &mut BTreeSet::new(), &mut BTreeMap::new(), 1),
            Ok(2)
        );
        let next = frames.get_mut(&3).unwrap();
        next.calls.push(ResourceGraphSite {
            offset: 0,
            target: ResourceGraphTarget::Function(3),
            owner: None,
            block: 0,
            instruction: 0,
            arguments: vec![ResourceFixtureArgument::Take(0)],
            owner_result: Some(0),
        });
        assert!(visit(7, &frames, &mut BTreeSet::new(), &mut BTreeMap::new(), 1).is_err());
    }
}

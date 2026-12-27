//! Deterministic writable memory for the opt-in byte-buffer ELF profile.
//! This is an abstract process memory: it never invokes a host syscall.
use std::cell::RefCell;
pub(super) const MAX_MAPPING: u64 = 1024 * 1024;
const MAX_LIVE: usize = 17; // sixteen owners plus a replacement during grow
const MAX_STATIC: u64 = 64 * 1024;
const MAX_ATTEMPTS: u64 = 512;
pub(super) const ARENA_START: u64 = 0x0000_6000_0000_0000;
pub(super) const ARENA_END: u64 = ARENA_START + MAX_MAPPING * MAX_ATTEMPTS;
const ENOMEM: u64 = (-12i64) as u64;

struct Region {
    addr: u64,
    bytes: Vec<u8>,
    // Used only by the opt-in closed resource observer, not by normal maps.
    resource_writes: u128,
}

impl Region {
    fn offset(&self, addr: u64, len: usize) -> Option<usize> {
        let start = usize::try_from(addr.checked_sub(self.addr)?).ok()?;
        (start.checked_add(len)? <= self.bytes.len()).then_some(start)
    }
}

/// All addresses are model integers, never host pointers. Mappings occupy
/// separate deterministic 1 MiB slots; no address is reused during a run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResourceFixtureAllocation {
    Available,
    Denied,
}

struct ResourceSchedule {
    decisions: Vec<ResourceFixtureAllocation>,
    used: usize,
}
/// Actual modeled heap access, collected only during an armed append call.
/// Static state, stack, and observation snapshot reads do not enter this log.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AppendHeapAccess {
    pub(super) address: u64,
    pub(super) byte: u8,
    pub(super) write: bool,
}

pub(super) struct Memory {
    static_regions: Vec<Region>,
    maps: Vec<Region>,
    static_bytes: u64,
    attempts: u64,
    next: u64,
    allow_at_most: u64,
    resource: Option<ResourceSchedule>,
    append_access: RefCell<Option<Vec<AppendHeapAccess>>>,
}

fn zeros(len: usize) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(len)
        .map_err(|_| "model memory budget exhausted (inconclusive)")?;
    bytes.resize(len, 0);
    Ok(bytes)
}

impl Memory {
    pub(super) fn new(allow_at_most: u64) -> Result<Self, String> {
        if allow_at_most > MAX_MAPPING {
            return Err("unsupported allocation response profile".into());
        }
        Ok(Self {
            static_regions: vec![],
            maps: vec![],
            static_bytes: 0,
            attempts: 0,
            next: ARENA_START,
            allow_at_most,
            resource: None,
            append_access: RefCell::new(None),
        })
    }

    pub(super) fn new_resource_fixture(
        decisions: &[ResourceFixtureAllocation],
    ) -> Result<Self, String> {
        if decisions.len() > 3 {
            return Err("resource fixture schedule exceeds bound".into());
        }
        let mut memory = Self::new(64)?;
        memory.resource = Some(ResourceSchedule {
            decisions: decisions.to_vec(),
            used: 0,
        });
        Ok(memory)
    }

    pub(super) fn resource_consumed(&self) -> Result<usize, String> {
        self.resource
            .as_ref()
            .map(|p| p.used)
            .ok_or_else(|| "missing resource fixture policy".into())
    }

    pub(super) fn reset_resource_writes(&mut self) -> Result<(), String> {
        self.resource_consumed()?;
        for map in &mut self.maps {
            map.resource_writes = 0;
        }
        Ok(())
    }

    // Private exact-capacity live-region snapshot: invoked exclusively by the
    // observer using its own previously observed map result, never a caller
    // supplied pointer or a runtime-static layout. Only initialized bytes
    // are copied to the mathematical observation.
    pub(super) fn resource_snapshot(
        &self,
        base: u64,
        cap: u64,
        len: usize,
    ) -> Result<(Vec<u8>, u128), String> {
        self.resource_consumed()?;
        if cap == 0 || cap > 64 || len as u64 > cap {
            return Err("invalid resource fixture map snapshot extent".into());
        }
        let region = self
            .maps
            .iter()
            .find(|r| r.addr == base && r.bytes.len() as u64 == cap)
            .ok_or("resource fixture snapshot is not the exact live map")?;
        Ok((region.bytes[..len].to_vec(), region.resource_writes))
    }
    pub(super) fn resource_map_count(&self) -> Result<usize, String> {
        self.resource_consumed()?;
        Ok(self.maps.len())
    }

    pub(super) fn static_segment(
        &mut self,
        addr: u64,
        data: &[u8],
        len: u64,
    ) -> Result<(), String> {
        if len > MAX_STATIC - self.static_bytes || data.len() as u64 > len {
            return Err("writable static segment budget exceeded".into());
        }
        let mut bytes = zeros(len as usize)?;
        bytes[..data.len()].copy_from_slice(data);
        self.static_regions.push(Region {
            addr,
            bytes,
            resource_writes: 0,
        });
        self.static_bytes += len;
        Ok(())
    }

    pub(super) fn read(&self, addr: u64, out: &mut [u8]) -> bool {
        for region in &self.static_regions {
            if let Some(off) = region.offset(addr, out.len()) {
                out.copy_from_slice(&region.bytes[off..off + out.len()]);
                return true;
            }
        }
        for region in &self.maps {
            if let Some(off) = region.offset(addr, out.len()) {
                let bytes = &region.bytes[off..off + out.len()];
                if !Self::append_log(&self.append_access, addr, bytes, false) {
                    return false;
                }
                out.copy_from_slice(bytes);
                return true;
            }
        }
        false
    }

    pub(super) fn write(&mut self, addr: u64, src: &[u8]) -> bool {
        for region in &mut self.static_regions {
            if let Some(off) = region.offset(addr, src.len()) {
                region.bytes[off..off + src.len()].copy_from_slice(src);
                return true;
            }
        }
        for region in &mut self.maps {
            if let Some(off) = region.offset(addr, src.len()) {
                if !Self::append_log(&self.append_access, addr, src, true) {
                    return false;
                }
                region.bytes[off..off + src.len()].copy_from_slice(src);
                if self.resource.is_some() {
                    for i in off..off + src.len() {
                        region.resource_writes |= 1u128 << i;
                    }
                }
                return true;
            }
        }
        false
    }
    fn append_log(
        log: &RefCell<Option<Vec<AppendHeapAccess>>>,
        addr: u64,
        bytes: &[u8],
        write: bool,
    ) -> bool {
        let mut log = log.borrow_mut();
        let Some(access) = log.as_mut() else {
            return true;
        };
        // The allowed runtime uses volatile single-byte heap operations.
        // At most an old 64-byte prefix relocation plus 64-byte suffix copy.
        if bytes.len() != 1 || access.len() >= 256 {
            return false;
        }
        access.push(AppendHeapAccess {
            address: addr,
            byte: bytes[0],
            write,
        });
        true
    }
    pub(super) fn begin_append_access(&mut self) -> Result<(), String> {
        if self.resource.is_none() || self.append_access.get_mut().is_some() {
            return Err("append access log requires inactive resource fixture".into());
        }
        *self.append_access.get_mut() = Some(Vec::new());
        Ok(())
    }
    pub(super) fn finish_append_access(&mut self) -> Result<Vec<AppendHeapAccess>, String> {
        self.append_access
            .get_mut()
            .take()
            .ok_or("append access log was not armed".into())
    }

    /// Observe the prefix up to a single byte destination in a live mapping.
    /// No static, stack, released or page-rounded addresses are accepted.
    pub(super) fn file_read_prefix(&self, addr: u64) -> Result<(u64, Vec<u8>), String> {
        for region in &self.maps {
            if let Some(off) = region.offset(addr, 1) {
                let mut prefix = Vec::new();
                prefix
                    .try_reserve_exact(off)
                    .map_err(|_| "file observation budget exceeded (inconclusive)")?;
                prefix.extend_from_slice(&region.bytes[..off]);
                return Ok((off as u64, prefix));
            }
        }
        Err("file read destination outside live mapped memory".into())
    }

    pub(super) fn has_live_maps(&self) -> bool {
        !self.maps.is_empty()
    }

    /// Validate the complete requested suffix of an exact-size, live map.
    /// A short response does not relax the destination range requirement.
    /// Static segments, the stack, page-rounded slack and prior mappings
    /// cannot grant access. Returned addresses are private model integers.
    pub(super) fn bulk_target(
        &self,
        addr: u64,
        total: u64,
        requested: u64,
        limit: u64,
    ) -> Result<u64, String> {
        let count = usize::try_from(requested).map_err(|_| "invalid bulk requested range")?;
        if requested == 0 || limit.checked_sub(total) != Some(requested) {
            return Err("invalid bulk requested range".into());
        }
        self.maps
            .iter()
            .find_map(|region| {
                (region.bytes.len() as u64 == limit
                    && region
                        .offset(addr, count)
                        .is_some_and(|off| off as u64 == total))
                .then_some(region.addr)
            })
            .ok_or_else(|| {
                "bulk read destination is not the exact remaining live mapping range".into()
            })
    }

    pub(super) fn write_bulk_prefix(
        &mut self,
        addr: u64,
        requested: u64,
        bytes: &[u8],
    ) -> Result<(), String> {
        let count = usize::try_from(requested).map_err(|_| "invalid bulk requested range")?;
        if count == 0 || bytes.len() > count {
            return Err("invalid bulk transfer size".into());
        }
        for region in &mut self.maps {
            if let Some(off) = region.offset(addr, count) {
                region.bytes[off..off + bytes.len()].copy_from_slice(bytes);
                return Ok(());
            }
        }
        Err("bulk transfer outside live mapped memory".into())
    }

    /// Exact profile: mmap(NULL,len,PROT_READ|PROT_WRITE,
    /// MAP_PRIVATE|MAP_ANONYMOUS,-1,0). Linux rounds up to pages; this stricter
    /// model permits access only to requested bytes (the runtime's extent).
    pub(super) fn map(&mut self, args: [u64; 6]) -> Result<u64, String> {
        let [address, len, prot, flags, fd, offset] = args;
        if address != 0
            || len == 0
            || len > MAX_MAPPING
            || prot != 3
            || flags != 0x22
            || fd != u64::MAX
            || offset != 0
        {
            return Err("unsupported anonymous mapping request".into());
        }
        if self.attempts == MAX_ATTEMPTS {
            return Err("mapping attempt budget exhausted (inconclusive)".into());
        }
        self.attempts += 1;
        if let Some(schedule) = &mut self.resource {
            if len > 64 {
                return Err("resource fixture allocation outside fixed capacity".into());
            }
            let response = *schedule
                .decisions
                .get(schedule.used)
                .ok_or("resource fixture allocation schedule exhausted (inconclusive)")?;
            schedule.used += 1;
            if response == ResourceFixtureAllocation::Denied {
                return Ok(ENOMEM);
            }
            if self.maps.len() >= 5 {
                return Err("resource fixture live map bound exceeded".into());
            }
        } else if len > self.allow_at_most {
            return Ok(ENOMEM);
        }
        if self.maps.len() == MAX_LIVE {
            return Err("live mapping profile exceeded (inconclusive)".into());
        }
        let addr = self.next;
        let bytes = zeros(len as usize)?;
        self.next += MAX_MAPPING;
        self.maps.push(Region {
            addr,
            bytes,
            resource_writes: 0,
        });
        Ok(addr)
    }

    /// Only release of a complete live mapping with its original requested
    /// length is modeled. No partial unmaps, alias reuse, or generic VM APIs.
    pub(super) fn unmap(&mut self, addr: u64, len: u64) -> Result<u64, String> {
        let index = self
            .maps
            .iter()
            .position(|m| m.addr == addr && m.bytes.len() as u64 == len)
            .ok_or("unsupported mapping release")?;
        self.maps.remove(index);
        Ok(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(n: u64) -> [u64; 6] {
        [0, n, 3, 0x22, u64::MAX, 0]
    }

    #[test]
    fn resource_schedule_is_positive_map_only_bounded_and_tracks_fresh_zero() {
        use ResourceFixtureAllocation::{Available, Denied};
        let mut m = Memory::new_resource_fixture(&[Available, Denied, Available]).unwrap();
        assert!(m.map(args(0)).is_err());
        assert_eq!(m.resource_consumed().unwrap(), 0);
        let old = m.map(args(2)).unwrap();
        assert_eq!(m.map(args(1)).unwrap(), ENOMEM);
        assert_eq!(m.resource_snapshot(old, 2, 1).unwrap(), (vec![0], 0));
        assert!(m.write(old, &[0])); // value unchanged, but actual store is observed
        assert_eq!(m.resource_snapshot(old, 2, 1).unwrap(), (vec![0], 1));
        m.reset_resource_writes().unwrap();
        let new = m.map(args(5)).unwrap();
        assert!(m.write(new, &[0]));
        assert_eq!(m.resource_snapshot(new, 5, 1).unwrap(), (vec![0], 1));
        assert_eq!(m.resource_snapshot(old, 2, 1).unwrap(), (vec![0], 0));
        assert!(m.resource_snapshot(old + 1, 2, 1).is_err());
        assert!(m.unmap(old, 2).is_ok());
        assert!(m.resource_snapshot(old, 2, 1).is_err());
        assert!(m.unmap(new, 5).is_ok());
        assert_eq!(m.resource_map_count().unwrap(), 0);
        assert_eq!(m.resource_consumed().unwrap(), 3);
        assert!(m.map(args(1)).is_err());
        assert!(Memory::new_resource_fixture(&[Available; 4]).is_err());
        assert!(
            Memory::new_resource_fixture(&[])
                .unwrap()
                .map(args(1))
                .is_err()
        );
        let mut old = Memory::new(1).unwrap();
        assert_eq!(old.map(args(2)).unwrap(), ENOMEM); // unchanged old policy
    }

    #[test]
    fn static_contents_and_zero_tail_are_distinct_from_unmapped_space() {
        let mut m = Memory::new(MAX_MAPPING).unwrap();
        m.static_segment(0x1000, &[2, 3], 4).unwrap();
        let mut bytes = [255; 4];
        assert!(m.read(0x1000, &mut bytes));
        assert_eq!(bytes, [2, 3, 0, 0]);
        assert!(m.write(0x1002, &[5, 7]));
        assert!(m.read(0x1000, &mut bytes));
        assert_eq!(bytes, [2, 3, 5, 7]);
        assert!(!m.read(0x1001, &mut bytes));
        assert!(!m.write(0x1003, &[1, 2]));
        assert!(m.static_segment(0x2000, &[], MAX_STATIC).is_err());
    }

    #[test]
    fn fresh_mapping_zeroes_and_release_disallows_old_access() {
        let mut m = Memory::new(MAX_MAPPING).unwrap();
        let a = m.map(args(3)).unwrap();
        let b = m.map(args(1)).unwrap();
        assert_ne!(a, b);
        assert_eq!(a % 4096, 0);
        let mut bytes = [255; 3];
        assert!(m.read(a, &mut bytes));
        assert_eq!(bytes, [0; 3]);
        assert!(m.write(a, &[1, 2, 3]));
        assert!(!m.write(a + 2, &[9, 9]));
        assert!(m.unmap(a, 2).is_err());
        assert!(m.read(a, &mut bytes));
        assert_eq!(bytes, [1, 2, 3]);
        assert_eq!(m.unmap(a, 3).unwrap(), 0);
        assert!(!m.read(a, &mut bytes));
        assert!(m.unmap(a, 3).is_err());
        assert!(m.map(args(3)).unwrap() > b);
    }

    #[test]
    fn modeled_denial_is_different_from_profile_exhaustion_or_bad_request() {
        let mut m = Memory::new(1).unwrap();
        assert_eq!(m.map(args(2)).unwrap(), ENOMEM);
        assert_eq!(m.map(args(1)).unwrap(), ARENA_START);
        assert!(m.map(args(0)).is_err());
        assert!(m.map(args(MAX_MAPPING + 1)).is_err());
        for (i, bad) in [(0, 1), (2, 7), (3, 0), (4, 0), (5, 1)] {
            let mut request = args(1);
            request[i] = bad;
            assert!(m.map(request).is_err());
        }
        for _ in 1..MAX_LIVE {
            m.map(args(1)).unwrap();
        }
        assert!(m.map(args(1)).unwrap_err().contains("profile"));
        let mut m = Memory::new(0).unwrap();
        for _ in 0..MAX_ATTEMPTS {
            assert_eq!(m.map(args(1)).unwrap(), ENOMEM);
        }
        assert!(m.map(args(1)).unwrap_err().contains("inconclusive"));
    }
    #[test]
    fn append_heap_log_is_opt_in_ordered_and_does_not_observe_snapshot_reads() {
        use ResourceFixtureAllocation::Available;
        let mut m = Memory::new_resource_fixture(&[Available, Available]).unwrap();
        let src = m.map(args(2)).unwrap();
        let dst = m.map(args(2)).unwrap();
        assert!(m.write(src, &[7, 9])); // ordinary legacy memory is unaffected
        assert!(m.finish_append_access().is_err());
        m.begin_append_access().unwrap();
        assert!(m.begin_append_access().is_err());
        let mut byte = [0];
        assert!(m.read(src, &mut byte));
        assert!(m.write(dst, &byte));
        assert!(m.read(src + 1, &mut byte));
        assert!(m.write(dst + 1, &byte));
        assert_eq!(m.resource_snapshot(dst, 2, 2).unwrap().0, [7, 9]);
        assert_eq!(
            m.finish_append_access().unwrap(),
            [
                AppendHeapAccess {
                    address: src,
                    byte: 7,
                    write: false
                },
                AppendHeapAccess {
                    address: dst,
                    byte: 7,
                    write: true
                },
                AppendHeapAccess {
                    address: src + 1,
                    byte: 9,
                    write: false
                },
                AppendHeapAccess {
                    address: dst + 1,
                    byte: 9,
                    write: true
                }
            ]
        );
        m.begin_append_access().unwrap();
        assert!(!m.read(src, &mut [0; 2]));
        assert!(!m.write(dst, &[1, 2]));
        assert!(m.finish_append_access().unwrap().is_empty());
        assert_eq!(m.resource_snapshot(dst, 2, 2).unwrap().0, [7, 9]);
    }
}

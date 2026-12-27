//! Algebraic checks over arbitrary symbolic octets, not sample bytes.
//! This checks the mathematical meaning of the staged snapshot operation;
//! it does not establish a native load/store or machine-code refinement.
type Affine = [u128; 16];

fn scale(a: Affine, k: u128) -> Option<Affine> {
    let mut out = [0; 16];
    for (dst, x) in out.iter_mut().zip(a) {
        *dst = x.checked_mul(k)?;
    }
    Some(out)
}

fn add(a: Affine, b: Affine) -> Option<Affine> {
    let mut out = [0; 16];
    for ((dst, x), y) in out.iter_mut().zip(a).zip(b) {
        *dst = x.checked_add(y)?;
    }
    Some(out)
}

// Maximum of a nonnegative affine expression in independent octets
// 0 <= b_i <= 255. Minimum is zero. Each checked integer coefficient is
// independent of byte *values*; no byte contents are enumerated.
fn maximum(a: Affine) -> Option<u128> {
    a.into_iter()
        .try_fold(0u128, |n, k| n.checked_add(k.checked_mul(255)?))
}

fn weight(index: usize) -> Option<u128> {
    1u128.checked_shl(u32::try_from(index.checked_mul(8)?).ok()?)
}

// Symbolic little-endian recursion: b_i + 256 * packed(tail).
fn lane(extent: usize, start: usize) -> Option<Affine> {
    if extent > 16 || !matches!(start, 0 | 8) {
        return None;
    }
    let count = extent.saturating_sub(start).min(8);
    let mut out = [0; 16];
    for i in (0..count).rev() {
        out = scale(out, 256)?;
        out[start + i] = out[start + i].checked_add(1)?;
    }
    Some(out)
}

// Independent per-digit Euclidean decomposition check. For arbitrary
// octets, W = lower + weight*digit + 256*weight*upper, where
// 0 <= lower < weight and digit in 0..255. This proves that extracting
// (W / weight) mod 256 yields exactly the designated byte; an inactive
// digit is zero. All identities are checked coefficient-by-coefficient.
fn check_lane(extent: usize, start: usize, expression: Affine) -> Option<()> {
    if extent > 16 || !matches!(start, 0 | 8) {
        return None;
    }
    if maximum(expression)? > u128::from(u64::MAX) {
        return None;
    }
    let count = extent.saturating_sub(start).min(8);
    for digit in 0..8 {
        let w = weight(digit)?;
        let mut lower = [0; 16];
        let mut this = [0; 16];
        let mut upper = [0; 16];
        for i in 0..count {
            let at = start + i;
            match i.cmp(&digit) {
                std::cmp::Ordering::Less => lower[at] = weight(i)?,
                std::cmp::Ordering::Equal => this[at] = 1,
                std::cmp::Ordering::Greater => upper[at] = weight(i - digit - 1)?,
            }
        }
        if maximum(lower)? >= w || maximum(this)? > 255 {
            return None;
        }
        let reconstructed = add(
            add(lower, scale(this, w)?)?,
            scale(upper, w.checked_mul(256)?)?,
        )?;
        if reconstructed != expression {
            return None;
        }
    }
    // A lane with no initialized bytes is identically zero; for a partial
    // lane the entire remaining high suffix is zero for all byte values.
    if maximum(expression)? >= weight(count)? {
        return None;
    }
    Some(())
}

struct SymbolicSnapshot {
    lo: Affine,
    hi: Affine,
    used: u64,
}

fn snapshot(extent: usize) -> Option<SymbolicSnapshot> {
    Some(SymbolicSnapshot {
        lo: lane(extent, 0)?,
        hi: lane(extent, 8)?,
        used: u64::try_from(extent).ok()?,
    })
}

fn check_snapshot(limit: usize, extent: usize, copy: SymbolicSnapshot) -> Option<()> {
    // The used lane is the exact length of the *same* acknowledged P
    // whose arbitrary octets feed the other two lanes, not a byte digit.
    if limit > 16 || extent > limit || copy.used != u64::try_from(extent).ok()? {
        return None;
    }
    check_lane(extent, 0, copy.lo)?;
    check_lane(extent, 8, copy.hi)
}

/// Split only on the finite *extent*. Each extent still contains arbitrary
/// independent byte symbols, and both lanes' coefficient decompositions
/// are algebraic identities for every valuation of those symbols.
pub(super) fn check_packing(limit: u64) -> Option<()> {
    let limit = usize::try_from(limit).ok()?;
    if limit > 16 {
        return None;
    }
    for used in 0..=limit {
        check_snapshot(limit, used, snapshot(used)?)?;
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symbolic_lane_identity_and_bounds_for_all_extents() {
        for n in 0..=16 {
            check_packing(n).unwrap();
        }
        assert!(check_packing(17).is_none());
    }

    #[test]
    fn independent_decomposition_rejects_symbolic_wrong_lanes_and_padding() {
        let mut bad = lane(16, 0).unwrap();
        bad.swap(0, 7);
        assert!(check_lane(16, 0, bad).is_none());
        let mut bad = lane(1, 0).unwrap();
        // Inactive symbol or duplicated coefficient cannot satisfy the
        // per-digit identity, even where sample bytes happen to be zero.
        bad[1] = 256;
        assert!(check_lane(1, 0, bad).is_none());
        let mut bad = lane(9, 8).unwrap();
        bad[0] = 1;
        assert!(check_lane(9, 8, bad).is_none());
        let mut bad = lane(8, 0).unwrap();
        bad[0] = 2;
        assert!(check_lane(8, 0, bad).is_none());
        let mut bad = snapshot(9).unwrap();
        bad.used = 8;
        assert!(check_snapshot(16, 9, bad).is_none());
        let mut bad = snapshot(9).unwrap();
        std::mem::swap(&mut bad.lo, &mut bad.hi);
        assert!(check_snapshot(16, 9, bad).is_none());
    }
}

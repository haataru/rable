mod sorted_values;
use crate::sorted_values::empty;
use crate::sorted_values::lower_bound;
use crate::sorted_values::upper_bound;
use crate::sorted_values::equal_range;
use crate::sorted_values::try_insert;
use crate::sorted_values::into_values;
use crate::sorted_values::try_remove;
use crate::sorted_values::after_remove;
use crate::sorted_values::count_matches;

// Keep four sorted signed measurements, including a duplicate and the
// signed minimum. Count the occurrences of a value without scanning
// inactive initialized backing cells.
#[verified]
#[total]
fn main() -> u64
    ensures { result == 42 }
{
    let start = empty::<i64,const 4>([77,88,99,111]);
    let a = try_insert::<i64,const 4>(start,5);
    assert(a.accepted && a.position == 0 && a.used == 1);
    assert(a.cells[0] == 5 && a.cells[1] == 88 &&
           a.cells[2] == 99 && a.cells[3] == 111);
    let av = into_values::<i64,const 4>(a);
    let b = try_insert::<i64,const 4>(av,-2);
    assert(b.accepted && b.position == 0 && b.used == 2);
    assert(b.cells[0] == -2 && b.cells[1] == 5 &&
           b.cells[2] == 99 && b.cells[3] == 111);
    let bv = into_values::<i64,const 4>(b);
    let c = try_insert::<i64,const 4>(bv,5);
    assert(c.accepted && c.position == 1);
    let cv = into_values::<i64,const 4>(c);
    let d = try_insert::<i64,const 4>(cv,-9223372036854775808);
    assert(d.accepted && d.position == 0 && d.used == 4);
    let dv = into_values::<i64,const 4>(d);
    let full = try_insert::<i64,const 4>(dv,41);
    assert(!full.accepted && full.position == 4 && full.used == 4);
    assert(full.cells[0] == -9223372036854775808 &&
           full.cells[1] == -2 && full.cells[2] == 5 &&
           full.cells[3] == 5);

    let full_values = into_values::<i64,const 4>(full);
    let occurrences = equal_range::<i64,const 4>(full_values,5);
    assert(occurrences.first == 2 && occurrences.past == 4);
    let count:u64 = occurrences.past - occurrences.first;
    assert(count == 2);
    let absent = equal_range::<i64,const 4>(full_values,0);
    assert(absent.first == 2 && absent.past == 2);
    assert(lower_bound::<i64,const 4>(full_values,9223372036854775807) == 4);
    assert(upper_bound::<i64,const 4>(full_values,-9223372036854775808) == 1);
    assert(start.used == 0 && start.cells[0] == 77 && a.cells[1] == 88);
    let counted = count_matches::<i64,const 4>(full_values,5);
    assert(counted.first == 2 && counted.past == 4 && counted.count == 2);

    // Remove one duplicate, preserving the other and every initialized
    // cell outside the shifted interval.
    let removed = try_remove::<i64,const 4>(full_values,2,0);
    assert(removed.removed && removed.previous == 5);
    assert(removed.used == 3 && removed.cells[2] == 5 && removed.cells[3] == 5);
    let next = after_remove::<i64,const 4>(removed);
    let remain = count_matches::<i64,const 4>(next,5);
    assert(remain.first == 2 && remain.past == 3 && remain.count == 1);

    // A non-active backing index is None even though the cell is initialized.
    let invalid = try_remove::<i64,const 4>(next,3,111);
    assert(!invalid.removed && invalid.previous == 111);
    assert(invalid.used == 3 && invalid.cells[3] == 5);
    // Removing the first shifts the rest but does not erase the old tail.
    let trimmed = try_remove::<i64,const 4>(next,0,0);
    assert(trimmed.removed && trimmed.previous == -9223372036854775808);
    assert(trimmed.used == 2 && trimmed.cells[0] == -2 &&
           trimmed.cells[1] == 5 && trimmed.cells[2] == 5 && trimmed.cells[3] == 5);
    assert(full_values.used == 4 && next.used == 3);
    return 40 + count;
}

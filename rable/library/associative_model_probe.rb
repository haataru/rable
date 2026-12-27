// Closed deterministic map/set model fixture. These are value snapshots, not
// heap-owning collections. The full u64 return is an injective packed vector
// of thirty individually bounded observable fields, not a checksum. Map
// contracts prove membership/value preservation across rehash, not its
// exact slot placement; the separate decoded oracle checks that placement.
mod hash_map_model;
mod hash_set_model;
use crate::hash_map_model::hash_empty;
use crate::hash_map_model::hash_put;
use crate::hash_map_model::hash_remove;
use crate::hash_map_model::hash_get;
use crate::hash_map_model::hash_grow;
use crate::hash_map_model::hash_next;
use crate::hash_set_model::set_empty;
use crate::hash_set_model::set_insert;
use crate::hash_set_model::set_remove;
use crate::hash_set_model::set_contains;
use crate::hash_set_model::set_grow;
use crate::hash_set_model::set_len;
use crate::hash_set_model::set_next;

#[verified] #[total]
fn bit(x:bool)->u64
    ensures { result<=1 && (result==1)==x }
{
    if x {return 1;}
    return 0;
}

// 38 bits: insertion/replacement/full results, previous values, deletion,
// surviving collided value, denied growth, rehash placement and cursor.
#[verified] #[total]
fn map_observed()->u64
    ensures { result<=274877906943 }
{
    let base=hash_empty(2);
    let first=hash_put(base,1,11);
    assert(first.status==0 && first.position==1);
    let collided=hash_put(first.state,3,13);
    assert(collided.status==0 && collided.position==0);
    let replaced=hash_put(collided.state,1,31);
    assert(replaced.status==1 && replaced.previous==11);
    let full=hash_put(replaced.state,5,33);
    assert(full.status==2);
    let removed=hash_remove(full.state,1);
    assert(removed.removed && removed.previous==31);
    let survivor=hash_get(removed.state,3);
    assert(survivor.found && survivor.value==13);
    let denied=hash_grow(removed.state,4,false);
    assert(denied.status==2);
    let grown=hash_grow(denied.state,4,true);
    assert(grown.status==0);
    let rehashed=hash_get(grown.state,3);
    assert(rehashed.found && rehashed.position<4 && rehashed.value==13);
    let item=hash_next(grown.state,0);
    assert(item.present && item.key==3 && item.next<=4);
    let end=hash_next(grown.state,item.next);
    assert(!end.present);
    let mut packed:u64=cast::<u64>(first.status);
    packed=packed*4+cast::<u64>(collided.status);
    packed=packed*4+cast::<u64>(replaced.status);
    packed=packed*16+replaced.previous;
    packed=packed*4+cast::<u64>(full.status);
    packed=packed*2+bit(removed.removed);
    packed=packed*32+removed.previous;
    packed=packed*2+bit(survivor.found);
    packed=packed*16+survivor.value;
    packed=packed*4+cast::<u64>(denied.status);
    packed=packed*4+cast::<u64>(grown.status);
    packed=packed*8+rehashed.position;
    packed=packed*8+item.key;
    packed=packed*8+item.next;
    packed=packed*2+bit(item.present);
    packed=packed*2+bit(end.present);
    return packed;
}

// 25 bits: insert, duplicate, full, removal, membership of both keys,
// rejected growth, successful rehash, cardinality and snapshot iteration.
#[verified] #[total]
fn set_observed()->u64
    ensures { result<=33554431 }
{
    let base=set_empty(2);
    let first=set_insert(base,0);
    assert(first.status==0);
    let collided=set_insert(first.state,2);
    assert(collided.status==0);
    let duplicate=set_insert(collided.state,0);
    assert(duplicate.status==1);
    let full=set_insert(duplicate.state,4);
    assert(full.status==2);
    let removed=set_remove(full.state,0);
    assert(removed.removed);
    let survivor=set_contains(removed.state,2);
    let absent=set_contains(removed.state,0);
    assert(survivor && !absent);
    let denied=set_grow(removed.state,4,false);
    assert(denied.status==2);
    let grown=set_grow(denied.state,4,true);
    assert(grown.status==0);
    let count=set_len(grown.state);
    assert(count==1);
    let item=set_next(grown.state,0);
    assert(item.present && item.key==2 && item.next<=4);
    let end=set_next(grown.state,item.next);
    assert(!end.present);
    let mut packed:u64=cast::<u64>(first.status);
    packed=packed*4+cast::<u64>(collided.status);
    packed=packed*4+cast::<u64>(duplicate.status);
    packed=packed*4+cast::<u64>(full.status);
    packed=packed*2+bit(removed.removed);
    packed=packed*2+bit(survivor);
    packed=packed*2+bit(absent);
    packed=packed*4+cast::<u64>(denied.status);
    packed=packed*4+cast::<u64>(grown.status);
    packed=packed*4+count;
    packed=packed*8+item.key;
    packed=packed*8+item.next;
    packed=packed*2+bit(item.present);
    packed=packed*2+bit(end.present);
    return packed;
}

#[verified] #[total]
fn main()->u64
    ensures { result<=9223372036854775807 }
{
    return map_observed()*33554432+set_observed();
}
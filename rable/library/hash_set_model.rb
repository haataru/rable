// Pure four-slot u64 set facade. The map is the sole source of slot,
// collision, removal and transactional rehash behavior. Zero values are
// a representation invariant, never a membership sentinel. No allocation,
// owning iterator or native admission follows from this mathematical model.
use crate::hash_map_model::HashMapModel;
use crate::hash_map_model::hash_empty;
use crate::hash_map_model::hash_get;
use crate::hash_map_model::hash_put;
use crate::hash_map_model::hash_remove;
use crate::hash_map_model::hash_grow;
use crate::hash_map_model::hash_next;

pub struct HashSetModel { table:HashMapModel }
// status 0 inserted, 1 already present (exact no-op), 2 full (exact no-op).
pub struct HashSetInsert { state:HashSetModel, status:u8 }
// Status from map: 0 grown, 1 invalid capacity, 2 modeled allocation denied.
pub struct HashSetGrow { state:HashSetModel, status:u8 }
pub struct HashSetRemove { state:HashSetModel, removed:bool }
// Snapshot cursor only: no borrowed or owning iterator.
pub struct HashSetItem { present:bool, position:u64, next:u64, key:u64 }

#[verified] #[total]
pub fn set_empty(cap:u64)->HashSetModel
    requires { cap<=4 }
    ensures { result.table.cap==cap }
    ensures { forall k:u64 in 0..4 { result.table.keys[k]==0 && result.table.values[k]==0 && result.table.occupied[k]==0 } }
    ensures { result.table.cap <= 4 }
    ensures { forall k:u64 in 0..4 { result.table.occupied[k] <= 1 && (k < result.table.cap || result.table.occupied[k] == 0) && (result.table.occupied[k] == 0 || result.table.values[k] == 0) } }
    ensures { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || result.table.occupied[i] == 0 || result.table.occupied[j] == 0 || result.table.keys[i] != result.table.keys[j]
    } } }
{
    return new HashSetModel{table:hash_empty(cap)};
}

#[verified] #[total]
pub fn set_contains(s:HashSetModel,key:u64)->bool
    requires { s.table.cap <= 4 }
    requires { forall k:u64 in 0..4 { s.table.occupied[k] <= 1 && (k < s.table.cap || s.table.occupied[k] == 0) && (s.table.occupied[k] == 0 || s.table.values[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || s.table.occupied[i] == 0 || s.table.occupied[j] == 0 || s.table.keys[i] != s.table.keys[j]
    } } }
    ensures { result == (exists k:u64 in 0..4 { s.table.occupied[k]==1 && s.table.keys[k]==key }) }
{
    let found=hash_get(s.table,key);
    return found.found;
}

#[verified] #[total]
pub fn set_len(s:HashSetModel)->u64
    requires { s.table.cap <= 4 }
    requires { forall k:u64 in 0..4 { s.table.occupied[k] <= 1 && (k < s.table.cap || s.table.occupied[k] == 0) && (s.table.occupied[k] == 0 || s.table.values[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || s.table.occupied[i] == 0 || s.table.occupied[j] == 0 || s.table.keys[i] != s.table.keys[j]
    } } }
    ensures { result<=s.table.cap && result<=4 }
    ensures { result == s.table.occupied[0]+s.table.occupied[1]+s.table.occupied[2]+s.table.occupied[3] }
{
    return s.table.occupied[0]+s.table.occupied[1]+s.table.occupied[2]+s.table.occupied[3];
}

#[verified] #[total]
pub fn set_insert(s:HashSetModel,key:u64)->HashSetInsert
    requires { s.table.cap <= 4 }
    requires { forall k:u64 in 0..4 { s.table.occupied[k] <= 1 && (k < s.table.cap || s.table.occupied[k] == 0) && (s.table.occupied[k] == 0 || s.table.values[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || s.table.occupied[i] == 0 || s.table.occupied[j] == 0 || s.table.keys[i] != s.table.keys[j]
    } } }
    ensures { result.state.table.cap <= 4 }
    ensures { forall k:u64 in 0..4 { result.state.table.occupied[k] <= 1 && (k < result.state.table.cap || result.state.table.occupied[k] == 0) && (result.state.table.occupied[k] == 0 || result.state.table.values[k] == 0) } }
    ensures { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || result.state.table.occupied[i] == 0 || result.state.table.occupied[j] == 0 || result.state.table.keys[i] != result.state.table.keys[j]
    } } }
    ensures { result.state.table.cap==s.table.cap && result.status<=2 }
    ensures { (result.status==1)==(exists k:u64 in 0..4 { s.table.occupied[k]==1 && s.table.keys[k]==key }) }
    ensures { (result.status==2)==((forall k:u64 in 0..4 {s.table.occupied[k]==0 || s.table.keys[k]!=key}) && (forall k:u64 in 0..4 { k>=s.table.cap || s.table.occupied[k]==1 })) }
    ensures { result.status==2 || (exists k:u64 in 0..4 { result.state.table.occupied[k]==1 && result.state.table.keys[k]==key }) }
    ensures { forall k:u64 in 0..4 { s.table.occupied[k]==0 || (result.state.table.occupied[k]==1 && result.state.table.keys[k]==s.table.keys[k]) } }
    ensures { forall k:u64 in 0..4 { result.state.table.occupied[k]==0 || result.state.table.keys[k]==key || (s.table.occupied[k]==1 && result.state.table.keys[k]==s.table.keys[k]) } }
    ensures { result.status!=0 || result.state.table.occupied[0]+result.state.table.occupied[1]+result.state.table.occupied[2]+result.state.table.occupied[3] == s.table.occupied[0]+s.table.occupied[1]+s.table.occupied[2]+s.table.occupied[3]+1 }
    ensures { result.status==0 || (forall k:u64 in 0..4 { result.state.table.keys[k]==s.table.keys[k] && result.state.table.occupied[k]==s.table.occupied[k] && result.state.table.values[k]==s.table.values[k] }) }
{
    let changed=hash_put(s.table,key,0);
    // Duplicate/full insertion is represented by the unchanged input.
    // The map's replacement would write the existing neutral value again;
    // a set need not perform that logically redundant state transition.
    if changed.status!=0 {return new HashSetInsert{state:s,status:changed.status};}
    return new HashSetInsert{state:new HashSetModel{table:changed.state},status:changed.status};
}

#[verified] #[total]
pub fn set_remove(s:HashSetModel,key:u64)->HashSetRemove
    requires { s.table.cap <= 4 }
    requires { forall k:u64 in 0..4 { s.table.occupied[k] <= 1 && (k < s.table.cap || s.table.occupied[k] == 0) && (s.table.occupied[k] == 0 || s.table.values[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || s.table.occupied[i] == 0 || s.table.occupied[j] == 0 || s.table.keys[i] != s.table.keys[j]
    } } }
    ensures { result.state.table.cap <= 4 }
    ensures { forall k:u64 in 0..4 { result.state.table.occupied[k] <= 1 && (k < result.state.table.cap || result.state.table.occupied[k] == 0) && (result.state.table.occupied[k] == 0 || result.state.table.values[k] == 0) } }
    ensures { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || result.state.table.occupied[i] == 0 || result.state.table.occupied[j] == 0 || result.state.table.keys[i] != result.state.table.keys[j]
    } } }
    ensures { result.state.table.cap==s.table.cap }
    ensures { result.removed == (exists k:u64 in 0..4 { s.table.occupied[k]==1 && s.table.keys[k]==key }) }
    ensures { forall k:u64 in 0..4 { result.state.table.occupied[k]==0 || result.state.table.keys[k]!=key } }
    ensures { forall k:u64 in 0..4 { result.state.table.keys[k]==s.table.keys[k] && result.state.table.values[k]==s.table.values[k] } }
    ensures { forall k:u64 in 0..4 { s.table.keys[k]==key || result.state.table.occupied[k]==s.table.occupied[k] } }
    ensures { result.removed || (forall k:u64 in 0..4 { result.state.table.occupied[k]==s.table.occupied[k] }) }
    ensures { !result.removed || result.state.table.occupied[0]+result.state.table.occupied[1]+result.state.table.occupied[2]+result.state.table.occupied[3]+1 == s.table.occupied[0]+s.table.occupied[1]+s.table.occupied[2]+s.table.occupied[3] }
{
    let changed=hash_remove(s.table,key);
    return new HashSetRemove{state:new HashSetModel{table:changed.state},removed:changed.removed};
}

#[verified] #[total]
pub fn set_grow(s:HashSetModel,requested:u64,available:bool)->HashSetGrow
    requires { s.table.cap <= 4 }
    requires { forall k:u64 in 0..4 { s.table.occupied[k] <= 1 && (k < s.table.cap || s.table.occupied[k] == 0) && (s.table.occupied[k] == 0 || s.table.values[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || s.table.occupied[i] == 0 || s.table.occupied[j] == 0 || s.table.keys[i] != s.table.keys[j]
    } } }
    ensures { result.state.table.cap <= 4 }
    ensures { forall k:u64 in 0..4 { result.state.table.occupied[k] <= 1 && (k < result.state.table.cap || result.state.table.occupied[k] == 0) && (result.state.table.occupied[k] == 0 || result.state.table.values[k] == 0) } }
    ensures { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || result.state.table.occupied[i] == 0 || result.state.table.occupied[j] == 0 || result.state.table.keys[i] != result.state.table.keys[j]
    } } }
    ensures { result.status<=2 }
    ensures { (result.status==1)==(requested<=s.table.cap || requested>4) }
    ensures { (result.status==2)==(requested>s.table.cap && requested<=4 && !available) }
    ensures { (result.status==0)==(requested>s.table.cap && requested<=4 && available) }
    ensures { result.status!=0 || result.state.table.cap==requested }
    ensures { result.status==0 || result.state.table.cap==s.table.cap }
    ensures { result.status==0 || (forall k:u64 in 0..4 { result.state.table.keys[k]==s.table.keys[k] && result.state.table.values[k]==s.table.values[k] && result.state.table.occupied[k]==s.table.occupied[k] }) }
    ensures { forall k:u64 in 0..4 { s.table.occupied[k]==0 || (exists j:u64 in 0..4 {result.state.table.occupied[j]==1 && result.state.table.keys[j]==s.table.keys[k]}) } }
    ensures { forall j:u64 in 0..4 { result.state.table.occupied[j]==0 || (exists k:u64 in 0..4 {s.table.occupied[k]==1 && s.table.keys[k]==result.state.table.keys[j]}) } }
{
    let changed=hash_grow(s.table,requested,available);
    return new HashSetGrow{state:new HashSetModel{table:changed.state},status:changed.status};
}

#[verified] #[total]
pub fn set_next(s:HashSetModel,cursor:u64)->HashSetItem
    requires { s.table.cap <= 4 }
    requires { forall k:u64 in 0..4 { s.table.occupied[k] <= 1 && (k < s.table.cap || s.table.occupied[k] == 0) && (s.table.occupied[k] == 0 || s.table.values[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || s.table.occupied[i] == 0 || s.table.occupied[j] == 0 || s.table.keys[i] != s.table.keys[j]
    } } }
    requires { cursor<=s.table.cap }
    ensures { cursor<=result.position && result.position<=s.table.cap }
    ensures { result.present==(result.position<s.table.cap) }
    ensures { !result.present || (result.next==result.position+1 && result.next<=s.table.cap && s.table.occupied[result.position]==1 && result.key==s.table.keys[result.position]) }
    ensures { result.present || (result.next==s.table.cap && result.key==0) }
    ensures { forall k:u64 in 0..4 { k<cursor || k>=result.position || s.table.occupied[k]==0 } }
{
    let item=hash_next(s.table,cursor);
    return new HashSetItem{present:item.present,position:item.position,next:item.next,key:item.key};
}

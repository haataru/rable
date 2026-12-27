// Four-slot *pure* hash-map foundation, not a heap allocator. The logical
// capacity may grow from 0 to 4; every backing word is physically initialized.
// Occupied is exactly 0 or 1. Only occupied slots have key/value meaning.
// Hash is key % cap, with cyclic first-free placement. Lookup scans the
// entire logical table rather than stopping at the first vacant slot, so a
// deletion cannot hide a collided key. No tombstone or zero-key sentinel.
pub struct HashMapModel { keys:[u64;4], values:[u64;4], occupied:[u64;4], cap:u64 }
pub struct HashLookup { found:bool, position:u64, value:u64 }
// status: 0 inserted, 1 replaced (previous meaningful), 2 full.
pub struct HashPut { state:HashMapModel, status:u8, position:u64, previous:u64, home:u64, quotient:u64 }
struct HashHome { index:u64, quotient:u64 }
pub struct HashRemove { state:HashMapModel, removed:bool, position:u64, previous:u64 }
// status: 0 grown, 1 invalid non-increasing/outside bound, 2 allocation denied.
pub struct HashGrow { state:HashMapModel, status:u8 }
pub struct HashItem { present:bool, position:u64, next:u64, key:u64, value:u64 }

#[verified] #[total]
pub fn hash_empty(cap:u64)->HashMapModel
    requires { cap <= 4 }
    ensures { result.cap == cap }
    ensures { forall k:u64 in 0..4 { result.occupied[k] == 0 && result.keys[k] == 0 && result.values[k] == 0 } }
    ensures { result.cap <= 4 }
    ensures { forall k:u64 in 0..4 { result.occupied[k] <= 1 && (k < result.cap || result.occupied[k] == 0) } }
    ensures { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || result.occupied[i] == 0 || result.occupied[j] == 0 || result.keys[i] != result.keys[j]
    } } }
{
    return new HashMapModel{keys:[0,0,0,0],values:[0,0,0,0],occupied:[0,0,0,0],cap:cap};
}

#[verified] #[total]
fn find(m:HashMapModel,key:u64)->u64
    requires { m.cap <= 4 }
    requires { forall k:u64 in 0..4 { m.occupied[k] <= 1 && (k < m.cap || m.occupied[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || m.occupied[i] == 0 || m.occupied[j] == 0 || m.keys[i] != m.keys[j]
    } } }
    ensures { result <= m.cap && (result == m.cap || (m.occupied[result] == 1 && m.keys[result] == key)) }
    ensures { forall k:u64 in 0..4 { m.occupied[k] == 0 || k == result || m.keys[k] != key } }
{
    let mut i:u64=0;
    while i<m.cap
        invariant { i <= m.cap }
        invariant { forall k:u64 in 0..4 { k >= i || m.occupied[k] == 0 || m.keys[k] != key } }
        decreases { m.cap-i }
    {
        if m.occupied[i] == 1 && m.keys[i] == key { return i; }
        i=i+1;
    }
    return i;
}

// A quotient/remainder witness expresses the exact modulo relationship in
// contracts without unsupported `%` or `/` syntax inside specifications.
#[verified] #[total]
fn home(key:u64,cap:u64)->HashHome
    requires { 1<=cap && cap<=4 }
    ensures { result.index<cap && ((cap==1 && result.quotient+result.index==key) || (cap==2 && result.quotient*2+result.index==key) || (cap==3 && result.quotient*3+result.index==key) || (cap==4 && result.quotient*4+result.index==key)) }
{
    if cap==1 {return new HashHome{index:0,quotient:key};}
    if cap==2 {return new HashHome{index:key%2,quotient:key/2};}
    if cap==3 {return new HashHome{index:key%3,quotient:key/3};}
    return new HashHome{index:key%4,quotient:key/4};
}

// Search the exact cyclic priority order [start,cap), [0,start).
#[verified] #[total]
fn vacancy(m:HashMapModel,start:u64)->u64
    requires { m.cap <= 4 }
    requires { forall k:u64 in 0..4 { m.occupied[k] <= 1 && (k < m.cap || m.occupied[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || m.occupied[i] == 0 || m.occupied[j] == 0 || m.keys[i] != m.keys[j]
    } } }
    requires { start <= m.cap }
    ensures { result <= m.cap && (result == m.cap || m.occupied[result] == 0) }
    ensures { result != m.cap || (forall k:u64 in 0..4 { k >= m.cap || m.occupied[k] == 1 }) }
    ensures { result >= start || (forall k:u64 in 0..4 { k < start || k >= m.cap || m.occupied[k] == 1 }) }
    ensures { result < start || (forall k:u64 in 0..4 { k < start || k >= result || m.occupied[k] == 1 }) }
    ensures { result >= start || (forall k:u64 in 0..4 { k >= result || m.occupied[k] == 1 }) }
{
    let mut i:u64=start;
    while i<m.cap
        invariant { start <= i && i <= m.cap }
        invariant { forall k:u64 in 0..4 { k < start || k >= i || m.occupied[k] == 1 } }
        decreases { m.cap-i }
    {
        if m.occupied[i] == 0 { return i; }
        i=i+1;
    }
    let mut j:u64=0;
    while j<start
        invariant { j <= start && start <= m.cap }
        invariant { forall k:u64 in 0..4 { k < start || k >= m.cap || m.occupied[k] == 1 } }
        invariant { forall k:u64 in 0..4 { k >= j || m.occupied[k] == 1 } }
        decreases { start-j }
    {
        if m.occupied[j] == 0 { return j; }
        j=j+1;
    }
    return m.cap;
}

#[verified] #[total]
pub fn hash_get(m:HashMapModel,key:u64)->HashLookup
    requires { m.cap <= 4 }
    requires { forall k:u64 in 0..4 { m.occupied[k] <= 1 && (k < m.cap || m.occupied[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || m.occupied[i] == 0 || m.occupied[j] == 0 || m.keys[i] != m.keys[j]
    } } }
    ensures { result.position <= m.cap && result.found == (result.position < m.cap) }
    ensures { result.found == (exists k:u64 in 0..4 { m.occupied[k]==1 && m.keys[k]==key }) }
    ensures { !result.found || (m.occupied[result.position]==1 && m.keys[result.position]==key && result.value==m.values[result.position]) }
    ensures { result.found || result.value == 0 }
{
    let i=find(m,key);
    if i == m.cap {return new HashLookup{found:false,position:i,value:0};}
    return new HashLookup{found:true,position:i,value:m.values[i]};
}

#[verified] #[total]
pub fn hash_put(m:HashMapModel,key:u64,value:u64)->HashPut
    requires { m.cap <= 4 }
    requires { forall k:u64 in 0..4 { m.occupied[k] <= 1 && (k < m.cap || m.occupied[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || m.occupied[i] == 0 || m.occupied[j] == 0 || m.keys[i] != m.keys[j]
    } } }
    ensures { result.status <= 2 && result.state.cap == m.cap }
    ensures { result.state.cap <= 4 }
    ensures { forall k:u64 in 0..4 { result.state.occupied[k] <= 1 && (k < result.state.cap || result.state.occupied[k] == 0) } }
    ensures { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || result.state.occupied[i] == 0 || result.state.occupied[j] == 0 || result.state.keys[i] != result.state.keys[j]
    } } }
    ensures { (result.status==1) == (exists k:u64 in 0..4 { m.occupied[k]==1 && m.keys[k]==key }) }
    ensures { (result.status==2) == ((forall k:u64 in 0..4 { m.occupied[k]==0 || m.keys[k]!=key }) && (forall k:u64 in 0..4 { k>=m.cap || m.occupied[k]==1 })) }
    ensures { result.position<=m.cap && (result.status==2)==(result.position==m.cap) }
    ensures { result.status!=0 || m.occupied[result.position]==0 }
    ensures { result.status!=1 || (m.occupied[result.position]==1 && m.keys[result.position]==key && result.previous==m.values[result.position]) }
    ensures { result.status==1 || result.previous==0 }
    ensures { result.status==2 || (result.state.occupied[result.position]==1 && result.state.keys[result.position]==key && result.state.values[result.position]==value) }
    ensures { forall k:u64 in 0..4 { (result.status==0 && k==result.position) || (result.state.keys[k]==m.keys[k] && result.state.occupied[k]==m.occupied[k]) } }
    ensures { forall k:u64 in 0..4 { (result.status!=2 && k==result.position) || result.state.values[k]==m.values[k] } }
    ensures { result.status!=0 || (result.home<m.cap && ((m.cap==1 && result.quotient+result.home==key) || (m.cap==2 && result.quotient*2+result.home==key) || (m.cap==3 && result.quotient*3+result.home==key) || (m.cap==4 && result.quotient*4+result.home==key))) }
    ensures { result.status==0 || (result.home==0 && result.quotient==0) }
    ensures { result.status!=0 || (m.cap>0 && (result.position>=result.home || (forall k:u64 in 0..4 { k<result.home || k>=m.cap || m.occupied[k]==1 }))) }
    ensures { result.status!=0 || (m.cap>0 && (result.position<result.home || (forall k:u64 in 0..4 { k<result.home || k>=result.position || m.occupied[k]==1 }))) }
    ensures { result.status!=0 || (m.cap>0 && (result.position>=result.home || (forall k:u64 in 0..4 { k>=result.position || m.occupied[k]==1 }))) }
    ensures { result.status==0 || result.state.occupied[0]+result.state.occupied[1]+result.state.occupied[2]+result.state.occupied[3] == m.occupied[0]+m.occupied[1]+m.occupied[2]+m.occupied[3] }
    ensures { result.status!=0 || result.state.occupied[0]+result.state.occupied[1]+result.state.occupied[2]+result.state.occupied[3] == m.occupied[0]+m.occupied[1]+m.occupied[2]+m.occupied[3]+1 }
{
    let i=find(m,key);
    let mut next=m;
    if i<m.cap {
        let previous:u64=m.values[i];
        next.values[i]=value;
        return new HashPut{state:next,status:1,position:i,previous:previous,home:0,quotient:0};
    }
    if m.cap==0 {return new HashPut{state:next,status:2,position:0,previous:0,home:0,quotient:0};}
    let h=home(key,m.cap);
    let pos=vacancy(m,h.index);
    if pos==m.cap {return new HashPut{state:next,status:2,position:pos,previous:0,home:0,quotient:0};}
    next.occupied[pos]=1;
    next.keys[pos]=key;
    next.values[pos]=value;
    return new HashPut{state:next,status:0,position:pos,previous:0,home:h.index,quotient:h.quotient};
}

#[verified] #[total]
pub fn hash_remove(m:HashMapModel,key:u64)->HashRemove
    requires { m.cap <= 4 }
    requires { forall k:u64 in 0..4 { m.occupied[k] <= 1 && (k < m.cap || m.occupied[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || m.occupied[i] == 0 || m.occupied[j] == 0 || m.keys[i] != m.keys[j]
    } } }
    ensures { result.state.cap==m.cap && result.position<=m.cap && result.removed==(result.position<m.cap) }
    ensures { result.state.cap <= 4 }
    ensures { forall k:u64 in 0..4 { result.state.occupied[k] <= 1 && (k < result.state.cap || result.state.occupied[k] == 0) } }
    ensures { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || result.state.occupied[i] == 0 || result.state.occupied[j] == 0 || result.state.keys[i] != result.state.keys[j]
    } } }
    ensures { result.removed==(exists k:u64 in 0..4 { m.occupied[k]==1 && m.keys[k]==key }) }
    ensures { !result.removed || (m.occupied[result.position]==1 && m.keys[result.position]==key && result.previous==m.values[result.position] && result.state.occupied[result.position]==0) }
    ensures { result.removed || result.previous==0 }
    ensures { forall k:u64 in 0..4 { result.state.keys[k]==m.keys[k] && result.state.values[k]==m.values[k] } }
    ensures { forall k:u64 in 0..4 { (result.removed && k==result.position) || result.state.occupied[k]==m.occupied[k] } }
    ensures { forall k:u64 in 0..4 { result.state.occupied[k]==0 || result.state.keys[k]!=key } }
{
    let i=find(m,key);
    let mut next=m;
    if i==m.cap {return new HashRemove{state:next,removed:false,position:i,previous:0};}
    let previous:u64=m.values[i];
    next.occupied[i]=0;
    return new HashRemove{state:next,removed:true,position:i,previous:previous};
}

// Narrow compositional fresh-placement theorem for rehash. Unlike the public
// put result, no replacement/full branch or inactive quotient is relevant.
struct FreshHashSlot { state:HashMapModel, position:u64 }
#[verified] #[total]
fn insert_for_growth(m:HashMapModel,key:u64,value:u64)->FreshHashSlot
    requires { m.cap<=4 && m.cap>0 }
    requires { forall k:u64 in 0..4 { m.occupied[k]<=1 && (k<m.cap || m.occupied[k]==0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 { i>=j || m.occupied[i]==0 || m.occupied[j]==0 || m.keys[i]!=m.keys[j] } } }
    requires { forall k:u64 in 0..4 { m.occupied[k]==0 || m.keys[k]!=key } }
    requires { exists k:u64 in 0..4 { k<m.cap && m.occupied[k]==0 } }
    ensures { result.state.cap==m.cap && result.position<m.cap && m.occupied[result.position]==0 }
    ensures { result.state.occupied[result.position]==1 && result.state.keys[result.position]==key && result.state.values[result.position]==value }
    ensures { forall k:u64 in 0..4 { k==result.position || (result.state.occupied[k]==m.occupied[k] && result.state.keys[k]==m.keys[k] && result.state.values[k]==m.values[k]) } }
    ensures { forall k:u64 in 0..4 { result.state.occupied[k]<=1 && (k<result.state.cap || result.state.occupied[k]==0) } }
    ensures { forall i:u64 in 0..4 { forall j:u64 in 0..4 { i>=j || result.state.occupied[i]==0 || result.state.occupied[j]==0 || result.state.keys[i]!=result.state.keys[j] } } }
    ensures { result.state.occupied[0]+result.state.occupied[1]+result.state.occupied[2]+result.state.occupied[3]==m.occupied[0]+m.occupied[1]+m.occupied[2]+m.occupied[3]+1 }
{
    let h=home(key,m.cap);
    let pos=vacancy(m,h.index);
    assert(pos<m.cap);
    let mut next=m;
    next.occupied[pos]=1;
    next.keys[pos]=key;
    next.values[pos]=value;
    return new FreshHashSlot{state:next,position:pos};
}

// Allocation availability is an explicit input to the mathematical model.
// No host allocation happens. Rebuild off to the side and commit only after
// every old occupied slot has been inserted in its new hash/probe table.
#[verified] #[total]
pub fn hash_grow(m:HashMapModel,requested:u64,available:bool)->HashGrow
    requires { m.cap <= 4 }
    requires { forall k:u64 in 0..4 { m.occupied[k] <= 1 && (k < m.cap || m.occupied[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || m.occupied[i] == 0 || m.occupied[j] == 0 || m.keys[i] != m.keys[j]
    } } }
    ensures { (result.status==1)==(requested<=m.cap || requested>4) }
    ensures { (result.status==2)==(requested>m.cap && requested<=4 && !available) }
    ensures { (result.status==0)==(requested>m.cap && requested<=4 && available) }
    ensures { result.status<=2 }
    ensures { result.status!=0 || result.state.cap==requested }
    ensures { result.status==0 || result.state.cap==m.cap }
    ensures { result.state.cap <= 4 }
    ensures { forall k:u64 in 0..4 { result.state.occupied[k] <= 1 && (k < result.state.cap || result.state.occupied[k] == 0) } }
    ensures { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || result.state.occupied[i] == 0 || result.state.occupied[j] == 0 || result.state.keys[i] != result.state.keys[j]
    } } }
    ensures { forall k:u64 in 0..4 { result.status==0 || (result.state.keys[k]==m.keys[k] && result.state.values[k]==m.values[k] && result.state.occupied[k]==m.occupied[k]) } }
    ensures { forall k:u64 in 0..4 { m.occupied[k]==0 || (exists j:u64 in 0..4 { result.state.occupied[j]==1 && result.state.keys[j]==m.keys[k] && result.state.values[j]==m.values[k] }) } }
    ensures { forall j:u64 in 0..4 { result.state.occupied[j]==0 || (exists k:u64 in 0..4 { m.occupied[k]==1 && m.keys[k]==result.state.keys[j] && m.values[k]==result.state.values[j] }) } }
{
    if requested<=m.cap || requested>4 {return new HashGrow{state:m,status:1};}
    if !available {return new HashGrow{state:m,status:2};}
    let mut next=hash_empty(requested);
    // Strict growth inside four slots means the fourth old slot is vacant.
    assert(m.occupied[3]==0);
    if m.occupied[0]==1 {
        let inserted=insert_for_growth(next,m.keys[0],m.values[0]);
        next=inserted.state;
    }
    if m.occupied[1]==1 {
        let inserted=insert_for_growth(next,m.keys[1],m.values[1]);
        next=inserted.state;
    }
    if m.occupied[2]==1 {
        let inserted=insert_for_growth(next,m.keys[2],m.values[2]);
        next=inserted.state;
    }
    return new HashGrow{state:next,status:0};
}

// Value-snapshot iteration, not an owning/mutable reference. Every call
// chooses the least occupied index >= cursor; success advances strictly.
#[verified] #[total]
pub fn hash_next(m:HashMapModel,cursor:u64)->HashItem
    requires { m.cap <= 4 }
    requires { forall k:u64 in 0..4 { m.occupied[k] <= 1 && (k < m.cap || m.occupied[k] == 0) } }
    requires { forall i:u64 in 0..4 { forall j:u64 in 0..4 {
        i >= j || m.occupied[i] == 0 || m.occupied[j] == 0 || m.keys[i] != m.keys[j]
    } } }
    requires { cursor<=m.cap }
    ensures { cursor<=result.position && result.position<=m.cap }
    ensures { result.present==(result.position<m.cap) }
    ensures { !result.present || (result.next==result.position+1 && result.next<=m.cap && m.occupied[result.position]==1 && result.key==m.keys[result.position] && result.value==m.values[result.position]) }
    ensures { result.present || (result.next==m.cap && result.key==0 && result.value==0) }
    ensures { forall k:u64 in 0..4 { k<cursor || k>=result.position || m.occupied[k]==0 } }
{
    let mut i:u64=cursor;
    while i<m.cap
        invariant { cursor<=i && i<=m.cap }
        invariant { forall k:u64 in 0..4 { k<cursor || k>=i || m.occupied[k]==0 } }
        decreases { m.cap-i }
    {
        if m.occupied[i]==1 {return new HashItem{present:true,position:i,next:i+1,key:m.keys[i],value:m.values[i]};}
        i=i+1;
    }
    return new HashItem{present:false,position:i,next:i,key:0,value:0};
}

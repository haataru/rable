# Call-scoped whole-owner sequence loans

The closed `verify-sequence-module` profile checks a parameterless main and
its actual reachable helper calls. This extension models whole-owner loans
of the existing bounded typed `Vec<T>` storage; it does not admit executable
borrowed-owner calls. It does not introduce general lifetime inference,
pointer aliasing rules, a native descriptor ABI, or stored references.

## Source example

The following source uses the direct shared/exclusive formal syntax. The
caller explicitly handles reservation denial, initializes its first element,
and lends the same owner across separate calls. The owner is still available
at the original caller binding once each call returns normally.

```rb
#[verified] fn first(v:&Vec<i16>)->i16 effects [Alloc]
ensures{result==-32768}
{let item:i16=vec_at(v,0);return item;}

#[verified] fn append(v:&mut Vec<i16>, item:i16)->bool effects [Alloc]
ensures{result==true || result==false}
{
 let ready:bool=vec_try_reserve(v,2);
 if ready {let added:bool=vec_try_push(v,item);return added;}
 else {return false;}
}

#[verified] fn main()->u64 effects [Alloc]
ensures{result==0 || result==1 || result==2}
{
 let mut values:Vec<i16>=vec_empty::<i16>();
 let peer:Vec<u8>=vec_empty::<u8>();
 let ready:bool=vec_try_reserve(&mut values,1);
 if ready {} else {vec_drop(peer);vec_drop(values);return 0;}
 let added:bool=vec_try_push(&mut values,-32768);
 if added {} else {vec_drop(peer);vec_drop(values);return 99;}
 let row:i16=first(&values);
 let changed:bool=append(&mut values,32767);
 let row_again:i16=first(&values);
 let n:u64=vec_len(&values);
 vec_drop(peer);vec_drop(values);return n;
}
```

The same source is available as
[`whole-owner-loan.rb`](../examples/closed-typed-sequence/whole-owner-loan.rb).
Save the source as `loan.rb`, then use the proof-only command:

```sh
rable verify-sequence-module loan.rb --json
```

The specified complete-path relation covers three ordinary outcomes: initial
reservation denied (result 0), second reservation denied (result 1), or
second reservation available (result 2). The first element is preserved
across either second-reservation outcome. The second value is initialized
only after a successful reservation and push. The separate `peer` is never
lent and remains distinct throughout.

## Exact scope and permissions

| Formal | Direct operations on that formal |
| --- | --- |
| `&Vec<T>` | `vec_len(v)`, `vec_at(v,index)` |
| `&mut Vec<T>` | Shared operations plus `vec_try_reserve(v,target)`, `vec_try_push(v,value)` |
| `Vec<T>` | Existing by-value owner operations and transfer rules |

Calls require direct actuals `&owner` or `&mut owner` of the exact nominal
shape. Exclusive actuals require a mutable caller binding. Each loan has
one original lender, one formal holder, one owner identity and one mode.
One descriptor occupies the holder slot while the lender is suspended;
entry snapshots are proof data, not a second owner. All owner arguments in a
single call must be distinct (including shared loans and by-value transfers).

An ordinary return checks the helper's actual result relation before
restoration. Shared loans preserve the exact capacity and initialized
prefix. Exclusive loans may change capacity or append initialized elements
using the permitted primitives, but preserve identity, the old initialized
prefix and the original lender binding. The actual storage is restored,
not reconstructed from captured entry values. Distinct unaffected owners
remain framed through nested calls. Reserve denial is handled by the
existing transactional allocation model; exhaustion of a proof budget is
not a modeled allocation denial or successful return.

This profile rejects passing an already borrowed formal to another helper,
creating a local reference or reborrow, returning or storing a reference,
repeated owner actuals, and moving, dropping, popping or replacing through
a loan. Such restrictions apply even to statically unreachable declarations
and operations. A helper may make another direct call with a distinct
owned local; the outer loan stays active until its original call returns.

## Proof and reporting boundary

On complete proof, the module JSON profile is
`closed-whole-owner-loan-sequence-proof-only`, with
`proof_verified:true`, `admitted:false` and `execution_supported:false`.
The proof replays all bounded reachable modeled allocation choices and checks
return relations for the calls actually reached by main. It is not a
universal proof of helper behavior for arbitrary caller inputs. The typed
logic model records the lender, holder, mode and identity when loans start
and end; these observations are abstract states, not native pointers. For
a refuted owner-bearing return the CLI may show entry argument snapshots
with `share` or `mut` modes, the actual result and the source declaration.

Neither this proof nor the separate restricted native typed-sequence and
composed byte-model paths grant native admission for a loan-bearing module.
There is no executable generated by this command. See the
[command contract and report format](cli.md#experimental-sequence-module-checker)
and [by-value transfer example](owned-sequence-owner-transfer-design.md).

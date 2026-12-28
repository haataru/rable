# Private next-stage O0 direct scalar-call ABI

Status: source-only design, independent of the first closed O0 gate. No
direct call is admitted by this document or by `o0/direct_abi.rs`. That
module is deliberately not wired into the first emitter or public CLI.

## Initial closed scope

The entry remains a unique verified, total, parameterless `main()`.
Every function has an exact global identity equal to its index in the
**same sealed VerifiedProgram**. Resolve each stored MIR
`Statement::Call{function, args, dest}` to one unique exact declaration,
and retain caller ID, block, statement, callee ID, actual argument order,
formal local IDs, and destination local. No export name, raw address,
dynamic callback, cross-package link, function pointer, external
function, or arbitrary symbol can substitute for this identity.

The first call extension accepts at most six immutable parameters with
exact `u64` or `bool` type, and one result of those two types. All
stored local types must be in that same scalar domain. No implicit U8
admission, sign extension, aggregate, pointer, owner, variadic, stack
argument, hidden result pointer, or foreign ABI. All functions must be
verified and total. Initially even helpers must have only empty or
literal-true preconditions. A later extension of nontrivial callee
requires must bind the actual precondition obligation at the exact
stored call to its successful whole-program verifier proof, not assume
a callee was checked in isolation.

All stored call sites are checked, including verifier-excluded blocks.
Reject recursive or mutually recursive stored edges, calls to entry,
unknown or duplicate declarations, mismatched arity/type/destination,
and disconnected helper definitions. Actual emitted reachability and
dead-block traps must still be checked separately by the lowerer; this
metadata is not a proof of the CFG or check identities.

## Stack and argument contract

Every activation has three disjoint fixed banks of eight-byte words:

| Bank | Count | RBP displacement for zero-based index |
|---|---:|---|
| Source locals, including formals | L | -8*(index+1) |
| Expression evaluation scratch | S | -8*(L+index+1) |
| Call argument staging | A = maximum stored call arity | -8*(L+S+index+1) |

The single assembler FrameLayout owns actual slot/displacement
encoding. ABI planning cross-checks the exact frame extent and
displacements. Reserve `align_up(8*(L+S+A),16)` bytes, maximum 256
words. Any padding is below the last word, never an initialized source
value, outgoing argument, or return-address slot.

Linux x86-64 System V integer registers:

| Argument position | Register |
|---:|---|
| 0 | RDI |
| 1 | RSI |
| 2 | RDX |
| 3 | RCX |
| 4 | R8 |
| 5 | R9 |

Do not define a second register enum; the assembler owns register and
opcode encoding. Its future E8 rel32 relocation/label interface must
bind a **function entry**, never a block label or supplied address.
RAX is the sole result word. Bool values are canonical whole-word 0 or
1, not low-byte-only values. U64 is its exact unsigned word.

### Call protocol

1. Evaluate actual argument expressions in source order using only the
   caller's local and expression-scratch banks. The MIR proof and
   lowerer, not this ABI plan, establish initialization, checked
   arithmetic and exact scalar representation.
2. Store each complete result in its dedicated staging word. The
   staging bank must not alias expression scratch, a caller local,
   another staged argument, or the call destination.
3. After **all** arguments finish, load the appropriate six-or-fewer
   register words from the assigned staging positions. No subsequent
   argument evaluation, scratch use, or register clobber precedes CALL.
4. CALL is a checked PC-relative E8 target to the exact callee entry.
   At that boundary RSP is 16-byte aligned; the hardware pushes the
   return address and callee entry has RSP mod 16 = 8.
5. The callee pushes RBP, sets RBP=RSP, and subtracts its exact aligned
   frame extent. Its saved caller RBP is at [rbp]; the return address at
   [rbp+8]. Store every actual incoming register word into its exact
   formal source-local slot before executing the body.
6. On each proved return, produce one canonical scalar word in RAX,
   restore RSP=RBP, pop RBP, RET. RBX and R12–R15 are not used; RBP
   restores exactly. Caller-saved registers (including RAX, RCX, RDX,
   RSI, RDI, R8–R11 and condition flags) are not assumed to survive.
7. Immediately store the actual RAX result into the exact caller
   destination slot; only then resume its source continuation. Any
   preceding result-destination alias with an actual input expression
   is harmless because argument staging completed first.

The caller's stack bank stays intact across a nested activation. No
live expression value is kept only in a caller-saved register across a
call. No outgoing stack arguments and no dynamic stack adjustments
between the caller's prologue and epilogue.

Source catalog planning computes a conservative longest **stored call
chain** (depth at most eight, at most 32 KiB). Each activation counts
its complete reserved frame plus the eight-byte hardware return word
and eight-byte saved RBP. The initial statically linked process entry's
own startup remains a separately bound fixed envelope.

## Independent machine acceptance still required

The source-only metadata may not be used as evidence that emitted calls,
registers, stack alignment or stores actually exist. Before widening
the O0 gate, bind one exact linked image to the sealed source, each
captured function and block label, and each actual E8 relocation.
The independent x86 observer must check:

* every instruction remains in the exact active function or fixed
  startup; actual CALL target equals the sealed source callee entry,
  real return address equals caller's exact next IP, and call depth and
  stack bounds match the source-bound frame catalog;
* actual caller argument registers match freshly materialized staging
  slots and the independently evaluated original MIR values;
* exact callee frame geometry and the fresh 64-bit formal stores,
  including canonical Bool high bits and formal order even when local
  IDs are not monotone;
* no changes to any suspended caller local or scratch, stack pointer,
  return word or callee-saved register; no access outside the active
  frame/call chain;
* exact normal return, restored RBP/RSP, actual canonical RAX, fresh
  store into the intended destination and no extra write to another
  role or padding;
* the independent original MIR's whole result/termination and all
  observed call boundaries; reject model timeout or unsupported
  instruction/shape, not fallback to Cranelift.

Acceptance fixtures should cover zero/six arguments, arguments whose
expression scratch clobbers RCX/RAX, permuted exact formal IDs, a helper
calling a second helper, a value preserved across repeated calls, a
Bool false/true return, and branch-local calls. Negative fixtures must
reject dead unknown or recursive edges, argument/destination shape
mismatch, stack-argument seventh actual, perturbed E8 target, wrong
fresh formal slot, noncanonical Bool, incorrect return-stack word and
caller-frame mutation.

No native launch, public CLI, external linker invocation, optimizer,
or self-hosting claim follows from this design.

# Canonical MIR artifact, version 4

This is a structural interchange representation for an ordered MIR
`Program`. It contains no proof token, signature, implicit external
references, or execution authority. Decoding must be followed by the
ordinary, independent admission checks before any execution or code
emission. In particular, a structurally representable program may have
invalid IDs, malformed types, false contracts, or dishonest attributes.

## Primitive framing

* Header: eight ASCII bytes `RABLEMIR`, then unsigned 16-bit version
  (little endian, currently 4). Versions 1, 2 and 3 are explicitly rejected; recompile source.
* Every ID, vector/string length, field/variant index, array length, and
  byte-span endpoint is unsigned 64-bit little endian. Conversion to/from
  host `usize` is checked.
* Integer expression literal: signed 128-bit little endian.
* Check ID: unsigned 32-bit little endian.
* Tag, bool, or option presence: a single byte. Bool/presence is exactly
  0 or 1. No alternative integer or tag representations.
* String: length in bytes followed by exactly that many strict UTF-8 bytes.
* Vector: element count followed by exactly that many elements, in stored
  order. No sorting, deduplication, or normalization.
* Span: start, then end. Option expression: presence, then expression if
  present.

The top-level vector contains functions. Each function encodes, in order:
name; locals; parameter-local IDs; return type; entry block ID; blocks;
requires expressions; ensures expressions; total flag; verified flag.
Each local encodes name, type, mutable flag. Each basic block encodes
statement vector, terminator, invariant expression vector, optional
decreases expression.

## Version 4 explicit tags

Tags are fixed by this table, not by Rust enum memory layout. A type is its
tag followed by its fields in the listed order.

| Type tag | Kind | Following fields |
|---:|---|---|
| 0-3 | I8, I16, I32, I64 (respectively) | none |
| 4-7 | U8, U16, U32, U64 | none |
| 8 | Bool | none |
| 9 | Unit | none |
| 10 | Array | element type, length |
| 11 | Slice | element type |
| 12 | Record | name; vector of (field name, type) |
| 13 | Enum | name; vector of variant names |
| 14 | Sum | name; vector of (variant name, type vector) |
| 15 | Ref | mutable bool, inner type |

Each expression encodes its declared type first, then its expression tag
and the following fields:

| Expr tag | Kind | Following fields |
|---:|---|---|
| 0 | Int | signed i128 |
| 1 | Bool | bool |
| 2 | Unit | none |
| 3 | Local | local ID |
| 4 | Result | none |
| 5 | Old | local ID |
| 6 | Binary | operator tag, left expr, right expr |
| 7 | Unary | operator tag, expr |
| 8 | Cast | expr |
| 9 | Record | expr vector |
| 10 | Field | base expr, declaration field index |
| 11 | EnumVariant | variant index |
| 12 | SumVariant | variant index, expr vector |
| 13 | SumTag | expr |
| 14 | SumField | base expr, variant index, field index |
| 15 | Index | base expr, index expr |
| 16 | SliceIndex | base, start, len, index exprs |
| 17 | Len | expr |
| 18 | Array | expr vector |
| 19 | Borrow | mutable bool, owner local ID |
| 20 | BorrowSlice | owner local ID, start expr, len expr |
| 21 | Deref | expr |
| 22 | Quantifier | universal bool, binder local ID, lower, upper, body exprs |
| 23 | Fits | target type, value expr |
| 24 | BorrowSharedSubslice | shared parent parameter local ID, relative start expr, len expr |
| 25 | BorrowExclusiveSubslice | exclusive parent parameter local ID, relative start expr, len expr |
| 26 | ValueEq (specification only) | left expr, right expr |

Binary operator tags, consecutively from 0 through 17:
`Add Sub Mul Div Rem Eq Ne Lt Le Gt Ge And Or BitAnd BitOr BitXor Shl Shr`.
Unary operator tags 0 through 2: `Not Neg BitNot`.

| Place tag | Kind | Following fields |
|---:|---|---|
| 0 | Local | local ID |
| 1 | Index | local ID, index expr |
| 2 | DerefIndex | local ID, index expr |
| 3 | Field | local ID, vector of declaration field indices |
| 4 | FieldIndex | local ID, vector of declaration field indices, index expr |

| Statement tag | Kind | Following fields |
|---:|---|---|
| 0 | Call | destination local ID, function string, argument expr vector |
| 1 | Assign | place, value expr |
| 2 | Check | check ID (u32), check kind tag, predicate expr, span |

Check kind tags 0 through 4: `Bounds Overflow Division Assertion Shift`.

| Terminator tag | Kind | Following fields |
|---:|---|---|
| 0 | Goto | block ID |
| 1 | Branch | condition expr, then block ID, else block ID |
| 2 | Return | expr |
| 3 | Unreachable | none |

## Bounds and canonicality

Encoder and decoder use the same resource profile: 16 MiB encoded bytes;
200,000 total charged nodes and collection elements; depth at most 128
(function root depth 0, recursive typed children contribute depth);
64 KiB per UTF-8 string; at most 4096 functions and at most 200,000
elements in any other vector. Charging both collection items and structural
nodes guarantees bounded allocation/work, not merely a bound on serialized
bytes. Decoding checks lengths against the remaining budget and input
before iterating and grows vectors only after individual items are decoded,
never reserving from an encoded claimed length. Trailing bytes are rejected.

All successful decodings re-encode to the exact input bytes. Errors expose
a byte offset and structured kind. Boundedness/structural validity are not
a proof of the decoded program's semantic validity. Version changes must
use a new explicit format version and decoder policy; do not silently
reinterpret previous-version tags. Tag 24 is a call-only shared subslice
candidate; structural decoding does not grant proof/native admission. Exact canonical bytes can serve as an identity
comparison against fresh encoding, not as a cryptographic signature.

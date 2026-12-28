# Private O0 ET_REL direct-call relocation and import scaffold

This next format component adds typed declaration and direct-call metadata to
closed relocatable objects. It is an independent source-only scaffold, not
an accepted object route, linker, or public freestanding build. The already
resolved closed `.text` object encoder remains separate and unchanged.

- Every local definition has a unique canonical source declaration ID, exact
  nonoverlapping text partition, scalar signature and export choice. The
  closed flavor has exactly one fixed `rable_entry` export, parameterless,
  with no imports. The companion flavor has fixed ID-derived names only;
  arbitrary external names are impossible in this API.
- An import is a typed companion ID explicitly admitted by the enclosing
  metadata catalog, not a resolved address. Each import must be referenced
  exactly by at least one source call, and no unknown/unexpected ID can become
  an undefined symbol. Each direct call references unique caller/block/
  statement identity and an exact target signature, and its five-byte raw
  text interval is `E8 00 00 00 00`. Its opcode and next-instruction offset
  are checked against the owning function region, with no overlapping or
  duplicate relocation field. Local targets must fit rel32. Actual complete
  machine instruction/control-flow decoding remains a separate proof-bound
  gate; format parsing does not discover undeclared instructions in text.
- Relocations are ordered by exact displacement offset, with one `R_X86_64_PC32`
  entry per admitted call, symbolic index and fixed signed addend -4. The
  eventual closed static linker must check each actual companion definition,
  full typed signature, exact symbol and displacement range; it must reject
  missing/ambiguous targets, unresolved imports or overlapping patches. This
  scaffold deliberately does not resolve any external address or call a
  general linker. A relocatable companion part has explicit ELF undefined
  records only for those exact allowed imports, never final admission.
- The independent reader checks actual header, section sizes/order/flags,
  zero padding, complete strings, symbol definitions and local/global order,
  `.rela.text` offsets/types/addends/indices and actual text bytes. The exact
  typed source metadata is retained alongside the object bytes: ELF symbol
  records alone do not encode source parameter types. A coherent substitution
  of signature metadata producing identical ELF bytes still fails the retained
  object's binding check.

No object path, callback, executable permission or process operation exists.
The ordinary/freestanding routes must separately derive the catalog from the
original admitted source and checked emitted instruction witness before using
this component. A future module-part linker may then remove every explicit
unresolved import by exact verified companion matching and independent final
byte/ABI validation. No fallback or public profile is introduced here.

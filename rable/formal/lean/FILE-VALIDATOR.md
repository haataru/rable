# Independent bounded file-validator composition

`FileValidatorModel.lean` composes the logical operation relations in
[ReadonlyFileModel.lean](ReadonlyFileModel.lean) with the strict finite
UTF-8 grammar in [Utf8OwnerModel.lean](Utf8OwnerModel.lean). It is an
independent model of the proposed [file validator](../../docs/file-validator-profile.md),
not a theorem about the Rable compiler or native executable.

## Main-region and probe composition

The application starts with a local path owner and a separate empty file
table. Its logical identity parameters are fixed to distinct local path,
main, probe and file resources, not physical file descriptors or addresses.
Path validity checks the initialized bytes for nonempty length at most
4095, no NUL and strict UTF-8. Invalid application paths do not attempt
open. For a valid path, both host success and host denial are possible.
The success and failure open states agree with the independent
`openReadOnly` relation.

On successful open, creation and reservation of the main and probe byte
owners can independently fail. A denied reserve leaves its newly created
empty owner to be cleaned up; a zero main bound does not require a
positive reserve. The logical path owner is retained until final cleanup
and never becomes a file payload. This local resource model does not
simulate the allocation implementation or claim that all allocation
requests succeed.

The normal filled-region invariant is:

- the same file identity remains live;
- the main owner has exact capacity N and initialized byte sequence P,
  with |P| <= N;
- the distinct probe owner has capacity one and empty contents;
- the number r of positive main reads is at most |P|.

A finite `Fill` derivation relates each actual positive main read
to the independent `readInto` relation with request N-|P| and
arbitrary nonempty byte chunk Q. Preservation proves that the stored
main contents become exactly P++Q, r increases once, all bounds remain,
and the remaining-byte variant N-|P| strictly decreases. In particular,
it does not enumerate possible chunks or assume that a request is filled.
The trace projection theorem identifies the final initialized prefix with
the concatenation of the exact acknowledged main bytes.

The terminal relation permits EOF or error on a positive main request
when not full. Once the main owner is full, the only terminal event is
a positive one-byte read into the disjoint probe. EOF, error or a single
extra byte are distinct outcomes. The main sequence is unchanged, and
the probe contains exactly its acknowledged bytes. Across all normal
application paths the read count is at most N+1, hence at most 4097 under
the specified profile bound N<=4096. Two explicit witness constructions
also verify the N=0 boundary: empty EOF succeeds; a positive extra byte
reports oversize, including on an ordinary close error.

## Outcome and resource properties

Classification of the entire observed initialized prefix occurs only
on the acknowledged EOF event. `application_eof_classification` proves
both directions of each classification: Valid iff EOF was observed and
the prefix satisfies the strict grammar; InvalidUtf8 iff EOF was
observed and that grammar rejects the prefix. Incomplete final scalars
are part of the grammar, so the proof neither assumes valid individual
chunks nor accepts truncated final encodings. `application_oversize`
instead proves exact-full main and a single extra probe byte iff TooLong.
Read errors preserve the buffer and never manufacture EOF.

The `Application` relation includes invalid path, refused open, main
reserve denial, probe reserve denial and completed main/probe reading.
Early paths have zero reads. Every normal path has exactly its specified
open/close control-observation sequence. In particular, successful open
requires exactly one ordinary close of the still-live file, regardless
of success/error result, and a refused open never results in a close.
The close-error exit projection is 7 iff an ordinary close error occurred;
the primary classification and exact main/probe observations remain
available.

Cleanup removes each created local owner exactly once (the allocated
and dropped lists agree and contain no duplicates). Both tables are
empty after any normal application return. These properties rely on
the actual independent logical lifecycle relation for I/O and an
explicit application-specific logical cleanup model for buffers; there
is no theorem that a native allocator, compiler or source borrow
checker implements those transitions.

Host outcomes are arbitrary within the modeled normal response contract.
The proofs cover finite returned executions, not a blocking I/O
termination guarantee, immutable filesystem snapshot, sandbox, permission
or pathname-confinement theorem. No native/source acceptance is claimed
by this change. The controlled source and native test suites are separate
from this formal check.

Run from the `rable/` workspace:

```sh
bash formal/lean/check-file-validator.sh
```

The checker recompiles both dependencies from Lean source in a fresh
temporary directory, checks all 59 application theorem reports and all
77 dependency reports, and rejects warnings or unexpected axioms.

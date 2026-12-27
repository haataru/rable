# Local clean-build reproducibility runbook

This is a release-readiness procedure and a record of earlier diagnostic
observations. It complements [release acceptance](release-acceptance.md#3-can-someone-reproduce-what-is-being-released).
A canonical-path local rebuild is a narrower result than reproducibility in
arbitrary source directories or on an independent host.

## What the diagnostic established

All observations below used the same immutable source revision
`f5c193d7a866f0638690b3e7f45b4afb49651dfe`, Rust/Cargo 1.100.1, the
offline dependency source cache, and the guarded x86-64 Linux WSL
environment. The first pair used default path handling; the subsequent
controlled pairs used identical remapping flags, the commit epoch and a
fixed locale. Each compilation started with a fresh target.

| Experiment | Observation |
| --- | --- |
| Different source and target roots, no path remapping | Both canonical archives were valid and the first unpacked distribution passed 25 smoke checks. Rable and archive hashes differed; Tessera and every packaged nonbinary member agreed. |
| Different source and target roots, both source paths remapped | Both unpacked distributions passed 25 smoke checks each. The actual original roots disappeared from the Rable location strings, but the machine-code section sizes and archive hashes still differed. |
| Same physical source and target paths, fresh compiled output each time | All 15 generated source files, 111 compiled files and the final Rable ELF were byte-identical. Rable SHA-256: `7a6ce90bdfd89739121a3a738f99c0d0b32239c31fd80faa9c0877611bd45144`. This was a binary comparison, not a second packaged-distribution test. |
| Different source roots, same fresh physical target path, all paths remapped | All 15 generated files agreed. Of 98 common compiled files, 96 agreed; the final Rable and CLI library differed. Another 13 files per build had different unit-hash names, beginning with the sibling `rable-x86-model` and `tessera` packages and propagating to their dependents. |

The last comparison identifies the path-sensitive input: the sibling
packages have their own Cargo workspaces and are used as path dependencies
outside the Rable workspace. Their Cargo unit identities change when the
physical source root changes, and the Rust symbol disambiguators in the
linked Rable executable change as well. The in-workspace syntax and MIR
packages and the generated Cranelift files agreed. Remapping embedded
source locations is useful, but it does not normalize Cargo's unit
identities. The different archive hashes were not just tar metadata or
a removable build ID.

A later exact combined release-readiness candidate
`6b812798f9a197efe00f84993cbf39a832bbeb64` completed the canonical-path
procedure below on the guarded E2 lane. Both fresh locked/offline builds
produced identical Rable and Tessera binaries and a byte-identical
12,462,080-byte canonical archive (SHA-256
`6a550b92564261a935d33adb0a7699fb38f8385310c064394faad34f29113284`).
All payload members' lengths and SHA-256 values were checked, the first
archive was independently checked against the second compiled pair, and
both unpacked distributions passed 38/38 smoke checks. This is historical
evidence for that exact older revision and the same canonical environment,
not evidence for the current candidate, arbitrary paths or another host.

Therefore the local release procedure below fixes **both** physical
source and target paths, extracts an immutable archive afresh for each
compilation, and retains only compact evidence from each build. This
preserves the separate package/workspace architecture without altering
the compiler, optimization or artifact contents. Do not describe the
earlier arbitrary-path experiments as successful or claim an independent
host result from a same-path observation.

## Preconditions

- An exact reviewed candidate Git SHA, with completed CI for that revision.
  The diagnostic revision above is historical evidence, not the current
  release candidate. Repeat all checks for the exact revision to be released.
- Existing Windows/WSL disk guard; do not run the script unguarded. Use one
  assigned exclusive lane and retain the existing limits (C: 80 GiB,
  D: 40 GiB, E: 80 GiB when the third disk is used, and at least 3 GiB free
  inside the capped volume). The script additionally requires 8 GiB
  free on the capped volume before starting.
- Pinned Rust 1.100.1, Z3 4.13.3.0, x86-64 Linux target, offline Cargo
  dependency source cache; record the actual tools and environment.
  No dependency fetching is part of this procedure.
- Keep the same assigned lane and exact canonical physical build directory
  for both builds (and any repeat intended to compare hashes). A path under
  another lane is genuinely a different physical path.
- The commit objects must exist locally. The procedure makes an isolated
  source/target pair within the capped volume, refuses any pre-existing
  canonical directory and never cleans the shared compiled cache, the
  developer checkout, retained drivers or dependency sources. It will
  leave a compact evidence directory for review.

## Build, package and smoke both clean copies under one lock

Save the following Bash body as a local script, for example
`reproduce-local.sh`. Pass it to the assigned existing guard once, not as
a series of independent shell commands. For the D: guarded workspace:

```powershell
$sha = '<exact-reviewed-candidate-commit>'
wsl -d Ubuntu -u root -- bash /mnt/d/Rable-build-cache/run-local-build.sh /mnt/d/Rable-build-cache bash /mnt/d/Rable-build-cache/reproduce-local.sh $sha
```

For an assigned E: lane, use its existing wrapper and location instead.
Do not globally move, mount, relabel or reconfigure filesystem paths.
The fixed path is local to this specific guard; changing it invalidates a
claim that later bytes will match the earlier same-path build.

Bash body (only for the guarded local workstation):

```bash
set -euo pipefail

repo=/mnt/c/Users/mark2/Desktop/Rable-recovered
candidate=${1:?Supply the full candidate SHA}
triple=x86_64-unknown-linux-gnu

# Require the guard configuration before writes or cleanup.
[[ $candidate =~ ^[0-9a-f]{40}$ ]]
[[ ${CARGO_NET_OFFLINE:-} == true ]]
[[ ${RUSTUP_TOOLCHAIN:-} == 1.100.1 ]]
cache=$(realpath -e -- "$(dirname "$CARGO_TARGET_DIR")")
[[ $cache == /mnt/rable-build-cache || $cache == /mnt/rable-build-e1 || $cache == /mnt/rable-build-e2 ]]
[[ $CARGO_TARGET_DIR == "$cache/target" && $TMPDIR == "$cache/tmp" ]]
[[ $(findmnt -rn -o TARGET -T "$cache") == "$cache" ]]
[[ $(findmnt -rn -o SOURCE -T "$cache") == /dev/loop* ]]
[[ $(findmnt -rn -o FSTYPE -T "$cache") == ext4 ]]
[[ $(df -B1 --output=size "$cache" | tail -1) -le $((24 * 1024**3)) ]]
[[ $(df -B1 --output=avail "$cache" | tail -1) -ge $((8 * 1024**3)) ]]

# Never expose the mutable Git checkout to dependency build scripts.
unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE
unset CARGO_ENCODED_RUSTFLAGS RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER
[[ $(GIT_DIR="$repo/.git" git cat-file -t "$candidate") == commit ]]
SOURCE_DATE_EPOCH=$(GIT_DIR="$repo/.git" git show -s --format=%ct "$candidate")
export SOURCE_DATE_EPOCH
export TZ=UTC LC_ALL=C

# The evidence directory can differ; the two freshly compiled source and
# target directories deliberately have exactly the same physical path.
canonical=$cache/release-canonical
mkdir -- "$canonical"                    # Refuse any pre-existing directory.
source=$canonical/source
target=$canonical/target
[[ $(realpath -e -- "$canonical") == "$canonical" ]]
[[ $(findmnt -rn -o TARGET -T "$canonical") == "$cache" ]]

# Each cleanup is restricted to this invocation's newly created directory
# and explicitly checked children. Do not remove any other worktree/cache.
clean_build() {
    local path
    for path in "$source" "$target"; do
        if [[ -e "$path" || -L "$path" ]]; then
            [[ ! -L "$path" && -d "$path" ]]
            [[ $(realpath -e -- "$path") == "$path" ]]
            [[ $(findmnt -rn -o TARGET -T "$path") == "$cache" ]]
            rm -rf -- "$path"
        fi
    done
}
cleanup() {
    clean_build
    rmdir -- "$canonical"
}
trap cleanup EXIT

work=$(mktemp -d "$TMPDIR/release-evidence.XXXXXXXX")
printf 'Evidence: %s\n' "$work"
exec > >(tee "$work/run.log") 2>&1
mkdir "$work/A" "$work/B"
export CARGO_TARGET_DIR="$target"
export RUSTFLAGS="--remap-path-prefix=$source=/rable-src --remap-path-prefix=$target=/rable-target"

printf 'candidate=%s\ntarget=%s\nsource=%s\ncargo_target=%s\nsource_date_epoch=%s\nflags=%s\n' \
    "$candidate" "$triple" "$source" "$target" "$SOURCE_DATE_EPOCH" "$RUSTFLAGS"
uname -srvmo
rustc -vV
cargo -V
cc --version
ld --version
getconf GNU_LIBC_VERSION
python3 --version
python3 -c 'import ctypes; z = ctypes.CDLL("libz3.so.4"); z.Z3_get_full_version.restype = ctypes.c_char_p; v = z.Z3_get_full_version(); print(v.decode()); assert v == b"Z3 4.13.3.0"'
GIT_DIR="$repo/.git" git archive --format=tar "$candidate" > "$work/source.tar"
sha256sum "$work/source.tar"

difference=0
smoke_failure=0
for side in A B; do
    # Fresh source AND target from immutable inputs at this exact path.
    [[ ! -e "$source" && ! -e "$target" ]]
    mkdir -- "$source"
    tar -xf "$work/source.tar" -C "$source"
    cd "$source/rable"
    sha256sum Cargo.lock ../tessera/Cargo.lock ../x86-model/Cargo.lock
    cargo build --release --locked --offline --target "$triple" -p rable-cli
    cargo build --release --locked --offline --target "$triple" \
        --manifest-path ../tessera/Cargo.toml -p tessera

    out=$work/$side
    cp "$target/$triple/release/rable" "$target/$triple/release/tessera" "$out/"
    sha256sum "$out/rable" "$out/tessera"

    # GIT_DIR is scoped only to the packager's immutable Git object reads.
    # In particular, Cranelift's dependency build script invokes git itself;
    # a global GIT_DIR could leak an unrelated mutable checkout HEAD.
    tool=tools/research-package.py
    GIT_DIR="$repo/.git" python3 "$tool" create "$out/package.tar" \
        --candidate-sha "$candidate" --rable "$out/rable" --tessera "$out/tessera"
    GIT_DIR="$repo/.git" python3 "$tool" check "$out/package.tar" \
        --candidate-sha "$candidate" --rable "$out/rable" --tessera "$out/tessera"
    if [[ $side == B ]]; then
        if ! GIT_DIR="$repo/.git" python3 "$tool" check "$work/A/package.tar" \
            --candidate-sha "$candidate" --rable "$out/rable" --tessera "$out/tessera"; then
            difference=1
        fi
    fi

    # Both actual distributions, unpacked outside the source checkout.
    tar -xf "$out/package.tar" -C "$out"
    package="$out/rable-linux-x86_64"
    manifest="$package/manifest.json"
    sha256sum "$out/package.tar" "$manifest"
    python3 - "$package" <<'PY'
import hashlib, json, pathlib, sys
root = pathlib.Path(sys.argv[1])
manifest = json.loads((root / "manifest.json").read_bytes())
for name, record in manifest["members"].items():
    path = root / name
    with path.open("rb") as stream:
        actual = hashlib.file_digest(stream, "sha256").hexdigest()
    assert path.stat().st_size == record["bytes"] and actual == record["sha256"]
PY
    rable_version=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["source_versions"]["rable"])' "$manifest")
    tessera_version=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["source_versions"]["tessera"])' "$manifest")
    smoke=tests/integration/research-release-smoke.py
    smoke_flags=(--typed-byte-stdio --line-report)
    # Candidates containing the public stream-report smoke extension
    # additionally exercise that bounded repeated-line profile.
    help=$(python3 "$smoke" --help)
    if [[ "$help" == *--stream-report* ]]; then
        smoke_flags+=(--stream-report)
    fi
    if [[ "$help" == *--resource-profile* ]]; then
        smoke_flags+=(--resource-profile)
    fi
    if [[ "$help" == *--typed-sequence-profile* ]]; then
        smoke_flags+=(--typed-sequence-profile)
    fi
    if [[ "$help" == *--file-prefix-profile* ]]; then
        smoke_flags+=(--file-prefix-profile)
    fi
    if [[ "$help" == *--composed-typed-sequence-profile* ]]; then
        smoke_flags+=(--composed-typed-sequence-profile)
    fi
    if [[ "$help" == *--whole-owner-loan-proof* ]]; then
        smoke_flags+=(--whole-owner-loan-proof)
    fi
    # The smoke source may precede the compiler feature. Enable this proof
    # extension only when the immutable extracted candidate exposes its
    # explicit UTF-8 owner profile, then require the actual JSON proof checks.
    if [[ "$help" == *--utf8-owner-proof* ]] &&
       grep -Fq 'const TEXT_PROFILE: &str = "closed-utf8-owner-sequence-proof-only";' \
           compiler/rable-cli/src/sequence_module_cli.rs; then
        smoke_flags+=(--utf8-owner-proof)
    fi
    # Model-only publication checks: compile, inspect and refuse; do not
    # launch the newly generated ELF. Older candidates remain unchanged.
    if [[ "$help" == *--text-profile* ]] &&
       grep -Fq 'bounded closed text profile' compiler/rable-cli/src/sequence_module_cli.rs; then
        smoke_flags+=(--text-profile)
    fi
    if [[ "$help" == *--mixed-typed-sequence-profile* ]] &&
       grep -Fq 'typed-sequence profile, mixed;' compiler/rable-cli/src/sequence_module_cli.rs; then
        smoke_flags+=(--mixed-typed-sequence-profile)
    fi
    if [[ "$help" == *--scoped-loan-profile* ]] &&
       grep -Fq 'scoped-loan profile;' compiler/rable-cli/src/sequence_module_cli.rs; then
        smoke_flags+=(--scoped-loan-profile)
    fi
    if [[ "$help" == *--file-fold-profile* ]] &&
       grep -Fq 'file-fold profile;' compiler/rable-cli/src/file_fold_cli.rs; then
        smoke_flags+=(--file-fold-profile)
    fi
    if [[ "$help" == *--heap-map-profile* ]] &&
       grep -Fq 'selected tier {} slots;' compiler/rable-cli/src/heap_map_cli.rs; then
        smoke_flags+=(--heap-map-profile)
    fi
    if [[ "$help" == *--heap-map-256-profile* ]] &&
       grep -Fq 'capacities 0/2/4/8/16/32/64/128/256' compiler/rable-cli/src/heap_map_cli.rs; then
        smoke_flags+=(--heap-map-256-profile)
    fi
    if [[ "$help" == *--typed-heap-map-profile* ]] &&
       grep -Fq 'typed bool/u8/i16/u64 Copy keys/values, capacities 0/2/4/8' compiler/rable-cli/src/heap_map_cli.rs &&
       [[ -f compiler/rable-codegen/tests/fixtures/public_typed_heap_map_status.rb &&
          -f compiler/rable-codegen/tests/fixtures/public_typed_heap_map_payload.rb ]]; then
        smoke_flags+=(--typed-heap-map-profile)
    fi
    if [[ "$help" == *--heap-map-4096-profile* ]] &&
       grep -Fq 'sparse max 16 operations and two positive reserve sites' compiler/rable-cli/src/heap_map_cli.rs &&
       [[ -f compiler/rable-codegen/tests/fixtures/public_heap_map_4096.rb ]]; then
        smoke_flags+=(--heap-map-4096-profile)
    fi
    if [[ "$help" == *--heap-set-profile* ]] &&
       [[ -f compiler/rable-cli/src/heap_set_cli.rs &&
          -f compiler/rable-codegen/tests/fixtures/public_heap_set_status.rb &&
          -f compiler/rable-codegen/tests/fixtures/public_heap_set_presence.rb ]] &&
       grep -Fq 'bounded heap-set profile; bool/u8/i16/u64 Copy keys, capacities 0/2/4/8' compiler/rable-cli/src/heap_set_cli.rs; then
        smoke_flags+=(--heap-set-profile)
    fi
    if ! python3 "$smoke" --candidate-sha "$candidate" \
        --rable-version "$rable_version" --tessera-version "$tessera_version" \
        --rable "$package/bin/rable" --tessera "$package/bin/tessera" \
        "${smoke_flags[@]}" > "$out/smoke.json"; then
        smoke_failure=1
    fi
    cd "$work"
    clean_build
done

# Compare the actual compiled members and canonical archives, not just
# a repackaging of the first pair of executables.
for member in rable tessera package.tar rable-linux-x86_64/manifest.json; do
    if ! cmp -s "$work/A/$member" "$work/B/$member"; then
        difference=1
        printf 'Different member: %s\n' "$member"
    fi
done
if (( difference )); then
    for side in A B; do
        for tool in rable tessera; do
            readelf -W -h -S -n -d "$work/$side/$tool" > "$work/$side/$tool.elf.txt"
        done
    done
fi
printf 'local_canonical_path_binary_and_package_difference=%s\nsmoke_failure=%s\n' \
    "$difference" "$smoke_failure"
(( difference == 0 && smoke_failure == 0 ))
```

The pair is considered reproducible **in this canonical local build
environment** only if both fresh compilations finish, both tools and
manifests compare byte for byte, the package check against the actually
compiled second binaries passes, and both unpacked smoke checks pass.
The baseline, typed-byte and bounded-line smoke checks total 25 for a
candidate containing those opt-ins. The additional `--stream-report`
extension increases this total to 38 when included. The optional
`--resource-profile` and `--typed-sequence-profile` extensions add 13 and
25 respectively, for 76 checks. The optional `--file-prefix-profile` adds nine
checks, for 85 on a candidate exposing all six original optional profiles.
The independent `--composed-typed-sequence-profile` and
`--whole-owner-loan-proof` extensions add 13 and two checks respectively,
for 100 with all eight opt-ins. The loan switch does not build or execute an ELF.
Once the immutable candidate also exposes the explicit UTF-8 owner proof
profile, `--utf8-owner-proof` adds two more proof-only checks, for 102.
The four model-only public profile extensions add four checks each (118
with all thirteen): compile and inspect, refuse existing output, refute a
false contract, refuse a dangling output link. They do not execute their
generated applications. The four fixed legacy heap-map sources add 16
checks (134 with all fourteen opt-ins); the independent fixed public256
source adds four (138 with fifteen). The typed Slots8 opt-in adds eight
compile/metadata/refusal checks for bool/i16 and i16/u8 fixed sources
(146 with typed maps and the fifteen earlier opt-ins). The independent
sparse4096 fixed source adds four (142 without typed maps, 150 with
all seventeen). The independent typed Slots8 Set switch adds eight
compile/metadata/refusal checks for u8 status and bool presence sources
(158 with all eighteen opt-ins). None of these map or set ELFs is executed.
The ordinary
package producer still does not run any packaged executable; the opt-in
smoke is a separately invoked acceptance.
The script flag alone does not establish support in an older compiler.
These are expected counts, not results for an untested archive. Report actual
checks and feature scope; each exposed profile must pass its acceptance and
package smoke on the exact candidate before publication.

Keep the exact command, canonical physical source and target paths,
tool versions, commit, epoch, source archive hash, the two archive and
binary hashes, both smoke reports, and any bounded ELF metadata describing
differences. The script removes only its owned temporary compiled source and
target trees. Remove the compact evidence directory only after review,
using the existing capped-workspace maintenance process.

For arbitrary-path reproducibility, repeat the diagnostic using separate
physical source/target roots with identical remapping flags in both
compilations, comparing Cargo unit identities and compiled member
bytes as well as package hashes. For independent-host evidence, build
on a separate documented x86-64 Linux host with matching pinned tools,
dependencies and canonical path conventions. Until those checks pass,
a same-path result does not establish either stronger claim. No manual
binary stripping, build-ID removal, package rewriting or suppression of
semantic differences is part of the procedure.
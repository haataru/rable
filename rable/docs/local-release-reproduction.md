# Local clean-build reproducibility runbook

Status: procedure, not a completed reproduction result. This complements
[release acceptance](release-acceptance.md#3-can-someone-reproduce-what-is-being-released).
The local probe uses two independently compiled copies of one immutable
commit, with different source directories but the same WSL distro, pinned
tools and offline Cargo dependency source cache. It does not certify
reproducibility on another host, source correspondence of arbitrary binaries,
language correctness, or permission to publish a release.

## Preconditions

- An exact reviewed candidate Git SHA, with its own successful CI results.
  For example, the candidate under consideration when drafting this procedure
  was `604c1a94f0be746d1b809fc3e8dfd45d4c3d9639`.
- Existing Windows/WSL local build guard; this is the only supported way to
  execute the following local procedure on the capped workstation.
  The guard selects Rust 1.100.1, the pinned Z3 4.13.3 library, offline Cargo,
  four jobs, one target/TMPDIR and exclusive build lock.
- No pending work requiring the shared compiled cache. The procedure
  intentionally clears the release-profile portion of that cache before each build. Get the integration lead's agreement
  before running it: builds cannot run in parallel while the lock is held.
  Do not remove dependency sources, worktrees, Git data or retained drivers.
- At least an estimated 8 GiB available inside the 24 GiB capped volume in
  addition to its 3 GiB minimum free-space reserve. Leave the existing
  host C: 80 GiB and D: 40 GiB guarded reserves intact. Initial measurements
  on the local workstation showed about 1.9 GiB of compiled target cache,
  386 MiB of retained drivers and 22 GiB available in the cap. The actual
  release-mode peak allocation and build time remain unmeasured; provisionally
  budget 5–20 minutes for the pair rather than starting other builds.
- The commit objects must exist locally; no fetching or dependency download is
  part of this procedure. The two source snapshots and all outputs, including
  logs, remain inside the existing cap. If the guard stops a build, retain the
  partial evidence and investigate; never bypass it or enlarge the cache.

## Run both clean builds under one lock

The following Bash body is intended to be saved as a local script (e.g.
`reproduce-local.sh`) and passed to the existing guard **once**, not executed
by running each command in separate WSL shells. Example invocation from
PowerShell, substituting the actual checkout and script paths if needed:

```powershell
$sha = '604c1a94f0be746d1b809fc3e8dfd45d4c3d9639'
wsl -d Ubuntu -u root -- bash /mnt/d/Rable-build-cache/run-local-build.sh /mnt/c/Users/mark2/Desktop/Rable-recovered/rable bash /mnt/d/Rable-build-cache/reproduce-local.sh $sha
```

Bash body (only for the guarded local workstation):

```bash
set -euo pipefail

cache=/mnt/rable-build-cache
target=$cache/target
repo=/mnt/c/Users/mark2/Desktop/Rable-recovered
candidate=${1:?Supply the full candidate SHA}
triple=x86_64-unknown-linux-gnu

# Require the guard configuration before any writes/clean.
# These structural checks supplement, not replace, the wrapper lock.
[[ $candidate =~ ^[0-9a-f]{40}$ ]]
[[ ${CARGO_TARGET_DIR:-} == "$target" ]]
[[ ${TMPDIR:-} == "$cache/tmp" ]]
[[ ${CARGO_NET_OFFLINE:-} == true ]]
[[ ${RUSTUP_TOOLCHAIN:-} == 1.100.1 ]]
[[ $(realpath -e -- "$target") == "$target" ]]
[[ $(findmnt -rn -o TARGET -T "$target") == "$cache" ]]
[[ $(findmnt -rn -o SOURCE -T "$target") == /dev/loop* ]]
[[ $(findmnt -rn -o FSTYPE -T "$target") == ext4 ]]
[[ $(df -B1 --output=size "$cache" | tail -1) -le $((24 * 1024**3)) ]]
[[ $(df -B1 --output=avail "$cache" | tail -1) -ge $((11 * 1024**3)) ]]
[[ $(git -C "$repo" cat-file -t "$candidate") == commit ]]

# Make a unique evidence directory outside target; preserve it on failure.
work=$(mktemp -d "$cache/snapshots/release-pair.XXXXXX")
printf 'Evidence: %s\n' "$work"
exec > >(tee "$work/run.log") 2>&1
mkdir "$work/A" "$work/B" "$work/first" "$work/second"
export GIT_DIR="$repo/.git"
export SOURCE_DATE_EPOCH=$(git -C "$repo" show -s --format=%ct "$candidate")
export TZ=UTC LC_ALL=C
unset CARGO_ENCODED_RUSTFLAGS RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER
# Use identical flags in BOTH builds, including both remappings. This avoids
# absolute source-tree paths in emitted locations where rustc supports remap.
export RUSTFLAGS="--remap-path-prefix=$work/A=/rable-src --remap-path-prefix=$work/B=/rable-src"

# Record the build environment and exact source.
printf 'candidate=%s\ntarget=%s\nsource_date_epoch=%s\nflags=%s\n' \
    "$candidate" "$triple" "$SOURCE_DATE_EPOCH" "$RUSTFLAGS"
uname -srvmo
rustc -vV
cargo -V
cc --version
ld --version
getconf GNU_LIBC_VERSION
python3 --version
python3 -c 'import ctypes; z = ctypes.CDLL("libz3.so.4"); z.Z3_get_full_version.restype = ctypes.c_char_p; v = z.Z3_get_full_version(); print(v.decode()); assert v == b"Z3 4.13.3.0"'
git -C "$repo" archive --format=tar "$candidate" > "$work/source.tar"
sha256sum "$work/source.tar"
for side in A B; do
    tar -xf "$work/source.tar" -C "$work/$side"
    (
        cd "$work/$side"
        sha256sum rable/Cargo.lock tessera/Cargo.lock x86-model/Cargo.lock
    )
done

build() {
    local source=$1
    local output=$2
    cd "$source/rable"
    # Restrict cleanup to the already checked shared target directory and
    # only the two release profile trees, including host build dependencies.
    # Cargo may refuse full-target clean on a precreated target missing its
    # CACHEDIR.TAG; never manufacture that marker to bypass the refusal.
    [[ $(realpath -e -- "$target") == "$cache/target" ]]
    [[ $(findmnt -rn -o TARGET -T "$target") == "$cache" ]]
    if [[ -e "$target/$triple/release" ]]; then
        cargo clean --release --target "$triple" --target-dir "$target"
    fi
    if [[ -e "$target/release" ]]; then
        cargo clean --release --target-dir "$target"
    fi
    [[ ! -e "$target/$triple/release" && ! -e "$target/release" ]]
    cargo build --release --locked --offline --target "$triple" -p rable-cli
    cargo build --release --locked --offline --target "$triple" \
        --manifest-path ../tessera/Cargo.toml -p tessera
    cp "$target/$triple/release/rable" "$target/$triple/release/tessera" "$output/"
    sha256sum "$output/rable" "$output/tessera"
}

# Both independent clean compilations, with only the first pair of executables
# retained across the second release-profile clean. No alternate cargo target is created.
set -x
build "$work/A" "$work/first"
build "$work/B" "$work/second"
set +x

# Preserve evidence from both sides even when reproducibility fails.
difference=0
for tool in rable tessera; do
    if ! cmp "$work/first/$tool" "$work/second/$tool"; then
        difference=1
        for side in first second; do
            readelf -h -S -n -d "$work/$side/$tool" > "$work/$side/$tool.elf.txt"
        done
    fi
done

# Package each actually compiled pair and compare complete canonical archives.
# Files come from the specified Git object, not the current working tree.
tool=$work/A/rable/tools/research-package.py
for side in first second; do
    python3 "$tool" create "$work/$side/package.tar" --candidate-sha "$candidate" \
        --rable "$work/$side/rable" --tessera "$work/$side/tessera"
done
if ! python3 "$tool" check "$work/first/package.tar" --candidate-sha "$candidate" \
        --rable "$work/second/rable" --tessera "$work/second/tessera"; then
    difference=1
fi
sha256sum "$work/first/package.tar" "$work/second/package.tar"

# Test both locally created distributions outside the source trees.
# Current candidates exposing build-line-report also run that bounded profile.
# Omit --line-report only for older revisions without the public command.
smoke_failure=0
for side in first second; do
    unpack="$work/$side"
    tar -xf "$unpack/package.tar" -C "$unpack"
    bin="$unpack/rable-linux-x86_64/bin"
    # Read versions from the manifest tied to this candidate's lockfile blobs.
    manifest="$unpack/rable-linux-x86_64/manifest.json"
    rable_version=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["source_versions"]["rable"])' "$manifest")
    tessera_version=$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["source_versions"]["tessera"])' "$manifest")
    if ! python3 "$work/A/rable/tests/integration/research-release-smoke.py" \
        --candidate-sha "$candidate" --rable-version "$rable_version" \
        --tessera-version "$tessera_version" --rable "$bin/rable" \
        --tessera "$bin/tessera" --line-report > "$unpack/smoke.json"; then
        smoke_failure=1
    fi
done
printf 'local_binary_and_package_difference=%s\nsmoke_failure=%s\n' \
    "$difference" "$smoke_failure"
(( difference == 0 && smoke_failure == 0 ))
```

The pair is considered locally reproducible only if both clean compilations
finish, both tools compare byte for byte, the package check passes against
the second compilation, and both unpacked smoke checks pass. Record binary
and archive digests, lockfile and source archive hashes, and the two
`smoke.json` reports including the generated ELF observations.
If artifacts differ, keep both digests and inspect the captured ELF metadata
and differing offsets. Source remapping and constant metadata are controls,
not evidence of determinism by themselves. A successful same-path rerun
or a repackaging of the first binaries does not replace the required second
clean compilation in a different source tree.

This local procedure keeps the evidence directory intentionally; remove
only that exact individually reviewed directory when the logs and results
are no longer needed, using the existing capped-workspace maintenance process.
Do not recursively clean the snapshots or drivers directory as a whole.

For stronger reproducibility evidence, repeat one build on a separate
documented x86-64 Linux host with matching pinned tools and dependencies,
and compare its actual binaries with the reference package. Two clean
local runs alone leave that separate-environment release gate open.

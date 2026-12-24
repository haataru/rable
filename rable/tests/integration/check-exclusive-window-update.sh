#!/usr/bin/env bash
# Checked pure nested exclusive byte windows; no effectful source or runtime.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
source=examples/exclusive-subslices/window_update.rb
spec=tests/spec/exclusive-window-update
[[ "$(uname -s):$(uname -m)" == Linux:x86_64 ]]
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

"$driver" verify "$source" --json > "$tmp/main.json"
python3 - "$tmp/main.json" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as file:
    report = json.load(file)
assert report["admitted"] is True, report
PY
"$driver" validate "$source"
"$driver" build "$source" -o "$tmp/window-update"
readelf -W -h "$tmp/window-update" > "$tmp/header"
readelf -W -l "$tmp/window-update" > "$tmp/segments"
grep -Eq '^  Class:[[:space:]]+ELF64$' "$tmp/header"
grep -Eq '^  Type:[[:space:]]+EXEC' "$tmp/header"
grep -Eq '^  Machine:[[:space:]]+Advanced Micro Devices X86-64$' "$tmp/header"
if grep -q INTERP "$tmp/segments"; then
    echo "unexpected dynamic interpreter" >&2
    exit 1
fi
test -z "$(nm --format=posix --undefined-only "$tmp/window-update")"
nm --format=posix --defined-only "$tmp/window-update" > "$tmp/symbols"
if grep -Eq '^rable_(buffer|file|io)_' "$tmp/symbols"; then
    echo "unexpected effectful runtime in pure window update" >&2
    exit 1
fi
status=0
"$tmp/window-update" > "$tmp/stdout" 2> "$tmp/stderr" || status=$?
[[ "$status" == 42 && ! -s "$tmp/stdout" && ! -s "$tmp/stderr" ]]
python3 "$spec/oracle.py"
python3 -B "$spec/export_trace.py" "$spec/reference.trace" --check
python3 "$spec/variants.py" "$source" "$tmp"

count=0
for file in "$tmp"/negative-*.rb; do
    name="$(basename "$file" .rb)"
    if "$driver" verify "$file" --json > "$tmp/$name.json" 2> "$tmp/$name.log"; then
        echo "accepted negative fixture: $name" >&2
        exit 1
    fi
    python3 - "$tmp/$name.json" "$name" <<'PY'
import json
import sys
with open(sys.argv[1], encoding="utf-8") as file:
    report = json.load(file)
name = sys.argv[2]
assert report["admitted"] is False, report
diagnostics = report.get("diagnostics", [])
findings = report.get("findings", [])
assert all(d["stage"] != "syntax" for d in diagnostics), report
typed = {
    "negative-stored-child", "negative-escaped-child",
    "negative-shared-parent", "negative-shared-child",
    "negative-signed-coordinate", "negative-later-parent-read",
    "negative-same-parent-disjoint", "negative-same-parent-empty",
    "negative-same-parent-forwarded",
}
refuted = {
    "negative-false-old-field",
    "negative-child-write-out-of-range", "negative-cap-is-not-parent",
    "negative-reversed-child", "negative-wrong-descendant-extent",
    "negative-empty-child-write",
}
# These false modular postconditions have direct byte/length witnesses
# in the pure oracle. Countermodel replay may nevertheless fail to
# validate a modular counterexample; that precise Unknown must refuse
# admission just as a concrete refutation does.
modular = {
    "negative-false-frame": ("replace_at", "ensures[4]"),
    "negative-lost-parent-extent": ("empty_window", "ensures[1]"),
}
if name in typed:
    assert report["status"] == "error" and diagnostics, report
elif name in modular:
    function, obligation = modular[name]
    assert report["status"] in ("refuted", "unknown"), report
    assert any(f["function"] == function and
               f["obligation"].startswith(obligation) and
               f["status"] == report["status"] for f in findings), report
else:
    assert name in refuted, name
    assert report["status"] == "refuted" and findings, report
print(f"{name}: {report['status']}")
PY
    if "$driver" build "$file" -o "$tmp/$name"; then
        echo "published negative fixture: $name" >&2
        exit 1
    fi
    [[ ! -e "$tmp/$name" ]]
    count=$((count + 1))
done
[[ "$count" == 17 ]]
echo "PASS pure exclusive window update, native/decoded result42 and 17 rejected near misses."

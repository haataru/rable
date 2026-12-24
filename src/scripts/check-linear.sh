#!/usr/bin/env bash
# Check the curated linear-certification subset, distinct from ordinary verification.
set -euo pipefail
cd "$(dirname "$0")/../../rable"
driver="${1:-target/debug/rable}"
test -x "$driver"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
for source in examples/linear/*.rb; do
    "$driver" certify-linear "$source"
    "$driver" validate "$source"
done
for source in examples/linear/negative/*.rb; do
    if "$driver" certify-linear "$source"; then
        printf 'unexpected certification success: %s\n' "$source" >&2
        exit 1
    fi
done
for query in examples/linear/queries/{contradiction,disjunction}.smt2; do
    "$driver" certify-query "$query" > "$tmp/proof"
    "$driver" check-linear-query "$query" "$tmp/proof"
done
for query in examples/linear/queries/{satisfiable,nonlinear}.smt2; do
    if "$driver" certify-query "$query" > "$tmp/proof"; then
        printf 'unexpected query certification success: %s\n' "$query" >&2
        exit 1
    fi
done

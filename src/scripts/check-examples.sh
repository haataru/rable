#!/usr/bin/env bash
# Run only curated, ordinary Rable examples; no external source is fetched.
set -euo pipefail
cd "$(dirname "$0")/../../rable"
driver="${1:-target/debug/rable}"
test -x "$driver"
for source in examples/*.rb examples/numeric/*.rb examples/casts/*.rb examples/records/*.rb examples/aggregate-results/*.rb examples/enums/*.rb examples/sums/*.rb examples/generics/*.rb examples/generic-functions/*.rb examples/slices/*.rb examples/shared-refs/*.rb examples/exclusive-refs/*.rb examples/shared-slices/*.rb examples/modules/demo/main.rb examples/result-library/main.rb examples/result-library/wide.rb; do
    printf '\n== %s ==\n' "$source"
    "$driver" verify "$source"
    "$driver" validate "$source"
done
for source in examples/negative/*.rb examples/numeric/negative/*.rb examples/casts/negative/*.rb examples/records/negative/*.rb examples/aggregate-results/negative/*.rb examples/enums/negative/*.rb examples/sums/negative/*.rb examples/generics/negative/*.rb examples/generic-functions/negative/*.rb examples/slices/negative/*.rb examples/shared-refs/negative/*.rb examples/exclusive-refs/negative/*.rb examples/shared-slices/negative/*.rb examples/result-library/negative/*.rb examples/result-library/negative/private_import/main.rb; do
    printf '\n== expected rejection: %s ==\n' "$source"
    if "$driver" verify "$source"; then
        printf 'unexpected verification success: %s\n' "$source" >&2
        exit 1
    fi
done

# Multi-file in-place page initialization and bounded exclusive slice effects.
for source in examples/exclusive-slices/page_buffer/main.rb examples/exclusive-slices/*.rb; do
    printf '\n== %s ==\n' "$source"
    "$driver" verify "$source"
    "$driver" validate "$source"
done
for source in examples/exclusive-slices/negative/*.rb; do
    printf '\n== expected rejection: %s ==\n' "$source"
    if "$driver" verify "$source"; then
        printf 'unexpected verification success: %s\n' "$source" >&2
        exit 1
    fi
done

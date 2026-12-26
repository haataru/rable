#!/usr/bin/env bash
# The app is linked once; all tokenization and decisions are ordinary Rable.
set -euo pipefail
export LC_ALL=C
cd "$(dirname "$0")/../.."
driver="$(realpath "${1:-target/debug/rable}")"
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

source=library/temperature_line_hosted_entry.rb
"$driver" verify "$source"
"$driver" build-scalar-object "$source" --entry line_status -o "$tmp/line.o"
cc -std=c11 -O2 -Wall -Wextra -Werror -no-pie -Wl,-z,noexecstack \
    examples/temperature-line-app/host.c "$tmp/line.o" -o "$tmp/temperature-line"
python3 tests/integration/temperature_line_app.py "$tmp/temperature-line"

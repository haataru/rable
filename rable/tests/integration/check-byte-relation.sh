#!/usr/bin/env bash
set -euo pipefail
python3 tests/integration/check-byte-relation.py "${1:-target/debug/rable}"

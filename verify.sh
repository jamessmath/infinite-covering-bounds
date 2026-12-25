#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -f SHA256SUMS ]]; then sha256sum --quiet -c SHA256SUMS; fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
mkdir -p .lake/review
# Only delete this package's build products. Keep all third-party dependencies.
rm -rf -- .lake/build
{
  lean --version
  lake --version
  lake build
} 2>&1 | tee .lake/review/build.log
lake env lean Audit.lean 2>&1 | tee .lake/review/axioms.log
if grep -Ei '(warning|error):' .lake/review/{build,axioms}.log; then exit 1; fi
python3 check_audit.py | tee .lake/review/check.log
if [[ -f SHA256SUMS ]]; then sha256sum --quiet -c SHA256SUMS; fi

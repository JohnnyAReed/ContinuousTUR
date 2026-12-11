#!/usr/bin/env bash
set -euo pipefail

echo "=== 1. Checking core library and Solution for sorry ==="
if grep -rnE "\bsorry\b" ContinuousTUR.lean ContinuousTUR/ ContinuousTURAudit/Solution.lean; then
  echo "FAIL: Found sorry in core library or Solution.lean"
  exit 1
fi

echo "=== 2. Running AxiomAudit on all 26 exported theorems ==="
lake env lean ContinuousTUR/AxiomAudit.lean

echo "=== 3. Negative control: verifying sorry gate catches injected sorry ==="
TMP_TEST=$(mktemp /tmp/neg_ctrl_XXXXXX.lean)
printf "theorem bogus : False := by sorry\n" > "$TMP_TEST"
if ! grep -rnE "\bsorry\b" "$TMP_TEST" >/dev/null; then
  rm -f "$TMP_TEST"
  echo "FAIL: Negative control did not detect injected sorry"
  exit 1
fi
rm -f "$TMP_TEST"
echo "PASS: Negative control and axiom audit succeeded."

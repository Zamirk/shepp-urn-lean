#!/usr/bin/env bash
# Run in a Lean environment with Mathlib on LEAN_PATH, e.g. lake env bash verify.sh
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
out=$(mktemp -d "$PWD/.lake/replay-XXXXXXXX")
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
lean -j2 -o "$out/SheppUrn.olean" SheppUrn.lean | tee "$out/audit.txt"
for name in $(sed -n 's!^#print axioms RedCard\.!!p' Audit.lean); do
  grep -Fqx "'RedCard.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/audit.txt"
done
echo 'The axiom lists match the expected three standard axioms.'
LEAN_NUM_THREADS=1 leanchecker -v SheppUrn
echo 'Kernel replay completed.'

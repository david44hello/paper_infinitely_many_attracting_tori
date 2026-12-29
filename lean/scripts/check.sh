#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."

echo "=== 1. Building AttractingTori and RegistrySolution ==="
lake build AttractingTori RegistrySolution

echo "=== 2. Checking PrintAxioms.lean ==="
lake env lean PrintAxioms.lean

echo "=== 3. Checking for sorry / admit / native_decide / custom axioms in library ==="
if grep -rnE '\b(sorry|admit|native_decide)\b' AttractingTori/ AttractingTori.lean RegistrySolution.lean PrintAxioms.lean; then
  echo "FAIL: found sorry/admit/native_decide in library"
  exit 1
fi
if grep -rnE '^\s*(private |public |protected |noncomputable )?axiom\b' AttractingTori/ AttractingTori.lean RegistrySolution.lean PrintAxioms.lean; then
  echo "FAIL: found custom axiom declaration in library"
  exit 1
fi

echo "ALL CHECKS PASSED"

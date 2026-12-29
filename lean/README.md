<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda 0.4.32. Statements compared with `lake comparator`.**

Theorem 1.1(a), Theorem 1.1(b), Theorem 1.1(c), and Corollary 1.2 are proved from Lean 4 and Mathlib alone, with no `sorry` in the proof library (`AttractingTori/` and `RegistrySolution.lean`) and no custom axioms.

The Lean construction selects one parameter. Two further claims in the paper fall outside these four statements. For almost every parameter, all sufficiently late tori are smooth, carry Diophantine linear flows up to smooth conjugacy, and satisfy absolute normal hyperbolicity at every finite order simultaneously. For every parameter in the interval and each fixed positive order, all sufficiently late tori satisfy absolute normal hyperbolicity at that order.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Every proof in `AttractingTori/` and `RegistrySolution.lean` builds from start to finish with no `sorry` and no custom axioms | passed |
| nanoda 0.4.32 | An independent proof checker verified the compiled environment | passed |
| Comparator | The compared theorems match their stated Lean declarations | passed |

Lean 4 source: https://github.com/david44hello/paper_infinitely_many_attracting_tori/tree/main/lean (checked with `lake comparator` and `nanoda` 0.4.32).

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_infinitely_many_attracting_tori/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Infinitely Many Attracting Tori in One Polynomial Vector Field

Theorem numbers as in version 1 of the paper.

This Lean 4 formalization covers Theorem 1.1(a), Theorem 1.1(b), Theorem 1.1(c), and Corollary 1.2 of *Novaes and Pereira's (2025) Torus Version of Hilbert's 16th Problem Has No Finite Bound: One 3D Polynomial Vector Field Has Infinitely Many Attracting Tori* (version 1) using Lean 4 and Mathlib alone, with no `sorry` in the proof library (`AttractingTori/` and `RegistrySolution.lean`; `RegistryChallenge.lean` holds only the four open challenge declarations compared by `lake comparator`), no custom axioms, and no external cited hypotheses.

## What is proved

Theorem 1.1(a), Theorem 1.1(b), Theorem 1.1(c), and Corollary 1.2 are stated in `AttractingTori/Paper/Statements.lean` using core definitions in `AttractingTori/Defs/Basic.lean`:

| Paper result | Lean declaration | Status and scope |
| --- | --- | --- |
| Theorem 1.1(a) | `AttractingTori.Paper.theorem_1_1_a` | Proved unconditionally. Existence of a polynomial vector field of degree at most `159` on `ℝ³` with an infinite sequence of pairwise disjoint, nested, locally maximal `C^∞` invariant `2`-tori in a compact set, alternately attracting and repelling and converging in Hausdorff distance to an invariant `2`-torus, each smoothly conjugate in actual time to a Diophantine linear flow and absolutely `j`-normally hyperbolic for every `j ≥ 1`. |
| Theorem 1.1(b) | `AttractingTori.Paper.theorem_1_1_b` | Proved unconditionally for all `d ≥ 2`. Existence of a polynomial vector field of degree at most `161 * 2^(d - 2) - 2` on `ℝ^{d+1}` with infinitely many pairwise disjoint, locally maximal `C^∞` attracting invariant `d`-tori in a compact set, each absolutely `j`-normally hyperbolic for every `j ≥ 1`. |
| Theorem 1.1(c) | `AttractingTori.Paper.theorem_1_1_c` | Proved unconditionally. Existence of a nowhere-vanishing polynomial vector field on `ℝ³` and a polynomial vector field on `ℝ⁴` tangent to `S³` and nowhere vanishing on `S³`, each admitting infinitely many pairwise disjoint `C^∞` attracting invariant `2`-tori converging in Hausdorff distance to an invariant `2`-torus (in a compact set for `ℝ³`), each absolutely `j`-normally hyperbolic for every `j ≥ 1` and smoothly conjugate in actual time to a Diophantine linear flow. |
| Corollary 1.2 | `AttractingTori.Paper.corollary_1_2` | Proved unconditionally for all `d ≥ 2`, `j ≥ 1`, and `m ≥ 161 * 2^(d - 2) - 2`: `maxNHIToriCount d j m = ⊤`. |

## Scope notes

- No external theorems or cited results are assumed; every step of the construction (order-6 resonant averaging, small-shear graph transform, `C^∞` regularity upgrade, quantitative circle conjugacy and Diophantine parameter selection, collar suspension, polynomial transfer, higher-dimensional quadratic lift, and Hopf-bundle / stereographic nonsingular transfer) is proved directly in Lean 4.
- `AttractingTori/Paper/Statements.lean` formalizes the exact existential statements of Theorem 1.1(a), Theorem 1.1(b), Theorem 1.1(c), and Corollary 1.2. Unnumbered remarks in the abstract and Section 1 — specifically the full-Lebesgue-measure smooth-tori conclusion for almost every `c` in the interval and the fixed-`j` statement for every `c` in the interval — are not exported as separate top-level theorems in `Statements.lean` (`AttractingTori/Proofs/CircleKAM2.lean` proves eventual simultaneous Diophantine control for almost every `c` and extracts one witness parameter `c` via `exists_good_param_pair`, using supporting estimates from `AttractingTori/Proofs/ParameterTuning.lean`).
- `AttractingTori/Defs/Witness.lean` provides basic consistency and non-vacuity checks for the definitions in `AttractingTori/Defs/Basic.lean` (including the quotient norm formula, well-definedness of `EmbeddedTorus.tangentSpace`, and the concrete Diophantine frequency vector `![1, √2]`).

## Guide

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a module-by-module walkthrough and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for the theorem mapping.

## How to verify

Install Lean 4 via `elan` (matching `lean-toolchain`) and run:

```bash
bash scripts/check.sh
```

The script ends with `ALL CHECKS PASSED`. To compare the four statements with the proofs, run `lake --no-cache comparator` in the same directory.

## License

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).

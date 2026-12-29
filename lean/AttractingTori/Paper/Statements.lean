-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
import AttractingTori.Proofs.MainAssembly
import AttractingTori.Proofs.HigherDimLift
import AttractingTori.Proofs.Corollary12

@[expose] public section

namespace AttractingTori.Paper

open scoped ContDiff
open AttractingTori

/-- **Theorem 1.1(a)** (`thm:main`, Part 1):
There exists a polynomial vector field of degree at most `159` on `ℝ³` admitting an infinite
sequence of pairwise disjoint, nested, locally maximal `C^∞` invariant `2`-tori in a compact
set, alternately attracting and repelling, converging in Hausdorff distance to an invariant
`2`-torus. Every torus in the sequence is smoothly conjugate in actual time to a Diophantine
linear flow and is absolutely `j`-normally hyperbolic for every positive integer `j` (in
forward time on even-indexed tori and reversed time on odd-indexed tori). -/
theorem theorem_1_1_a :
    ∃ (P : PolyVectorField 3), P.degLe 159 ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ 2 3 Set.univ)
        (T_inf : EmbeddedTorus ∞ 2 3 Set.univ)
        (K : Set (Euc 3)),
        IsCompact K ∧
        T_inf.carrier ⊆ K ∧
        (∀ n : ℕ, (T n).carrier ⊆ K) ∧
        IsInvariantSet P.eval Set.univ T_inf.carrier ∧
        IsNestedConvergingToriSeq T T_inf ∧
        (∀ n : ℕ, IsLocallyMaximal P.eval Set.univ (T n).carrier) ∧
        (∀ n : ℕ, SmoothlyConjToDiophantineFlow P.eval (T n)) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j →
          if Even n then IsAbsJNormallyAttracting P.eval (T n) j
          else IsAbsJNormallyAttracting (fun x => -P.eval x) (T n) j) := by
  exact AttractingTori.Proofs.MainAssembly.theorem_1_1_a_proof

/-- **Theorem 1.1(b)** (`thm:main`, Part 2):
For every `d ≥ 2`, there exists a polynomial vector field of degree at most
`161 * 2^(d - 2) - 2` on `ℝ^{d+1}` with infinitely many pairwise disjoint `C^∞` normally
attracting invariant `d`-tori in a compact set, each locally maximal and absolutely
`j`-normally hyperbolic for every positive integer `j`. -/
theorem theorem_1_1_b (d : ℕ) (hd : 2 ≤ d) :
    ∃ (P : PolyVectorField (d + 1)), P.degLe (161 * 2 ^ (d - 2) - 2) ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ d (d + 1) Set.univ)
        (K : Set (Euc (d + 1))),
        IsCompact K ∧
        (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
        (∀ n : ℕ, (T n).carrier ⊆ K) ∧
        (∀ n : ℕ, IsLocallyMaximal P.eval Set.univ (T n).carrier) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting P.eval (T n) j) := by
  have hbase : ∃ (P : PolyVectorField 3), P.degLe 159 ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ 2 3 Set.univ) (K : Set (Euc 3)),
        IsCompact K ∧
        (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
        (∀ n : ℕ, (T n).carrier ⊆ K) ∧
        (∀ n : ℕ, IsLocallyMaximal P.eval Set.univ (T n).carrier) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting P.eval (T n) j) := by
    obtain ⟨P, hdeg, T, _, K, hK, _, hTK, _, hnest, hloc, _, hnhi⟩ :=
      AttractingTori.Proofs.MainAssembly.theorem_1_1_a_proof
    refine ⟨P, hdeg, fun k => T (2 * k), K, hK,
      fun m n hmn => hnest.1 (2 * m) (2 * n) (by omega),
      fun k => hTK (2 * k),
      fun k => hloc (2 * k),
      fun k j hj => ?_⟩
    simpa [even_two_mul] using hnhi (2 * k) j hj
  exact AttractingTori.Proofs.HigherDimLift.theorem_1_1_b_of_base hbase d hd

/-- **Theorem 1.1(c)** (`thm:main`, Part 3):
There exist a nowhere-vanishing polynomial vector field on `ℝ³` and a polynomial vector field
on `ℝ⁴` tangent to the unit sphere `S³` and nowhere vanishing on `S³`, such that each of the
two flows has infinitely many pairwise disjoint `C^∞` normally attracting invariant `2`-tori
accumulating in Hausdorff distance on a regular invariant `2`-torus (in a compact set for
`ℝ³`), each absolutely `j`-normally hyperbolic for every positive integer `j` and smoothly
conjugate in actual time to a Diophantine linear flow. -/
theorem theorem_1_1_c :
    (∃ (P : PolyVectorField 3), NowhereZeroOn P.eval Set.univ ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ 2 3 Set.univ)
        (T_inf : EmbeddedTorus ∞ 2 3 Set.univ)
        (K : Set (Euc 3)),
        IsCompact K ∧
        T_inf.carrier ⊆ K ∧
        (∀ n : ℕ, (T n).carrier ⊆ K) ∧
        IsInvariantSet P.eval Set.univ T_inf.carrier ∧
        (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
        Filter.Tendsto (fun n => Metric.hausdorffDist (T n).carrier T_inf.carrier)
          Filter.atTop (nhds 0) ∧
        (∀ n : ℕ, SmoothlyConjToDiophantineFlow P.eval (T n)) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting P.eval (T n) j)) ∧
    (∃ (Q : PolyVectorField 4), TangentToSphere Q.eval ∧ NowhereZeroOn Q.eval (unitSphere 4) ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ 2 4 (unitSphere 4))
        (T_inf : EmbeddedTorus ∞ 2 4 (unitSphere 4)),
        IsInvariantSet Q.eval (unitSphere 4) T_inf.carrier ∧
        (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
        Filter.Tendsto (fun n => Metric.hausdorffDist (T n).carrier T_inf.carrier)
          Filter.atTop (nhds 0) ∧
        (∀ n : ℕ, SmoothlyConjToDiophantineFlow Q.eval (T n)) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting Q.eval (T n) j)) := by
  exact AttractingTori.Proofs.MainAssembly.theorem_1_1_c_proof

/-- **Corollary 1.2** (`cor:count`):
For all integers `d ≥ 2`, `j ≥ 1`, and `m ≥ 161 * 2^(d - 2) - 2`,
`N^d_j(m) = ∞`. -/
theorem corollary_1_2 (d j m : ℕ) (hd : 2 ≤ d) (hj : 1 ≤ j)
    (hm : 161 * 2 ^ (d - 2) - 2 ≤ m) :
    maxNHIToriCount d j m = ⊤ := by
  obtain ⟨P, hdeg, T, _, _, hdisj, _, _, hnhi⟩ := theorem_1_1_b d hd
  exact AttractingTori.Proofs.maxNHIToriCount_eq_top_of_seq P
    (AttractingTori.Proofs.polyDegLe_mono hdeg hm) T hdisj (fun n => hnhi n j hj)

end AttractingTori.Paper

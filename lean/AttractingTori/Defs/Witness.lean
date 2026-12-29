-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Defs.Witness

open scoped ContDiff RealInnerProductSpace
open AttractingTori

/-!
# Non-vacuity and Consistency Witnesses for `AttractingTori.Defs.Basic`

This file checks three definitions from `AttractingTori/Defs/Basic.lean`.

1. `quotNorm_nonneg` and `quotNorm_add_mem` give nonnegativity and invariance
   under adding a vector in the subspace. For a unit normal `u` orthogonal
   to the subspace, `quotNorm_eq_abs_inner` gives `|⟪v, u⟫|` when the
   tangential projection of `v` lies in the subspace.
2. `tangentSpace_param` proves `T.tangentSpace (T.param θ) = T.tangentAt θ`.
   The tangent space is independent of the choice of preimage of the point.
3. `isDiophantine_one_sqrt_two` gives an explicit frequency vector
   `![1, √2]` satisfying `IsDiophantine`.

-/

lemma quotNorm_nonneg {n : ℕ} (W : Submodule ℝ (Euc n)) (v : Euc n) : 0 ≤ quotNorm W v := by
  unfold quotNorm
  apply Real.sInf_nonneg
  rintro _ ⟨w, _, rfl⟩
  exact norm_nonneg _

lemma quotNorm_le_norm_sub {n : ℕ} {W : Submodule ℝ (Euc n)} {v w : Euc n} (hw : w ∈ W) :
    quotNorm W v ≤ ‖v - w‖ := by
  unfold quotNorm
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨w', _, rfl⟩
    exact norm_nonneg _
  · exact ⟨w, hw, rfl⟩

lemma quotNorm_add_mem {n : ℕ} {W : Submodule ℝ (Euc n)} {v w : Euc n} (hw : w ∈ W) :
    quotNorm W (v + w) = quotNorm W v := by
  unfold quotNorm
  congr 1
  ext r
  constructor
  · rintro ⟨w', hw', rfl⟩
    refine ⟨w' - w, W.sub_mem hw' hw, ?_⟩
    dsimp only
    congr 1
    rw [sub_sub_eq_add_sub, add_comm v w, add_sub_assoc]
  · rintro ⟨w', hw', rfl⟩
    refine ⟨w' + w, W.add_mem hw' hw, ?_⟩
    dsimp only
    congr 1
    rw [add_sub_add_right_eq_sub]

/-- For any subspace `W ⊆ ℝⁿ` and unit vector `u ⊥ W` such that `v - ⟪v, u⟫ u ∈ W`,
the Euclidean quotient norm `quotNorm W v` equals `|⟪v, u⟫|`. This applies both to
hypersurfaces in `ℝ^{d+1}` and to hypersurface tori inside `S³ ⊂ ℝ⁴`. -/
lemma quotNorm_eq_abs_inner {n : ℕ} {W : Submodule ℝ (Euc n)} {u v : Euc n}
    (hu_norm : ‖u‖ = 1) (hu_orth : ∀ w ∈ W, inner ℝ w u = 0)
    (hproj : v - (inner ℝ v u) • u ∈ W) :
    quotNorm W v = |inner ℝ v u| := by
  apply le_antisymm
  · calc quotNorm W v
        ≤ ‖v - (v - (inner ℝ v u) • u)‖ := quotNorm_le_norm_sub hproj
      _ = ‖(inner ℝ v u) • u‖ := by congr 1; abel
      _ = |inner ℝ v u| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = |inner ℝ v u| := by rw [hu_norm, mul_one]
  · unfold quotNorm
    apply le_csInf
    · exact ⟨‖v - 0‖, 0, W.zero_mem, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      have h1 : inner ℝ (v - w) u = inner ℝ v u := by
        rw [inner_sub_left, hu_orth w hw, sub_zero]
      have hcs := abs_real_inner_le_norm (v - w) u
      rw [h1, hu_norm, mul_one] at hcs
      exact hcs

/-- The tangent space `T.tangentAt θ` depends only on the point `T.param θ`, so
`T.tangentSpace (T.param θ) = T.tangentAt θ`. -/
lemma tangentSpace_param {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    (T : EmbeddedTorus r d n M) (θ : Euc d) :
    T.tangentSpace (T.param θ) = T.tangentAt θ := by
  classical
  have hmem : T.param θ ∈ T.carrier := ⟨θ, rfl⟩
  unfold EmbeddedTorus.tangentSpace
  simp only [hmem, ↓reduceDIte]
  set θ₀ := Classical.choose hmem
  have hθ₀ : T.param θ₀ = T.param θ := Classical.choose_spec hmem
  obtain ⟨k, hk⟩ := T.injModZ θ₀ θ hθ₀
  have hdiff : θ₀ = θ + WithLp.toLp 2 (fun i => (k i : ℝ)) := by
    ext i
    have hi := hk i
    simp only [PiLp.add_apply]
    linarith
  have hshift : T.param = fun x => T.param (x + WithLp.toLp 2 (fun i => (k i : ℝ))) := by
    funext x
    exact (T.periodic x k).symm
  have hfderiv : fderiv ℝ T.param θ₀ = fderiv ℝ T.param θ := by
    rw [hdiff]
    have hcomp : fderiv ℝ (fun x => T.param (x + WithLp.toLp 2 (fun i => (k i : ℝ)))) θ =
        fderiv ℝ T.param (θ + WithLp.toLp 2 (fun i => (k i : ℝ))) :=
      fderiv_comp_add_right (WithLp.toLp 2 (fun i => (k i : ℝ)))
    rw [← hshift] at hcomp
    exact hcomp.symm
  unfold EmbeddedTorus.tangentAt
  rw [hfderiv]

/-- Concrete Diophantine frequency vector `![1, √2]`: satisfies `IsDiophantine` with `γ = 1/3, τ = 1`. -/
theorem isDiophantine_one_sqrt_two : IsDiophantine ![1, Real.sqrt 2] := by
  refine ⟨1 / 3, 1, by norm_num, by norm_num, ?_⟩
  intro k hk
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_one, Real.rpow_neg_one]
  set a : ℤ := k 0
  set b : ℤ := k 1
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hk
    ext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have : (Real.sqrt 2) ^ 2 < 2 ^ 2 := by rw [hsqrt2_sq]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_pos : (0 : ℝ) < |(a : ℝ)| + |(b : ℝ)| := by
    rcases hab with ha | hb
    · have : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr ha)
      linarith [abs_nonneg (b : ℝ)]
    · have : (0 : ℝ) < |(b : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hb)
      linarith [abs_nonneg (a : ℝ)]
  -- Integer norm |a² - 2b²| ≥ 1 whenever (a, b) ≠ (0, 0)
  have hint_ne : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
    intro h0
    have hsq : (a : ℝ) ^ 2 = 2 * (b : ℝ) ^ 2 := by exact_mod_cast (sub_eq_zero.mp h0)
    rcases eq_or_ne b 0 with hb0 | hbne
    · rw [hb0] at h0
      have ha0 : a = 0 := by
        have : a ^ 2 = 0 := by linarith
        exact sq_eq_zero_iff.mp this
      rcases hab with h | h
      · exact h ha0
      · exact h hb0
    · have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
      have hb_real : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hbne
      have hratio : ((a : ℝ) / (b : ℝ)) ^ 2 = 2 := by
        rw [div_pow, hsq]; field_simp [hb_real]
      have habs : |(a : ℝ) / (b : ℝ)| = Real.sqrt 2 := by
        rw [← Real.sqrt_sq_eq_abs, hratio]
      rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
      · exact hirr ⟨(a : ℚ) / (b : ℚ), by push_cast; exact hpos⟩
      · exact hirr ⟨-((a : ℚ) / (b : ℚ)), by push_cast; linarith⟩
  have hint_ge : (1 : ℝ) ≤ |(a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2| := by
    have h1 : (1 : ℤ) ≤ |a ^ 2 - 2 * b ^ 2| := Int.one_le_abs hint_ne
    exact_mod_cast h1
  have hprod : |(a : ℝ) ^ 2 - 2 * (b : ℝ) ^ 2| =
      |(a : ℝ) + (b : ℝ) * Real.sqrt 2| * |(a : ℝ) - (b : ℝ) * Real.sqrt 2| := by
    rw [← abs_mul]
    congr 1
    nlinarith [hsqrt2_sq]
  have hconj : |(a : ℝ) - (b : ℝ) * Real.sqrt 2| ≤ 3 * (|(a : ℝ)| + |(b : ℝ)|) := by
    calc |(a : ℝ) - (b : ℝ) * Real.sqrt 2|
        ≤ |(a : ℝ)| + |(b : ℝ) * Real.sqrt 2| := abs_sub _ _
      _ = |(a : ℝ)| + |(b : ℝ)| * Real.sqrt 2 := by
          rw [abs_mul, abs_of_pos hsqrt2_pos]
      _ ≤ 3 * (|(a : ℝ)| + |(b : ℝ)|) := by
          nlinarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
  have h_inv : (1 / 3 : ℝ) * (|(a : ℝ)| + |(b : ℝ)|)⁻¹ = 1 / (3 * (|(a : ℝ)| + |(b : ℝ)|)) := by
    field_simp
  rw [h_inv, div_le_iff₀ (by linarith)]
  calc (1 : ℝ) ≤ |(a : ℝ) + (b : ℝ) * Real.sqrt 2| * |(a : ℝ) - (b : ℝ) * Real.sqrt 2| := by
        rw [← hprod]; exact hint_ge
    _ ≤ |(a : ℝ) + (b : ℝ) * Real.sqrt 2| * (3 * (|(a : ℝ)| + |(b : ℝ)|)) := by
        gcongr

end AttractingTori.Defs.Witness

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.CircleKAM
public import AttractingTori.Proofs.CircleKAM2
public import AttractingTori.Proofs.GraphTransform
public import AttractingTori.Proofs.GraphTransformCinfty
public import AttractingTori.Proofs.GraphTransformUpgrade
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.ParameterTuning

open scoped ContDiff Topology
open Set Metric Filter
open AttractingTori.Proofs.CircleKAM
open AttractingTori.Proofs.CircleKAM2
open AttractingTori.Proofs.GraphTransform
open AttractingTori.Proofs.GraphTransformCinfty
open AttractingTori.Proofs.GraphTransformUpgrade

/-!
# Section 4b / Assembly Helper: Implicit Zeros, Sharp Rotation-Number Lipschitz, and C^∞ KAM Upgrade

Self-contained analytical machinery used in `MainAssembly.lean` for both System 1 and System 2:
1. `implicit_zero_exists_unique` / `implicit_zero_exists_unique_pos`: elementary IVT +
   bi-Lipschitz zero branch `c ↦ s_*(c)` for `F(c, s) = 0`.
2. `continuousOn_transNum_of_unif`: `C^0`-continuity of `c ↦ (T c).transNum`.
3. `transNum_sharp_lip_at_dioph`: sharp `(1 + 2ε)`-Lipschitz estimate for `(T_c').transNum` at a
   `C^1`-linearizable lift `T_c` (used to verify `hα_lip` in `CircleKAM2.exists_good_param_pair` /
   `exists_good_param_ae`).
4. `centered_strip_baseLift`, `centered_strip_C1_conj_of_dioph`, `centered_strip_Cinfty_of_dioph`:
   packages a centered `StripMap (-d₀) d₀` meeting the `centered_fixedGraph_C48_bound` hypotheses
   with `M₀`-Diophantine rotation number into a `C^∞` invariant graph and a `C^∞` circle
   linearization `H, H_inv`.
-/

/-! ### 1. Elementary Implicit Zero Branch -/

/-- Given `F : ℝ → ℝ → ℝ` on `[c₀ - δ₁, c₀ + δ₁] × [s₀ - δ₂, s₀ + δ₂]` that is strictly decreasing
in `s` with slope in `[-b_hi, -b_lo]` and bi-Lipschitz in `c` with constants `[a_lo, a_hi]`,
if `|F c₀ s₀| ≤ b_lo * δ₂ / 4` and `a_hi * δ₁ ≤ b_lo * δ₂ / 4`, then for every
`c ∈ [c₀ - δ₁, c₀ + δ₁]` there is a unique zero `s_* c ∈ [s₀ - δ₂ / 2, s₀ + δ₂ / 2]`,
and `s_*` is bi-Lipschitz with constants `[a_lo / b_hi, a_hi / b_lo]`. -/
theorem implicit_zero_exists_unique {s₀ c₀ δ₁ δ₂ b_lo b_hi a_lo a_hi : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hblo : 0 < b_lo) (hbhi : b_lo ≤ b_hi)
    (halo : 0 < a_lo) (hahi : a_lo ≤ a_hi)
    (F : ℝ → ℝ → ℝ)
    (hF0 : |F c₀ s₀| ≤ b_lo * δ₂ / 4)
    (hδ_small : a_hi * δ₁ ≤ b_lo * δ₂ / 4)
    (hF_cont : ∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁), ContinuousOn (F c) (Icc (s₀ - δ₂) (s₀ + δ₂)))
    (hF_s : ∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁),
      ∀ s₁ ∈ Icc (s₀ - δ₂) (s₀ + δ₂), ∀ s₂ ∈ Icc (s₀ - δ₂) (s₀ + δ₂), s₁ ≤ s₂ →
        b_lo * (s₂ - s₁) ≤ -(F c s₂ - F c s₁) ∧ -(F c s₂ - F c s₁) ≤ b_hi * (s₂ - s₁))
    (hF_c : ∀ s ∈ Icc (s₀ - δ₂) (s₀ + δ₂),
      ∀ c₁ ∈ Icc (c₀ - δ₁) (c₀ + δ₁), ∀ c₂ ∈ Icc (c₀ - δ₁) (c₀ + δ₁),
        a_lo * |c₂ - c₁| ≤ |F c₂ s - F c₁ s| ∧ |F c₂ s - F c₁ s| ≤ a_hi * |c₂ - c₁|) :
    ∃ s_star : ℝ → ℝ,
      (∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁), s_star c ∈ Icc (s₀ - δ₂ / 2) (s₀ + δ₂ / 2)) ∧
      (∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁), F c (s_star c) = 0) ∧
      (∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁), ∀ c' ∈ Icc (c₀ - δ₁) (c₀ + δ₁),
        (a_lo / b_hi) * |c' - c| ≤ |s_star c' - s_star c| ∧
        |s_star c' - s_star c| ≤ (a_hi / b_lo) * |c' - c|) := by
  have hbhi_pos : 0 < b_hi := lt_of_lt_of_le hblo hbhi
  have hc₀_mem : c₀ ∈ Icc (c₀ - δ₁) (c₀ + δ₁) := ⟨by linarith, by linarith⟩
  have hs₀_mem : s₀ ∈ Icc (s₀ - δ₂) (s₀ + δ₂) := ⟨by linarith, by linarith⟩
  have hex : ∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁),
      ∃ s ∈ Icc (s₀ - δ₂ / 2) (s₀ + δ₂ / 2), F c s = 0 := by
    intro c hc
    have hcc₀ : |c - c₀| ≤ δ₁ := abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hFc_s₀ : |F c s₀| ≤ b_lo * δ₂ / 2 := by
      have h1 := (hF_c s₀ hs₀_mem c₀ hc₀_mem c hc).2
      have htri : |F c s₀| ≤ |F c s₀ - F c₀ s₀| + |F c₀ s₀| := by
        simpa [sub_add_cancel] using abs_add_le (F c s₀ - F c₀ s₀) (F c₀ s₀)
      have hahi_nn : 0 ≤ a_hi := by linarith
      have h2 : a_hi * |c - c₀| ≤ a_hi * δ₁ := mul_le_mul_of_nonneg_left hcc₀ hahi_nn
      linarith
    have hleft_mem : s₀ - δ₂ / 2 ∈ Icc (s₀ - δ₂) (s₀ + δ₂) := ⟨by linarith, by linarith⟩
    have hright_mem : s₀ + δ₂ / 2 ∈ Icc (s₀ - δ₂) (s₀ + δ₂) := ⟨by linarith, by linarith⟩
    have hF_left : 0 ≤ F c (s₀ - δ₂ / 2) := by
      have hs := (hF_s c hc (s₀ - δ₂ / 2) hleft_mem s₀ hs₀_mem (by linarith)).1
      have hFc_lo := (abs_le.mp hFc_s₀).1
      linarith
    have hF_right : F c (s₀ + δ₂ / 2) ≤ 0 := by
      have hs := (hF_s c hc s₀ hs₀_mem (s₀ + δ₂ / 2) hright_mem (by linarith)).1
      have hFc_hi := (abs_le.mp hFc_s₀).2
      linarith
    have hsub : Icc (s₀ - δ₂ / 2) (s₀ + δ₂ / 2) ⊆ Icc (s₀ - δ₂) (s₀ + δ₂) :=
      Icc_subset_Icc (by linarith) (by linarith)
    have h0_mem : (0 : ℝ) ∈ Icc (F c (s₀ + δ₂ / 2)) (F c (s₀ - δ₂ / 2)) := ⟨hF_right, hF_left⟩
    exact intermediate_value_Icc' (by linarith) ((hF_cont c hc).mono hsub) h0_mem
  classical
  let s_star : ℝ → ℝ := fun c =>
    if hc : c ∈ Icc (c₀ - δ₁) (c₀ + δ₁) then (hex c hc).choose else s₀
  have hs_mem : ∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁), s_star c ∈ Icc (s₀ - δ₂ / 2) (s₀ + δ₂ / 2) := by
    intro c hc; simp only [s_star, hc, ↓reduceDIte]; exact (hex c hc).choose_spec.1
  have hs_zero : ∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁), F c (s_star c) = 0 := by
    intro c hc; simp only [s_star, hc, ↓reduceDIte]; exact (hex c hc).choose_spec.2
  have hs_abs : ∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁),
      ∀ s₁ ∈ Icc (s₀ - δ₂) (s₀ + δ₂), ∀ s₂ ∈ Icc (s₀ - δ₂) (s₀ + δ₂),
        b_lo * |s₂ - s₁| ≤ |F c s₂ - F c s₁| ∧ |F c s₂ - F c s₁| ≤ b_hi * |s₂ - s₁| := by
    intro c hc s₁ hs₁ s₂ hs₂
    rcases le_total s₁ s₂ with hle | hle
    · have ⟨h1, h2⟩ := hF_s c hc s₁ hs₁ s₂ hs₂ hle
      have hdiff_nn : 0 ≤ s₂ - s₁ := sub_nonneg.mpr hle
      have hF_np : F c s₂ - F c s₁ ≤ 0 := by nlinarith
      rw [abs_of_nonneg hdiff_nn, abs_of_nonpos hF_np]
      exact ⟨h1, h2⟩
    · have ⟨h1, h2⟩ := hF_s c hc s₂ hs₂ s₁ hs₁ hle
      have hdiff_nn : 0 ≤ s₁ - s₂ := sub_nonneg.mpr hle
      have hF_np : F c s₁ - F c s₂ ≤ 0 := by nlinarith
      rw [abs_sub_comm s₂ s₁, abs_sub_comm (F c s₂) (F c s₁),
        abs_of_nonneg hdiff_nn, abs_of_nonpos hF_np]
      exact ⟨h1, h2⟩
  refine ⟨s_star, hs_mem, hs_zero, fun c hc c' hc' => ?_⟩
  have hsub : Icc (s₀ - δ₂ / 2) (s₀ + δ₂ / 2) ⊆ Icc (s₀ - δ₂) (s₀ + δ₂) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have heq : F c' (s_star c') - F c' (s_star c) = -(F c' (s_star c) - F c (s_star c)) := by
    rw [hs_zero c hc, hs_zero c' hc']; ring
  have habs_eq : |F c' (s_star c') - F c' (s_star c)| = |F c' (s_star c) - F c (s_star c)| := by
    rw [heq, abs_neg]
  have hs_bd := hs_abs c' hc' (s_star c) (hsub (hs_mem c hc)) (s_star c') (hsub (hs_mem c' hc'))
  have hc_bd := hF_c (s_star c) (hsub (hs_mem c hc)) c hc c' hc'
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hbhi_pos]
    have h1 : a_lo * |c' - c| ≤ b_hi * |s_star c' - s_star c| := by linarith [hc_bd.1, hs_bd.2, habs_eq]
    linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hblo]
    have h2 : b_lo * |s_star c' - s_star c| ≤ a_hi * |c' - c| := by linarith [hs_bd.1, hc_bd.2, habs_eq]
    linarith

/-- Same as `implicit_zero_exists_unique` when `F` is strictly *increasing* in `s`
with slope in `[b_lo, b_hi]` (applied to `-F`). -/
theorem implicit_zero_exists_unique_pos {s₀ c₀ δ₁ δ₂ b_lo b_hi a_lo a_hi : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hblo : 0 < b_lo) (hbhi : b_lo ≤ b_hi)
    (halo : 0 < a_lo) (hahi : a_lo ≤ a_hi)
    (F : ℝ → ℝ → ℝ)
    (hF0 : |F c₀ s₀| ≤ b_lo * δ₂ / 4)
    (hδ_small : a_hi * δ₁ ≤ b_lo * δ₂ / 4)
    (hF_cont : ∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁), ContinuousOn (F c) (Icc (s₀ - δ₂) (s₀ + δ₂)))
    (hF_s : ∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁),
      ∀ s₁ ∈ Icc (s₀ - δ₂) (s₀ + δ₂), ∀ s₂ ∈ Icc (s₀ - δ₂) (s₀ + δ₂), s₁ ≤ s₂ →
        b_lo * (s₂ - s₁) ≤ F c s₂ - F c s₁ ∧ F c s₂ - F c s₁ ≤ b_hi * (s₂ - s₁))
    (hF_c : ∀ s ∈ Icc (s₀ - δ₂) (s₀ + δ₂),
      ∀ c₁ ∈ Icc (c₀ - δ₁) (c₀ + δ₁), ∀ c₂ ∈ Icc (c₀ - δ₁) (c₀ + δ₁),
        a_lo * |c₂ - c₁| ≤ |F c₂ s - F c₁ s| ∧ |F c₂ s - F c₁ s| ≤ a_hi * |c₂ - c₁|) :
    ∃ s_star : ℝ → ℝ,
      (∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁), s_star c ∈ Icc (s₀ - δ₂ / 2) (s₀ + δ₂ / 2)) ∧
      (∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁), F c (s_star c) = 0) ∧
      (∀ c ∈ Icc (c₀ - δ₁) (c₀ + δ₁), ∀ c' ∈ Icc (c₀ - δ₁) (c₀ + δ₁),
        (a_lo / b_hi) * |c' - c| ≤ |s_star c' - s_star c| ∧
        |s_star c' - s_star c| ≤ (a_hi / b_lo) * |c' - c|) := by
  obtain ⟨s_star, hmem, hzero, hlip⟩ := implicit_zero_exists_unique hδ₁ hδ₂ hblo hbhi halo hahi
    (fun c s => -F c s)
    (by simpa [abs_neg] using hF0) hδ_small
    (fun c hc => (hF_cont c hc).neg)
    (fun c hc s₁ hs₁ s₂ hs₂ hle => by
      have := hF_s c hc s₁ hs₁ s₂ hs₂ hle
      constructor <;> linarith)
    (fun s hs c₁ hc₁ c₂ hc₂ => by
      have := hF_c s hs c₁ hc₁ c₂ hc₂
      have heq : |-F c₂ s - -F c₁ s| = |F c₂ s - F c₁ s| := by
        rw [show -F c₂ s - -F c₁ s = -(F c₂ s - F c₁ s) by ring, abs_neg]
      rw [heq]; exact this)
  exact ⟨s_star, hmem, fun c hc => neg_eq_zero.mp (hzero c hc), hlip⟩

/-! ### 2. Continuity of Translation Number and Sharp Diophantine Lipschitz Estimate -/

/-- A `C^0`-uniformly Lipschitz family of circle lifts has continuous translation number. -/
theorem continuousOn_transNum_of_unif {c₁ c₂ K : ℝ} (hK : 0 ≤ K)
    (T : ℝ → CircleLift)
    (hT_lip : ∀ c ∈ Icc c₁ c₂, ∀ c' ∈ Icc c₁ c₂, ∀ u, |T c' u - T c u| ≤ K * |c' - c|) :
    ContinuousOn (fun c => (T c).transNum) (Icc c₁ c₂) := by
  rw [Metric.continuousOn_iff]
  intro c hc ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (3 / ε)
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    have : (0 : ℝ) < 3 / ε := by positivity
    linarith
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have h3m : 3 / (m : ℝ) < ε := (div_lt_iff₀ hm_real).mpr (by
    have := (div_lt_iff₀ hε).mp hm; linarith)
  have hTc_uc : UniformContinuous (T c) := by
    let g : ℝ → ℝ := fun u => T c u - u
    have hg_cont : Continuous g := (T c).continuous_toFun.sub continuous_id
    have hg_uc : UniformContinuous g := by
      rw [Metric.uniformContinuous_iff]
      intro η hη
      have hcomp := isCompact_Icc (a := (-1 : ℝ)) (b := 2)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
        (hcomp.uniformContinuousOn_of_continuous hg_cont.continuousOn) η hη
      refine ⟨min δ (1 / 2), lt_min hδ_pos (by norm_num), fun x y hxy => ?_⟩
      let k : ℤ := ⌊x⌋
      have hx' : x - (k : ℝ) ∈ Icc (-1 : ℝ) 2 :=
        ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
      have hy' : y - (k : ℝ) ∈ Icc (-1 : ℝ) 2 := by
        rw [Real.dist_eq] at hxy
        have h1 : |x - y| < 1 / 2 := lt_of_lt_of_le hxy (min_le_right _ _)
        have h2 := abs_lt.mp h1
        constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
      have hper_int : ∀ (z : ℝ) (n : ℤ), g (z + n) = g z := fun z n => by
        simp [g, (T c).add_int]
      have hg_x : g (x - k) = g x := by simpa [sub_eq_add_neg] using hper_int x (-k)
      have hg_y : g (y - k) = g y := by simpa [sub_eq_add_neg] using hper_int y (-k)
      rw [← hg_x, ← hg_y]
      refine hδ (x - k) hx' (y - k) hy' ?_
      rw [Real.dist_eq] at hxy ⊢
      have heq : x - (k : ℝ) - (y - (k : ℝ)) = x - y := by ring
      rw [heq]
      exact lt_of_lt_of_le hxy (min_le_left _ _)
    have hsum : (T c : ℝ → ℝ) = fun u => g u + u := funext fun u => by simp [g]
    rw [hsum]
    exact hg_uc.add uniformContinuous_id
  have hiter_cont : ∀ k : ℕ, ∀ η > 0, ∃ δ > 0, ∀ c' ∈ Icc c₁ c₂, |c' - c| < δ →
      |(T c')^[k] 0 - (T c)^[k] 0| < η := by
    intro k
    induction k with
    | zero =>
      intro η hη
      exact ⟨1, zero_lt_one, fun _ _ _ => by simpa using hη⟩
    | succ k ih =>
      intro η hη
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp hTc_uc (η / 2) (by positivity)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := ih δ₁ hδ₁_pos
      let δ : ℝ := min δ₂ ((η / 2) / (K + 1))
      refine ⟨δ, lt_min hδ₂_pos (by positivity), fun c' hc' hcc' => ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hstep1 : |T c' ((T c')^[k] 0) - T c ((T c')^[k] 0)| < η / 2 := by
        have h1 := hT_lip c hc c' hc' ((T c')^[k] 0)
        have h2 : |c' - c| < (η / 2) / (K + 1) := lt_of_lt_of_le hcc' (min_le_right _ _)
        calc |T c' ((T c')^[k] 0) - T c ((T c')^[k] 0)|
            ≤ K * |c' - c| := h1
          _ ≤ (K + 1) * |c' - c| := by nlinarith [abs_nonneg (c' - c)]
          _ < (K + 1) * ((η / 2) / (K + 1)) := mul_lt_mul_of_pos_left h2 (by linarith)
          _ = η / 2 := mul_div_cancel₀ (η / 2) (by linarith)
      have hstep2 : |T c ((T c')^[k] 0) - T c ((T c)^[k] 0)| < η / 2 := by
        have hk := hδ₂ c' hc' (lt_of_lt_of_le hcc' (min_le_left _ _))
        simpa [Real.dist_eq] using hδ₁ (by simpa [Real.dist_eq] using hk)
      have htri : |T c' ((T c')^[k] 0) - T c ((T c)^[k] 0)| ≤
          |T c' ((T c')^[k] 0) - T c ((T c')^[k] 0)| +
          |T c ((T c')^[k] 0) - T c ((T c)^[k] 0)| := by
        simpa [sub_add_sub_cancel] using abs_add_le
          (T c' ((T c')^[k] 0) - T c ((T c')^[k] 0))
          (T c ((T c')^[k] 0) - T c ((T c)^[k] 0))
      linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := hiter_cont m 1 zero_lt_one
  refine ⟨δ, hδ_pos, fun c' hc' hcc' => ?_⟩
  rw [Real.dist_eq] at hcc' ⊢
  have h1 := (T c').abs_iterate_div_sub_transNum_le hm_pos 0
  have h2 := (T c).abs_iterate_div_sub_transNum_le hm_pos 0
  have h3 := hδ c' hc' hcc'
  simp only [sub_zero] at h1 h2
  have hdiv : |(T c')^[m] 0 / (m : ℝ) - (T c)^[m] 0 / (m : ℝ)| < 1 / (m : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hm_real]
    exact div_lt_div_of_pos_right h3 hm_real
  have hsplit : (T c').transNum - (T c).transNum =
      ((T c').transNum - (T c')^[m] 0 / (m : ℝ)) +
      ((T c')^[m] 0 / (m : ℝ) - (T c)^[m] 0 / (m : ℝ)) +
      ((T c)^[m] 0 / (m : ℝ) - (T c).transNum) := by ring
  rw [hsplit]
  have htri1 := abs_add_le
    (((T c').transNum - (T c')^[m] 0 / (m : ℝ)) +
     ((T c')^[m] 0 / (m : ℝ) - (T c)^[m] 0 / (m : ℝ)))
    ((T c)^[m] 0 / (m : ℝ) - (T c).transNum)
  have htri2 := abs_add_le
    ((T c').transNum - (T c')^[m] 0 / (m : ℝ))
    ((T c')^[m] 0 / (m : ℝ) - (T c)^[m] 0 / (m : ℝ))
  rw [abs_sub_comm (T c').transNum] at htri2
  have hsum_m : 1 / (m : ℝ) + 1 / (m : ℝ) + 1 / (m : ℝ) = 3 / (m : ℝ) := by ring
  linarith

/-- **Sharp Rotation-Number Lipschitz Estimate at a Linearizable Circle Lift:**
If `T_c` is `C^1`-conjugate to translation `u ↦ u + α_c` via a degree-1 diffeomorphism `h` with
`|deriv h u - 1| ≤ ε ≤ 1 / 2`, and `|T_c' y - T_c y| ≤ D` for all `y`, then
`|T_c'.transNum - α_c| ≤ (1 + 2 * ε) * D`. -/
theorem transNum_sharp_lip_at_dioph (T_c T_c' : CircleLift)
    {h : ℝ → ℝ} {α_c ε D : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hD0 : 0 ≤ D)
    (hh_cd : ContDiff ℝ 1 h)
    (hh_mono : StrictMono h)
    (hh_per : ∀ u, h (u + 1) = h u + 1)
    (hh_conj : ∀ u, T_c (h u) = h (u + α_c))
    (hh_deriv : ∀ u, |deriv h u - 1| ≤ ε)
    (hdiff : ∀ y, |T_c' y - T_c y| ≤ D) :
    |T_c'.transNum - α_c| ≤ (1 + 2 * ε) * D := by
  have hh_cont : Continuous h := hh_cd.continuous
  have hh_add_int : ∀ (u : ℝ) (k : ℤ), h (u + k) = h u + k := by
    intro u k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : u + ((n + 1 : ℤ) : ℝ) = (u + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [h1, hh_per, ih]; push_cast; ring
    | pred n ih =>
      have h1 : (u + ((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 = u + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      have h2 := hh_per (u + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      rw [h1, ih] at h2
      push_cast at h2 ⊢
      linarith
  have hh_surj : Function.Surjective h := by
    intro y
    let k_lo : ℤ := ⌊y - h 0⌋ - 1
    let k_hi : ℤ := ⌈y - h 0⌉ + 1
    have hlo : h (k_lo : ℝ) ≤ y := by
      have := hh_add_int 0 k_lo
      rw [zero_add] at this; rw [this]
      have : (k_lo : ℝ) ≤ y - h 0 := by
        simp only [k_lo, Int.cast_sub, Int.cast_one]
        linarith [Int.floor_le (y - h 0)]
      linarith
    have hhi : y ≤ h (k_hi : ℝ) := by
      have := hh_add_int 0 k_hi
      rw [zero_add] at this; rw [this]
      have : y - h 0 ≤ (k_hi : ℝ) := by
        simp only [k_hi, Int.cast_add, Int.cast_one]
        linarith [Int.le_ceil (y - h 0)]
      linarith
    have hle : (k_lo : ℝ) ≤ (k_hi : ℝ) := hh_mono.le_iff_le.mp (hlo.trans hhi)
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc hle hh_cont.continuousOn ⟨hlo, hhi⟩
    exact ⟨u, hu⟩
  let h_inv : ℝ → ℝ := Function.invFun h
  have hinv_left : ∀ u, h_inv (h u) = u := Function.leftInverse_invFun hh_mono.injective
  have hinv_right : ∀ y, h (h_inv y) = y := Function.rightInverse_invFun hh_surj
  have hinv_per : ∀ y, h_inv (y + 1) = h_inv y + 1 := fun y => by
    apply hh_mono.injective
    rw [hinv_right, hh_per, hinv_right]
  have hinv_mono : StrictMono h_inv := by
    intro y₁ y₂ hy
    by_contra hle
    have hle' : h_inv y₂ ≤ h_inv y₁ := le_of_not_gt hle
    have := hh_mono.monotone hle'
    rw [hinv_right, hinv_right] at this
    linarith
  have h_lower : ∀ u₁ u₂, (1 - ε) * |u₂ - u₁| ≤ |h u₂ - h u₁| := by
    intro u₁ u₂
    rcases le_total u₁ u₂ with hle | hle
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope h hlt hh_cont.continuousOn
          (fun x _ => (hh_cd.differentiable one_ne_zero x).differentiableWithinAt)
        have hderiv_lo : 1 - ε ≤ deriv h ξ := by linarith [(abs_le.mp (hh_deriv ξ)).1]
        have hpos : 0 < u₂ - u₁ := sub_pos.mpr hlt
        have heq : h u₂ - h u₁ = deriv h ξ * (u₂ - u₁) := by
          rw [hξ, div_mul_cancel₀ _ hpos.ne']
        rw [abs_of_pos hpos, heq, abs_mul, abs_of_pos hpos, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_right hderiv_lo hpos.le
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · simp
      · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope h hlt hh_cont.continuousOn
          (fun x _ => (hh_cd.differentiable one_ne_zero x).differentiableWithinAt)
        have hderiv_lo : 1 - ε ≤ deriv h ξ := by linarith [(abs_le.mp (hh_deriv ξ)).1]
        have hpos : 0 < u₁ - u₂ := sub_pos.mpr hlt
        have heq : h u₁ - h u₂ = deriv h ξ * (u₁ - u₂) := by
          rw [hξ, div_mul_cancel₀ _ hpos.ne']
        rw [abs_sub_comm u₂ u₁, abs_sub_comm (h u₂) (h u₁),
          abs_of_pos hpos, heq, abs_mul, abs_of_pos hpos, abs_of_nonneg (by linarith)]
        exact mul_le_mul_of_nonneg_right hderiv_lo hpos.le
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hinv_lip : ∀ y₁ y₂, |h_inv y₂ - h_inv y₁| ≤ (1 - ε)⁻¹ * |y₂ - y₁| := by
    intro y₁ y₂
    have h1 := h_lower (h_inv y₁) (h_inv y₂)
    rw [hinv_right, hinv_right] at h1
    rw [inv_mul_eq_div, le_div_iff₀ h1mε_pos]
    linarith
  have hinv_cont : Continuous h_inv := by
    rw [Metric.continuous_iff]
    intro y η hη
    refine ⟨η * (1 - ε), by positivity, fun z hz => ?_⟩
    rw [Real.dist_eq] at hz ⊢
    calc |h_inv z - h_inv y| ≤ (1 - ε)⁻¹ * |z - y| := hinv_lip y z
      _ < (1 - ε)⁻¹ * (η * (1 - ε)) := mul_lt_mul_of_pos_left hz (inv_pos.mpr h1mε_pos)
      _ = η := by field_simp [h1mε_pos.ne']
  let S : CircleLift :=
    { toFun := fun u => h_inv (T_c' (h u))
      continuous_toFun := hinv_cont.comp (T_c'.continuous_toFun.comp hh_cont)
      monotone_toFun := hinv_mono.monotone.comp (T_c'.monotone_toFun.comp hh_mono.monotone)
      periodic_toFun := fun u => by simp only [hh_per, T_c'.periodic_toFun, hinv_per] }
  have hS_trans : S.transNum = T_c'.transNum :=
    T_c'.transNum_conj S h h_inv hh_per hh_cont hinv_right (fun _ => rfl)
  have hS_close : ∀ u, |S u - (u + α_c)| ≤ (1 - ε)⁻¹ * D := by
    intro u
    have hTc_u : u + α_c = h_inv (T_c (h u)) := by rw [hh_conj, hinv_left]
    rw [hTc_u]
    exact (hinv_lip (T_c (h u)) (T_c' (h u))).trans
      (mul_le_mul_of_nonneg_left (hdiff (h u)) (inv_nonneg.mpr h1mε_pos.le))
  have hmem := S.transNum_mem_Icc (a := α_c - (1 - ε)⁻¹ * D) (b := α_c + (1 - ε)⁻¹ * D) (fun u => by
    have h := abs_le.mp (hS_close u)
    constructor <;> linarith)
  rw [hS_trans] at hmem
  have hinv_le : (1 - ε)⁻¹ ≤ 1 + 2 * ε := by
    rw [inv_le_iff_one_le_mul₀ h1mε_pos]
    nlinarith
  have habs : |T_c'.transNum - α_c| ≤ (1 - ε)⁻¹ * D :=
    abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  exact habs.trans (mul_le_mul_of_nonneg_right hinv_le hD0)

/-! ### 3. Elementary `C^k` Graph-Composition Bound (for finite `k = 48`) -/

private lemma iterPDeriv_congr_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ ψ : ℝ × ℝ → ℝ}
    (hEq : Set.EqOn φ ψ U) : ∀ p q, Set.EqOn (iterPDeriv p q φ) (iterPDeriv p q ψ) U := by
  intro p
  induction p with
  | zero =>
    intro q
    induction q with
    | zero => exact hEq
    | succ q ihq => exact pderivS_congr_on hU ihq
  | succ p ihp =>
    intro q
    exact pderivU_congr_on hU (ihp q)

private lemma iterPDeriv_pderivU_eq {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) :
    ∀ p q, Set.EqOn (iterPDeriv p q (pderivU φ)) (iterPDeriv (p + 1) q φ) U := by
  intro p
  induction p with
  | zero =>
    intro q
    induction q with
    | zero => intro x _; rfl
    | succ q ihq =>
      intro x hx
      change pderivS (iterPDeriv 0 q (pderivU φ)) x = pderivU (pderivS (iterPDeriv 0 q φ)) x
      have h1 : pderivS (iterPDeriv 0 q (pderivU φ)) x = pderivS (pderivU (iterPDeriv 0 q φ)) x :=
        pderivS_congr_on hU ihq hx
      rw [h1]
      exact (pderivU_pderivS_comm hU (contDiffOn_iterPDeriv hU hφ 0 q) hx).symm
  | succ p ihp =>
    intro q
    exact pderivU_congr_on hU (ihp q)

private lemma iterPDeriv_pderivS_eq {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → ℝ} :
    ∀ p q, Set.EqOn (iterPDeriv p q (pderivS φ)) (iterPDeriv p (q + 1) φ) U := by
  intro p
  induction p with
  | zero =>
    intro q
    induction q with
    | zero => intro x _; rfl
    | succ q ihq => exact pderivS_congr_on hU ihq
  | succ p ihp =>
    intro q
    exact pderivU_congr_on hU (ihp q)

/-- Simple `C^k` derivative bound for `u ↦ φ (u, h u)` where `φ` is `C^∞` on `ℝ × Ioo a' b'`
and `h` is only `ContDiff ℝ k h` (finite `k`, not yet `C^∞`). -/
lemma exists_bound_iteratedDeriv_graph_fin (K : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ k ≤ K,
        ∀ {a' b' : ℝ} (φ : ℝ × ℝ → ℝ), ContDiffOn ℝ ∞ φ (Set.univ ×ˢ Ioo a' b') →
          ∀ (h : ℝ → ℝ), ContDiff ℝ k h → (∀ u, h u ∈ Ioo a' b') →
            ∀ (M D : ℝ), 0 ≤ M → 0 ≤ D →
              (∀ p q, p + q ≤ k → ∀ u, |iterPDeriv p q φ (u, h u)| ≤ M) →
              (∀ l, 1 ≤ l → l ≤ k → ∀ u, |iteratedDeriv l h u| ≤ D) →
              ∀ u, |iteratedDeriv k (fun v => φ (v, h v)) u| ≤ C * M * (1 + D) ^ k := by
  induction K with
  | zero =>
    refine ⟨1, le_rfl, fun k hk {a' b'} φ _ h _ _ M D _ _ hM _ u => ?_⟩
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simpa [iteratedDeriv_zero, iterPDeriv_zero_zero] using hM 0 0 le_rfl u
  | succ K ih =>
    obtain ⟨C, hC1, hC⟩ := ih
    let C' : ℝ := C * (1 + (2 : ℝ) ^ K)
    have hC'1 : 1 ≤ C' := by
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      dsimp only [C']; nlinarith
    have hCC' : C ≤ C' := by
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ K := by positivity
      dsimp only [C']; nlinarith
    refine ⟨C', hC'1, fun k hk {a' b'} φ hφ h hh hh_mem M D hM hD hφ_bd hh_bd u => ?_⟩
    by_cases hkK : k ≤ K
    · exact (hC k hkK φ hφ h hh hh_mem M D hM hD hφ_bd hh_bd u).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' hM) (by positivity))
    · have hk_eq : k = K + 1 := by omega
      subst hk_eq
      have hU_open : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioo a' b') := isOpen_univ.prod isOpen_Ioo
      have hφ1 : ContDiffOn ℝ 1 φ (Set.univ ×ˢ Ioo a' b') := hφ.of_le (by simp)
      have hh1 : ContDiff ℝ 1 h := hh.of_le (by exact_mod_cast Nat.succ_pos K)
      have hh_K : ContDiff ℝ K h := hh.of_le (by exact_mod_cast Nat.le_succ K)
      have hh'_K : ContDiff ℝ K (deriv h) :=
        ((contDiff_succ_iff_deriv (n := (K : ℕ∞))).mp (by simpa using hh)).2.2
      have hderiv_eq : deriv (fun v => φ (v, h v)) =
          fun v => pderivU φ (v, h v) + pderivS φ (v, h v) * deriv h v := by
        ext v
        have hmem : (v, h v) ∈ Set.univ ×ˢ Ioo a' b' := ⟨trivial, hh_mem v⟩
        have hdiff : DifferentiableAt ℝ φ (v, h v) :=
          (hφ1.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds hmem)
        exact (hasDerivAt_comp_graph hdiff (hh1.differentiable one_ne_zero v).hasDerivAt).deriv
      have hpU_cd : ContDiffOn ℝ ∞ (pderivU φ) (Set.univ ×ˢ Ioo a' b') :=
        contDiffOn_pderivU hU_open hφ
      have hpS_cd : ContDiffOn ℝ ∞ (pderivS φ) (Set.univ ×ˢ Ioo a' b') :=
        contDiffOn_pderivS hU_open hφ
      have hcompU_cd : ContDiff ℝ K (fun v => pderivU φ (v, h v)) :=
        contDiffOn_univ.mp ((hpU_cd.of_le (by simp)).comp
          (contDiff_id.prodMk hh_K).contDiffOn fun v _ => ⟨trivial, hh_mem v⟩)
      have hcompS_cd : ContDiff ℝ K (fun v => pderivS φ (v, h v)) :=
        contDiffOn_univ.mp ((hpS_cd.of_le (by simp)).comp
          (contDiff_id.prodMk hh_K).contDiffOn fun v _ => ⟨trivial, hh_mem v⟩)
      have hcompSmul_cd : ContDiff ℝ K (fun v => pderivS φ (v, h v) * deriv h v) :=
        hcompS_cd.mul hh'_K
      rw [iteratedDeriv_succ', hderiv_eq]
      have hadd : iteratedDeriv K (fun v => pderivU φ (v, h v) + pderivS φ (v, h v) * deriv h v) u =
          iteratedDeriv K (fun v => pderivU φ (v, h v)) u +
          iteratedDeriv K (fun v => pderivS φ (v, h v) * deriv h v) u :=
        iteratedDeriv_fun_add hcompU_cd.contDiffAt hcompSmul_cd.contDiffAt
      rw [hadd]
      have hbdU : |iteratedDeriv K (fun v => pderivU φ (v, h v)) u| ≤ C * M * (1 + D) ^ K := by
        refine hC K le_rfl (pderivU φ) hpU_cd h hh_K hh_mem M D hM hD ?_
          (fun l hl1 hlK v => hh_bd l hl1 (by omega) v) u
        intro p q hpq v
        rw [iterPDeriv_pderivU_eq hU_open hφ p q ⟨trivial, hh_mem v⟩]
        exact hφ_bd (p + 1) q (by omega) v
      have hbdS : |iteratedDeriv K (fun v => pderivS φ (v, h v) * deriv h v) u| ≤
          C * M * (2 : ℝ) ^ K * D * (1 + D) ^ K := by
        rw [iteratedDeriv_mul_eq hcompS_cd hh'_K u]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ i ∈ Finset.range (K + 1),
            |(K.choose i : ℝ) * iteratedDeriv i (fun v => pderivS φ (v, h v)) u *
              iteratedDeriv (K - i) (deriv h) u| ≤
            (K.choose i : ℝ) * (C * M * (1 + D) ^ K * D) := by
          intro i hi
          have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hdh : |iteratedDeriv (K - i) (deriv h) u| ≤ D := by
            rw [← iteratedDeriv_succ']
            exact hh_bd (K - i + 1) (by omega) (by omega) u
          have hi_bd : |iteratedDeriv i (fun v => pderivS φ (v, h v)) u| ≤ C * M * (1 + D) ^ K := by
            have h1 := hC i hiK (pderivS φ) hpS_cd h (hh.of_le (by exact_mod_cast (by omega : i ≤ K + 1)))
              hh_mem M D hM hD
              (fun p q hpq v => by
                rw [iterPDeriv_pderivS_eq hU_open p q ⟨trivial, hh_mem v⟩]
                exact hφ_bd p (q + 1) (by omega) v)
              (fun l hl1 hli v => hh_bd l hl1 (by omega) v) u
            have hpow : (1 + D) ^ i ≤ (1 + D) ^ K := pow_le_pow_right₀ (by linarith) hiK
            exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
          have hprod : |iteratedDeriv i (fun v => pderivS φ (v, h v)) u| *
              |iteratedDeriv (K - i) (deriv h) u| ≤ (C * M * (1 + D) ^ K) * D :=
            mul_le_mul hi_bd hdh (abs_nonneg _) (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
        calc ∑ i ∈ Finset.range (K + 1),
              |(K.choose i : ℝ) * iteratedDeriv i (fun v => pderivS φ (v, h v)) u *
                iteratedDeriv (K - i) (deriv h) u|
            ≤ ∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ) * (C * M * (1 + D) ^ K * D) :=
              Finset.sum_le_sum hterm
          _ = (∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ)) * (C * M * (1 + D) ^ K * D) := by
              rw [Finset.sum_mul]
          _ = (2 : ℝ) ^ K * (C * M * (1 + D) ^ K * D) := by
              have hsum : (∑ i ∈ Finset.range (K + 1), (K.choose i : ℝ)) = (2 : ℝ) ^ K := by
                exact_mod_cast Nat.sum_range_choose K
              rw [hsum]
          _ = C * M * (2 : ℝ) ^ K * D * (1 + D) ^ K := by ring
      have htri := abs_add_le
        (iteratedDeriv K (fun v => pderivU φ (v, h v)) u)
        (iteratedDeriv K (fun v => pderivS φ (v, h v) * deriv h v) u)
      have hD_le : D ≤ 1 + D := by linarith
      have h1_le : 1 ≤ 1 + D := by linarith
      have h1 : C * M * (1 + D) ^ K ≤ C * M * (1 + D) ^ (K + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1_le (Nat.le_succ K))
          (mul_nonneg (by linarith) hM)
      have h2 : C * M * (2 : ℝ) ^ K * D * (1 + D) ^ K ≤
          C * (2 : ℝ) ^ K * M * (1 + D) ^ (K + 1) := by
        rw [pow_succ]
        have hnn : 0 ≤ C * M * (2 : ℝ) ^ K * (1 + D) ^ K := by positivity
        nlinarith
      have hsum_eq : C * M * (1 + D) ^ (K + 1) + C * (2 : ℝ) ^ K * M * (1 + D) ^ (K + 1) =
          C' * M * (1 + D) ^ (K + 1) := by dsimp only [C']; ring
      linarith

/-! ### 4. Centered Strip Map → `CircleLift`, `C^1` Conjugacy, and `C^∞` Upgrade -/

/-- Packages the base map `u ↦ M.X u (M.fixedGraph.1 u)` of any `StripMap` as a `CircleLift`. -/
noncomputable def stripBaseLift {a b : ℝ} (M : StripMap a b) : CircleLift where
  toFun := M.baseMap M.fixedGraph
  continuous_toFun := M.baseMap_continuous M.fixedGraph
  monotone_toFun := (M.baseMap_strictMono M.fixedGraph).monotone
  periodic_toFun := M.baseMap_periodic M.fixedGraph

/-- Helper: `iterPDeriv p q (fun x : ℝ × ℝ => U x.2)` equals `0` if `p ≥ 1`, and
`iteratedDeriv q U x.2` if `p = 0`. -/
private lemma iterPDeriv_snd_comp {a' b' : ℝ} {U : ℝ → ℝ} :
    ∀ p q, ∀ x ∈ (Set.univ : Set ℝ) ×ˢ Ioo a' b',
      iterPDeriv p q (fun y : ℝ × ℝ => U y.2) x =
        if p = 0 then iteratedDeriv q U x.2 else 0 := by
  have hU_open : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioo a' b') := isOpen_univ.prod isOpen_Ioo
  intro p
  induction p with
  | zero =>
    intro q
    induction q with
    | zero => intro x _; simp [iterPDeriv_zero_zero, iteratedDeriv_zero]
    | succ q ihq =>
      intro x hx
      simp only [↓reduceIte, iterPDeriv_zero_succ]
      have hEq : Set.EqOn (iterPDeriv 0 q (fun y : ℝ × ℝ => U y.2))
          (fun y : ℝ × ℝ => iteratedDeriv q U y.2) ((Set.univ : Set ℝ) ×ˢ Ioo a' b') :=
        fun y hy => by simpa using ihq y hy
      rw [pderivS_congr_on hU_open hEq hx]
      simp only [pderivS, iteratedDeriv_succ]
  | succ p ihp =>
    intro q x hx
    simp only [Nat.succ_ne_zero, ↓reduceIte, iterPDeriv_succ_left]
    by_cases hp0 : p = 0
    · subst hp0
      have hEq : Set.EqOn (iterPDeriv 0 q (fun y : ℝ × ℝ => U y.2))
          (fun y : ℝ × ℝ => iteratedDeriv q U y.2) ((Set.univ : Set ℝ) ×ˢ Ioo a' b') :=
        fun y hy => by simpa using ihp q y hy
      rw [pderivU_congr_on hU_open hEq hx]
      simp [pderivU]
    · have hEq : Set.EqOn (iterPDeriv p q (fun y : ℝ × ℝ => U y.2))
          (fun _ : ℝ × ℝ => (0 : ℝ)) ((Set.univ : Set ℝ) ×ˢ Ioo a' b') :=
        fun y hy => by simpa [hp0] using ihp q y hy
      rw [pderivU_congr_on hU_open hEq hx]
      simp [pderivU]

/-- **Centered Strip `C^{48}` Base-Lift & `C^1` / `C^∞` Linearization Package:**
Given `0 < d₀`, `0 < b₀`, `0 < C₀`, there exist uniform constants `μ_min > 0`, `M_min ≥ 2`,
`C_lin > 0`, `C_g0 > 0`, `C_48 > 0` such that for any centered `StripMap (-d₀) d₀` `M` with
`M.L = μ^2`, `0 < μ ≤ μ_min`, meeting the `centered_fixedGraph_C48_bound` hypotheses:
1. `ContDiff ℝ 48 M.fixedGraph.1` and `∀ k ≤ 48, ∀ u, |iteratedDeriv k M.fixedGraph.1 u| ≤ C_48 * μ^2`;
2. `|(stripBaseLift M).transNum - U 0| ≤ C_g0 * μ^2`;
3. If `M_min ≤ M₀`, `μ ≤ M₀ ^ (-11 : ℝ)`, and `IsDioph1D M₀ (stripBaseLift M).transNum`, then:
   - `ContDiff ℝ ∞ M.fixedGraph.1`, and
   - there exist `H, H_inv : ℝ → ℝ` with `ContDiff ℝ ∞ H`, `ContDiff ℝ ∞ H_inv`, `StrictMono H`,
     `H_inv (H u) = u`, `H (H_inv y) = y`, `H (u + 1) = H u + 1`, `0 < deriv H u`,
     `|deriv H u - 1| ≤ C_lin * M₀ ^ (-15 : ℝ)`, and
     `M.X (H u) (M.fixedGraph.1 (H u)) = H (u + (stripBaseLift M).transNum)`. -/
private lemma centered_g_c48_bound {d₀ C₀ C_48 C_comp : ℝ} (hd₀ : 0 < d₀) (hC₀ : 0 < C₀)
    (hC48 : 0 < C_48) (hCcomp1 : 1 ≤ C_comp)
    (hCcomp : ∀ (k : ℕ), k ≤ 48 →
      ∀ {a' b' : ℝ} (φ : ℝ × ℝ → ℝ), ContDiffOn ℝ ∞ φ (Set.univ ×ˢ Ioo a' b') →
        ∀ (h : ℝ → ℝ), ContDiff ℝ k h → (∀ u, h u ∈ Ioo a' b') →
          ∀ (M D : ℝ), 0 ≤ M → 0 ≤ D →
            (∀ p q, p + q ≤ k → ∀ u, |iterPDeriv p q φ (u, h u)| ≤ M) →
            (∀ l, 1 ≤ l → l ≤ k → ∀ u, |iteratedDeriv l h u| ≤ D) →
            ∀ u, |iteratedDeriv k (fun v => φ (v, h v)) u| ≤ C_comp * M * (1 + D) ^ k)
    {μ α : ℝ} (hμ : 0 < μ) (hμ_le1 : μ ≤ 1)
    {U : ℝ → ℝ} {e : ℝ → ℝ → ℝ} {h_fix g : ℝ → ℝ}
    (hU_cd : ContDiffOn ℝ ∞ U (Ioo (-2 * d₀) (2 * d₀)))
    (he_cd : ContDiffOn ℝ ∞ (Function.uncurry e) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)))
    (hfix_c48 : ContDiff ℝ 48 h_fix)
    (hfix_mem : ∀ u, h_fix u ∈ Icc (-d₀) d₀)
    (hfix_bd : ∀ k ≤ 48, ∀ u, |iteratedDeriv k h_fix u| ≤ C_48 * μ ^ 2)
    (hU_bd : ∀ k ≤ 49, ∀ w ∈ Icc (-d₀) d₀, |iteratedDeriv k U w| ≤ C₀)
    (he_bd : ∀ p q, p + q ≤ 49 → ∀ u, ∀ w ∈ Icc (-d₀) d₀,
      |iterPDeriv p q (Function.uncurry e) (u, w)| ≤ C₀ * μ ^ 3)
    (hg_eq : ∀ u, g u = U (h_fix u) + e u (h_fix u) - α)
    {k : ℕ} (hk : k ≤ 48) (hk0 : k ≠ 0) (u : ℝ) :
    |iteratedDeriv k g u| ≤ 2 * C_comp * C₀ * (1 + C_48) ^ 48 := by
  have hfix_mem_open : ∀ v, h_fix v ∈ Ioo (-2 * d₀) (2 * d₀) := fun v =>
    ⟨by linarith [(hfix_mem v).1], by linarith [(hfix_mem v).2]⟩
  have hU_prod_cd : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => U y.2) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) :=
    hU_cd.comp contDiffOn_snd fun _ hp => hp.2
  have hk_top : (k : WithTop ℕ∞) ≤ (48 : WithTop ℕ∞) := by
    change ((k : ℕ∞) : WithTop ℕ∞) ≤ ((48 : ℕ∞) : WithTop ℕ∞)
    exact_mod_cast hk
  have hfix_k : ContDiff ℝ k h_fix := hfix_c48.of_le hk_top
  have hpair : ContDiff ℝ k (fun v => (v, h_fix v)) := contDiff_id.prodMk hfix_k
  let f₁ : ℝ → ℝ := fun v => (fun y : ℝ × ℝ => U y.2) (v, h_fix v)
  let f₂ : ℝ → ℝ := fun v => Function.uncurry e (v, h_fix v)
  have h1_cd : ContDiff ℝ k f₁ :=
    contDiffOn_univ.mp ((hU_prod_cd.of_le (by simp)).comp hpair.contDiffOn fun v _ =>
      ⟨trivial, hfix_mem_open v⟩)
  have h2_cd : ContDiff ℝ k f₂ :=
    contDiffOn_univ.mp ((he_cd.of_le (by simp)).comp hpair.contDiffOn fun v _ =>
      ⟨trivial, hfix_mem_open v⟩)
  have hg_fun : g = fun v => (f₁ v + f₂ v) + (-α) := funext fun v => by
    rw [hg_eq v]; dsimp only [f₁, f₂, Function.uncurry]; ring
  have hconst0 : iteratedDeriv k (fun _ : ℝ => -α) u = 0 := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [iteratedDeriv_succ', deriv_const']
    exact iteratedDeriv_const_zero
  have hsub_eq : iteratedDeriv k g u = iteratedDeriv k f₁ u + iteratedDeriv k f₂ u := by
    rw [hg_fun,
      iteratedDeriv_fun_add (f := fun v => f₁ v + f₂ v) (g := fun _ => -α)
        (h1_cd.add h2_cd).contDiffAt contDiffAt_const,
      hconst0, add_zero,
      iteratedDeriv_fun_add (f := f₁) (g := f₂) h1_cd.contDiffAt h2_cd.contDiffAt]
  rw [hsub_eq]
  have hD_bd : ∀ l, 1 ≤ l → l ≤ k → ∀ v, |iteratedDeriv l h_fix v| ≤ C_48 := by
    intro l _ hlk v
    have hμsq1 : μ ^ 2 ≤ 1 := by nlinarith
    exact (hfix_bd l (by omega) v).trans (by nlinarith)
  have hb1 : |iteratedDeriv k f₁ u| ≤ C_comp * C₀ * (1 + C_48) ^ k := by
    refine hCcomp k hk (fun y : ℝ × ℝ => U y.2) hU_prod_cd h_fix hfix_k hfix_mem_open
      C₀ C_48 hC₀.le hC48.le ?_ hD_bd u
    intro p q hpq v
    rw [iterPDeriv_snd_comp p q (v, h_fix v) ⟨trivial, hfix_mem_open v⟩]
    split_ifs
    · exact hU_bd q (by omega) (h_fix v) (hfix_mem v)
    · rw [abs_zero]; exact hC₀.le
  have hb2 : |iteratedDeriv k f₂ u| ≤ C_comp * C₀ * (1 + C_48) ^ k := by
    refine hCcomp k hk (Function.uncurry e) he_cd h_fix hfix_k hfix_mem_open
      C₀ C_48 hC₀.le hC48.le ?_ hD_bd u
    intro p q hpq v
    have h1 := he_bd p q (by omega) v (h_fix v) (hfix_mem v)
    have hμ3 : μ ^ 3 ≤ 1 := pow_le_one₀ hμ.le hμ_le1
    exact h1.trans (by nlinarith)
  have hpow_le : (1 + C_48) ^ k ≤ (1 + C_48) ^ 48 := pow_le_pow_right₀ (by linarith) hk
  have htri := abs_add_le (iteratedDeriv k f₁ u) (iteratedDeriv k f₂ u)
  have hnn : 0 ≤ C_comp * C₀ := by positivity
  nlinarith

theorem centered_strip_Cinfty_of_dioph {d₀ b₀ C₀ : ℝ} (hd₀ : 0 < d₀) (hb₀ : 0 < b₀) (hC₀ : 0 < C₀) :
    ∃ (μ_min M_min C_lin C_g0 C_48 : ℝ),
      0 < μ_min ∧ 2 ≤ M_min ∧ 0 < C_lin ∧ 0 < C_g0 ∧ 0 < C_48 ∧
      ∀ (μ : ℝ), 0 < μ → μ ≤ μ_min →
        ∀ (M : StripMap (-d₀) d₀), M.L = μ ^ 2 →
          ∀ (U V : ℝ → ℝ) (e f : ℝ → ℝ → ℝ),
            (∀ u w, M.X u w = u + U w + e u w) →
            (∀ u w, M.S u w = w + μ * V w + f u w) →
            ContDiffOn ℝ ∞ U (Ioo (-2 * d₀) (2 * d₀)) →
            ContDiffOn ℝ ∞ V (Ioo (-2 * d₀) (2 * d₀)) →
            V 0 = 0 →
            (∀ w ∈ Icc (-d₀) d₀, deriv V w ≤ -b₀) →
            (∀ k ≤ 49, ∀ w ∈ Icc (-d₀) d₀,
              |iteratedDeriv k U w| ≤ C₀ ∧ |iteratedDeriv k V w| ≤ C₀) →
            ContDiffOn ℝ ∞ (Function.uncurry e) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) →
            ContDiffOn ℝ ∞ (Function.uncurry f) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) →
            (∀ p q, p + q ≤ 49 → ∀ u, ∀ w ∈ Icc (-d₀) d₀,
              |iterPDeriv p q (Function.uncurry e) (u, w)| ≤ C₀ * μ ^ 3 ∧
              |iterPDeriv p q (Function.uncurry f) (u, w)| ≤ C₀ * μ ^ 3) →
            (ContDiff ℝ 48 M.fixedGraph.1 ∧
             (∀ k ≤ 48, ∀ u, |iteratedDeriv k M.fixedGraph.1 u| ≤ C_48 * μ ^ 2) ∧
             |(stripBaseLift M).transNum - U 0| ≤ C_g0 * μ ^ 2 ∧
             ∀ {M₀ : ℝ}, M_min ≤ M₀ → μ ≤ M₀ ^ (-11 : ℝ) →
               IsDioph1D M₀ (stripBaseLift M).transNum →
               ContDiff ℝ ∞ M.fixedGraph.1 ∧
               ∃ H H_inv : ℝ → ℝ,
                 ContDiff ℝ ∞ H ∧
                 ContDiff ℝ ∞ H_inv ∧
                 StrictMono H ∧
                 (∀ u, H_inv (H u) = u) ∧
                 (∀ y, H (H_inv y) = y) ∧
                 (∀ u, H (u + 1) = H u + 1) ∧
                 (∀ u, M.X (H u) (M.fixedGraph.1 (H u)) = H (u + (stripBaseLift M).transNum)) ∧
                 (∀ u, 0 < deriv H u) ∧
                 (∀ u, |deriv H u - 1| ≤ C_lin * M₀ ^ (-15 : ℝ))) := by
  obtain ⟨μ₀, hμ₀, C_48, hC48_pos, hC48_all⟩ := centered_fixedGraph_C48_bound hd₀ hb₀ hC₀
  obtain ⟨C_comp, hCcomp1, hCcomp⟩ := exists_bound_iteratedDeriv_graph_fin 48
  obtain ⟨M_kam1, C_lin1, hMkam1, hClin1, hlin1⟩ := circle_linearization_C1
  obtain ⟨M_kam2, C_lin2, hMkam2, hClin2, hlin2⟩ := circle_linearization_Cinfty
  let C_g0 : ℝ := 2 * (C₀ * C_48 + C₀) + 1
  have hCg0_pos : 0 < C_g0 := by positivity
  let C_g48 : ℝ := 2 * C_comp * C₀ * (1 + C_48) ^ 48 + C_g0 + 1
  have hCg48_pos : 0 < C_g48 := by positivity
  -- Choose `μ_min` small enough for `centered_fixedGraph_C48_bound`, `deriv g > -1/2`, and `j = 1` contraction.
  let B_contr : ℝ := 20 * (C₀ + 1) ^ 2 + 1
  let μ_min : ℝ := min (min μ₀ 1)
    (min (b₀ / (4 * B_contr)) (1 / (4 * (C₀ * C_48 + C₀ + 1))))
  have hμ_min_pos : 0 < μ_min := by
    dsimp only [μ_min, B_contr]; positivity
  -- Choose `M_min` large enough so `C_g0 * M_min^{-2} ≤ 1`, `C_g48 ≤ M_min^{12}`, `C_lin1 * M_min^{-15} ≤ 1/2`.
  let M_min : ℝ := max (max M_kam1 M_kam2) (max (max C_g0 C_g48) (max (2 * C_lin1 + 2) 2))
  have hM_min_ge2 : 2 ≤ M_min :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM_min_ge1 : 1 ≤ M_min := by linarith
  refine ⟨μ_min, M_min, C_lin2, C_g0, C_48, hμ_min_pos, hM_min_ge2, hClin2, hCg0_pos, hC48_pos, ?_⟩
  intro μ hμ hμ_le M hML U V e f hX hS hU_cd hV_cd hV0 hV_deriv hUV_bd he_cd hf_cd hef_bd
  have hμ_le0 : μ ≤ μ₀ := hμ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hμ_le1 : μ ≤ 1 := hμ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hμ_contr : μ ≤ b₀ / (4 * B_contr) := hμ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμ_small : μ ≤ 1 / (4 * (C₀ * C_48 + C₀ + 1)) :=
    hμ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hfix_c48, hfix_bd⟩ := hC48_all μ hμ hμ_le0 M hML U V e f hX hS hU_cd hV_cd hV0
    hV_deriv hUV_bd he_cd hf_cd hef_bd
  have hfix_mem : ∀ u, M.fixedGraph.1 u ∈ Icc (-d₀) d₀ := M.fixedGraph.2.2.1
  have hfix_mem_open : ∀ u, M.fixedGraph.1 u ∈ Ioo (-2 * d₀) (2 * d₀) := fun u =>
    ⟨by linarith [(hfix_mem u).1], by linarith [(hfix_mem u).2]⟩
  have hU_lip : ∀ w ∈ Icc (-d₀) d₀, |U w - U 0| ≤ C₀ * |w| := by
    intro w hw
    have h0 : (0 : ℝ) ∈ Icc (-d₀) d₀ := ⟨by linarith, by linarith⟩
    have hconv : Convex ℝ (Icc (-d₀) d₀) := convex_Icc (-d₀) d₀
    have hdiff : ∀ x ∈ Icc (-d₀) d₀, HasDerivAt U (deriv U x) x := fun x hx =>
      ((hU_cd.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioo.mem_nhds ⟨by linarith [hx.1], by linarith [hx.2]⟩) |>.hasDerivAt
    have hbd : ∀ x ∈ Icc (-d₀) d₀, ‖deriv U x‖ ≤ C₀ := fun x hx => by
      simpa [Real.norm_eq_abs, iteratedDeriv_one] using (hUV_bd 1 (by omega) x hx).1
    have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hdiff x hx).hasDerivWithinAt) hbd h0 hw
    simpa [Real.norm_eq_abs, sub_zero] using hmv
  -- Bound `|A_* u - (u + U 0)| ≤ (C₀ * C_48 + C₀) * μ^2`
  have hA_close : ∀ u, |stripBaseLift M u - (u + U 0)| ≤ (C₀ * C_48 + C₀) * μ ^ 2 := by
    intro u
    change |M.X u (M.fixedGraph.1 u) - (u + U 0)| ≤ _
    rw [hX u (M.fixedGraph.1 u)]
    have hsplit : u + U (M.fixedGraph.1 u) + e u (M.fixedGraph.1 u) - (u + U 0) =
        (U (M.fixedGraph.1 u) - U 0) + e u (M.fixedGraph.1 u) := by ring
    rw [hsplit]
    have h1 := hU_lip (M.fixedGraph.1 u) (hfix_mem u)
    have h2 : |M.fixedGraph.1 u| ≤ C_48 * μ ^ 2 := by
      simpa [iteratedDeriv_zero] using hfix_bd 0 (by omega) u
    have h3 : |e u (M.fixedGraph.1 u)| ≤ C₀ * μ ^ 3 := by
      simpa [iterPDeriv_zero_zero] using (hef_bd 0 0 (by omega) u (M.fixedGraph.1 u) (hfix_mem u)).1
    have hμ3 : μ ^ 3 ≤ μ ^ 2 := by nlinarith only [hμ, hμ_le1, sq_nonneg μ]
    have htri := abs_add_le (U (M.fixedGraph.1 u) - U 0) (e u (M.fixedGraph.1 u))
    nlinarith only [h1, h2, h3, hμ3, htri, hC₀]
  have hα_close : |(stripBaseLift M).transNum - U 0| ≤ (C₀ * C_48 + C₀) * μ ^ 2 := by
    have hmem := (stripBaseLift M).transNum_mem_Icc
      (a := U 0 - (C₀ * C_48 + C₀) * μ ^ 2)
      (b := U 0 + (C₀ * C_48 + C₀) * μ ^ 2)
      (fun u => by
        have h := abs_le.mp (hA_close u)
        constructor <;> linarith only [h.1, h.2])
    exact abs_le.mpr ⟨by linarith only [hmem.1], by linarith only [hmem.2]⟩
  have hα_close_Cg0 : |(stripBaseLift M).transNum - U 0| ≤ C_g0 * μ ^ 2 := by
    have hle : C₀ * C_48 + C₀ ≤ C_g0 := by
      have hnn : 0 ≤ C₀ * C_48 + C₀ := by positivity
      dsimp only [C_g0]; linarith only [hnn]
    exact hα_close.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg μ))
  refine ⟨hfix_c48, hfix_bd, hα_close_Cg0, ?_⟩
  intro M₀ hM₀_ge hμ_M₀ hdioph
  have hM₀_pos : 0 < M₀ := by linarith
  have hM₀_ge1 : 1 ≤ M₀ := by linarith
  set α := (stripBaseLift M).transNum
  let g : ℝ → ℝ := fun u => stripBaseLift M u - (u + α)
  have hg_eq : ∀ u, g u = U (M.fixedGraph.1 u) + e u (M.fixedGraph.1 u) - α := fun u => by
    change M.X u (M.fixedGraph.1 u) - (u + α) = _
    rw [hX u (M.fixedGraph.1 u)]; ring
  have hg_per : ∀ u, g (u + 1) = g u := fun u => by
    simp only [g, (stripBaseLift M).periodic_toFun]; ring
  have hU_open_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ Ioo (-2 * d₀) (2 * d₀)) :=
    isOpen_univ.prod isOpen_Ioo
  have hU_prod_cd : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ => U y.2) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) :=
    hU_cd.comp contDiffOn_snd fun _ hp => hp.2
  have hg_c48 : ContDiff ℝ 48 g := by
    have hfun : g = fun u => (fun y : ℝ × ℝ => U y.2) (u, M.fixedGraph.1 u) +
        Function.uncurry e (u, M.fixedGraph.1 u) - α := funext hg_eq
    rw [hfun]
    have hpair : ContDiff ℝ 48 (fun u => (u, M.fixedGraph.1 u)) := contDiff_id.prodMk hfix_c48
    have h1 : ContDiff ℝ 48 (fun u => (fun y : ℝ × ℝ => U y.2) (u, M.fixedGraph.1 u)) :=
      contDiffOn_univ.mp ((hU_prod_cd.of_le (by simp)).comp hpair.contDiffOn fun u _ =>
        ⟨trivial, hfix_mem_open u⟩)
    have h2 : ContDiff ℝ 48 (fun u => Function.uncurry e (u, M.fixedGraph.1 u)) :=
      contDiffOn_univ.mp ((he_cd.of_le (by simp)).comp hpair.contDiffOn fun u _ =>
        ⟨trivial, hfix_mem_open u⟩)
    exact (h1.add h2).sub contDiff_const
  -- `|g u| ≤ C_g0 * μ^2 ≤ M₀^{-20}`
  have hg_c0_μ : ∀ u, |g u| ≤ C_g0 * μ ^ 2 := by
    intro u
    have hsplit : g u = (stripBaseLift M u - (u + U 0)) - (α - U 0) := by dsimp only [g]; ring
    rw [hsplit]
    have htri := abs_sub (stripBaseLift M u - (u + U 0)) (α - U 0)
    have h1 := hA_close u
    have h2 := hα_close
    have hnn : 0 ≤ μ ^ 2 := sq_nonneg μ
    have hdef : C_g0 = 2 * (C₀ * C_48 + C₀) + 1 := rfl
    nlinarith only [htri, h1, h2, hnn, hdef]
  have hg_c0 : ∀ u, |g u| ≤ M₀ ^ (-20 : ℝ) := by
    intro u
    have hμsq : μ ^ 2 ≤ M₀ ^ (-22 : ℝ) := by
      have h1 : μ ^ 2 ≤ (M₀ ^ (-11 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hμ.le hμ_M₀ 2
      have h2 : (M₀ ^ (-11 : ℝ)) ^ 2 = M₀ ^ (-22 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM₀_pos.le]; norm_num
      linarith only [h1, h2]
    have hCg0_le : C_g0 ≤ M₀ ^ (2 : ℝ) := by
      have h1 : C_g0 ≤ M₀ :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hM₀_ge
      have h2 : M₀ ≤ M₀ ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith only [hM₀_ge1]
      linarith only [h1, h2]
    calc |g u| ≤ C_g0 * μ ^ 2 := hg_c0_μ u
      _ ≤ M₀ ^ (2 : ℝ) * M₀ ^ (-22 : ℝ) := mul_le_mul hCg0_le hμsq (sq_nonneg μ) (by positivity)
      _ = M₀ ^ (-20 : ℝ) := by rw [← Real.rpow_add hM₀_pos]; norm_num
  -- `|iteratedDeriv k g u| ≤ C_g48 ≤ M₀^{12}` for `k ≤ 48`
  have hg_c48_bd : ∀ k ≤ 48, ∀ u, |iteratedDeriv k g u| ≤ M₀ ^ (12 : ℝ) := by
    intro k hk u
    have hCg48_le : C_g48 ≤ M₀ ^ (12 : ℝ) := by
      have h1 : C_g48 ≤ M₀ :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hM₀_ge
      have h2 : M₀ ≤ M₀ ^ (12 : ℝ) := by
        rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : M₀ ^ 1 ≤ M₀ ^ 12 := pow_le_pow_right₀ hM₀_ge1 (by omega)
        simpa using this
      linarith only [h1, h2]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [iteratedDeriv_zero]
      have h1 := hg_c0_μ u
      have h2 : C_g0 * μ ^ 2 ≤ C_g48 := by
        have hμsq1 : μ ^ 2 ≤ 1 := by nlinarith only [hμ, hμ_le1]
        have hterm_nn : 0 ≤ 2 * C_comp * C₀ * (1 + C_48) ^ 48 := by positivity
        have hdef : C_g48 = 2 * C_comp * C₀ * (1 + C_48) ^ 48 + C_g0 + 1 := rfl
        nlinarith only [hμsq1, hCg0_pos, hterm_nn, hdef]
      exact (h1.trans h2).trans hCg48_le
    · have h1 := centered_g_c48_bound hd₀ hC₀ hC48_pos hCcomp1 hCcomp hμ hμ_le1
        hU_cd he_cd hfix_c48 hfix_mem hfix_bd
        (fun l hl w hw => (hUV_bd l hl w hw).1)
        (fun p q hpq v w hw => (hef_bd p q hpq v w hw).1)
        hg_eq hk hk0 u
      have htot : 2 * C_comp * C₀ * (1 + C_48) ^ 48 ≤ C_g48 := by
        dsimp only [C_g48]; linarith
      exact (h1.trans htot).trans hCg48_le
  -- Positive derivative `0 < 1 + deriv g u`
  have hT_mono : ∀ u, 0 < 1 + deriv g u := by
    intro u
    have hdiff_e : DifferentiableAt ℝ (Function.uncurry e) (u, M.fixedGraph.1 u) :=
      ((he_cd.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
        (hU_open_prod.mem_nhds ⟨trivial, hfix_mem_open u⟩)
    have hdiff_U : DifferentiableAt ℝ U (M.fixedGraph.1 u) :=
      ((hU_cd.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioo.mem_nhds (hfix_mem_open u))
    have hdiff_h : HasDerivAt M.fixedGraph.1 (deriv M.fixedGraph.1 u) u :=
      ((hfix_c48.of_le (by simp)).differentiable one_ne_zero u).hasDerivAt
    have hdg : HasDerivAt g (deriv U (M.fixedGraph.1 u) * deriv M.fixedGraph.1 u +
        (pderivU (Function.uncurry e) (u, M.fixedGraph.1 u) +
         pderivS (Function.uncurry e) (u, M.fixedGraph.1 u) * deriv M.fixedGraph.1 u)) u := by
      have h1 : HasDerivAt (fun v => U (M.fixedGraph.1 v))
          (deriv U (M.fixedGraph.1 u) * deriv M.fixedGraph.1 u) u :=
        hdiff_U.hasDerivAt.comp u hdiff_h
      have h2 := hasDerivAt_comp_graph hdiff_e hdiff_h
      have h3 := (h1.add h2).sub_const α
      exact h3.congr_of_eventuallyEq (Filter.Eventually.of_forall hg_eq)
    rw [hdg.deriv]
    have hU' : |deriv U (M.fixedGraph.1 u)| ≤ C₀ := by
      simpa [iteratedDeriv_one] using (hUV_bd 1 (by omega) (M.fixedGraph.1 u) (hfix_mem u)).1
    have hh' : |deriv M.fixedGraph.1 u| ≤ C_48 * μ ^ 2 := by
      simpa [iteratedDeriv_one] using hfix_bd 1 (by omega) u
    have heu : |pderivU (Function.uncurry e) (u, M.fixedGraph.1 u)| ≤ C₀ * μ ^ 3 := by
      simpa [iterPDeriv_succ_left, iterPDeriv_zero_zero] using (hef_bd 1 0 (by omega) u (M.fixedGraph.1 u) (hfix_mem u)).1
    have hes : |pderivS (Function.uncurry e) (u, M.fixedGraph.1 u)| ≤ C₀ * μ ^ 3 := by
      simpa [iterPDeriv_zero_succ, iterPDeriv_zero_zero] using (hef_bd 0 1 (by omega) u (M.fixedGraph.1 u) (hfix_mem u)).1
    have hprod1 : |deriv U (M.fixedGraph.1 u) * deriv M.fixedGraph.1 u| ≤ C₀ * (C_48 * μ ^ 2) := by
      rw [abs_mul]; exact mul_le_mul hU' hh' (abs_nonneg _) hC₀.le
    have hprod2 : |pderivS (Function.uncurry e) (u, M.fixedGraph.1 u) * deriv M.fixedGraph.1 u| ≤
        (C₀ * μ ^ 3) * (C_48 * μ ^ 2) := by
      rw [abs_mul]; exact mul_le_mul hes hh' (abs_nonneg _) (by positivity)
    have hμ_bound : C₀ * C_48 * μ ^ 2 + C₀ * μ ^ 3 + C₀ * C_48 * μ ^ 5 ≤ 1 / 2 := by
      have h1 : μ * (C₀ * C_48 + C₀ + 1) ≤ 1 / 4 := by
        have hpos : (0 : ℝ) < 4 * (C₀ * C_48 + C₀ + 1) := by positivity
        have := (le_div_iff₀ hpos).mp hμ_small
        linarith only [this]
      have hμ2 : μ ^ 2 ≤ μ := by nlinarith only [hμ, hμ_le1]
      have hμ3 : μ ^ 3 ≤ μ := by nlinarith only [hμ, hμ_le1, sq_nonneg μ]
      have hμ5 : μ ^ 5 ≤ μ := by
        have : μ ^ 5 ≤ μ ^ 1 := pow_le_pow_of_le_one hμ.le hμ_le1 (by omega)
        simpa using this
      have hnn1 : 0 ≤ C₀ * C_48 := mul_nonneg hC₀.le hC48_pos.le
      nlinarith only [h1, hμ2, hμ3, hμ5, hnn1, hC₀, hμ]
    have h1 := (abs_le.mp hprod1).1
    have h2 := (abs_le.mp heu).1
    have h3 := (abs_le.mp hprod2).1
    linarith only [h1, h2, h3, hμ_bound]
  have hT_trans : ∀ (T : CircleLift), (∀ u, T u = u + α + g u) → T.transNum = α := by
    intro T hT
    have hEq : T = stripBaseLift M := by
      cases T with
      | mk f hc hm hp =>
        unfold stripBaseLift
        congr 1
        funext u
        have hu := hT u
        dsimp only at hu
        simp only [g, stripBaseLift] at hu
        linarith
    rw [hEq]
  -- Step 1: Apply `circle_linearization_C1`!
  have hM₀_kam1 : M_kam1 ≤ M₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM₀_ge
  obtain ⟨H₁, hH₁_cd, hH₁_mono, hH₁_per, hH₁_conj, hH₁_deriv⟩ :=
    hlin1 hM₀_kam1 hdioph hg_per hg_c48 hT_mono hT_trans hg_c0 hg_c48_bd
  have hH₁_pos : ∀ u, 0 < deriv H₁ u := by
    intro u
    have h1 := (abs_le.mp (hH₁_deriv u)).1
    have h2 : C_lin1 * M₀ ^ (-15 : ℝ) ≤ 1 / 2 := by
      have hM_clin : 2 * C_lin1 + 2 ≤ M₀ :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM₀_ge
      have hpow : M₀ ^ (-15 : ℝ) ≤ M₀⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hM₀_ge1 (by norm_num)
      calc C_lin1 * M₀ ^ (-15 : ℝ) ≤ C_lin1 * M₀⁻¹ := mul_le_mul_of_nonneg_left hpow hClin1.le
        _ = C_lin1 / M₀ := by rw [div_eq_mul_inv]
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hM₀_pos zero_lt_two]; linarith
    linarith
  -- Step 2: Apply `fixedGraph_contDiff_nat` (`j = 1`) to get uniform convergence of `deriv (T^[n] h₀)`!
  have hX_cd : ContDiffOn ℝ ∞ (Function.uncurry M.X) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) := by
    have heq : Function.uncurry M.X = fun p => p.1 + U p.2 + Function.uncurry e p := by
      ext ⟨u', w'⟩; exact hX u' w'
    rw [heq]
    exact (contDiffOn_fst.add hU_prod_cd).add he_cd
  have hS_cd : ContDiffOn ℝ ∞ (Function.uncurry M.S) (Set.univ ×ˢ Ioo (-2 * d₀) (2 * d₀)) := by
    have heq : Function.uncurry M.S = fun p => p.2 + μ * V p.2 + Function.uncurry f p := by
      ext ⟨u', w'⟩; exact hS u' w'
    rw [heq]
    exact (contDiffOn_snd.add (contDiffOn_const.mul
      (hV_cd.comp (contDiffOn_snd (s := (Set.univ : Set ℝ) ×ˢ Ioo (-2 * d₀) (2 * d₀)))
        fun _ hp => hp.2))).add hf_cd
  let h₀ : LipGraphSet (-d₀) d₀ M.L :=
    mkLipGraph M.hL (fun _ => 0) (fun _ => rfl)
      (fun _ => ⟨by linarith, by linarith⟩)
      (fun _ _ => by simp; exact mul_nonneg M.hL (abs_nonneg _))
  have hh₀_cd : ContDiff ℝ ∞ h₀.1 := contDiff_const
  have hiter_cd : ∀ n, ContDiff ℝ ∞ (M.graphTransform^[n] h₀).1 := by
    intro n
    induction n with
    | zero => exact hh₀_cd
    | succ n ihn =>
      rw [Function.iterate_succ_apply']
      exact (contDiff_graphTransform (by linarith) (by linarith) M hX_cd hS_cd _ ihn).2.2.2
  have hcontr_j1 : ∀ k, 2 ≤ k → k ≤ 1 + 1 → ∃ q_k < 1, ∀ n u,
      let h := M.graphTransform^[n] h₀
      |(pderivS (Function.uncurry M.S) (u, h.1 u) -
          deriv (M.graphTransform h).1 (M.baseMap h u) *
            pderivS (Function.uncurry M.X) (u, h.1 u)) /
        (deriv (M.baseMap h) u) ^ k| ≤ q_k := by
    intro k hk2 hk_le
    have hk_eq : k = 2 := by omega
    subst hk_eq
    refine ⟨1 - (b₀ / 4) * μ, by nlinarith only [hb₀, hμ], fun n u => ?_⟩
    set h := M.graphTransform^[n] h₀
    have hh_cd : ContDiff ℝ ∞ h.1 := hiter_cd n
    have hTh_cd : ContDiff ℝ ∞ (M.graphTransform h).1 := by
      simpa only [h, ← Function.iterate_succ_apply'] using hiter_cd (n + 1)
    have hh_mem : h.1 u ∈ Icc (-d₀) d₀ := h.2.2.1 u
    have hh_mem_open : h.1 u ∈ Ioo (-2 * d₀) (2 * d₀) :=
      ⟨by linarith [hh_mem.1], by linarith [hh_mem.2]⟩
    -- Compute `pderivS S`, `pderivS X`, `deriv (baseMap h)`
    have hpS_S : pderivS (Function.uncurry M.S) (u, h.1 u) =
        1 + μ * deriv V (h.1 u) + pderivS (Function.uncurry f) (u, h.1 u) := by
      have hdiff_V : DifferentiableAt ℝ V (h.1 u) :=
        ((hV_cd.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioo.mem_nhds hh_mem_open)
      have hdiff_f : DifferentiableAt ℝ (Function.uncurry f) (u, h.1 u) :=
        ((hf_cd.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
          (hU_open_prod.mem_nhds ⟨trivial, hh_mem_open⟩)
      have hline : HasDerivAt (fun t => M.S u t)
          (1 + μ * deriv V (h.1 u) + pderivS (Function.uncurry f) (u, h.1 u)) (h.1 u) := by
        have h1 := (hasDerivAt_id (h.1 u)).add (hdiff_V.hasDerivAt.const_mul μ)
        have h2 := h1.add (hasDerivAt_pderivS hdiff_f)
        exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hS u t)
      exact hline.deriv
    have hpS_X : pderivS (Function.uncurry M.X) (u, h.1 u) =
        deriv U (h.1 u) + pderivS (Function.uncurry e) (u, h.1 u) := by
      have hdiff_U : DifferentiableAt ℝ U (h.1 u) :=
        ((hU_cd.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioo.mem_nhds hh_mem_open)
      have hdiff_e : DifferentiableAt ℝ (Function.uncurry e) (u, h.1 u) :=
        ((he_cd.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
          (hU_open_prod.mem_nhds ⟨trivial, hh_mem_open⟩)
      have hline : HasDerivAt (fun t => M.X u t)
          (deriv U (h.1 u) + pderivS (Function.uncurry e) (u, h.1 u)) (h.1 u) := by
        have h1 := ((hasDerivAt_const (h.1 u) u).add hdiff_U.hasDerivAt).add (hasDerivAt_pderivS hdiff_e)
        simpa [zero_add] using h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => hX u t)
      exact hline.deriv
    have hdA : deriv (M.baseMap h) u =
        1 + pderivU (Function.uncurry e) (u, h.1 u) +
        (deriv U (h.1 u) + pderivS (Function.uncurry e) (u, h.1 u)) * deriv h.1 u := by
      have hdiff_U : DifferentiableAt ℝ U (h.1 u) :=
        ((hU_cd.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
          (isOpen_Ioo.mem_nhds hh_mem_open)
      have hdiff_e : DifferentiableAt ℝ (Function.uncurry e) (u, h.1 u) :=
        ((he_cd.of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
          (hU_open_prod.mem_nhds ⟨trivial, hh_mem_open⟩)
      have hdiff_h : HasDerivAt h.1 (deriv h.1 u) u :=
        (hh_cd.differentiable (by simp) u).hasDerivAt
      have h1 := ((hasDerivAt_id u).add (hdiff_U.hasDerivAt.comp u hdiff_h)).add
        (hasDerivAt_comp_graph hdiff_e hdiff_h)
      have h2 := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by
        change M.X v (h.1 v) = _; exact hX v (h.1 v))
      change deriv (fun v => M.X v (h.1 v)) u = _
      rw [h2.deriv]; ring
    have hV'_le : deriv V (h.1 u) ≤ -b₀ := hV_deriv (h.1 u) hh_mem
    have hV'_abs : |deriv V (h.1 u)| ≤ C₀ := by
      simpa [iteratedDeriv_one] using (hUV_bd 1 (by omega) (h.1 u) hh_mem).2
    have hU'_abs : |deriv U (h.1 u)| ≤ C₀ := by
      simpa [iteratedDeriv_one] using (hUV_bd 1 (by omega) (h.1 u) hh_mem).1
    have hfs : |pderivS (Function.uncurry f) (u, h.1 u)| ≤ C₀ * μ ^ 3 := by
      simpa [iterPDeriv_zero_succ, iterPDeriv_zero_zero] using (hef_bd 0 1 (by omega) u (h.1 u) hh_mem).2
    have heu : |pderivU (Function.uncurry e) (u, h.1 u)| ≤ C₀ * μ ^ 3 := by
      simpa [iterPDeriv_succ_left, iterPDeriv_zero_zero] using (hef_bd 1 0 (by omega) u (h.1 u) hh_mem).1
    have hes : |pderivS (Function.uncurry e) (u, h.1 u)| ≤ C₀ * μ ^ 3 := by
      simpa [iterPDeriv_zero_succ, iterPDeriv_zero_zero] using (hef_bd 0 1 (by omega) u (h.1 u) hh_mem).1
    have hh'_abs : |deriv h.1 u| ≤ μ ^ 2 := by
      rw [← hML]
      exact abs_deriv_le_of_lip (hh_cd.differentiable (by simp)) h.2.2.2 u
    have hTh'_abs : |deriv (M.graphTransform h).1 (M.baseMap h u)| ≤ μ ^ 2 := by
      rw [← hML]
      exact abs_deriv_le_of_lip (hTh_cd.differentiable (by simp)) (M.graphTransform h).2.2.2 _
    -- Key smallness inequalities from `μ ≤ b₀ / (4 * B_contr)` and `μ ≤ 1`:
    have hb₀_le_C₀ : b₀ ≤ C₀ := by
      have h0 : (0 : ℝ) ∈ Icc (-d₀) d₀ := ⟨by linarith, by linarith⟩
      have h1 := hV_deriv 0 h0
      have h2 : |deriv V 0| ≤ C₀ := by simpa [iteratedDeriv_one] using (hUV_bd 1 (by omega) 0 h0).2
      linarith [(abs_le.mp h2).1]
    have hμB : B_contr * μ ≤ b₀ / 4 := by
      have hpos : (0 : ℝ) < 4 * B_contr := by dsimp only [B_contr]; positivity
      have := (le_div_iff₀ hpos).mp hμ_contr
      linarith only [this]
    have hμC0 : (C₀ + 1) * μ ≤ 1 / 4 := by
      have hB_def : B_contr = 20 * (C₀ + 1) ^ 2 + 1 := rfl
      have hB_ge : 4 * (C₀ + 1) * C₀ ≤ B_contr := by nlinarith only [hB_def, hC₀]
      nlinarith only [hμB, hB_ge, hb₀_le_C₀, hC₀, hμ]
    have hnum_le : |pderivS (Function.uncurry M.S) (u, h.1 u) -
        deriv (M.graphTransform h).1 (M.baseMap h u) * pderivS (Function.uncurry M.X) (u, h.1 u)| ≤
        1 - (b₀ / 2) * μ := by
      rw [hpS_S, hpS_X]
      have hS_pos : 0 ≤ 1 + μ * deriv V (h.1 u) := by
        have hlo : -C₀ ≤ deriv V (h.1 u) := (abs_le.mp hV'_abs).1
        nlinarith only [hlo, hμC0, hμ, hC₀]
      have hS_le : 1 + μ * deriv V (h.1 u) ≤ 1 - b₀ * μ := by nlinarith only [hV'_le, hμ]
      have hprod_X : |deriv (M.graphTransform h).1 (M.baseMap h u) *
          (deriv U (h.1 u) + pderivS (Function.uncurry e) (u, h.1 u))| ≤
          μ ^ 2 * (C₀ + C₀ * μ ^ 3) := by
        rw [abs_mul]
        refine mul_le_mul hTh'_abs ?_ (abs_nonneg _) (sq_nonneg μ)
        exact (abs_add_le _ _).trans (add_le_add hU'_abs hes)
      have herr_le : C₀ * μ ^ 3 + μ ^ 2 * (C₀ + C₀ * μ ^ 3) ≤ (b₀ / 2) * μ := by
        have hμ3 : μ ^ 3 ≤ μ ^ 2 := by nlinarith only [hμ, hμ_le1, sq_nonneg μ]
        have hμ5 : μ ^ 5 ≤ μ ^ 2 := pow_le_pow_of_le_one hμ.le hμ_le1 (by omega)
        have hB_def : B_contr = 20 * (C₀ + 1) ^ 2 + 1 := rfl
        have hB : 3 * C₀ ≤ B_contr := by nlinarith only [hB_def, hC₀]
        nlinarith only [hμ3, hμ5, hB, hμB, hC₀, hμ, hμ_le1, sq_nonneg μ]
      have h1 := abs_le.mp hfs
      have h2 := abs_le.mp hprod_X
      rw [abs_le]
      constructor
      · have hbμ14 : b₀ * μ ≤ 1 / 4 := by nlinarith only [hb₀_le_C₀, hμC0, hμ]
        linarith only [hS_pos, herr_le, h1.1, h2.2, hbμ14]
      · linarith only [hS_le, herr_le, h1.2, h2.1]
    have hdA_lo : 1 - (b₀ / 16) * μ ≤ deriv (M.baseMap h) u := by
      rw [hdA]
      have hprod : |(deriv U (h.1 u) + pderivS (Function.uncurry e) (u, h.1 u)) * deriv h.1 u| ≤
          (C₀ + C₀ * μ ^ 3) * μ ^ 2 := by
        rw [abs_mul]
        exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hU'_abs hes)) hh'_abs
          (abs_nonneg _) (by positivity)
      have herr : C₀ * μ ^ 3 + (C₀ + C₀ * μ ^ 3) * μ ^ 2 ≤ (b₀ / 16) * μ := by
        have hμ3 : μ ^ 3 ≤ μ ^ 2 := by nlinarith only [hμ, hμ_le1, sq_nonneg μ]
        have hμ5 : μ ^ 5 ≤ μ ^ 2 := pow_le_pow_of_le_one hμ.le hμ_le1 (by omega)
        have hB_def : B_contr = 20 * (C₀ + 1) ^ 2 + 1 := rfl
        have hB : 16 * (3 * C₀) ≤ 4 * B_contr := by nlinarith only [hB_def, hC₀]
        nlinarith only [hμ3, hμ5, hB, hμB, hC₀, hμ, hμ_le1, sq_nonneg μ]
      have h1 := (abs_le.mp heu).1
      have h2 := (abs_le.mp hprod).1
      linarith only [h1, h2, herr]
    have hbμ_small : b₀ * μ ≤ 1 := by nlinarith only [hb₀_le_C₀, hμC0, hμ]
    have hdA_pos : 0 < deriv (M.baseMap h) u := by linarith only [hdA_lo, hbμ_small]
    have hdA_sq_lo : 1 - (b₀ / 8) * μ ≤ (deriv (M.baseMap h) u) ^ 2 := by
      have h1 : (1 - (b₀ / 16) * μ) ^ 2 ≤ (deriv (M.baseMap h) u) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hbμ_small]) hdA_lo 2
      nlinarith only [h1, sq_nonneg (b₀ * μ)]
    dsimp only
    rw [abs_div, abs_of_pos (pow_pos hdA_pos 2), div_le_iff₀ (pow_pos hdA_pos 2)]
    calc _ ≤ 1 - (b₀ / 2) * μ := hnum_le
      _ ≤ (1 - (b₀ / 4) * μ) * (1 - (b₀ / 8) * μ) := by
          nlinarith only [hb₀, hμ, hbμ_small, sq_nonneg (b₀ * μ)]
      _ ≤ (1 - (b₀ / 4) * μ) * (deriv (M.baseMap h) u) ^ 2 :=
          mul_le_mul_of_nonneg_left hdA_sq_lo (by linarith only [hbμ_small])
  have ⟨hfix_c1, hunif_all⟩ := fixedGraph_contDiff_nat (by linarith) (by linarith) M hX_cd hS_cd
    1 h₀ hh₀_cd hcontr_j1
  have hderiv_unif : TendstoUniformly (fun n => deriv (M.graphTransform^[n] h₀).1)
      (deriv M.fixedGraph.1) atTop := by
    simpa [iteratedDeriv_one] using hunif_all 1 le_rfl
  -- Step 3: Upgrade `M.fixedGraph.1` to `ContDiff ℝ ∞` via `fixedGraph_contDiff_infty_of_C1_conj`!
  have hH₁_conj_X : ∀ u, M.X (H₁ u) (M.fixedGraph.1 (H₁ u)) = H₁ (u + α) := by
    intro u
    have h1 := hH₁_conj u
    have h2 : H₁ u + α + g (H₁ u) = M.X (H₁ u) (M.fixedGraph.1 (H₁ u)) := by
      simp [g, stripBaseLift, StripMap.baseMap]
    linarith
  have hfix_smooth : ContDiff ℝ ∞ M.fixedGraph.1 :=
    fixedGraph_contDiff_infty_of_C1_conj (by linarith) (by linarith) M hX_cd hS_cd
      hfix_c1 h₀ hh₀_cd hderiv_unif hH₁_cd hH₁_per hH₁_pos hH₁_conj_X
  -- Step 4: Now `g` is `ContDiff ℝ ∞ g`, so apply `circle_linearization_Cinfty`!
  have hg_smooth : ContDiff ℝ ∞ g := by
    have hfun : g = fun u => (fun y : ℝ × ℝ => U y.2) (u, M.fixedGraph.1 u) +
        Function.uncurry e (u, M.fixedGraph.1 u) - α := funext hg_eq
    rw [hfun]
    have hpair : ContDiff ℝ ∞ (fun u => (u, M.fixedGraph.1 u)) := contDiff_id.prodMk hfix_smooth
    have h1 : ContDiff ℝ ∞ (fun u => (fun y : ℝ × ℝ => U y.2) (u, M.fixedGraph.1 u)) :=
      contDiffOn_univ.mp (hU_prod_cd.comp hpair.contDiffOn fun u _ => ⟨trivial, hfix_mem_open u⟩)
    have h2 : ContDiff ℝ ∞ (fun u => Function.uncurry e (u, M.fixedGraph.1 u)) :=
      contDiffOn_univ.mp (he_cd.comp hpair.contDiffOn fun u _ => ⟨trivial, hfix_mem_open u⟩)
    exact (h1.add h2).sub contDiff_const
  have hM₀_kam2 : M_kam2 ≤ M₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM₀_ge
  obtain ⟨H, H_inv, hH_cd, hHinv_cd, hH_mono, hH_left, hH_right, hH_per, hH_conj, hH_pos, hH_deriv⟩ :=
    hlin2 hM₀_kam2 hdioph hg_per hg_smooth hT_mono hT_trans hg_c0 hg_c48_bd
  have hH_conj_X : ∀ u, M.X (H u) (M.fixedGraph.1 (H u)) = H (u + α) := by
    intro u
    have h1 := hH_conj u
    have h2 : H u + α + g (H u) = M.X (H u) (M.fixedGraph.1 (H u)) := by
      simp [g, stripBaseLift, StripMap.baseMap]
    linarith
  exact ⟨hfix_smooth, H, H_inv, hH_cd, hHinv_cd, hH_mono, hH_left, hH_right, hH_per,
    hH_conj_X, hH_pos, hH_deriv⟩

end AttractingTori.Proofs.ParameterTuning

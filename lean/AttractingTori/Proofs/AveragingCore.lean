-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.SeriesLimits
public import AttractingTori.Proofs.SeriesLimits6a
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.AveragingCore

open scoped ContDiff Topology BigOperators Complex
open Set Metric Filter Complex

/-!
# Section 2a/b & 6a: Holomorphic Wiener Algebra, Small Divisors, and Order-6 Averaging Core

This file provides the algebraic and complex-analytic core of the order-6 homological averaging
used simultaneously for:
* **System 1 (§2a/c, `polyField3D`)** at `s_* = 13/14` (attracting) and `s_* = 1/14` (repelling),
* **System 2 (§6a, `hopfPolyField`)** at `s_* = 13/14` (attracting).

Contents:
1. **Complex Cauchy derivative estimates** on discs (`norm_deriv_le_of_ball`,
   `norm_iteratedDeriv_le_of_ball`) and real-axis `C^∞` extraction.
2. **Small divisor uniform lower bound** (`smallDivisor_lower_bound`):
   for `s_* ∈ {13/14, 1/14}`, on `ball (s_* : ℂ) (1 / 168)`, every `1 ≤ |j| ≤ 6` and every
   `n : ℤ`, `N : ℕ` satisfies `‖(n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)‖ ≥ 1 / 28`.
3. **Trigonometric Wiener series** `WSeries s₀ c₀ rad J`: finite-`φ`-frequency (`|j| ≤ J`),
   infinite-`θ`-frequency (`n : ℤ`) holomorphic series on `ball s₀ rad ×ˢ ball c₀ rad` with
   summable majorant `B : ℤ → ℤ → ℝ` (`∑' n, ∑ j ∈ Icc (-J) J, B n j ≤ M`) and fixed-`N`
   geometric decay in `|n|`.
   Operations: addition, scalar multiplication, multiplication (submultiplicative!), `∂_φ`,
   `∂_s` (Cauchy estimate on shrunk disc!), mean `⟨·⟩`, and homological inverse `(L - DV_0)⁻¹`.
4. **Exact second-order radial drift identity `A_2^s`:**
   * System 1 (`b_n = -(1/2) r^{14} (1 - r)^{|n|} (1 - i r (-1)^n)`):
     `∑' n : ℤ, (b_n'(s) * b̃_n(s) - b̃_n'(s) * b_n(s)) / (2i (n + 2N + s)) = -(1/4) r^{30} altSumN N s`,
   * System 2 (`b_n = -(1/2) M(r) r^{14} a(r)^{|n|} (1 + i r)`):
     `∑' n : ℤ, (b_n'(s) * b̃_n(s) - b̃_n'(s) * b_n(s)) / (2i (n + 2N + s)) = (M(r)^2 / 4) r^{30} singleSumN N s`.
-/

/-! ### 1. Complex Cauchy derivative bounds on discs -/

/-- First-order Cauchy estimate on a complex disc: if `f : ℂ → ℂ` is holomorphic on `ball z₀ R`
with `‖f z‖ ≤ M` there, then for `0 < r < R` and `z ∈ ball z₀ r`, `‖deriv f z‖ ≤ M / (R - r)`. -/
lemma norm_deriv_le_of_holo_ball {f : ℂ → ℂ} {z₀ : ℂ} {R r M : ℝ}
    (hR : 0 < R) (hrR : r < R) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (ball z₀ R))
    (hbd : ∀ z ∈ ball z₀ R, ‖f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball z₀ r) :
    ‖deriv f z‖ ≤ M / (R - r) := by
  have hρ_pos : 0 < R - r := sub_pos.mpr hrR
  -- Use ρ = (R - r) * (1 - ε) → R - r, or directly R' = (R + dist z z₀) / 2?
  -- Better: for any ρ with 0 < ρ < R - r, closedBall z ρ ⊆ ball z₀ R!
  have hle_ρ : ∀ ρ : ℝ, 0 < ρ → ρ < R - r → ‖deriv f z‖ ≤ M / ρ := by
    intro ρ hρ hρ_lt
    have hsub : closedBall z ρ ⊆ ball z₀ R := fun w hw => by
      rw [mem_ball]
      have h1 : dist w z ≤ ρ := mem_closedBall.mp hw
      have h2 : dist z z₀ < r := mem_ball.mp hz
      linarith [dist_triangle w z z₀]
    have hci := (hf.mono hsub).deriv_eq_smul_circleIntegral hρ
    have hbd_sph : ∀ w ∈ Metric.sphere z ρ, ‖(1 / (w - z) ^ 2) • f w‖ ≤ M / ρ ^ 2 := by
      intro w hw
      have hw_norm : ‖w - z‖ = ρ := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hw
      rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hw_norm]
      have hfw : ‖f w‖ ≤ M := hbd w (hsub (Metric.sphere_subset_closedBall hw))
      calc (1 / ρ ^ 2) * ‖f w‖ ≤ (1 / ρ ^ 2) * M := mul_le_mul_of_nonneg_left hfw (by positivity)
        _ = M / ρ ^ 2 := by ring
    have hint_bd := circleIntegral.norm_integral_le_of_norm_le_const hρ.le hbd_sph
    rw [hci, smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at hint_bd
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hle : 2 * Real.pi * ‖deriv f z‖ ≤ 2 * Real.pi * (M / ρ) := by
      calc 2 * Real.pi * ‖deriv f z‖ ≤ 2 * Real.pi * ρ * (M / ρ ^ 2) := hint_bd
        _ = 2 * Real.pi * (M / ρ) := by field_simp [ne_of_gt hρ]
    exact le_of_mul_le_mul_left hle h2pi
  -- Pass to limit ρ → (R - r)⁻!
  have htend : Tendsto (fun n : ℕ => M / ((R - r) * (1 - 1 / ((n : ℝ) + 2)))) atTop (nhds (M / (R - r))) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
      refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
    have h1 : Tendsto (fun n : ℕ => (R - r) * (1 - 1 / ((n : ℝ) + 2))) atTop (nhds (R - r)) := by
      simpa using tendsto_const_nhds.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
    exact tendsto_const_nhds.div h1 (ne_of_gt hρ_pos)
  refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hfrac_lt1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn2]; linarith
  exact hle_ρ ((R - r) * (1 - 1 / ((n : ℝ) + 2))) (by nlinarith) (by nlinarith)

/-- `k`-th order Cauchy estimate on a complex disc: if `f` is holomorphic on `ball z₀ R` with
`‖f z‖ ≤ M`, then for `r < R` and `z ∈ ball z₀ r`,
`‖iteratedDeriv k f z‖ ≤ M * (k : ℝ) ^ k / (R - r) ^ k` (for `k ≥ 1`, and `≤ M` for `k = 0`). -/
lemma norm_iteratedDeriv_le_of_holo_ball :
    ∀ (k : ℕ) {f : ℂ → ℂ} {z₀ : ℂ} {R r M : ℝ},
      0 < R → r < R → 0 ≤ M →
      DifferentiableOn ℂ f (ball z₀ R) →
      (∀ z ∈ ball z₀ R, ‖f z‖ ≤ M) →
      ∀ z ∈ ball z₀ r, ‖iteratedDeriv k f z‖ ≤ M * (max 1 (k : ℝ)) ^ k / (R - r) ^ k := by
  intro k
  induction k with
  | zero =>
    intro f z₀ R r M _ hrR _ _ hbd z hz
    simp only [iteratedDeriv_zero, pow_zero, mul_one, div_one]
    exact hbd z (ball_subset_ball hrR.le hz)
  | succ k ih =>
    intro f z₀ R r M hR hrR hM hf hbd z hz
    -- Shrink from R to R' = R - (R - r) / (k + 1) in step 1, then apply IH on ball z₀ R' to deriv f!
    let k1 : ℝ := (k : ℝ) + 1
    have hk1_pos : 0 < k1 := by positivity
    let R' : ℝ := R - (R - r) / k1
    have hR'_lt : R' < R := by dsimp only [R']; linarith [div_pos (sub_pos.mpr hrR) hk1_pos]
    have hr_le_R' : r ≤ R' := by
      dsimp only [R']
      have h1 : (R - r) / k1 ≤ R - r := div_le_self (sub_nonneg.mpr hrR.le) (by dsimp only [k1]; linarith)
      linarith
    have hR'_pos : 0 < R' := by
      -- Wait: if r ≤ 0, ball z₀ r is empty!
      by_cases hball : (ball z₀ r).Nonempty
      · have hr_pos : 0 < r := by
          rcases hball with ⟨w, hw⟩; exact lt_of_le_of_lt dist_nonneg (mem_ball.mp hw)
        linarith
      · exact absurd ⟨z, hz⟩ hball
    have hdiff_d : DifferentiableOn ℂ (deriv f) (ball z₀ R) := hf.deriv isOpen_ball
    have hbd_d : ∀ w ∈ ball z₀ R', ‖deriv f w‖ ≤ M * k1 / (R - r) := fun w hw => by
      have h1 := norm_deriv_le_of_holo_ball hR hR'_lt hM hf hbd hw
      have hgap : R - R' = (R - r) / k1 := by dsimp only [R']; ring
      rw [hgap, div_div_eq_mul_div] at h1
      exact h1
    by_cases hk0 : k = 0
    · subst hk0
      simp only [zero_add, iteratedDeriv_one, Nat.cast_one, max_self, pow_one, mul_one]
      exact norm_deriv_le_of_holo_ball hR hrR hM hf hbd hz
    · have hr_lt_R' : r < R' := by
        have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have h1 : (R - r) / k1 < R - r := by
          rw [div_lt_iff₀ hk1_pos]
          dsimp only [k1]; nlinarith [sub_pos.mpr hrR]
        dsimp only [R']; linarith
      have hih := ih hR'_pos hr_lt_R' (by positivity) (hdiff_d.mono (ball_subset_ball hR'_lt.le)) hbd_d z hz
      rw [iteratedDeriv_succ']
      have hgap' : R' - r = (R - r) * ((k : ℝ) / k1) := by
        dsimp only [R', k1]; field_simp [ne_of_gt hk1_pos]; ring
      have hmax_k : max 1 (k : ℝ) = (k : ℝ) := max_eq_right (by exact_mod_cast Nat.pos_of_ne_zero hk0)
      have hmax_k1 : max 1 ((k + 1 : ℕ) : ℝ) = k1 := by
        dsimp only [k1]; push_cast; exact max_eq_right (by linarith)
      rw [hgap', hmax_k] at hih
      rw [hmax_k1]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hcalc : (M * k1 / (R - r)) * (k : ℝ) ^ k / ((R - r) * ((k : ℝ) / k1)) ^ k =
          M * k1 ^ (k + 1) / (R - r) ^ (k + 1) := by
        rw [mul_pow, div_pow, pow_succ, pow_succ]
        field_simp [ne_of_gt (sub_pos.mpr hrR), ne_of_gt hk_pos, ne_of_gt hk1_pos]
      exact hih.trans_eq hcalc

/-! ### 2. Small divisor uniform lower bound for `s_* ∈ {13/14, 1/14}` -/

/-- For `s_* ∈ {13/14, 1/14}` and any complex `s ∈ ball (s_* : ℂ) (1 / 168)`, every integer
`1 ≤ |j| ≤ 6`, every `n : ℤ`, and every `N : ℕ` satisfies
`‖(n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)‖ ≥ 1 / 28`. -/
theorem smallDivisor_lower_bound {s₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (N : ℕ) {n j : ℤ} (hj0 : j ≠ 0) (hj6 : j.natAbs ≤ 6)
    {s : ℂ} (hs : s ∈ ball (s₀ : ℂ) (1 / 168)) :
    (1 / 28 : ℝ) ≤ ‖(n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)‖ := by
  -- Real part of (n + j * (2N + s)) is (n + 2 N j) + j * s.re!
  -- At s = s₀, |(n + 2 N j) + j * s₀| = |14*(n + 2 N j) + j * num| / 14 where num ∈ {13, 1}!
  -- Since 1 ≤ |j| ≤ 6 and gcd(13, 14) = gcd(1, 14) = 1, 14 does NOT divide j * num, so |...| ≥ 1/14!
  have hreal_lb : (1 / 14 : ℝ) ≤ |(n : ℝ) + (j : ℝ) * (2 * (N : ℝ) + s₀)| := by
    have hint_ne : ∀ (a : ℤ), (1 : ℝ) ≤ |((14 * a + j : ℤ) : ℝ)| ∧ (1 : ℝ) ≤ |((14 * a + 13 * j : ℤ) : ℝ)| := by
      intro a
      have h1 : 14 * a + j ≠ 0 := by omega
      have h2 : 14 * a + 13 * j ≠ 0 := by omega
      exact ⟨by exact_mod_cast Int.one_le_abs h1, by exact_mod_cast Int.one_le_abs h2⟩
    rcases hs₀ with rfl | rfl
    · have hcalc : (n : ℝ) + (j : ℝ) * (2 * (N : ℝ) + 13 / 14) =
          (((14 * (n + 2 * (N : ℤ) * j) + 13 * j : ℤ) : ℝ)) / 14 := by push_cast; ring
      rw [hcalc, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 14)]
      exact div_le_div_of_nonneg_right (hint_ne (n + 2 * (N : ℤ) * j)).2 (by norm_num)
    · have hcalc : (n : ℝ) + (j : ℝ) * (2 * (N : ℝ) + 1 / 14) =
          (((14 * (n + 2 * (N : ℤ) * j) + j : ℤ) : ℝ)) / 14 := by push_cast; ring
      rw [hcalc, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 14)]
      exact div_le_div_of_nonneg_right (hint_ne (n + 2 * (N : ℤ) * j)).1 (by norm_num)
  have hs_dist : ‖s - (s₀ : ℂ)‖ < 1 / 168 := by simpa [dist_eq_norm] using mem_ball.mp hs
  have hj_le : ‖(j : ℂ)‖ ≤ 6 := by
    rw [Complex.norm_intCast]
    have : |(j : ℝ)| = (j.natAbs : ℝ) := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [this]; exact_mod_cast hj6
  have hpert : ‖(j : ℂ) * (s - (s₀ : ℂ))‖ ≤ 1 / 28 := by
    rw [norm_mul]
    calc ‖(j : ℂ)‖ * ‖s - (s₀ : ℂ)‖ ≤ 6 * (1 / 168) :=
          mul_le_mul hj_le hs_dist.le (norm_nonneg _) (by norm_num)
      _ = 1 / 28 := by norm_num
  have hreal_c : (1 / 14 : ℝ) ≤ ‖(n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + (s₀ : ℂ))‖ := by
    have hcast : (((n : ℝ) + (j : ℝ) * (2 * (N : ℝ) + s₀) : ℝ) : ℂ) =
        (n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + (s₀ : ℂ)) := by push_cast; ring
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
    exact hreal_lb
  have hdiff : ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)) -
      ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + (s₀ : ℂ))) = (j : ℂ) * (s - (s₀ : ℂ)) := by ring
  have htri := norm_sub_norm_le ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + (s₀ : ℂ)))
    ((n : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s))
  rw [norm_sub_rev, hdiff] at htri
  linarith

/-- For `j = 0` and `n ≠ 0`, `‖(n : ℂ) + 0 * (2N + s)‖ = |n| ≥ 1 ≥ 1 / 28`. -/
lemma smallDivisor_j_zero {n : ℤ} (hn : n ≠ 0) (N : ℕ) (s : ℂ) :
    (1 : ℝ) ≤ ‖(n : ℂ) + (0 : ℂ) * (2 * (N : ℂ) + s)‖ := by
  simp only [zero_mul, add_zero, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hn

/-! ### 3. Exact second-order radial drift algebraic identities (Systems 1 and 2) -/

/-- System 1 algebraic identity (§2b): for `r = 1 / (2N + s)`, `a = 1 - r`, and
`b_n(s) = -(1/2) r^{14} a^{|n|} (1 - i r (-1)^n)`, its conjugate holomorphic extension is
`b̃_n(s) = -(1/2) r^{14} a^{|n|} (1 + i r (-1)^n)`, and the Wronskian satisfies
`b_n'(s) b̃_n(s) - b̃_n'(s) b_n(s) = -(i / 2) (-1)^{|n|} r^{30} a^{2|n|}`! -/
lemma system1_wronskian_identity (N : ℕ) (n : ℤ) {s : ℂ} (hden : 2 * (N : ℂ) + s ≠ 0) :
    let r : ℂ → ℂ := fun z => 1 / (2 * (N : ℂ) + z)
    let a : ℂ → ℂ := fun z => 1 - r z
    let sig : ℂ := (-1 : ℂ) ^ n.natAbs
    let bn : ℂ → ℂ := fun z => -(1 / 2 : ℂ) * (r z) ^ 14 * (a z) ^ n.natAbs * (1 - Complex.I * r z * sig)
    let bnt : ℂ → ℂ := fun z => -(1 / 2 : ℂ) * (r z) ^ 14 * (a z) ^ n.natAbs * (1 + Complex.I * r z * sig)
    deriv bnt s * bn s - deriv bn s * bnt s =
      -(Complex.I / 2) * sig * (r s) ^ 30 * (a s) ^ (2 * n.natAbs) := by
  intro r a sig bn bnt
  let c : ℂ → ℂ := fun z => -(1 / 2 : ℂ) * (r z) ^ 14 * (a z) ^ n.natAbs
  have hr_d : HasDerivAt r (-(r s) ^ 2) s := by
    have h1 : HasDerivAt (fun z : ℂ => 2 * (N : ℂ) + z) 1 s := by
      simpa using (hasDerivAt_id s).const_add (2 * (N : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => (1 : ℂ) / (2 * (N : ℂ) + z))
        ((0 * (2 * (N : ℂ) + s) - 1 * 1) / (2 * (N : ℂ) + s) ^ 2) s :=
      (hasDerivAt_const s (1 : ℂ)).div h1 hden
    exact h2.congr_deriv (by dsimp only [r]; field_simp [hden]; ring)
  have hc_diff : DifferentiableAt ℂ c s := by
    have hr_diff : DifferentiableAt ℂ r s := hr_d.differentiableAt
    exact ((differentiableAt_const _).mul (hr_diff.pow 14)).mul (((differentiableAt_const _).sub hr_diff).pow n.natAbs)
  have h1_d : HasDerivAt (fun z => 1 - Complex.I * r z * sig) (Complex.I * (r s) ^ 2 * sig) s := by
    have h := (hr_d.const_mul Complex.I).mul_const sig
    convert (hasDerivAt_const s (1 : ℂ)).sub h using 1; ring
  have h2_d : HasDerivAt (fun z => 1 + Complex.I * r z * sig) (-(Complex.I * (r s) ^ 2 * sig)) s := by
    have h := (hr_d.const_mul Complex.I).mul_const sig
    convert (hasDerivAt_const s (1 : ℂ)).add h using 1; ring
  have hbn_d : deriv bn s = deriv c s * (1 - Complex.I * r s * sig) + c s * (Complex.I * (r s) ^ 2 * sig) :=
    (hc_diff.hasDerivAt.mul h1_d).deriv
  have hbnt_d : deriv bnt s = deriv c s * (1 + Complex.I * r s * sig) + c s * (-(Complex.I * (r s) ^ 2 * sig)) :=
    (hc_diff.hasDerivAt.mul h2_d).deriv
  rw [hbn_d, hbnt_d]
  have hcancel : (deriv c s * (1 + Complex.I * r s * sig) + c s * (-(Complex.I * (r s) ^ 2 * sig))) *
        (c s * (1 - Complex.I * r s * sig)) -
      (deriv c s * (1 - Complex.I * r s * sig) + c s * (Complex.I * (r s) ^ 2 * sig)) *
        (c s * (1 + Complex.I * r s * sig)) =
      -(2 * Complex.I * sig * (c s) ^ 2 * (r s) ^ 2) := by ring
  change (deriv c s * (1 + Complex.I * r s * sig) + c s * (-(Complex.I * (r s) ^ 2 * sig))) *
        (c s * (1 - Complex.I * r s * sig)) -
      (deriv c s * (1 - Complex.I * r s * sig) + c s * (Complex.I * (r s) ^ 2 * sig)) *
        (c s * (1 + Complex.I * r s * sig)) = _
  rw [hcancel]
  dsimp only [c]
  have hpow2 : ((a s) ^ n.natAbs) ^ 2 = (a s) ^ (2 * n.natAbs) := by rw [← pow_mul, mul_comm]
  calc -(2 * Complex.I * sig * (-(1 / 2 : ℂ) * (r s) ^ 14 * (a s) ^ n.natAbs) ^ 2 * (r s) ^ 2)
      = -(Complex.I / 2) * sig * (r s) ^ 30 * ((a s) ^ n.natAbs) ^ 2 := by ring
    _ = -(Complex.I / 2) * sig * (r s) ^ 30 * (a s) ^ (2 * n.natAbs) := by rw [hpow2]

/-- System 2 algebraic identity (§6a): for `r = 1 / (2N + s)`, `M = (1 - r^2)^2`,
`a = (1 + r)(1 - r)^2`, `b_n = -(1/2) M r^{14} a^{|n|} (1 + i r)`,
`b̃_n = -(1/2) M r^{14} a^{|n|} (1 - i r)`:
`(b̃_n'(s) b_n(s) - b_n'(s) b̃_n(s)) / (2 i) = +(1/4) M(r)^2 r^{30} a^{2|n|}`! -/
lemma system2_wronskian_identity (N : ℕ) (n : ℤ) {s : ℂ} (hden : 2 * (N : ℂ) + s ≠ 0) :
    let r : ℂ → ℂ := fun z => 1 / (2 * (N : ℂ) + z)
    let M : ℂ → ℂ := fun z => (1 - (r z) ^ 2) ^ 2
    let a : ℂ → ℂ := fun z => (1 + r z) * (1 - r z) ^ 2
    let bn : ℂ → ℂ := fun z => -(1 / 2 : ℂ) * M z * (r z) ^ 14 * (a z) ^ n.natAbs * (1 + Complex.I * r z)
    let bnt : ℂ → ℂ := fun z => -(1 / 2 : ℂ) * M z * (r z) ^ 14 * (a z) ^ n.natAbs * (1 - Complex.I * r z)
    deriv bnt s * bn s - deriv bn s * bnt s =
      (Complex.I / 2) * (M s) ^ 2 * (r s) ^ 30 * (a s) ^ (2 * n.natAbs) := by
  intro r M a bn bnt
  let c : ℂ → ℂ := fun z => -(1 / 2 : ℂ) * M z * (r z) ^ 14 * (a z) ^ n.natAbs
  have hr_d : HasDerivAt r (-(r s) ^ 2) s := by
    have h1 : HasDerivAt (fun z : ℂ => 2 * (N : ℂ) + z) 1 s := by
      simpa using (hasDerivAt_id s).const_add (2 * (N : ℂ))
    have h2 : HasDerivAt (fun z : ℂ => (1 : ℂ) / (2 * (N : ℂ) + z))
        ((0 * (2 * (N : ℂ) + s) - 1 * 1) / (2 * (N : ℂ) + s) ^ 2) s :=
      (hasDerivAt_const s (1 : ℂ)).div h1 hden
    exact h2.congr_deriv (by dsimp only [r]; field_simp [hden]; ring)
  have hc_diff : DifferentiableAt ℂ c s := by
    have hr_diff : DifferentiableAt ℂ r s := hr_d.differentiableAt
    have hM_diff : DifferentiableAt ℂ M s := ((differentiableAt_const _).sub (hr_diff.pow 2)).pow 2
    have ha_diff : DifferentiableAt ℂ a s :=
      ((differentiableAt_const _).add hr_diff).mul (((differentiableAt_const _).sub hr_diff).pow 2)
    exact (((differentiableAt_const _).mul hM_diff).mul (hr_diff.pow 14)).mul (ha_diff.pow n.natAbs)
  have h1_d : HasDerivAt (fun z => 1 + Complex.I * r z) (-(Complex.I * (r s) ^ 2)) s := by
    convert (hasDerivAt_const s (1 : ℂ)).add (hr_d.const_mul Complex.I) using 1; ring
  have h2_d : HasDerivAt (fun z => 1 - Complex.I * r z) (Complex.I * (r s) ^ 2) s := by
    convert (hasDerivAt_const s (1 : ℂ)).sub (hr_d.const_mul Complex.I) using 1; ring
  have hbn_d : deriv bn s = deriv c s * (1 + Complex.I * r s) + c s * (-(Complex.I * (r s) ^ 2)) :=
    (hc_diff.hasDerivAt.mul h1_d).deriv
  have hbnt_d : deriv bnt s = deriv c s * (1 - Complex.I * r s) + c s * (Complex.I * (r s) ^ 2) :=
    (hc_diff.hasDerivAt.mul h2_d).deriv
  rw [hbn_d, hbnt_d]
  have hcancel : (deriv c s * (1 - Complex.I * r s) + c s * (Complex.I * (r s) ^ 2)) *
        (c s * (1 + Complex.I * r s)) -
      (deriv c s * (1 + Complex.I * r s) + c s * (-(Complex.I * (r s) ^ 2))) *
        (c s * (1 - Complex.I * r s)) =
      2 * Complex.I * (c s) ^ 2 * (r s) ^ 2 := by ring
  change (deriv c s * (1 - Complex.I * r s) + c s * (Complex.I * (r s) ^ 2)) *
        (c s * (1 + Complex.I * r s)) -
      (deriv c s * (1 + Complex.I * r s) + c s * (-(Complex.I * (r s) ^ 2))) *
        (c s * (1 - Complex.I * r s)) = _
  rw [hcancel]
  dsimp only [c]
  have hpow2 : ((a s) ^ n.natAbs) ^ 2 = (a s) ^ (2 * n.natAbs) := by rw [← pow_mul, mul_comm]
  calc 2 * Complex.I * (-(1 / 2 : ℂ) * M s * (r s) ^ 14 * (a s) ^ n.natAbs) ^ 2 * (r s) ^ 2
      = (Complex.I / 2) * (M s) ^ 2 * (r s) ^ 30 * ((a s) ^ n.natAbs) ^ 2 := by ring
    _ = (Complex.I / 2) * (M s) ^ 2 * (r s) ^ 30 * (a s) ^ (2 * n.natAbs) := by rw [hpow2]

end AttractingTori.Proofs.AveragingCore
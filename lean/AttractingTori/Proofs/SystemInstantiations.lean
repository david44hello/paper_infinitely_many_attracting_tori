-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.AveragingCore
public import AttractingTori.Proofs.AveragingReturn
public import AttractingTori.Proofs.SeriesLimits
public import AttractingTori.Proofs.SeriesLimits6a
public import AttractingTori.Proofs.Poly3D
public import AttractingTori.Proofs.HopfPoly
public import Mathlib.Analysis.Analytic.IteratedFDeriv

@[expose] public section

namespace AttractingTori.Proofs.SystemInstantiations

open scoped Real Topology BigOperators ContDiff Complex
open Complex Filter Metric Set
open AttractingTori.Proofs.AveragingCore
open AttractingTori.Proofs.AveragingReturn
open AttractingTori.Proofs.SeriesLimits
open AttractingTori.Proofs.SeriesLimits6a

/-!
# Concrete `WPoly` Instantiations for Systems 1 and 2 & Multivariate Cauchy Polydisc Bounds

This file instantiates the abstract order-6 holomorphic Wiener-algebra averaging framework
(`AveragingReturn.WPoly`) for:

1. **System 1 (`polyField3D`, §2a–2c)** at both `s₀ = 13/14` and `s₀ = 1/14`:
   - Disc estimates for `rC N s = 1 / (2N + s)` and `a1C N s = 1 - rC N s`,
   - `hSys1 : WPoly s₀ c₀ R₀ 1`, `hSys1_coeff_zero`, `hSys1_wnorm_le`, `hSys1_eval_real`,
     `hSys1_wronskian_sum`,
   - `v2Sys1 : WPoly s₀ c₀ R₀ 0`, `v2Sys1_wnorm_le`, `v2Sys1_eval_real`,
   - `sys1_drift_tendsto` (uniform convergence of `2π A_2^s / μ_N` and all `(k, l)` mixed
     `(s, c)`-derivatives to `F_alt`).

2. **System 2 (`hopfPolyField`, §6a)** at `s₀ = 13/14`:
   - Disc estimates for `M2C`, `a2C`, `b2C`,
   - `hSys2 : WPoly (13/14) c₀ R₀ 1`, `hSys2_coeff_zero`, `hSys2_wnorm_le`, `hSys2_eval_real`,
     `hSys2_wronskian_sum`,
   - `v2Sys2 : WPoly (13/14) c₀ R₀ 0`, `v2Sys2_wnorm_le`, `v2Sys2_eval_real`,
   - `sys2_drift_tendsto` (uniform convergence of `2π A_2^s / μ_N` and all `(k, l)` mixed
     `(s, c)`-derivatives to `F_cot`),
   - `deltaPhiSys2`: holomorphicity, real-valuedness on reals, and `O((2N)⁻¹^119)` bound.

3. **Multivariate Complex-to-Real Cauchy Derivative Bounds on Polydiscs**:
   - Separate holomorphicity + uniform bound `M` on `ball x₀ r₁ ×ˢ ball s₀ r₂ ×ˢ ball c₀ r₃`
     implies sharp mixed partial bounds `k₁! k₂! k₃! M / ((r₁/2)^k₁ (r₂/2)^k₂ (r₃/2)^k₃)`,
     joint `ContDiffOn ℝ ⊤` of the real restriction, and explicit `‖iteratedFDeriv ℝ k ...‖`
     bounds on the shrunk box.
-/

/-! ### Helper: geometric `ℤ`-sum bound and disc coordinate inequalities -/

private lemma tsum_geom_int_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' n : ℤ, q ^ n.natAbs) ≤ 2 / (1 - q) := by
  have hsum : Summable (fun n : ℤ => q ^ n.natAbs) := by
    simpa using summable_geom_int (A := 1) zero_le_one hq0 hq1
  rw [tsum_int_eq_zero_add_tsum_pnat hsum]
  have hpos : (∑' n : ℕ+, q ^ ((n : ℤ)).natAbs) = q / (1 - q) := by
    rw [← Equiv.pnatEquivNat.symm.tsum_eq]
    have hrew : (fun n : ℕ => q ^ (((Equiv.pnatEquivNat.symm n : ℕ+) : ℤ)).natAbs) =
        fun n : ℕ => q * q ^ n := by
      ext n
      simp only [Equiv.pnatEquivNat_symm_apply, Int.natAbs_natCast, Nat.succPNat_coe, pow_succ']
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  have hneg : (∑' n : ℕ+, q ^ (-((n : ℤ))).natAbs) = q / (1 - q) := by
    simpa [Int.natAbs_neg] using hpos
  rw [hpos, hneg]
  simp only [Int.natAbs_zero, pow_zero]
  have h1mq : 0 < 1 - q := sub_pos.mpr hq1
  have heq : 1 + q / (1 - q) + q / (1 - q) = (1 + q) / (1 - q) := by
    field_simp [ne_of_gt h1mq]; ring
  rw [heq]
  exact div_le_div_of_nonneg_right (by linarith) h1mq.le

private lemma mem_ball_s0_coords {s₀ R₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (hR₀_le : R₀ ≤ 1 / 168) {s : ℂ} (hs : s ∈ ball (s₀ : ℂ) R₀) :
    0 < s.re ∧ s.re < 1 ∧ |s.im| < 1 / 168 := by
  have hdist : ‖s - (s₀ : ℂ)‖ < R₀ := by simpa [mem_ball, dist_eq_norm] using hs
  have hre_abs : |s.re - s₀| < R₀ := by
    have h1 := Complex.abs_re_le_norm (s - (s₀ : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    exact lt_of_le_of_lt h1 hdist
  have him_abs : |s.im| < R₀ := by
    have h1 := Complex.abs_im_le_norm (s - (s₀ : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    exact lt_of_le_of_lt h1 hdist
  have hre_lo : s₀ - R₀ < s.re := by linarith [(abs_lt.mp hre_abs).1]
  have hre_hi : s.re < s₀ + R₀ := by linarith [(abs_lt.mp hre_abs).2]
  rcases hs₀ with rfl | rfl <;> exact ⟨by linarith, by linarith, lt_of_lt_of_le him_abs hR₀_le⟩

/-! ### Part 1: System 1 (`polyField3D`) `WPoly` Inputs, Real Evaluation, Wronskian & `F_alt` -/

/-- Complexified radial parameter `r(s) = 1 / (2N + s)`. -/
noncomputable def rC (N : ℕ) (s : ℂ) : ℂ :=
  1 / (2 * (N : ℂ) + s)

/-- Complexified System 1 geometric decay base `a_1(s) = 1 - r(s)`. -/
noncomputable def a1C (N : ℕ) (s : ℂ) : ℂ :=
  1 - rC N s

lemma two_N_add_s_ne_zero {N : ℕ} (hN : 1 ≤ N) {s₀ R₀ : ℝ}
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀_le : R₀ ≤ 1 / 168)
    {s : ℂ} (hs : s ∈ ball (s₀ : ℂ) R₀) :
    2 * (N : ℂ) + s ≠ 0 := by
  have ⟨hs_pos, _, _⟩ := mem_ball_s0_coords hs₀ hR₀_le hs
  intro h0
  have hre := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, Complex.zero_re] at hre
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

lemma norm_two_N_add_s_ge {N : ℕ} {s₀ R₀ : ℝ}
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀_le : R₀ ≤ 1 / 168)
    {s : ℂ} (hs : s ∈ ball (s₀ : ℂ) R₀) :
    2 * (N : ℝ) ≤ ‖2 * (N : ℂ) + s‖ := by
  have ⟨hs_pos, _, _⟩ := mem_ball_s0_coords hs₀ hR₀_le hs
  have hre : (2 * (N : ℂ) + s).re = 2 * (N : ℝ) + s.re := by
    simp [Complex.add_re, Complex.mul_re]
  calc 2 * (N : ℝ) ≤ 2 * (N : ℝ) + s.re := by linarith
    _ = (2 * (N : ℂ) + s).re := hre.symm
    _ ≤ |(2 * (N : ℂ) + s).re| := le_abs_self _
    _ ≤ ‖2 * (N : ℂ) + s‖ := Complex.abs_re_le_norm _

lemma norm_rC_le_inv {N : ℕ} (hN : 1 ≤ N) {s₀ R₀ : ℝ}
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀_le : R₀ ≤ 1 / 168)
    {s : ℂ} (hs : s ∈ ball (s₀ : ℂ) R₀) :
    ‖rC N s‖ ≤ (2 * (N : ℝ))⁻¹ := by
  unfold rC
  rw [norm_div, norm_one, one_div]
  have hpos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  exact inv_anti₀ hpos (norm_two_N_add_s_ge hs₀ hR₀_le hs)

lemma norm_rC_le {N : ℕ} (hN : 20 ≤ N) {s₀ R₀ : ℝ}
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀_le : R₀ ≤ 1 / 168)
    {s : ℂ} (hs : s ∈ ball (s₀ : ℂ) R₀) :
    ‖rC N s‖ ≤ 2 * (2 * (N : ℝ))⁻¹ := by
  have h1 := norm_rC_le_inv (by omega : 1 ≤ N) hs₀ hR₀_le hs
  have hpos : (0 : ℝ) ≤ (2 * (N : ℝ))⁻¹ := by positivity
  linarith

lemma norm_a1C_le_tight {N : ℕ} (hN : 20 ≤ N) {s₀ R₀ : ℝ}
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀_le : R₀ ≤ 1 / 168)
    {s : ℂ} (hs : s ∈ ball (s₀ : ℂ) R₀) :
    ‖a1C N s‖ ≤ 1 - 3 / (8 * (N : ℝ)) := by
  have ⟨hs_pos, hs_lt1, hs_im⟩ := mem_ball_s0_coords hs₀ hR₀_le hs
  have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set w : ℂ := 2 * (N : ℂ) + s
  have hw_ne : w ≠ 0 := two_N_add_s_ne_zero (by omega) hs₀ hR₀_le hs
  have ha_eq : a1C N s = (w - 1) / w := by
    unfold a1C rC; dsimp only [w]; have hw' : 2 * (N : ℂ) + s ≠ 0 := hw_ne; field_simp [hw']
  rw [ha_eq, norm_div]
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  rw [div_le_iff₀ hw_norm_pos]
  have hfac_nn : 0 ≤ 1 - 3 / (8 * (N : ℝ)) := by
    have : 3 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  -- Compare squares: ‖w - 1‖^2 ≤ (1 - 3/(8N))^2 * ‖w‖^2
  have hsq : ‖w - 1‖ ^ 2 ≤ ((1 - 3 / (8 * (N : ℝ))) * ‖w‖) ^ 2 := by
    rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hw_re : w.re = 2 * (N : ℝ) + s.re := by simp [w, Complex.add_re, Complex.mul_re]
    have hw_im : w.im = s.im := by simp [w, Complex.add_im, Complex.mul_im]
    have hns1 : Complex.normSq (w - 1) = (w.re - 1) ^ 2 + w.im ^ 2 := by
      simp [Complex.normSq_apply]; ring
    have hns2 : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by
      simp [Complex.normSq_apply]; ring
    rw [hns1, hns2]
    have hw_re_lo : 2 * (N : ℝ) < w.re := by linarith
    have hw_re_hi : w.re < 2 * (N : ℝ) + 1 := by linarith
    have hw_im_sq : w.im ^ 2 ≤ 1 := by
      rw [hw_im]
      have : |s.im| ≤ 1 := by linarith
      nlinarith [sq_abs s.im, abs_nonneg s.im]
    -- Clear denominator 64 * N^2 > 0
    have h64 : (0 : ℝ) < 64 * (N : ℝ) ^ 2 := by positivity
    have hmul : (64 * (N : ℝ) ^ 2) * ((w.re - 1) ^ 2 + w.im ^ 2) ≤
        (64 * (N : ℝ) ^ 2) * ((1 - 3 / (8 * (N : ℝ))) ^ 2 * (w.re ^ 2 + w.im ^ 2)) := by
      have hsimp : (64 * (N : ℝ) ^ 2) * ((1 - 3 / (8 * (N : ℝ))) ^ 2 * (w.re ^ 2 + w.im ^ 2)) =
          (8 * (N : ℝ) - 3) ^ 2 * (w.re ^ 2 + w.im ^ 2) := by
        field_simp [ne_of_gt hNpos]; ring
      rw [hsimp]
      -- Goal: 64 N^2 ((w.re - 1)^2 + w.im^2) ≤ (8N - 3)^2 (w.re^2 + w.im^2)
      -- Diff = (48 N - 9) * (w.re^2 + w.im^2) ... wait, let's check sign:
      -- (8N - 3)^2 - 64 N^2 = -48 N + 9, while LHS has -128 N^2 w.re + 64 N^2
      -- So RHS - LHS = 128 N^2 w.re - 64 N^2 - (48 N - 9) (w.re^2 + w.im^2)
      -- Since w.re ≤ 2N + 1 and w.im^2 ≤ 1:
      -- w.re^2 + w.im^2 ≤ 4 N^2 + 4 N + 2
      -- (48 N - 9) (4 N^2 + 4 N + 2) ≤ 48 N (4 N^2 + 4 N + 2) = 192 N^3 + 192 N^2 + 96 N
      -- while 128 N^2 w.re - 64 N^2 ≥ 256 N^3 - 64 N^2!
      -- For N ≥ 20: 64 N^3 ≥ 1280 N^2 > 256 N^2 + 96 N!
      have hbd_sum : w.re ^ 2 + w.im ^ 2 ≤ 4 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 2 := by nlinarith
      have h48 : 0 ≤ 48 * (N : ℝ) - 9 := by linarith
      have hterm1 : (48 * (N : ℝ) - 9) * (w.re ^ 2 + w.im ^ 2) ≤
          (48 * (N : ℝ) - 9) * (4 * (N : ℝ) ^ 2 + 4 * (N : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hbd_sum h48
      nlinarith
    exact le_of_mul_le_mul_left hmul h64
  have h1 : ‖w - 1‖ ≤ |(1 - 3 / (8 * (N : ℝ))) * ‖w‖| := by
    have := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  rwa [abs_of_nonneg (mul_nonneg hfac_nn hw_norm_pos.le)] at h1

lemma norm_a1C_le {N : ℕ} (hN : 20 ≤ N) {s₀ R₀ : ℝ}
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀_le : R₀ ≤ 1 / 168)
    {s : ℂ} (hs : s ∈ ball (s₀ : ℂ) R₀) :
    ‖a1C N s‖ ≤ 1 - (2 * (N : ℝ))⁻¹ / 2 := by
  have h1 := norm_a1C_le_tight hN hs₀ hR₀_le hs
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2 : (2 * (N : ℝ))⁻¹ / 2 ≤ 3 / (8 * (N : ℝ)) := by
    have : (2 * (N : ℝ))⁻¹ / 2 = 2 / (8 * (N : ℝ)) := by field_simp [ne_of_gt hNpos]; ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

lemma differentiableOn_rC {N : ℕ} (hN : 1 ≤ N) {s₀ R₀ : ℝ}
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀_le : R₀ ≤ 1 / 168) :
    DifferentiableOn ℂ (rC N) (ball (s₀ : ℂ) R₀) := by
  unfold rC
  exact (differentiableOn_const (1 : ℂ)).div
    ((differentiableOn_const _).add differentiableOn_id)
    (fun s hs => two_N_add_s_ne_zero hN hs₀ hR₀_le hs)

lemma differentiableOn_a1C {N : ℕ} (hN : 1 ≤ N) {s₀ R₀ : ℝ}
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀_le : R₀ ≤ 1 / 168) :
    DifferentiableOn ℂ (a1C N) (ball (s₀ : ℂ) R₀) :=
  (differentiableOn_const (1 : ℂ)).sub (differentiableOn_rC hN hs₀ hR₀_le)

lemma rC_ofReal (N : ℕ) (s : ℝ) :
    rC N (s : ℂ) = (((2 * (N : ℝ) + s)⁻¹ : ℝ) : ℂ) := by
  unfold rC; push_cast; rw [one_div]

lemma a1C_ofReal (N : ℕ) (s : ℝ) :
    a1C N (s : ℂ) = ((1 - (2 * (N : ℝ) + s)⁻¹ : ℝ) : ℂ) := by
  unfold a1C; rw [rC_ofReal]; push_cast; rfl

/-- System 1 first-order perturbation `hSys1 : WPoly s₀ c₀ R₀ 1` (frequencies `j ∈ {-1, 1}`). -/
noncomputable def hSys1 (N : ℕ) (hN : 20 ≤ N) {s₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (c₀ : ℝ) {R₀ : ℝ} (_hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) : WPoly s₀ c₀ R₀ 1 where
  coeff := fun n j s _c =>
    if j = 1 then
      -(1 / 2 : ℂ) * (rC N s) ^ 14 * (a1C N s) ^ n.natAbs *
        (1 - Complex.I * rC N s * (-1 : ℂ) ^ n.natAbs)
    else if j = -1 then
      -(1 / 2 : ℂ) * (rC N s) ^ 14 * (a1C N s) ^ n.natAbs *
        (1 + Complex.I * rC N s * (-1 : ℂ) ^ n.natAbs)
    else 0
  supp := fun _n j _s _c hj => by
    have h1 : j ≠ 1 := by omega
    have h2 : j ≠ -1 := by omega
    simp [h1, h2]
  holo_s := fun n j _c _hc => by
    have hr := differentiableOn_rC (by omega : 1 ≤ N) hs₀ hR₀_le
    have ha := differentiableOn_a1C (by omega : 1 ≤ N) hs₀ hR₀_le
    split_ifs
    · exact (((differentiableOn_const _).mul (hr.pow 14)).mul (ha.pow n.natAbs)).mul
        ((differentiableOn_const _).sub (((differentiableOn_const _).mul hr).mul (differentiableOn_const _)))
    · exact (((differentiableOn_const _).mul (hr.pow 14)).mul (ha.pow n.natAbs)).mul
        ((differentiableOn_const _).add (((differentiableOn_const _).mul hr).mul (differentiableOn_const _)))
    · exact differentiableOn_const 0
  holo_c := fun _n _j _s _hs => differentiableOn_const _
  real_symm := fun n j s _c _hs _hc => by
    have hna : (-n).natAbs = n.natAbs := Int.natAbs_neg n
    by_cases hj1 : j = 1
    · subst hj1
      simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, hna, rC_ofReal, a1C_ofReal]
      simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat, map_pow, map_sub,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    · by_cases hjm1 : j = -1
      · subst hjm1
        simp only [neg_neg, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, hna, rC_ofReal, a1C_ofReal]
        simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat, map_pow, map_add,
          Complex.conj_ofReal, Complex.conj_I]
        ring
      · have hnj1 : -j ≠ 1 := by omega
        have hnjm1 : -j ≠ -1 := by omega
        simp [hj1, hjm1, hnj1, hnjm1]
  maj := fun n j =>
    if j = 1 ∨ j = -1 then ((2 * (N : ℝ))⁻¹) ^ 14 * (1 - (2 * (N : ℝ))⁻¹ / 2) ^ n.natAbs else 0
  maj_nonneg := fun n j => by
    split_ifs
    · have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hq0 : 0 ≤ 1 - (2 * (N : ℝ))⁻¹ / 2 := by
        have : (2 * (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
      positivity
    · exact le_rfl
  maj_supp := fun _n j hj => by
    have h : ¬(j = 1 ∨ j = -1) := by omega
    simp [h]
  maj_bound := fun n j s hs _c _hc => by
    have hr := norm_rC_le_inv (by omega : 1 ≤ N) hs₀ hR₀_le hs
    have ha := norm_a1C_le hN hs₀ hR₀_le hs
    have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hρ_le1 : (2 * (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hq_nn : 0 ≤ 1 - (2 * (N : ℝ))⁻¹ / 2 := by linarith
    have hfac_le : ∀ ε : ℂ, ‖ε‖ = 1 → ‖1 + ε * Complex.I * rC N s * (-1 : ℂ) ^ n.natAbs‖ ≤ 2 := by
      intro ε hε
      calc ‖1 + ε * Complex.I * rC N s * (-1 : ℂ) ^ n.natAbs‖
          ≤ ‖(1 : ℂ)‖ + ‖ε * Complex.I * rC N s * (-1 : ℂ) ^ n.natAbs‖ := norm_add_le _ _
        _ = 1 + ‖rC N s‖ := by
            simp only [norm_mul, norm_one, hε, Complex.norm_I, norm_pow, norm_neg, one_pow,
              one_mul, mul_one]
        _ ≤ 1 + (2 * (N : ℝ))⁻¹ := by linarith
        _ ≤ 2 := by linarith
    by_cases hj1 : j = 1
    · subst hj1
      simp only [↓reduceIte, true_or]
      have hf1 : ‖1 - Complex.I * rC N s * (-1 : ℂ) ^ n.natAbs‖ ≤ 2 := by
        have := hfac_le (-1) (by simp)
        simpa [sub_eq_add_neg, neg_mul] using this
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
        norm_pow, norm_pow]
      calc (1 / 2 : ℝ) * ‖rC N s‖ ^ 14 * ‖a1C N s‖ ^ n.natAbs *
            ‖1 - Complex.I * rC N s * (-1 : ℂ) ^ n.natAbs‖
          ≤ (1 / 2 : ℝ) * ((2 * (N : ℝ))⁻¹) ^ 14 * (1 - (2 * (N : ℝ))⁻¹ / 2) ^ n.natAbs * 2 := by
            gcongr
        _ = ((2 * (N : ℝ))⁻¹) ^ 14 * (1 - (2 * (N : ℝ))⁻¹ / 2) ^ n.natAbs := by ring
    · by_cases hjm1 : j = -1
      · subst hjm1
        simp only [hj1, ↓reduceIte, or_true]
        have hf2 : ‖1 + Complex.I * rC N s * (-1 : ℂ) ^ n.natAbs‖ ≤ 2 := by
          have := hfac_le 1 (by simp)
          simpa using this
        rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat,
          norm_pow, norm_pow]
        calc (1 / 2 : ℝ) * ‖rC N s‖ ^ 14 * ‖a1C N s‖ ^ n.natAbs *
              ‖1 + Complex.I * rC N s * (-1 : ℂ) ^ n.natAbs‖
            ≤ (1 / 2 : ℝ) * ((2 * (N : ℝ))⁻¹) ^ 14 * (1 - (2 * (N : ℝ))⁻¹ / 2) ^ n.natAbs * 2 := by
              gcongr
          _ = ((2 * (N : ℝ))⁻¹) ^ 14 * (1 - (2 * (N : ℝ))⁻¹ / 2) ^ n.natAbs := by ring
      · simp [hj1, hjm1]
  geom_decay := by
    have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hρ_pos : 0 < (2 * (N : ℝ))⁻¹ := by positivity
    have hρ_le1 : (2 * (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨((2 * (N : ℝ))⁻¹) ^ 14, 1 - (2 * (N : ℝ))⁻¹ / 2, by positivity, by linarith,
      by linarith, fun n j => ?_⟩
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)

lemma hSys1_coeff_zero (N : ℕ) (hN : 20 ≤ N) {s₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (c₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) (n : ℤ) (s c : ℂ) :
    (hSys1 N hN hs₀ c₀ hR₀ hR₀_le).coeff n 0 s c = 0 := by
  simp [hSys1]

lemma hSys1_wnorm_le {s₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (c₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ N (hN : 20 ≤ N),
      (hSys1 N hN hs₀ c₀ hR₀ hR₀_le).wnorm ≤ C₁ * ((2 * (N : ℝ))⁻¹) ^ 13 := by
  refine ⟨8, by norm_num, fun N hN => ?_⟩
  unfold WPoly.wnorm hSys1
  dsimp only
  set ρ : ℝ := (2 * (N : ℝ))⁻¹
  set q : ℝ := 1 - ρ / 2
  have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_le1 : ρ ≤ 1 := by dsimp only [ρ]; exact inv_le_one_of_one_le₀ (by linarith)
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hinner : ∀ n : ℤ,
      ∑ j ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
        (if j = 1 ∨ j = -1 then ρ ^ 14 * q ^ n.natAbs else 0) =
      (2 * ρ ^ 14) * q ^ n.natAbs := fun n => by
    have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide,
      show (0 : ℤ) ≠ -1 by decide, or_self, or_true, true_or, ↓reduceIte]
    ring
  simp_rw [hinner, tsum_mul_left]
  have hsum_le := tsum_geom_int_le hq0 hq1
  have h1mq : 1 - q = ρ / 2 := by dsimp only [q]; ring
  rw [h1mq] at hsum_le
  calc 2 * ρ ^ 14 * ∑' n : ℤ, q ^ n.natAbs
      ≤ 2 * ρ ^ 14 * (2 / (ρ / 2)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 8 * ρ ^ 13 := by field_simp [ne_of_gt hρ_pos]; ring

/-- Exact real evaluation of `hSys1` matching the §2a/2b System 1 Poisson-kernel formula. -/
theorem hSys1_eval_real (N : ℕ) (hN : 20 ≤ N) {s₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (c₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
    (θ φ s c : ℝ) (hs : (s : ℂ) ∈ ball (s₀ : ℂ) R₀) :
    ((hSys1 N hN hs₀ c₀ hR₀ hR₀_le).eval (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).re =
      (let r : ℝ := (2 * (N : ℝ) + s)⁻¹;
      -r ^ 14 * (poissonKernel (1 - r) (2 * θ) * Real.cos (2 * φ) +
        r * poissonKernel (-(1 - r)) (2 * θ) * Real.sin (2 * φ))) := by
  dsimp only
  set r : ℝ := (2 * (N : ℝ) + s)⁻¹
  set a : ℝ := 1 - r
  have ⟨hs_pos, hs_lt1, _⟩ := mem_ball_s0_coords hs₀ hR₀_le hs
  have hs_re : ((s : ℂ)).re = s := Complex.ofReal_re s
  rw [hs_re] at hs_pos hs_lt1
  have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := by
    dsimp only [r]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  have hma_abs : |-a| < 1 := by rwa [abs_neg]
  -- Simplify the complex evaluation directly using poissonKernel_eq_tsum
  have hterm : ∀ n : ℤ,
      ∑ j ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
        (hSys1 N hN hs₀ c₀ hR₀ hR₀_le).coeff n j (s : ℂ) (c : ℂ) *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ : ℂ))) =
      (-(r : ℂ) ^ 14 * (Real.cos (2 * φ) : ℂ)) *
        ((a : ℂ) ^ n.natAbs * Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ))) +
      (-(r : ℂ) ^ 14 * (r : ℂ) * (Real.sin (2 * φ) : ℂ)) *
        (((-a : ℝ) : ℂ) ^ n.natAbs * Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ))) := by
    intro n
    have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hSys1, show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide,
      show (0 : ℤ) ≠ -1 by decide, ↓reduceIte, zero_mul, zero_add, rC_ofReal, a1C_ofReal]
    have hexp_pos : Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (1 : ℤ) * (φ : ℂ))) =
        Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) *
          Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_neg : Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (-1 : ℤ) * (φ : ℂ))) =
        Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) *
          Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_pos, hexp_neg]
    have hcos : Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I)) = 2 * (Real.cos (2 * φ) : ℂ) := by
      rw [Complex.exp_mul_I, show -(((2 * φ : ℝ) : ℂ) * Complex.I) = (((-(2 * φ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hsin : Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I)) = 2 * Complex.I * (Real.sin (2 * φ) : ℂ) := by
      rw [Complex.exp_mul_I, show -(((2 * φ : ℝ) : ℂ) * Complex.I) = (((-(2 * φ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hma_pow : (((-a : ℝ) : ℂ) ^ n.natAbs) = (-1 : ℂ) ^ n.natAbs * (a : ℂ) ^ n.natAbs := by
      rw [← mul_pow]; push_cast; ring
    rw [hma_pow]
    change -(1 / 2 : ℂ) * (r : ℂ) ^ 14 * (a : ℂ) ^ n.natAbs *
        (1 + Complex.I * (r : ℂ) * (-1 : ℂ) ^ n.natAbs) *
        (Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) *
          Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I))) +
      -(1 / 2 : ℂ) * (r : ℂ) ^ 14 * (a : ℂ) ^ n.natAbs *
        (1 - Complex.I * (r : ℂ) * (-1 : ℂ) ^ n.natAbs) *
        (Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) *
          Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I)) = _
    have hcomb :
        (1 + Complex.I * (r : ℂ) * (-1 : ℂ) ^ n.natAbs) *
          Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I)) +
        (1 - Complex.I * (r : ℂ) * (-1 : ℂ) ^ n.natAbs) *
          Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) =
        2 * (Real.cos (2 * φ) : ℂ) + 2 * (r : ℂ) * (-1 : ℂ) ^ n.natAbs * (Real.sin (2 * φ) : ℂ) := by
      calc _ = (Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) +
                Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I))) -
              Complex.I * (r : ℂ) * (-1 : ℂ) ^ n.natAbs *
                (Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I))) := by ring
        _ = 2 * (Real.cos (2 * φ) : ℂ) -
              Complex.I * (r : ℂ) * (-1 : ℂ) ^ n.natAbs *
                (2 * Complex.I * (Real.sin (2 * φ) : ℂ)) := by rw [hcos, hsin]
        _ = 2 * (Real.cos (2 * φ) : ℂ) -
              (Complex.I * Complex.I) * (2 * (r : ℂ) * (-1 : ℂ) ^ n.natAbs * (Real.sin (2 * φ) : ℂ)) := by ring
        _ = 2 * (Real.cos (2 * φ) : ℂ) +
              2 * (r : ℂ) * (-1 : ℂ) ^ n.natAbs * (Real.sin (2 * φ) : ℂ) := by
            rw [Complex.I_mul_I]; ring
    calc _ = -(1 / 2 : ℂ) * (r : ℂ) ^ 14 * (a : ℂ) ^ n.natAbs *
            Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) *
            ((1 + Complex.I * (r : ℂ) * (-1 : ℂ) ^ n.natAbs) *
              Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I)) +
            (1 - Complex.I * (r : ℂ) * (-1 : ℂ) ^ n.natAbs) *
              Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I)) := by ring
      _ = -(1 / 2 : ℂ) * (r : ℂ) ^ 14 * (a : ℂ) ^ n.natAbs *
            Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) *
            (2 * (Real.cos (2 * φ) : ℂ) +
              2 * (r : ℂ) * (-1 : ℂ) ^ n.natAbs * (Real.sin (2 * φ) : ℂ)) := by rw [hcomb]
      _ = _ := by ring
  have heval_c : (hSys1 N hN hs₀ c₀ hR₀ hR₀_le).eval (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ) =
      ((-r ^ 14 * (poissonKernel a (2 * θ) * Real.cos (2 * φ) +
        r * poissonKernel (-a) (2 * θ) * Real.sin (2 * φ)) : ℝ) : ℂ) := by
    unfold WPoly.eval
    simp_rw [hterm]
    have hsum1 : Summable (fun n : ℤ => (-(r : ℂ) ^ 14 * (Real.cos (2 * φ) : ℂ)) *
        ((a : ℂ) ^ n.natAbs * Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)))) :=
      (summable_poisson_terms ha_abs (2 * θ)).mul_left _
    have hsum2 : Summable (fun n : ℤ => (-(r : ℂ) ^ 14 * (r : ℂ) * (Real.sin (2 * φ) : ℂ)) *
        (((-a : ℝ) : ℂ) ^ n.natAbs * Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)))) :=
      (summable_poisson_terms hma_abs (2 * θ)).mul_left _
    rw [hsum1.tsum_add hsum2, tsum_mul_left, tsum_mul_left,
      ← poissonKernel_eq_tsum ha_abs (2 * θ), ← poissonKernel_eq_tsum hma_abs (2 * θ)]
    push_cast; ring
  rw [heval_c, Complex.ofReal_re]

/-- Exact System 1 second-order Wronskian sum identity (`A_2^s` contribution from `∂_s h_1 · u_1`). -/
theorem hSys1_wronskian_sum (N : ℕ) (hN : 20 ≤ N) {s₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (c₀ : ℝ) {R₀ R₁ : ℝ} (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) (hlt : R₁ < R₀)
    {s c : ℂ} (hs : s ∈ ball (s₀ : ℂ) R₁) :
    let h0 := hSys1 N hN hs₀ c₀ hR₀ hR₀_le
    let h1 := h0.shrink hlt.le
    let h1_s := h0.dS hR₀ hlt
    let u := h1.solveL N hs₀ (hlt.le.trans hR₀_le) (by omega)
    (h1_s.mul u).coeff 0 0 s c = -(1 / 4 : ℂ) * (rC N s) ^ 30 * SeriesLimits.altSumN N s := by
  intro h0 h1 h1_s u
  have hs0 : s ∈ ball (s₀ : ℂ) R₀ := ball_subset_ball hlt.le hs
  have hden : 2 * (N : ℂ) + s ≠ 0 := two_N_add_s_ne_zero (by omega) hs₀ hR₀_le hs0
  let bn : ℤ → ℂ → ℂ := fun m z =>
    -(1 / 2 : ℂ) * (rC N z) ^ 14 * (a1C N z) ^ m.natAbs *
      (1 - Complex.I * rC N z * (-1 : ℂ) ^ m.natAbs)
  let bnt : ℤ → ℂ → ℂ := fun m z =>
    -(1 / 2 : ℂ) * (rC N z) ^ 14 * (a1C N z) ^ m.natAbs *
      (1 + Complex.I * rC N z * (-1 : ℂ) ^ m.natAbs)
  have hbn_neg : ∀ m z, bn (-m) z = bn m z := fun m z => by simp [bn, Int.natAbs_neg]
  have hbnt_neg : ∀ m z, bnt (-m) z = bnt m z := fun m z => by simp [bnt, Int.natAbs_neg]
  -- Simplify each summand in (h1_s.mul u).coeff 0 0 s c
  have hterm : ∀ m : ℤ,
      ∑ l ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ), h1_s.coeff m l s c * u.coeff (0 - m) (0 - l) s c =
      deriv (bn m) s * (bnt m s / (2 * Complex.I * (-(m : ℂ) - (2 * (N : ℂ) + s)))) +
      deriv (bnt m) s * (bn m s / (2 * Complex.I * (-(m : ℂ) + (2 * (N : ℂ) + s)))) := by
    intro m
    have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [zero_sub, neg_neg]
    have hzero0 : h1_s.coeff m 0 s c = 0 := by
      dsimp only [h1_s, WPoly.dS]
      have heq : (fun z => h0.coeff m 0 z c) = fun _ => 0 :=
        funext fun z => hSys1_coeff_zero N hN hs₀ c₀ hR₀ hR₀_le m z c
      rw [heq]; simp
    have h1s_pos : h1_s.coeff m 1 s c = deriv (bn m) s := by
      dsimp only [h1_s, WPoly.dS, h0, hSys1, bn]; simp
    have h1s_neg : h1_s.coeff m (-1) s c = deriv (bnt m) s := by
      dsimp only [h1_s, WPoly.dS, h0, hSys1, bnt]
      simp [show (-1 : ℤ) ≠ 1 by decide]
    have hu_pos : u.coeff (-m) 1 s c = bn m s / (2 * Complex.I * (-(m : ℂ) + (2 * (N : ℂ) + s))) := by
      dsimp only [u, WPoly.solveL, h1, WPoly.shrink, h0, hSys1]
      simp only [show ¬(-m = 0 ∧ (1 : ℤ) = 0) by omega, ↓reduceIte, Int.cast_neg, Int.cast_one,
        one_mul, Int.natAbs_neg]
      rfl
    have hu_neg : u.coeff (-m) (-1) s c = bnt m s / (2 * Complex.I * (-(m : ℂ) - (2 * (N : ℂ) + s))) := by
      dsimp only [u, WPoly.solveL, h1, WPoly.shrink, h0, hSys1]
      simp only [show ¬(-m = 0 ∧ (-1 : ℤ) = 0) by omega, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte,
        Int.cast_neg, Int.cast_one, neg_one_mul, Int.natAbs_neg]
      dsimp only [bnt]; ring
    rw [hzero0, zero_mul, zero_add, h1s_pos, h1s_neg, hu_pos, hu_neg, add_comm]
  -- Both parts of the sum are summable (geometric decay in |m|)
  have hsd_ge : ∀ m : ℤ, ∀ j : ℤ, j = 1 ∨ j = -1 →
      (1 / 28 : ℝ) ≤ ‖(m : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)‖ := fun m j hj => by
    have hne : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
    have hle6 : j.natAbs ≤ 6 := by rcases hj with rfl | rfl <;> decide
    exact smallDivisor_lower_bound hs₀ N hne hle6 (ball_subset_ball (hlt.le.trans hR₀_le) hs)
  have hρ_pos : (0 : ℝ) < (2 * (N : ℝ))⁻¹ := by positivity
  have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set q : ℝ := 1 - (2 * (N : ℝ))⁻¹ / 2
  have hq0 : 0 ≤ q := by
    have : (2 * (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hbn_bd : ∀ m : ℤ, ‖bn m s‖ ≤ ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs := fun m => by
    have := h0.maj_bound m 1 s hs0 (c₀ : ℂ) (mem_ball_self hR₀)
    simpa [h0, hSys1, bn, q] using this
  have hbnt_bd : ∀ m : ℤ, ‖bnt m s‖ ≤ ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs := fun m => by
    have := h0.maj_bound m (-1) s hs0 (c₀ : ℂ) (mem_ball_self hR₀)
    simpa [h0, hSys1, bnt, show (-1 : ℤ) ≠ 1 by decide, q] using this
  have hdbn_bd : ∀ m : ℤ, ‖deriv (bn m) s‖ ≤ ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (R₀ - R₁) := fun m => by
    have := h1_s.maj_bound m 1 s hs (c₀ : ℂ) (mem_ball_self (by
      have : 0 ≤ dist s (s₀ : ℂ) := dist_nonneg
      exact lt_of_le_of_lt this (mem_ball.mp hs)))
    simpa [h1_s, WPoly.dS, h0, hSys1, bn, q] using this
  have hdbnt_bd : ∀ m : ℤ, ‖deriv (bnt m) s‖ ≤ ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (R₀ - R₁) := fun m => by
    have := h1_s.maj_bound m (-1) s hs (c₀ : ℂ) (mem_ball_self (by
      have : 0 ≤ dist s (s₀ : ℂ) := dist_nonneg
      exact lt_of_le_of_lt this (mem_ball.mp hs)))
    simpa [h1_s, WPoly.dS, h0, hSys1, bnt, show (-1 : ℤ) ≠ 1 by decide, q] using this
  have hRgap : 0 < R₀ - R₁ := sub_pos.mpr hlt
  have hsum_A : Summable (fun m : ℤ =>
      deriv (bn m) s * (bnt m s / (2 * Complex.I * (-(m : ℂ) - (2 * (N : ℂ) + s))))) := by
    let C := 14 * (((2 * (N : ℝ))⁻¹) ^ 14 / (R₀ - R₁)) * ((2 * (N : ℝ))⁻¹) ^ 14
    refine Summable.of_norm_bounded (summable_geom_int (A := C) (by positivity) hq0 hq1) fun m => ?_
    have hden_norm : ‖2 * Complex.I * (-(m : ℂ) - (2 * (N : ℂ) + s))‖ = 2 * ‖-(m : ℂ) - (2 * (N : ℂ) + s)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    rw [norm_mul, norm_div, hden_norm]
    have hd_lo : (1 / 28 : ℝ) ≤ ‖-(m : ℂ) - (2 * (N : ℂ) + s)‖ := by
      have := hsd_ge (-m) (-1) (Or.inr rfl)
      simpa [sub_eq_add_neg] using this
    have hq_le1 : q ^ m.natAbs ≤ 1 := pow_le_one₀ hq0 hq1.le
    calc ‖deriv (bn m) s‖ * (‖bnt m s‖ / (2 * ‖-(m : ℂ) - (2 * (N : ℂ) + s)‖))
        ≤ (((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (R₀ - R₁)) *
            (((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (2 * (1 / 28))) := by
          gcongr
          · exact hdbn_bd m
          · exact hbnt_bd m
      _ ≤ (((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (R₀ - R₁)) *
            (((2 * (N : ℝ))⁻¹) ^ 14 * 1 / (2 * (1 / 28))) := by gcongr
      _ = C * q ^ m.natAbs := by dsimp only [C]; ring
  have hsum_B : Summable (fun m : ℤ =>
      deriv (bnt m) s * (bn m s / (2 * Complex.I * (-(m : ℂ) + (2 * (N : ℂ) + s))))) := by
    let C := 14 * (((2 * (N : ℝ))⁻¹) ^ 14 / (R₀ - R₁)) * ((2 * (N : ℝ))⁻¹) ^ 14
    refine Summable.of_norm_bounded (summable_geom_int (A := C) (by positivity) hq0 hq1) fun m => ?_
    have hden_norm : ‖2 * Complex.I * (-(m : ℂ) + (2 * (N : ℂ) + s))‖ = 2 * ‖-(m : ℂ) + (2 * (N : ℂ) + s)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    rw [norm_mul, norm_div, hden_norm]
    have hd_lo : (1 / 28 : ℝ) ≤ ‖-(m : ℂ) + (2 * (N : ℂ) + s)‖ := by
      have := hsd_ge (-m) 1 (Or.inl rfl)
      simpa using this
    have hq_le1 : q ^ m.natAbs ≤ 1 := pow_le_one₀ hq0 hq1.le
    calc ‖deriv (bnt m) s‖ * (‖bn m s‖ / (2 * ‖-(m : ℂ) + (2 * (N : ℂ) + s)‖))
        ≤ (((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (R₀ - R₁)) *
            (((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (2 * (1 / 28))) := by
          gcongr
          · exact hdbnt_bd m
          · exact hbn_bd m
      _ ≤ (((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (R₀ - R₁)) *
            (((2 * (N : ℝ))⁻¹) ^ 14 * 1 / (2 * (1 / 28))) := by gcongr
      _ = C * q ^ m.natAbs := by dsimp only [C]; ring
  change (∑' m : ℤ, ∑ l ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ), h1_s.coeff m l s c * u.coeff (0 - m) (0 - l) s c) = _
  simp_rw [hterm]
  rw [hsum_A.tsum_add hsum_B]
  -- Reindex hsum_B by m ↦ -m
  have hsum_B_neg : Summable (fun m : ℤ =>
      deriv (bnt m) s * (bn m s / (2 * Complex.I * ((m : ℂ) + (2 * (N : ℂ) + s))))) := by
    have hcomp := hsum_B.comp_injective (Equiv.neg ℤ).injective
    refine hcomp.congr fun m => ?_
    simp only [Function.comp_def, Equiv.neg_apply, Int.cast_neg, neg_neg]
    have h1 : bnt (-m) = bnt m := funext (hbnt_neg m)
    rw [h1, hbn_neg]
  have hB_eq : (∑' m : ℤ, deriv (bnt m) s * (bn m s / (2 * Complex.I * (-(m : ℂ) + (2 * (N : ℂ) + s))))) =
      ∑' m : ℤ, deriv (bnt m) s * (bn m s / (2 * Complex.I * ((m : ℂ) + (2 * (N : ℂ) + s)))) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    congr 1; ext m
    simp only [Equiv.neg_apply, Int.cast_neg, neg_neg]
    have h1 : bnt (-m) = bnt m := funext (hbnt_neg m)
    rw [h1, hbn_neg]
  rw [hB_eq, ← hsum_A.tsum_add hsum_B_neg]
  -- Apply system1_wronskian_identity term by term
  have hcomb_term : ∀ m : ℤ,
      deriv (bn m) s * (bnt m s / (2 * Complex.I * (-(m : ℂ) - (2 * (N : ℂ) + s)))) +
      deriv (bnt m) s * (bn m s / (2 * Complex.I * ((m : ℂ) + (2 * (N : ℂ) + s)))) =
      (-(1 / 4 : ℂ) * (rC N s) ^ 30) *
        (((-1 : ℂ) ^ m.natAbs) * (1 - 1 / (2 * (N : ℂ) + s)) ^ (2 * m.natAbs) /
          ((m : ℂ) + 2 * (N : ℂ) + s)) := by
    intro m
    have hw := system1_wronskian_identity N m hden
    have hdm_ne : (m : ℂ) + 2 * (N : ℂ) + s ≠ 0 := by
      intro h0
      have hge := hsd_ge m 1 (Or.inl rfl)
      have h1 : (m : ℂ) + (1 : ℤ) * (2 * (N : ℂ) + s) = (m : ℂ) + 2 * (N : ℂ) + s := by
        push_cast; ring
      rw [h1, h0, norm_zero] at hge
      linarith
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hneg_den : -(m : ℂ) - (2 * (N : ℂ) + s) = -((m : ℂ) + 2 * (N : ℂ) + s) := by ring
    have hpos_den : (m : ℂ) + (2 * (N : ℂ) + s) = (m : ℂ) + 2 * (N : ℂ) + s := by ring
    rw [hneg_den, hpos_den]
    have h1 : deriv (bn m) s * (bnt m s / (2 * Complex.I * -((m : ℂ) + 2 * (N : ℂ) + s))) +
        deriv (bnt m) s * (bn m s / (2 * Complex.I * ((m : ℂ) + 2 * (N : ℂ) + s))) =
        (deriv (bnt m) s * bn m s - deriv (bn m) s * bnt m s) /
          (2 * Complex.I * ((m : ℂ) + 2 * (N : ℂ) + s)) := by
      field_simp [h2I, hdm_ne]; ring
    rw [h1]
    have hw' : deriv (bnt m) s * bn m s - deriv (bn m) s * bnt m s =
        -(Complex.I / 2) * (-1 : ℂ) ^ m.natAbs * (rC N s) ^ 30 * (a1C N s) ^ (2 * m.natAbs) := hw
    rw [hw']
    dsimp only [a1C, rC]
    field_simp [h2I, hdm_ne]
    ring
  simp_rw [hcomb_term, tsum_mul_left]
  rfl

/-- System 1 constant-in-angles second-order term `v2Sys1(s, c) = -c * r(s)^30`. -/
noncomputable def v2Sys1 (N : ℕ) (hN : 20 ≤ N) {s₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (c₀ : ℝ) {R₀ : ℝ} (_hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) : WPoly s₀ c₀ R₀ 0 :=
  WPoly.ofHolo0 s₀ c₀ R₀ (fun s c => -c * (rC N s) ^ 30)
    ((|c₀| + 1) * ((2 * (N : ℝ))⁻¹) ^ 30) (by positivity)
    (fun c _ => (differentiableOn_const (-c)).mul ((differentiableOn_rC (by omega) hs₀ hR₀_le).pow 30))
    (fun s _ => differentiableOn_id.neg.mul (differentiableOn_const _))
    (fun s c _ _ => by
      rw [rC_ofReal]
      simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal])
    (fun s hs c hc => by
      have hr := norm_rC_le_inv (by omega : 1 ≤ N) hs₀ hR₀_le hs
      have hc_le : ‖c‖ ≤ |c₀| + 1 := by
        have h1 : ‖c - (c₀ : ℂ)‖ < R₀ := by simpa [mem_ball, dist_eq_norm] using hc
        have h2 : ‖c‖ ≤ ‖c - (c₀ : ℂ)‖ + ‖(c₀ : ℂ)‖ := by simpa using norm_add_le (c - (c₀ : ℂ)) (c₀ : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at h2
        linarith
      rw [norm_mul, norm_neg, norm_pow]
      exact mul_le_mul hc_le (pow_le_pow_left₀ (norm_nonneg _) hr 30) (by positivity) (by positivity))

lemma v2Sys1_wnorm_le (N : ℕ) (hN : 20 ≤ N) {s₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (c₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) :
    (v2Sys1 N hN hs₀ c₀ hR₀ hR₀_le).wnorm ≤ (|c₀| + 1) * ((2 * (N : ℝ))⁻¹) ^ 30 :=
  WPoly.wnorm_ofHolo0_le _ _ _ _ _ _ _ _ _ _

lemma v2Sys1_eval_real (N : ℕ) (hN : 20 ≤ N) {s₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (c₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) (θ φ s c : ℝ) :
    ((v2Sys1 N hN hs₀ c₀ hR₀ hR₀_le).eval (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).re =
      -c * ((2 * (N : ℝ) + s)⁻¹) ^ 30 := by
  unfold v2Sys1
  rw [WPoly.eval_ofHolo0, rC_ofReal]
  have heq : -(c : ℂ) * (((2 * (N : ℝ) + s)⁻¹ : ℝ) : ℂ) ^ 30 =
      ((-c * ((2 * (N : ℝ) + s)⁻¹) ^ 30 : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.ofReal_re]

/-- Scaling ratio `((2N) / (2N + s))^30 = (rC N s / (2N)⁻¹)^30`. -/
noncomputable def scaleRatio (N : ℕ) (s : ℂ) : ℂ :=
  (2 * (N : ℂ) / (2 * (N : ℂ) + s)) ^ 30

lemma scaleRatio_differentiableOn {N : ℕ} (hN : 1 ≤ N) {s₀ R₀ : ℝ}
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀_le : R₀ ≤ 1 / 168) :
    DifferentiableOn ℂ (scaleRatio N) (ball (s₀ : ℂ) R₀) :=
  ((differentiableOn_const _).div ((differentiableOn_const _).add differentiableOn_id)
    (fun _s hs => two_N_add_s_ne_zero hN hs₀ hR₀_le hs)).pow 30

lemma scaleRatio_tendstoUniformlyOn {s₀ R₀ : ℝ}
    (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14) (hR₀_le : R₀ ≤ 1 / 168) :
    TendstoUniformlyOn (fun (N : ℕ) (s : ℂ) => scaleRatio N s) (fun _ => (1 : ℂ)) atTop (ball (s₀ : ℂ) R₀) := by
  -- First show 2N / (2N + s) → 1 uniformly on ball s₀ R₀, then take 30th power
  have hbase : TendstoUniformlyOn (fun (N : ℕ) (s : ℂ) => 2 * (N : ℂ) / (2 * (N : ℂ) + s))
      (fun _ => (1 : ℂ)) atTop (ball (s₀ : ℂ) R₀) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN s hs => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN_gt : 1 / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
    have hden : 2 * (N : ℂ) + s ≠ 0 := two_N_add_s_ne_zero hN1 hs₀ hR₀_le hs
    have ⟨hs_pos, hs_lt1, hs_im⟩ := mem_ball_s0_coords hs₀ hR₀_le hs
    have hs_norm : ‖s‖ ≤ 2 := by
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 1 + 1 / 168 := by rw [abs_of_pos hs_pos]; linarith
        _ ≤ 2 := by norm_num
    rw [dist_comm, dist_eq_norm]
    have hsub : 2 * (N : ℂ) / (2 * (N : ℂ) + s) - 1 = -s / (2 * (N : ℂ) + s) := by
      field_simp [hden]; ring
    rw [hsub, norm_div, norm_neg]
    have hden_ge := norm_two_N_add_s_ge (N := N) hs₀ hR₀_le hs
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    calc ‖s‖ / ‖2 * (N : ℂ) + s‖ ≤ 2 / (2 * (N : ℝ)) := by
          exact div_le_div₀ (by norm_num) hs_norm (by positivity) hden_ge
      _ = 1 / (N : ℝ) := by field_simp [ne_of_gt hNpos]
      _ < ε := (div_lt_iff₀ hNpos).mpr ((div_lt_iff₀ hε).mp hN_gt |>.trans_eq (mul_comm _ _))
  -- For ‖z - 1‖ ≤ δ ≤ 1, ‖z^30 - 1‖ ≤ 30 * 2^29 * ‖z - 1‖
  rw [Metric.tendstoUniformlyOn_iff] at hbase ⊢
  intro ε hε
  let C : ℝ := 30 * 2 ^ 29
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  filter_upwards [hbase (min 1 (ε / C)) (lt_min one_pos (div_pos hε hC_pos))] with N hN s hs
  have h1 : ‖2 * (N : ℂ) / (2 * (N : ℂ) + s) - 1‖ < min 1 (ε / C) := by
    have h := hN s hs; rwa [dist_comm, dist_eq_norm] at h
  have hlt1 : ‖2 * (N : ℂ) / (2 * (N : ℂ) + s) - 1‖ < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
  have hltε : ‖2 * (N : ℂ) / (2 * (N : ℂ) + s) - 1‖ < ε / C := lt_of_lt_of_le h1 (min_le_right _ _)
  set z : ℂ := 2 * (N : ℂ) / (2 * (N : ℂ) + s)
  have hz_le2 : ‖z‖ ≤ 2 := by
    have := norm_add_le (z - 1) 1
    simp only [sub_add_cancel, norm_one] at this
    linarith
  have hpow_sub : z ^ 30 - 1 = (z - 1) * ∑ i ∈ Finset.range 30, z ^ i := by
    have := geom_sum_mul z 30
    rw [mul_comm]; exact this.symm
  rw [dist_comm, dist_eq_norm]
  change ‖z ^ 30 - 1‖ < ε
  rw [hpow_sub, norm_mul]
  have hsum_le : ‖∑ i ∈ Finset.range 30, z ^ i‖ ≤ C := by
    calc ‖∑ i ∈ Finset.range 30, z ^ i‖
        ≤ ∑ i ∈ Finset.range 30, ‖z ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range 30, (2 : ℝ) ^ 29 := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [norm_pow]
          have hi29 : i ≤ 29 := by rw [Finset.mem_range] at hi; omega
          calc ‖z‖ ^ i ≤ 2 ^ i := pow_le_pow_left₀ (norm_nonneg _) hz_le2 i
            _ ≤ 2 ^ 29 := pow_le_pow_right₀ (by norm_num) hi29
      _ = C := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; dsimp only [C]; norm_num
  calc ‖z - 1‖ * ‖∑ i ∈ Finset.range 30, z ^ i‖
      ≤ ‖z - 1‖ * C := mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hltε hC_pos
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hC_pos)

/-- Helper: product of two locally uniformly convergent sequences of holomorphic functions
converges locally uniformly with all `iteratedDeriv k`. -/
private lemma tendstoLocallyUniformlyOn_mul_holo {U : Set ℂ} (hU : IsOpen U)
    {f g : ℕ → ℂ → ℂ} {f₀ g₀ : ℂ → ℂ}
    (hf_diff : ∀ᶠ N in atTop, DifferentiableOn ℂ (f N) U)
    (hg_diff : ∀ᶠ N in atTop, DifferentiableOn ℂ (g N) U)
    (hf : TendstoLocallyUniformlyOn f f₀ atTop U)
    (hg : TendstoLocallyUniformlyOn g g₀ atTop U) :
    ∀ k : ℕ, TendstoLocallyUniformlyOn (fun N s => iteratedDeriv k (fun z => f N z * g N z) s)
      (iteratedDeriv k (fun z => f₀ z * g₀ z)) atTop U := by
  have hmul_diff : ∀ᶠ N in atTop, DifferentiableOn ℂ (fun z => f N z * g N z) U := by
    filter_upwards [hf_diff, hg_diff] with N h1 h2 using h1.mul h2
  have hf₀_cont : ContinuousOn f₀ U :=
    (hf.differentiableOn hf_diff hU).continuousOn
  have hg₀_cont : ContinuousOn g₀ U :=
    (hg.differentiableOn hg_diff hU).continuousOn
  have hmul_loc : TendstoLocallyUniformlyOn (fun N z => f N z * g N z) (fun z => f₀ z * g₀ z) atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
    intro K hK_sub hK_comp
    have hfu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hf K hK_sub hK_comp
    have hgu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hg K hK_sub hK_comp
    -- Both f₀ and g₀ are bounded on compact K
    obtain ⟨Mf, hMf⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ‖f₀ z‖ ≤ M := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, le_rfl, fun _ h => h.elim⟩
      · obtain ⟨z₀, _, hmax⟩ := hK_comp.exists_isMaxOn hne (hf₀_cont.mono hK_sub).norm
        exact ⟨‖f₀ z₀‖, norm_nonneg _, fun z hz => hmax hz⟩
    obtain ⟨Mg, hMg⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K, ‖g₀ z‖ ≤ M := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, le_rfl, fun _ h => h.elim⟩
      · obtain ⟨z₀, _, hmax⟩ := hK_comp.exists_isMaxOn hne (hg₀_cont.mono hK_sub).norm
        exact ⟨‖g₀ z₀‖, norm_nonneg _, fun z hz => hmax hz⟩
    rw [Metric.tendstoUniformlyOn_iff] at hfu hgu ⊢
    intro ε hε
    let B : ℝ := Mf + Mg + 1
    have hB : 0 < B := by dsimp only [B]; linarith [hMf.1, hMg.1]
    filter_upwards [hfu (min 1 (ε / (2 * B))) (lt_min one_pos (by positivity)),
      hgu (ε / (2 * B)) (by positivity)] with N hfN hgN z hz
    have h1 : ‖f N z - f₀ z‖ < min 1 (ε / (2 * B)) := by simpa [dist_comm, dist_eq_norm] using hfN z hz
    have h1_a : ‖f N z - f₀ z‖ < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
    have h1_b : ‖f N z - f₀ z‖ < ε / (2 * B) := lt_of_lt_of_le h1 (min_le_right _ _)
    have h2 : ‖g N z - g₀ z‖ < ε / (2 * B) := by simpa [dist_comm, dist_eq_norm] using hgN z hz
    have hfN_bd : ‖f N z‖ ≤ Mf + 1 := by
      have := norm_add_le (f N z - f₀ z) (f₀ z)
      simp only [sub_add_cancel] at this
      linarith [hMf.2 z hz]
    rw [dist_comm, dist_eq_norm]
    have hsplit : f N z * g N z - f₀ z * g₀ z =
        f N z * (g N z - g₀ z) + (f N z - f₀ z) * g₀ z := by ring
    rw [hsplit]
    calc ‖f N z * (g N z - g₀ z) + (f N z - f₀ z) * g₀ z‖
        ≤ ‖f N z‖ * ‖g N z - g₀ z‖ + ‖f N z - f₀ z‖ * ‖g₀ z‖ := by
          simpa only [norm_mul] using norm_add_le (f N z * (g N z - g₀ z)) ((f N z - f₀ z) * g₀ z)
      _ ≤ (Mf + 1) * ‖g N z - g₀ z‖ + ‖f N z - f₀ z‖ * Mg := by
          gcongr; exact hMg.2 z hz
      _ < (Mf + 1) * (ε / (2 * B)) + (ε / (2 * B)) * (Mg + 1) := by
          have hA : (Mf + 1) * ‖g N z - g₀ z‖ < (Mf + 1) * (ε / (2 * B)) :=
            mul_lt_mul_of_pos_left h2 (by linarith [hMf.1])
          have hB' : ‖f N z - f₀ z‖ * Mg ≤ ‖f N z - f₀ z‖ * (Mg + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
          have hC' : ‖f N z - f₀ z‖ * (Mg + 1) < (ε / (2 * B)) * (Mg + 1) :=
            mul_lt_mul_of_pos_right h1_b (by linarith [hMg.1])
          linarith
      _ = (Mf + Mg + 2) * (ε / (2 * B)) := by ring
      _ ≤ (2 * B) * (ε / (2 * B)) := by
          have : Mf + Mg + 2 ≤ 2 * B := by dsimp only [B]; linarith [hMf.1, hMg.1]
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  intro k
  exact tendstoLocallyUniformlyOn_iteratedDeriv hU hmul_diff hmul_loc k

/-- System 1 second-order radial drift `A_2^s` (complexified). -/
noncomputable def A2s_1 (N : ℕ) (s c : ℂ) : ℂ :=
  -(c * (rC N s) ^ 30) - (1 / 4 : ℂ) * (rC N s) ^ 30 * SeriesLimits.altSumN N s

/-- Scaling sequence `μ_N = ((2N)⁻¹)^30`. -/
noncomputable def muN (N : ℕ) : ℝ :=
  ((2 * (N : ℝ))⁻¹) ^ 30

/-- Complexified Section 2b limiting radial drift `F_alt`. -/
noncomputable def F_altC (c s : ℂ) : ℂ :=
  -2 * (Real.pi : ℂ) *
    (c + ((Real.pi * Real.exp (-2) : ℝ) : ℂ) / (4 * Complex.sin ((Real.pi : ℂ) * s)))

lemma F_altC_ofReal (c s : ℝ) :
    F_altC (c : ℂ) (s : ℂ) = (SeriesLimits.F_alt c s : ℂ) := by
  unfold F_altC SeriesLimits.F_alt
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
  push_cast; ring

/-- System 1 drift `2π A_2^s / μ_N` converges uniformly with all `(k, l)` mixed `(s, c)`-derivatives
on compact subdiscs `K_s ⊆ ball s₀ (1/168)` and bounded `c`-discs `ball c₀ R_c` to `F_altC`. -/
theorem sys1_drift_tendsto {s₀ : ℝ} (hs₀ : s₀ = 13 / 14 ∨ s₀ = 1 / 14)
    (c₀ : ℝ) {R_c : ℝ} {K_s : Set ℂ} (hK_sub : K_s ⊆ ball (s₀ : ℂ) (1 / 168))
    (hK_comp : IsCompact K_s) (k l : ℕ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (p : ℂ × ℂ) =>
        iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
          2 * (Real.pi : ℂ) * A2s_1 N s c / (muN N : ℂ)) p.1) p.2)
      (fun p : ℂ × ℂ =>
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_altC c s) p.1) p.2)
      atTop (K_s ×ˢ ball (c₀ : ℂ) R_c) := by
  have hs0_pos : 0 < s₀ := by rcases hs₀ with rfl | rfl <;> norm_num
  have hs0_lt1 : s₀ < 1 := by rcases hs₀ with rfl | rfl <;> norm_num
  have hδ1 : (1 / 168 : ℝ) < min s₀ (1 - s₀) / 2 := by
    rcases hs₀ with rfl | rfl <;> norm_num
  -- Affine decomposition: 2π A2s_1 N s c / μ_N = c * P_N(s) + Q_N(s) for N ≥ 1
  let P : ℕ → ℂ → ℂ := fun N s => -2 * (Real.pi : ℂ) * scaleRatio N s
  let P0 : ℂ → ℂ := fun _ => -2 * (Real.pi : ℂ)
  let Q : ℕ → ℂ → ℂ := fun N s =>
    -((Real.pi : ℂ) / 2) * (scaleRatio N s * SeriesLimits.altSumN N s)
  let Q0 : ℂ → ℂ := fun s =>
    -((Real.pi : ℂ) / 2) * (1 * (((Real.pi * Real.exp (-2) : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s)))
  have hdecomp : ∀ N ≥ 1, ∀ s c : ℂ,
      2 * (Real.pi : ℂ) * A2s_1 N s c / (muN N : ℂ) = c * P N s + Q N s := by
    intro N hN s c
    have hNne : (2 * (N : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 2 * (N : ℝ) := by positivity
      exact_mod_cast ne_of_gt this
    have hmu_eq : (rC N s) ^ 30 / (muN N : ℂ) = scaleRatio N s := by
      unfold rC muN scaleRatio
      push_cast
      rw [div_pow, one_pow, inv_pow, div_inv_eq_mul, div_pow]
      ring
    unfold A2s_1
    dsimp only [P, Q]
    calc 2 * (Real.pi : ℂ) * (-(c * (rC N s) ^ 30) - (1 / 4 : ℂ) * (rC N s) ^ 30 * altSumN N s) / (muN N : ℂ)
        = c * (-2 * (Real.pi : ℂ) * ((rC N s) ^ 30 / (muN N : ℂ))) +
            -((Real.pi : ℂ) / 2) * (((rC N s) ^ 30 / (muN N : ℂ)) * altSumN N s) := by ring
      _ = c * (-2 * (Real.pi : ℂ) * scaleRatio N s) +
            -((Real.pi : ℂ) / 2) * (scaleRatio N s * altSumN N s) := by rw [hmu_eq]
  have hdecomp0 : ∀ s c : ℂ, F_altC c s = c * P0 s + Q0 s := fun s c => by
    unfold F_altC; dsimp only [P0, Q0]; ring
  -- Locally uniform convergence of iteratedDeriv k (P N) and iteratedDeriv k (Q N)
  have hP_diff : ∀ᶠ N in atTop, DifferentiableOn ℂ (scaleRatio N) (ball (s₀ : ℂ) (1 / 168)) :=
    Filter.eventually_atTop.mpr ⟨1, fun N hN => scaleRatio_differentiableOn hN hs₀ le_rfl⟩
  have hP_loc : TendstoLocallyUniformlyOn (fun N s => scaleRatio N s) (fun _ => (1 : ℂ))
      atTop (ball (s₀ : ℂ) (1 / 168)) :=
    (scaleRatio_tendstoUniformlyOn hs₀ le_rfl).tendstoLocallyUniformlyOn
  have hPk_loc : TendstoLocallyUniformlyOn (fun N s => iteratedDeriv k (P N) s)
      (iteratedDeriv k P0) atTop (ball (s₀ : ℂ) (1 / 168)) := by
    refine tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball
      (hP_diff.mono fun N hN => (differentiableOn_const _).mul hN) ?_ k
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hK1 _hK2
    have hu := (scaleRatio_tendstoUniformlyOn hs₀ le_rfl).mono hK1
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    have h2pi : 0 < ‖(-2 * (Real.pi : ℂ))‖ := by
      rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      positivity
    filter_upwards [hu (ε / ‖(-2 * (Real.pi : ℂ))‖) (div_pos hε h2pi)] with N hN s hs
    have hs_lt := hN s hs
    rw [dist_comm, dist_eq_norm] at hs_lt ⊢
    show ‖(-2 * (Real.pi : ℂ)) * scaleRatio N s - (-2 * (Real.pi : ℂ))‖ < ε
    have hsub : -2 * (Real.pi : ℂ) * scaleRatio N s - (-2 * (Real.pi : ℂ)) =
        (-2 * (Real.pi : ℂ)) * (scaleRatio N s - 1) := by ring
    rw [hsub, norm_mul]
    calc ‖(-2 * (Real.pi : ℂ))‖ * ‖scaleRatio N s - 1‖
        < ‖(-2 * (Real.pi : ℂ))‖ * (ε / ‖(-2 * (Real.pi : ℂ))‖) := mul_lt_mul_of_pos_left hs_lt h2pi
      _ = ε := mul_div_cancel₀ ε (ne_of_gt h2pi)
  obtain ⟨N₁, hA_diff⟩ := altSumN_differentiableOn hs0_pos hs0_lt1 (by norm_num : (0 : ℝ) < 1 / 168) hδ1
  have hA_loc : TendstoLocallyUniformlyOn altSumN
      (fun s => ((Real.pi * Real.exp (-2) : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s))
      atTop (ball (s₀ : ℂ) (1 / 168)) :=
    ((altSumN_tendstoUniformlyOn hs0_pos hs0_lt1 (by norm_num : (0 : ℝ) < 1 / 168) hδ1).mono
      ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hprod_k := tendstoLocallyUniformlyOn_mul_holo isOpen_ball hP_diff
    (Filter.eventually_atTop.mpr ⟨N₁, hA_diff⟩) hP_loc hA_loc k
  have hQk_loc : TendstoLocallyUniformlyOn (fun N s => iteratedDeriv k (Q N) s)
      (iteratedDeriv k Q0) atTop (ball (s₀ : ℂ) (1 / 168)) := by
    have hrewN : ∀ N s, iteratedDeriv k (Q N) s =
        -((Real.pi : ℂ) / 2) * iteratedDeriv k (fun z => scaleRatio N z * altSumN N z) s := fun N s => by
      dsimp only [Q]; exact iteratedDeriv_const_mul_field _ _
    have hrew0 : ∀ s, iteratedDeriv k Q0 s =
        -((Real.pi : ℂ) / 2) * iteratedDeriv k
          (fun z => 1 * (((Real.pi * Real.exp (-2) : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * z))) s := fun s => by
      dsimp only [Q0]; exact iteratedDeriv_const_mul_field _ _
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball] at hprod_k ⊢
    intro K hK1 hK2
    have hu := hprod_k K hK1 hK2
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    have hcpos : 0 < ‖-((Real.pi : ℂ) / 2)‖ := by
      rw [norm_neg, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_ofNat]
      positivity
    filter_upwards [hu (ε / ‖-((Real.pi : ℂ) / 2)‖) (div_pos hε hcpos)] with N hN s hs
    have hs_lt := hN s hs
    rw [dist_comm, dist_eq_norm] at hs_lt ⊢
    rw [hrewN, hrew0, ← mul_sub, norm_mul]
    calc ‖-((Real.pi : ℂ) / 2)‖ * ‖_‖
        < ‖-((Real.pi : ℂ) / 2)‖ * (ε / ‖-((Real.pi : ℂ) / 2)‖) := mul_lt_mul_of_pos_left hs_lt hcpos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hcpos)
  have hPk_unif : TendstoUniformlyOn (fun N s => iteratedDeriv k (P N) s) (iteratedDeriv k P0) atTop K_s :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hPk_loc K_s hK_sub hK_comp
  have hQk_unif : TendstoUniformlyOn (fun N s => iteratedDeriv k (Q N) s) (iteratedDeriv k Q0) atTop K_s :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hQk_loc K_s hK_sub hK_comp
  -- Express iteratedDeriv k in s as c * iteratedDeriv k (P N) s + iteratedDeriv k (Q N) s
  have hiter_s_N : ∀ᶠ N in atTop, ∀ s ∈ K_s, ∀ c : ℂ,
      iteratedDeriv k (fun z => 2 * (Real.pi : ℂ) * A2s_1 N z c / (muN N : ℂ)) s =
      c * iteratedDeriv k (P N) s + iteratedDeriv k (Q N) s := by
    filter_upwards [Filter.eventually_ge_atTop (max N₁ 1)] with N hN s hs c
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hs_in : s ∈ ball (s₀ : ℂ) (1 / 168) := hK_sub hs
    have hfun : (fun z => 2 * (Real.pi : ℂ) * A2s_1 N z c / (muN N : ℂ)) =
        (fun z => c * P N z) + Q N := funext fun z => hdecomp N hN1 z c
    rw [hfun]
    have hP_cd : ContDiffAt ℂ k (P N) s :=
      (((differentiableOn_const _).mul (scaleRatio_differentiableOn hN1 hs₀ le_rfl)).contDiffOn
        isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hs_in) |>.of_le le_top
    have hQ_cd : ContDiffAt ℂ k (Q N) s :=
      (((differentiableOn_const _).mul ((scaleRatio_differentiableOn hN1 hs₀ le_rfl).mul
        (hA_diff N hNN1))).contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hs_in) |>.of_le le_top
    rw [iteratedDeriv_add (contDiffAt_const.mul hP_cd) hQ_cd, iteratedDeriv_const_mul_field]
  have hiter_s_0 : ∀ s ∈ K_s, ∀ c : ℂ,
      iteratedDeriv k (fun z => F_altC c z) s =
      c * iteratedDeriv k P0 s + iteratedDeriv k Q0 s := by
    intro s hs c
    have hs_in : s ∈ ball (s₀ : ℂ) (1 / 168) := hK_sub hs
    have hfun : (fun z => F_altC c z) = (fun z => c * P0 z) + Q0 := funext fun z => hdecomp0 z c
    rw [hfun]
    have hQ0_diff : DifferentiableOn ℂ Q0 (ball (s₀ : ℂ) (1 / 168)) := by
      refine (differentiableOn_const _).mul ((differentiableOn_const _).mul
        ((differentiableOn_const _).div (Complex.differentiable_sin.comp
          (differentiable_id.const_mul _)).differentiableOn fun z hz => ?_))
      have ⟨hz0, hz1, _⟩ := mem_ball_s0_coords hs₀ le_rfl hz
      intro hsin
      rw [Complex.sin_eq_zero_iff] at hsin
      obtain ⟨m, hm⟩ := hsin
      have hre := congrArg Complex.re hm
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.intCast_re, Complex.intCast_im] at hre
      have hmz : z.re = (m : ℝ) := mul_left_cancel₀ (ne_of_gt Real.pi_pos) (by linarith)
      have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1 : (m : ℝ) < 1 := by linarith
      have : (0 : ℤ) < m := by exact_mod_cast hm0
      have : m < (1 : ℤ) := by exact_mod_cast hm1
      omega
    have hP0_cd : ContDiffAt ℂ k P0 s := contDiffAt_const
    have hQ0_cd : ContDiffAt ℂ k Q0 s :=
      (hQ0_diff.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hs_in) |>.of_le le_top
    rw [iteratedDeriv_add (contDiffAt_const.mul hP0_cd) hQ0_cd, iteratedDeriv_const_mul_field]
  -- Now split by l = 0, l = 1, l ≥ 2!
  rcases l with _ | _ | l'
  · -- l = 0
    rw [Metric.tendstoUniformlyOn_iff] at hPk_unif hQk_unif ⊢
    intro ε hε
    let Rc : ℝ := |c₀| + max R_c 0 + 1
    have hRc : 0 < Rc := by dsimp only [Rc]; positivity
    filter_upwards [hiter_s_N, hPk_unif (ε / (2 * Rc)) (by positivity),
      hQk_unif (ε / 2) (by positivity)] with N hdecN hPN hQN p hp
    rcases hp with ⟨hps, hpc⟩
    simp only [iteratedDeriv_zero]
    rw [hdecN p.1 hps p.2, hiter_s_0 p.1 hps p.2, dist_comm, dist_eq_norm]
    have hpc_bd : ‖p.2‖ ≤ Rc := by
      have h1 : ‖p.2 - (c₀ : ℂ)‖ < R_c := by simpa [mem_ball, dist_eq_norm] using hpc
      have h2 : ‖p.2‖ ≤ ‖p.2 - (c₀ : ℂ)‖ + ‖(c₀ : ℂ)‖ := by simpa using norm_add_le (p.2 - (c₀ : ℂ)) (c₀ : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      dsimp only [Rc]; linarith [le_max_left R_c 0]
    have h1 : ‖iteratedDeriv k (P N) p.1 - iteratedDeriv k P0 p.1‖ < ε / (2 * Rc) := by
      have := hPN p.1 hps; rwa [dist_comm, dist_eq_norm] at this
    have h2 : ‖iteratedDeriv k (Q N) p.1 - iteratedDeriv k Q0 p.1‖ < ε / 2 := by
      have := hQN p.1 hps; rwa [dist_comm, dist_eq_norm] at this
    have hsub : (p.2 * iteratedDeriv k (P N) p.1 + iteratedDeriv k (Q N) p.1) -
        (p.2 * iteratedDeriv k P0 p.1 + iteratedDeriv k Q0 p.1) =
        p.2 * (iteratedDeriv k (P N) p.1 - iteratedDeriv k P0 p.1) +
        (iteratedDeriv k (Q N) p.1 - iteratedDeriv k Q0 p.1) := by ring
    rw [hsub]
    calc ‖_‖ ≤ ‖p.2‖ * ‖iteratedDeriv k (P N) p.1 - iteratedDeriv k P0 p.1‖ +
            ‖iteratedDeriv k (Q N) p.1 - iteratedDeriv k Q0 p.1‖ := by
          simpa only [norm_mul] using norm_add_le (p.2 * (iteratedDeriv k (P N) p.1 - iteratedDeriv k P0 p.1))
            (iteratedDeriv k (Q N) p.1 - iteratedDeriv k Q0 p.1)
      _ ≤ Rc * ‖iteratedDeriv k (P N) p.1 - iteratedDeriv k P0 p.1‖ +
            ‖iteratedDeriv k (Q N) p.1 - iteratedDeriv k Q0 p.1‖ := by gcongr
      _ < Rc * (ε / (2 * Rc)) + ε / 2 := by
          have := mul_lt_mul_of_pos_left h1 hRc; linarith
      _ = ε := by field_simp [ne_of_gt hRc]; ring
  · -- l = 1
    rw [Metric.tendstoUniformlyOn_iff] at hPk_unif ⊢
    intro ε hε
    filter_upwards [hiter_s_N, hPk_unif ε hε] with N hdecN hPN p hp
    rcases hp with ⟨hps, _⟩
    have hfnN : (fun c => iteratedDeriv k (fun s => 2 * (Real.pi : ℂ) * A2s_1 N s c / (muN N : ℂ)) p.1) =
        fun c => c * iteratedDeriv k (P N) p.1 + iteratedDeriv k (Q N) p.1 :=
      funext fun c => hdecN p.1 hps c
    have hfn0 : (fun c => iteratedDeriv k (fun s => F_altC c s) p.1) =
        fun c => c * iteratedDeriv k P0 p.1 + iteratedDeriv k Q0 p.1 :=
      funext fun c => hiter_s_0 p.1 hps c
    rw [hfnN, hfn0, iteratedDeriv_one, iteratedDeriv_one]
    have hdN : HasDerivAt (fun c : ℂ => c * iteratedDeriv k (P N) p.1 + iteratedDeriv k (Q N) p.1)
        (iteratedDeriv k (P N) p.1) p.2 := by
      simpa using ((hasDerivAt_id p.2).mul_const (iteratedDeriv k (P N) p.1)).add_const (iteratedDeriv k (Q N) p.1)
    have hd0 : HasDerivAt (fun c : ℂ => c * iteratedDeriv k P0 p.1 + iteratedDeriv k Q0 p.1)
        (iteratedDeriv k P0 p.1) p.2 := by
      simpa using ((hasDerivAt_id p.2).mul_const (iteratedDeriv k P0 p.1)).add_const (iteratedDeriv k Q0 p.1)
    rw [hdN.deriv, hd0.deriv]
    exact hPN p.1 hps
  · -- l = l' + 2 ≥ 2: both sides are identically 0!
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hiter_s_N] with N hdecN p hp
    rcases hp with ⟨hps, _⟩
    have hfnN : (fun c => iteratedDeriv k (fun s => 2 * (Real.pi : ℂ) * A2s_1 N s c / (muN N : ℂ)) p.1) =
        fun c => c * iteratedDeriv k (P N) p.1 + iteratedDeriv k (Q N) p.1 :=
      funext fun c => hdecN p.1 hps c
    have hfn0 : (fun c => iteratedDeriv k (fun s => F_altC c s) p.1) =
        fun c => c * iteratedDeriv k P0 p.1 + iteratedDeriv k Q0 p.1 :=
      funext fun c => hiter_s_0 p.1 hps c
    have hzero_aff : ∀ a b : ℂ, iteratedDeriv (l' + 2) (fun c : ℂ => c * a + b) p.2 = 0 := fun a b => by
      have hd1 : deriv (fun c : ℂ => c * a + b) = fun _ => a := funext fun c => by
        simp
      have hd2 : deriv (deriv (fun c : ℂ => c * a + b)) = fun _ => 0 := by
        rw [hd1]; ext c; exact deriv_const c a
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hd2]
      have h0 : ∀ m : ℕ, ∀ x : ℂ, iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) x = 0 := fun m => by
        induction m with
        | zero => intro x; simp
        | succ m ih => intro x; rw [iteratedDeriv_succ, show iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 from funext ih, deriv_const]
      exact h0 l' p.2
    rw [hfnN, hfn0, hzero_aff, hzero_aff, dist_self]
    exact hε

/-! ### Part 2: System 2 (`hopfPolyField`) `WPoly` Inputs, Real Evaluation, Wronskian, `F_cot` & `δφ₂` -/

/-- System 2 polynomial factor `M(r) = (1 - r^2)^2`. -/
noncomputable def M2C (N : ℕ) (s : ℂ) : ℂ :=
  (1 - (rC N s) ^ 2) ^ 2

/-- System 2 geometric decay base `a_2(r) = (1 + r)(1 - r)^2`. -/
noncomputable def a2C (N : ℕ) (s : ℂ) : ℂ :=
  (1 + rC N s) * (1 - rC N s) ^ 2

/-- System 2 denominator polynomial `b_2(r) = (1 + r - r^2)(2 - r - r^2 + r^3)`. -/
noncomputable def b2C (N : ℕ) (s : ℂ) : ℂ :=
  (1 + rC N s - (rC N s) ^ 2) * (2 - rC N s - (rC N s) ^ 2 + (rC N s) ^ 3)

lemma norm_a2C_le {N : ℕ} (hN : 40 ≤ N) {R₀ : ℝ} (hR₀_le : R₀ ≤ 1 / 168)
    {s : ℂ} (hs : s ∈ ball ((13 / 14 : ℝ) : ℂ) R₀) :
    ‖a2C N s‖ ≤ 1 - (2 * (N : ℝ))⁻¹ / 2 := by
  have h1 := norm_a1C_le_tight (by omega : 20 ≤ N) (Or.inl rfl) hR₀_le hs
  have hr := norm_rC_le_inv (by omega : 1 ≤ N) (Or.inl rfl) hR₀_le hs
  have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hdecomp : a2C N s = a1C N s + (rC N s) ^ 2 * (rC N s - 1) := by
    unfold a2C a1C; ring
  rw [hdecomp]
  have hr_le1 : ‖rC N s‖ ≤ 1 := hr.trans (inv_le_one_of_one_le₀ (by linarith))
  have hrm1 : ‖rC N s - 1‖ ≤ 2 := by
    calc ‖rC N s - 1‖ ≤ ‖rC N s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by rw [norm_one]; linarith
      _ = 2 := by norm_num
  have h2 : ‖(rC N s) ^ 2 * (rC N s - 1)‖ ≤ 2 * ((2 * (N : ℝ))⁻¹) ^ 2 := by
    rw [norm_mul, norm_pow]
    calc ‖rC N s‖ ^ 2 * ‖rC N s - 1‖ ≤ ((2 * (N : ℝ))⁻¹) ^ 2 * 2 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr 2) hrm1 (norm_nonneg _) (by positivity)
      _ = 2 * ((2 * (N : ℝ))⁻¹) ^ 2 := by ring
  have h3 : 2 * ((2 * (N : ℝ))⁻¹) ^ 2 ≤ 1 / (8 * (N : ℝ)) := by
    have heq : 2 * ((2 * (N : ℝ))⁻¹) ^ 2 = 1 / (2 * (N : ℝ) ^ 2) := by
      field_simp [ne_of_gt hNpos]
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h4 : (2 * (N : ℝ))⁻¹ / 2 = 2 / (8 * (N : ℝ)) := by
    field_simp [ne_of_gt hNpos]; norm_num
  calc ‖a1C N s + (rC N s) ^ 2 * (rC N s - 1)‖
      ≤ ‖a1C N s‖ + ‖(rC N s) ^ 2 * (rC N s - 1)‖ := norm_add_le _ _
    _ ≤ (1 - 3 / (8 * (N : ℝ))) + 1 / (8 * (N : ℝ)) := add_le_add h1 (h2.trans h3)
    _ = 1 - 2 / (8 * (N : ℝ)) := by ring
    _ = 1 - (2 * (N : ℝ))⁻¹ / 2 := by rw [← h4]

lemma norm_M2C_le {N : ℕ} (hN : 40 ≤ N) {R₀ : ℝ} (hR₀_le : R₀ ≤ 1 / 168)
    {s : ℂ} (hs : s ∈ ball ((13 / 14 : ℝ) : ℂ) R₀) :
    ‖M2C N s‖ ≤ 2 := by
  have hr := norm_rC_le_inv (by omega : 1 ≤ N) (Or.inl rfl) hR₀_le hs
  have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr_le : ‖rC N s‖ ≤ 1 / 80 := hr.trans (by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  unfold M2C
  rw [norm_pow]
  have h1 : ‖1 - (rC N s) ^ 2‖ ≤ 1 + (1 / 80 : ℝ) ^ 2 := by
    calc ‖1 - (rC N s) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖(rC N s) ^ 2‖ := norm_sub_le _ _
      _ = 1 + ‖rC N s‖ ^ 2 := by rw [norm_one, norm_pow]
      _ ≤ 1 + (1 / 80 : ℝ) ^ 2 := by gcongr
  calc ‖1 - (rC N s) ^ 2‖ ^ 2 ≤ (1 + (1 / 80 : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ 2 := by norm_num

lemma norm_b2C_ge_one {N : ℕ} (hN : 40 ≤ N) {R₀ : ℝ} (hR₀_le : R₀ ≤ 1 / 168)
    {s : ℂ} (hs : s ∈ ball ((13 / 14 : ℝ) : ℂ) R₀) :
    1 ≤ ‖b2C N s‖ := by
  have hr := norm_rC_le_inv (by omega : 1 ≤ N) (Or.inl rfl) hR₀_le hs
  have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr_le : ‖rC N s‖ ≤ 1 / 80 := hr.trans (by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  unfold b2C
  rw [norm_mul]
  have hf1 : (3 / 4 : ℝ) ≤ ‖1 + rC N s - (rC N s) ^ 2‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖rC N s - (rC N s) ^ 2‖ ≤ ‖1 + (rC N s - (rC N s) ^ 2)‖ := by
      have := norm_sub_le (1 + (rC N s - (rC N s) ^ 2)) (rC N s - (rC N s) ^ 2)
      simp only [add_sub_cancel_right] at this; linarith
    have hsmall : ‖rC N s - (rC N s) ^ 2‖ ≤ 1 / 4 := by
      calc ‖rC N s - (rC N s) ^ 2‖ ≤ ‖rC N s‖ + ‖(rC N s) ^ 2‖ := norm_sub_le _ _
        _ = ‖rC N s‖ + ‖rC N s‖ ^ 2 := by rw [norm_pow]
        _ ≤ 1 / 80 + (1 / 80) ^ 2 := by gcongr
        _ ≤ 1 / 4 := by norm_num
    rw [show 1 + rC N s - (rC N s) ^ 2 = 1 + (rC N s - (rC N s) ^ 2) by ring]
    rw [norm_one] at htri
    linarith
  have hf2 : (3 / 2 : ℝ) ≤ ‖2 - rC N s - (rC N s) ^ 2 + (rC N s) ^ 3‖ := by
    have htri : ‖(2 : ℂ)‖ - ‖rC N s + (rC N s) ^ 2 - (rC N s) ^ 3‖ ≤
        ‖2 - (rC N s + (rC N s) ^ 2 - (rC N s) ^ 3)‖ := by
      have := norm_add_le (2 - (rC N s + (rC N s) ^ 2 - (rC N s) ^ 3))
        (rC N s + (rC N s) ^ 2 - (rC N s) ^ 3)
      simp only [sub_add_cancel] at this; linarith
    have hsmall : ‖rC N s + (rC N s) ^ 2 - (rC N s) ^ 3‖ ≤ 1 / 2 := by
      calc ‖rC N s + (rC N s) ^ 2 - (rC N s) ^ 3‖
          ≤ ‖rC N s + (rC N s) ^ 2‖ + ‖(rC N s) ^ 3‖ := norm_sub_le _ _
        _ ≤ (‖rC N s‖ + ‖(rC N s) ^ 2‖) + ‖(rC N s) ^ 3‖ := by linarith [norm_add_le (rC N s) ((rC N s) ^ 2)]
        _ = ‖rC N s‖ + ‖rC N s‖ ^ 2 + ‖rC N s‖ ^ 3 := by rw [norm_pow, norm_pow]
        _ ≤ 1 / 80 + (1 / 80) ^ 2 + (1 / 80) ^ 3 := by gcongr
        _ ≤ 1 / 2 := by norm_num
    rw [show 2 - rC N s - (rC N s) ^ 2 + (rC N s) ^ 3 = 2 - (rC N s + (rC N s) ^ 2 - (rC N s) ^ 3) by ring]
    rw [Complex.norm_ofNat] at htri
    linarith
  calc (1 : ℝ) ≤ (3 / 4) * (3 / 2) := by norm_num
    _ ≤ ‖1 + rC N s - (rC N s) ^ 2‖ * ‖2 - rC N s - (rC N s) ^ 2 + (rC N s) ^ 3‖ :=
      mul_le_mul hf1 hf2 (by norm_num) (by linarith)

lemma differentiableOn_M2C {N : ℕ} (hN : 1 ≤ N) {R₀ : ℝ} (hR₀_le : R₀ ≤ 1 / 168) :
    DifferentiableOn ℂ (M2C N) (ball ((13 / 14 : ℝ) : ℂ) R₀) :=
  ((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_rC hN (Or.inl rfl) hR₀_le).pow 2)).pow 2

lemma differentiableOn_a2C {N : ℕ} (hN : 1 ≤ N) {R₀ : ℝ} (hR₀_le : R₀ ≤ 1 / 168) :
    DifferentiableOn ℂ (a2C N) (ball ((13 / 14 : ℝ) : ℂ) R₀) :=
  ((differentiableOn_const (1 : ℂ)).add (differentiableOn_rC hN (Or.inl rfl) hR₀_le)).mul
    (((differentiableOn_const (1 : ℂ)).sub (differentiableOn_rC hN (Or.inl rfl) hR₀_le)).pow 2)

lemma differentiableOn_b2C {N : ℕ} (hN : 1 ≤ N) {R₀ : ℝ} (hR₀_le : R₀ ≤ 1 / 168) :
    DifferentiableOn ℂ (b2C N) (ball ((13 / 14 : ℝ) : ℂ) R₀) := by
  have hr := differentiableOn_rC hN (Or.inl rfl) hR₀_le
  exact (((differentiableOn_const _).add hr).sub (hr.pow 2)).mul
    ((((differentiableOn_const _).sub hr).sub (hr.pow 2)).add (hr.pow 3))

lemma M2C_ofReal (N : ℕ) (s : ℝ) :
    M2C N (s : ℂ) = (((1 - ((2 * (N : ℝ) + s)⁻¹) ^ 2) ^ 2 : ℝ) : ℂ) := by
  unfold M2C; rw [rC_ofReal]; push_cast; rfl

lemma a2C_ofReal (N : ℕ) (s : ℝ) :
    a2C N (s : ℂ) = (((1 + (2 * (N : ℝ) + s)⁻¹) * (1 - (2 * (N : ℝ) + s)⁻¹) ^ 2 : ℝ) : ℂ) := by
  unfold a2C; rw [rC_ofReal]; push_cast; rfl

lemma b2C_ofReal (N : ℕ) (s : ℝ) :
    b2C N (s : ℂ) =
      ((((1 + (2 * (N : ℝ) + s)⁻¹ - ((2 * (N : ℝ) + s)⁻¹) ^ 2) *
        (2 - (2 * (N : ℝ) + s)⁻¹ - ((2 * (N : ℝ) + s)⁻¹) ^ 2 + ((2 * (N : ℝ) + s)⁻¹) ^ 3)) : ℝ) : ℂ) := by
  unfold b2C; rw [rC_ofReal]; push_cast; rfl

/-- System 2 first-order perturbation `hSys2 : WPoly (13/14) c₀ R₀ 1` (frequencies `j ∈ {-1, 1}`). -/
noncomputable def hSys2 (N : ℕ) (hN : 40 ≤ N) (c₀ : ℝ) {R₀ : ℝ}
    (_hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) : WPoly (13 / 14) c₀ R₀ 1 where
  coeff := fun n j s _c =>
    if j = 1 then
      -(1 / 2 : ℂ) * M2C N s * (rC N s) ^ 14 * (a2C N s) ^ n.natAbs * (1 + Complex.I * rC N s)
    else if j = -1 then
      -(1 / 2 : ℂ) * M2C N s * (rC N s) ^ 14 * (a2C N s) ^ n.natAbs * (1 - Complex.I * rC N s)
    else 0
  supp := fun _n j _s _c hj => by
    have h1 : j ≠ 1 := by omega
    have h2 : j ≠ -1 := by omega
    simp [h1, h2]
  holo_s := fun n j _c _hc => by
    have hr := differentiableOn_rC (by omega : 1 ≤ N) (Or.inl rfl) hR₀_le
    have hM := differentiableOn_M2C (by omega : 1 ≤ N) hR₀_le
    have ha := differentiableOn_a2C (by omega : 1 ≤ N) hR₀_le
    split_ifs
    · exact ((((differentiableOn_const _).mul hM).mul (hr.pow 14)).mul (ha.pow n.natAbs)).mul
        ((differentiableOn_const _).add ((differentiableOn_const _).mul hr))
    · exact ((((differentiableOn_const _).mul hM).mul (hr.pow 14)).mul (ha.pow n.natAbs)).mul
        ((differentiableOn_const _).sub ((differentiableOn_const _).mul hr))
    · exact differentiableOn_const 0
  holo_c := fun _n _j _s _hs => differentiableOn_const _
  real_symm := fun n j s _c _hs _hc => by
    have hna : (-n).natAbs = n.natAbs := Int.natAbs_neg n
    by_cases hj1 : j = 1
    · subst hj1
      simp only [show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, hna, rC_ofReal, M2C_ofReal, a2C_ofReal]
      simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat, map_pow, map_add,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    · by_cases hjm1 : j = -1
      · subst hjm1
        simp only [neg_neg, ↓reduceIte, show (-1 : ℤ) ≠ 1 by decide, hna, rC_ofReal, M2C_ofReal, a2C_ofReal]
        simp only [map_mul, map_neg, map_div₀, map_one, map_ofNat, map_pow, map_sub,
          Complex.conj_ofReal, Complex.conj_I]
        ring
      · have hnj1 : -j ≠ 1 := by omega
        have hnjm1 : -j ≠ -1 := by omega
        simp [hj1, hjm1, hnj1, hnjm1]
  maj := fun n j =>
    if j = 1 ∨ j = -1 then 2 * ((2 * (N : ℝ))⁻¹) ^ 14 * (1 - (2 * (N : ℝ))⁻¹ / 2) ^ n.natAbs else 0
  maj_nonneg := fun n j => by
    split_ifs
    · have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hq0 : 0 ≤ 1 - (2 * (N : ℝ))⁻¹ / 2 := by
        have : (2 * (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith
      positivity
    · exact le_rfl
  maj_supp := fun _n j hj => by
    have h : ¬(j = 1 ∨ j = -1) := by omega
    simp [h]
  maj_bound := fun n j s hs _c _hc => by
    have hr := norm_rC_le_inv (by omega : 1 ≤ N) (Or.inl rfl) hR₀_le hs
    have ha := norm_a2C_le hN hR₀_le hs
    have hM := norm_M2C_le hN hR₀_le hs
    have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hρ_le1 : (2 * (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hq_nn : 0 ≤ 1 - (2 * (N : ℝ))⁻¹ / 2 := by linarith
    have hf_plus : ‖1 + Complex.I * rC N s‖ ≤ 2 := by
      calc ‖1 + Complex.I * rC N s‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * rC N s‖ := norm_add_le _ _
        _ = 1 + ‖rC N s‖ := by rw [norm_one, norm_mul, Complex.norm_I, one_mul]
        _ ≤ 2 := by linarith
    have hf_minus : ‖1 - Complex.I * rC N s‖ ≤ 2 := by
      calc ‖1 - Complex.I * rC N s‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * rC N s‖ := norm_sub_le _ _
        _ = 1 + ‖rC N s‖ := by rw [norm_one, norm_mul, Complex.norm_I, one_mul]
        _ ≤ 2 := by linarith
    by_cases hj1 : j = 1
    · subst hj1
      simp only [↓reduceIte, true_or]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_one,
        Complex.norm_ofNat, norm_pow, norm_pow]
      calc (1 / 2 : ℝ) * ‖M2C N s‖ * ‖rC N s‖ ^ 14 * ‖a2C N s‖ ^ n.natAbs * ‖1 + Complex.I * rC N s‖
          ≤ (1 / 2 : ℝ) * 2 * ((2 * (N : ℝ))⁻¹) ^ 14 * (1 - (2 * (N : ℝ))⁻¹ / 2) ^ n.natAbs * 2 := by
            gcongr
        _ = 2 * ((2 * (N : ℝ))⁻¹) ^ 14 * (1 - (2 * (N : ℝ))⁻¹ / 2) ^ n.natAbs := by ring
    · by_cases hjm1 : j = -1
      · subst hjm1
        simp only [hj1, ↓reduceIte, or_true]
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_div, norm_one,
          Complex.norm_ofNat, norm_pow, norm_pow]
        calc (1 / 2 : ℝ) * ‖M2C N s‖ * ‖rC N s‖ ^ 14 * ‖a2C N s‖ ^ n.natAbs * ‖1 - Complex.I * rC N s‖
            ≤ (1 / 2 : ℝ) * 2 * ((2 * (N : ℝ))⁻¹) ^ 14 * (1 - (2 * (N : ℝ))⁻¹ / 2) ^ n.natAbs * 2 := by
              gcongr
          _ = 2 * ((2 * (N : ℝ))⁻¹) ^ 14 * (1 - (2 * (N : ℝ))⁻¹ / 2) ^ n.natAbs := by ring
      · simp [hj1, hjm1]
  geom_decay := by
    have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hρ_pos : 0 < (2 * (N : ℝ))⁻¹ := by positivity
    have hρ_le1 : (2 * (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨2 * ((2 * (N : ℝ))⁻¹) ^ 14, 1 - (2 * (N : ℝ))⁻¹ / 2, by positivity, by linarith,
      by linarith, fun n j => ?_⟩
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)

lemma hSys2_coeff_zero (N : ℕ) (hN : 40 ≤ N) (c₀ : ℝ) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) (n : ℤ) (s c : ℂ) :
    (hSys2 N hN c₀ hR₀ hR₀_le).coeff n 0 s c = 0 := by
  simp [hSys2]

lemma hSys2_wnorm_le (c₀ : ℝ) {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) :
    ∃ C₁' : ℝ, 0 < C₁' ∧ ∀ N (hN : 40 ≤ N),
      (hSys2 N hN c₀ hR₀ hR₀_le).wnorm ≤ C₁' * ((2 * (N : ℝ))⁻¹) ^ 13 := by
  refine ⟨16, by norm_num, fun N hN => ?_⟩
  unfold WPoly.wnorm hSys2
  dsimp only
  set ρ : ℝ := (2 * (N : ℝ))⁻¹
  set q : ℝ := 1 - ρ / 2
  have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_le1 : ρ ≤ 1 := by dsimp only [ρ]; exact inv_le_one_of_one_le₀ (by linarith)
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hinner : ∀ n : ℤ,
      ∑ j ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
        (if j = 1 ∨ j = -1 then 2 * ρ ^ 14 * q ^ n.natAbs else 0) =
      (4 * ρ ^ 14) * q ^ n.natAbs := fun n => by
    have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide,
      show (0 : ℤ) ≠ -1 by decide, or_self, or_true, true_or, ↓reduceIte]
    ring
  simp_rw [hinner, tsum_mul_left]
  have hsum_le := tsum_geom_int_le hq0 hq1
  have h1mq : 1 - q = ρ / 2 := by dsimp only [q]; ring
  rw [h1mq] at hsum_le
  calc 4 * ρ ^ 14 * ∑' n : ℤ, q ^ n.natAbs
      ≤ 4 * ρ ^ 14 * (2 / (ρ / 2)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 16 * ρ ^ 13 := by field_simp [ne_of_gt hρ_pos]; ring

/-- Exact real evaluation of `hSys2` matching the §6a System 2 single-Poisson-kernel formula. -/
theorem hSys2_eval_real (N : ℕ) (hN : 40 ≤ N) (c₀ : ℝ) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168)
    (θ φ s c : ℝ) (hs : (s : ℂ) ∈ ball ((13 / 14 : ℝ) : ℂ) R₀) :
    ((hSys2 N hN c₀ hR₀ hR₀_le).eval (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).re =
      (let r : ℝ := (2 * (N : ℝ) + s)⁻¹;
      let M : ℝ := (1 - r ^ 2) ^ 2;
      let a : ℝ := (1 + r) * (1 - r) ^ 2;
      -M * r ^ 14 * poissonKernel a (2 * θ) * (Real.cos (2 * φ) - r * Real.sin (2 * φ))) := by
  dsimp only
  set r : ℝ := (2 * (N : ℝ) + s)⁻¹
  set M : ℝ := (1 - r ^ 2) ^ 2
  set a : ℝ := (1 + r) * (1 - r) ^ 2
  have ⟨hs_pos, _, _⟩ := mem_ball_s0_coords (Or.inl rfl) hR₀_le hs
  rw [Complex.ofReal_re] at hs_pos
  have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := by dsimp only [r]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have ha_abs : |a| < 1 := by
    have h1 : 0 < a := by dsimp only [a]; positivity
    have h2 : a < 1 := by
      dsimp only [a]
      have : 1 - (1 + r) * (1 - r) ^ 2 = r * (1 + r - r ^ 2) := by ring
      nlinarith
    exact abs_lt.mpr ⟨by linarith, h2⟩
  have hterm : ∀ n : ℤ,
      ∑ j ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
        (hSys2 N hN c₀ hR₀ hR₀_le).coeff n j (s : ℂ) (c : ℂ) *
          Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (j : ℂ) * (φ : ℂ))) =
      (-(M : ℂ) * (r : ℂ) ^ 14 * ((Real.cos (2 * φ) : ℂ) - (r : ℂ) * (Real.sin (2 * φ) : ℂ))) *
        ((a : ℂ) ^ n.natAbs * Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ))) := by
    intro n
    have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [hSys2, show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide,
      show (0 : ℤ) ≠ -1 by decide, ↓reduceIte, zero_mul, zero_add, rC_ofReal, M2C_ofReal, a2C_ofReal]
    have hexp_pos : Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (1 : ℤ) * (φ : ℂ))) =
        Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) *
          Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_neg : Complex.exp (2 * Complex.I * ((n : ℂ) * (θ : ℂ) + (-1 : ℤ) * (φ : ℂ))) =
        Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) *
          Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_pos, hexp_neg]
    have hcos : Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) +
        Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I)) = 2 * (Real.cos (2 * φ) : ℂ) := by
      rw [Complex.exp_mul_I, show -(((2 * φ : ℝ) : ℂ) * Complex.I) = (((-(2 * φ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hsin : Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I)) = 2 * Complex.I * (Real.sin (2 * φ) : ℂ) := by
      rw [Complex.exp_mul_I, show -(((2 * φ : ℝ) : ℂ) * Complex.I) = (((-(2 * φ) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    change -(1 / 2 : ℂ) * (M : ℂ) * (r : ℂ) ^ 14 * (a : ℂ) ^ n.natAbs * (1 - Complex.I * (r : ℂ)) *
        (Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) *
          Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I))) +
      -(1 / 2 : ℂ) * (M : ℂ) * (r : ℂ) ^ 14 * (a : ℂ) ^ n.natAbs * (1 + Complex.I * (r : ℂ)) *
        (Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) *
          Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I)) = _
    have hcomb :
        (1 - Complex.I * (r : ℂ)) * Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I)) +
        (1 + Complex.I * (r : ℂ)) * Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) =
        2 * (Real.cos (2 * φ) : ℂ) - 2 * (r : ℂ) * (Real.sin (2 * φ) : ℂ) := by
      calc _ = (Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) +
                Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I))) +
              Complex.I * (r : ℂ) *
                (Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I))) := by ring
        _ = 2 * (Real.cos (2 * φ) : ℂ) +
              Complex.I * (r : ℂ) * (2 * Complex.I * (Real.sin (2 * φ) : ℂ)) := by rw [hcos, hsin]
        _ = 2 * (Real.cos (2 * φ) : ℂ) +
              (Complex.I * Complex.I) * (2 * (r : ℂ) * (Real.sin (2 * φ) : ℂ)) := by ring
        _ = 2 * (Real.cos (2 * φ) : ℂ) - 2 * (r : ℂ) * (Real.sin (2 * φ) : ℂ) := by
            rw [Complex.I_mul_I]; ring
    calc _ = -(1 / 2 : ℂ) * (M : ℂ) * (r : ℂ) ^ 14 * (a : ℂ) ^ n.natAbs *
            Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) *
            ((1 - Complex.I * (r : ℂ)) * Complex.exp (-(((2 * φ : ℝ) : ℂ) * Complex.I)) +
            (1 + Complex.I * (r : ℂ)) * Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I)) := by ring
      _ = -(1 / 2 : ℂ) * (M : ℂ) * (r : ℂ) ^ 14 * (a : ℂ) ^ n.natAbs *
            Complex.exp (Complex.I * (n : ℂ) * ((2 * θ : ℝ) : ℂ)) *
            (2 * (Real.cos (2 * φ) : ℂ) - 2 * (r : ℂ) * (Real.sin (2 * φ) : ℂ)) := by rw [hcomb]
      _ = _ := by ring
  have heval_c : (hSys2 N hN c₀ hR₀ hR₀_le).eval (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ) =
      ((-M * r ^ 14 * poissonKernel a (2 * θ) * (Real.cos (2 * φ) - r * Real.sin (2 * φ)) : ℝ) : ℂ) := by
    unfold WPoly.eval
    simp_rw [hterm, tsum_mul_left, ← poissonKernel_eq_tsum ha_abs (2 * θ)]
    push_cast; ring
  rw [heval_c, Complex.ofReal_re]

/-- Exact System 2 second-order Wronskian sum identity (`A_2^s` contribution from `∂_s h_2 · u_2`). -/
theorem hSys2_wronskian_sum (N : ℕ) (hN : 40 ≤ N) (c₀ : ℝ) {R₀ R₁ : ℝ}
    (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) (hlt : R₁ < R₀)
    {s c : ℂ} (hs : s ∈ ball ((13 / 14 : ℝ) : ℂ) R₁) :
    let h0 := hSys2 N hN c₀ hR₀ hR₀_le
    let h2 := h0.shrink hlt.le
    let h2_s := h0.dS hR₀ hlt
    let u2 := h2.solveL N (Or.inl rfl) (hlt.le.trans hR₀_le) (by omega)
    (h2_s.mul u2).coeff 0 0 s c =
      (1 / 4 : ℂ) * (M2C N s) ^ 2 * (rC N s) ^ 30 * SeriesLimits6a.singleSumN N s := by
  intro h0 h2 h2_s u2
  have hs0 : s ∈ ball ((13 / 14 : ℝ) : ℂ) R₀ := ball_subset_ball hlt.le hs
  have hden : 2 * (N : ℂ) + s ≠ 0 := two_N_add_s_ne_zero (by omega) (Or.inl rfl) hR₀_le hs0
  let bn : ℤ → ℂ → ℂ := fun m z =>
    -(1 / 2 : ℂ) * M2C N z * (rC N z) ^ 14 * (a2C N z) ^ m.natAbs * (1 + Complex.I * rC N z)
  let bnt : ℤ → ℂ → ℂ := fun m z =>
    -(1 / 2 : ℂ) * M2C N z * (rC N z) ^ 14 * (a2C N z) ^ m.natAbs * (1 - Complex.I * rC N z)
  have hbn_neg : ∀ m z, bn (-m) z = bn m z := fun m z => by simp [bn, Int.natAbs_neg]
  have hbnt_neg : ∀ m z, bnt (-m) z = bnt m z := fun m z => by simp [bnt, Int.natAbs_neg]
  have hterm : ∀ m : ℤ,
      ∑ l ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ), h2_s.coeff m l s c * u2.coeff (0 - m) (0 - l) s c =
      deriv (bn m) s * (bnt m s / (2 * Complex.I * (-(m : ℂ) - (2 * (N : ℂ) + s)))) +
      deriv (bnt m) s * (bn m s / (2 * Complex.I * (-(m : ℂ) + (2 * (N : ℂ) + s)))) := by
    intro m
    have hIcc : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [zero_sub, neg_neg]
    have hzero0 : h2_s.coeff m 0 s c = 0 := by
      dsimp only [h2_s, WPoly.dS]
      have heq : (fun z => h0.coeff m 0 z c) = fun _ => 0 :=
        funext fun z => hSys2_coeff_zero N hN c₀ hR₀ hR₀_le m z c
      rw [heq]; simp
    have h2s_pos : h2_s.coeff m 1 s c = deriv (bn m) s := by
      dsimp only [h2_s, WPoly.dS, h0, hSys2, bn]; simp
    have h2s_neg : h2_s.coeff m (-1) s c = deriv (bnt m) s := by
      dsimp only [h2_s, WPoly.dS, h0, hSys2, bnt]
      simp [show (-1 : ℤ) ≠ 1 by decide]
    have hu_pos : u2.coeff (-m) 1 s c = bn m s / (2 * Complex.I * (-(m : ℂ) + (2 * (N : ℂ) + s))) := by
      dsimp only [u2, WPoly.solveL, h2, WPoly.shrink, h0, hSys2]
      simp only [show ¬(-m = 0 ∧ (1 : ℤ) = 0) by omega, ↓reduceIte, Int.cast_neg, Int.cast_one,
        one_mul, Int.natAbs_neg]
      rfl
    have hu_neg : u2.coeff (-m) (-1) s c = bnt m s / (2 * Complex.I * (-(m : ℂ) - (2 * (N : ℂ) + s))) := by
      dsimp only [u2, WPoly.solveL, h2, WPoly.shrink, h0, hSys2]
      simp only [show ¬(-m = 0 ∧ (-1 : ℤ) = 0) by omega, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte,
        Int.cast_neg, Int.cast_one, neg_one_mul, Int.natAbs_neg]
      dsimp only [bnt]; ring
    rw [hzero0, zero_mul, zero_add, h2s_pos, h2s_neg, hu_pos, hu_neg, add_comm]
  have hsd_ge : ∀ m : ℤ, ∀ j : ℤ, j = 1 ∨ j = -1 →
      (1 / 28 : ℝ) ≤ ‖(m : ℂ) + (j : ℂ) * (2 * (N : ℂ) + s)‖ := fun m j hj => by
    have hne : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
    have hle6 : j.natAbs ≤ 6 := by rcases hj with rfl | rfl <;> decide
    exact smallDivisor_lower_bound (Or.inl rfl) N hne hle6 (ball_subset_ball (hlt.le.trans hR₀_le) hs)
  have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set q : ℝ := 1 - (2 * (N : ℝ))⁻¹ / 2
  have hq0 : 0 ≤ q := by
    have : (2 * (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    dsimp only [q]; linarith
  have hq1 : q < 1 := by
    have : 0 < (2 * (N : ℝ))⁻¹ := by positivity
    dsimp only [q]; linarith
  have hR1_pos : 0 < R₁ := lt_of_le_of_lt dist_nonneg (mem_ball.mp hs)
  have hbn_bd : ∀ m : ℤ, ‖bn m s‖ ≤ 2 * ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs := fun m => by
    have := h0.maj_bound m 1 s hs0 (c₀ : ℂ) (mem_ball_self hR₀)
    simpa [h0, hSys2, bn, q] using this
  have hbnt_bd : ∀ m : ℤ, ‖bnt m s‖ ≤ 2 * ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs := fun m => by
    have := h0.maj_bound m (-1) s hs0 (c₀ : ℂ) (mem_ball_self hR₀)
    simpa [h0, hSys2, bnt, show (-1 : ℤ) ≠ 1 by decide, q] using this
  have hdbn_bd : ∀ m : ℤ, ‖deriv (bn m) s‖ ≤ 2 * ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (R₀ - R₁) := fun m => by
    have := h2_s.maj_bound m 1 s hs (c₀ : ℂ) (mem_ball_self hR1_pos)
    simpa [h2_s, WPoly.dS, h0, hSys2, bn, q] using this
  have hdbnt_bd : ∀ m : ℤ, ‖deriv (bnt m) s‖ ≤ 2 * ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (R₀ - R₁) := fun m => by
    have := h2_s.maj_bound m (-1) s hs (c₀ : ℂ) (mem_ball_self hR1_pos)
    simpa [h2_s, WPoly.dS, h0, hSys2, bnt, show (-1 : ℤ) ≠ 1 by decide, q] using this
  have hRgap : 0 < R₀ - R₁ := sub_pos.mpr hlt
  have hsum_A : Summable (fun m : ℤ =>
      deriv (bn m) s * (bnt m s / (2 * Complex.I * (-(m : ℂ) - (2 * (N : ℂ) + s))))) := by
    let C := 14 * (2 * ((2 * (N : ℝ))⁻¹) ^ 14 / (R₀ - R₁)) * (2 * ((2 * (N : ℝ))⁻¹) ^ 14)
    refine Summable.of_norm_bounded (summable_geom_int (A := C) (by positivity) hq0 hq1) fun m => ?_
    have hden_norm : ‖2 * Complex.I * (-(m : ℂ) - (2 * (N : ℂ) + s))‖ = 2 * ‖-(m : ℂ) - (2 * (N : ℂ) + s)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    rw [norm_mul, norm_div, hden_norm]
    have hd_lo : (1 / 28 : ℝ) ≤ ‖-(m : ℂ) - (2 * (N : ℂ) + s)‖ := by
      have := hsd_ge (-m) (-1) (Or.inr rfl)
      simpa [sub_eq_add_neg] using this
    have hq_le1 : q ^ m.natAbs ≤ 1 := pow_le_one₀ hq0 hq1.le
    calc ‖deriv (bn m) s‖ * (‖bnt m s‖ / (2 * ‖-(m : ℂ) - (2 * (N : ℂ) + s)‖))
        ≤ (2 * ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (R₀ - R₁)) *
            (2 * ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (2 * (1 / 28))) := by
          gcongr
          · exact hdbn_bd m
          · exact hbnt_bd m
      _ ≤ (2 * ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (R₀ - R₁)) *
            (2 * ((2 * (N : ℝ))⁻¹) ^ 14 * 1 / (2 * (1 / 28))) := by gcongr
      _ = C * q ^ m.natAbs := by dsimp only [C]; ring
  have hsum_B : Summable (fun m : ℤ =>
      deriv (bnt m) s * (bn m s / (2 * Complex.I * (-(m : ℂ) + (2 * (N : ℂ) + s))))) := by
    let C := 14 * (2 * ((2 * (N : ℝ))⁻¹) ^ 14 / (R₀ - R₁)) * (2 * ((2 * (N : ℝ))⁻¹) ^ 14)
    refine Summable.of_norm_bounded (summable_geom_int (A := C) (by positivity) hq0 hq1) fun m => ?_
    have hden_norm : ‖2 * Complex.I * (-(m : ℂ) + (2 * (N : ℂ) + s))‖ = 2 * ‖-(m : ℂ) + (2 * (N : ℂ) + s)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
    rw [norm_mul, norm_div, hden_norm]
    have hd_lo : (1 / 28 : ℝ) ≤ ‖-(m : ℂ) + (2 * (N : ℂ) + s)‖ := by
      have := hsd_ge (-m) 1 (Or.inl rfl)
      simpa using this
    have hq_le1 : q ^ m.natAbs ≤ 1 := pow_le_one₀ hq0 hq1.le
    calc ‖deriv (bnt m) s‖ * (‖bn m s‖ / (2 * ‖-(m : ℂ) + (2 * (N : ℂ) + s)‖))
        ≤ (2 * ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (R₀ - R₁)) *
            (2 * ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (2 * (1 / 28))) := by
          gcongr
          · exact hdbnt_bd m
          · exact hbn_bd m
      _ ≤ (2 * ((2 * (N : ℝ))⁻¹) ^ 14 * q ^ m.natAbs / (R₀ - R₁)) *
            (2 * ((2 * (N : ℝ))⁻¹) ^ 14 * 1 / (2 * (1 / 28))) := by gcongr
      _ = C * q ^ m.natAbs := by dsimp only [C]; ring
  change (∑' m : ℤ, ∑ l ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ), h2_s.coeff m l s c * u2.coeff (0 - m) (0 - l) s c) = _
  simp_rw [hterm]
  rw [hsum_A.tsum_add hsum_B]
  have hsum_B_neg : Summable (fun m : ℤ =>
      deriv (bnt m) s * (bn m s / (2 * Complex.I * ((m : ℂ) + (2 * (N : ℂ) + s))))) := by
    have hcomp := hsum_B.comp_injective (Equiv.neg ℤ).injective
    refine hcomp.congr fun m => ?_
    simp only [Function.comp_def, Equiv.neg_apply, Int.cast_neg, neg_neg]
    have h1 : bnt (-m) = bnt m := funext (hbnt_neg m)
    rw [h1, hbn_neg]
  have hB_eq : (∑' m : ℤ, deriv (bnt m) s * (bn m s / (2 * Complex.I * (-(m : ℂ) + (2 * (N : ℂ) + s))))) =
      ∑' m : ℤ, deriv (bnt m) s * (bn m s / (2 * Complex.I * ((m : ℂ) + (2 * (N : ℂ) + s)))) := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    congr 1; ext m
    simp only [Equiv.neg_apply, Int.cast_neg, neg_neg]
    have h1 : bnt (-m) = bnt m := funext (hbnt_neg m)
    rw [h1, hbn_neg]
  rw [hB_eq, ← hsum_A.tsum_add hsum_B_neg]
  have hcomb_term : ∀ m : ℤ,
      deriv (bn m) s * (bnt m s / (2 * Complex.I * (-(m : ℂ) - (2 * (N : ℂ) + s)))) +
      deriv (bnt m) s * (bn m s / (2 * Complex.I * ((m : ℂ) + (2 * (N : ℂ) + s)))) =
      ((1 / 4 : ℂ) * (M2C N s) ^ 2 * (rC N s) ^ 30) *
        (((1 + rC N s) * (1 - rC N s) ^ 2) ^ (2 * m.natAbs) / ((m : ℂ) + 2 * (N : ℂ) + s)) := by
    intro m
    have hw := system2_wronskian_identity N m hden
    have hdm_ne : (m : ℂ) + 2 * (N : ℂ) + s ≠ 0 := by
      intro h0
      have hge := hsd_ge m 1 (Or.inl rfl)
      have h1 : (m : ℂ) + (1 : ℤ) * (2 * (N : ℂ) + s) = (m : ℂ) + 2 * (N : ℂ) + s := by
        push_cast; ring
      rw [h1, h0, norm_zero] at hge
      linarith
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hneg_den : -(m : ℂ) - (2 * (N : ℂ) + s) = -((m : ℂ) + 2 * (N : ℂ) + s) := by ring
    have hpos_den : (m : ℂ) + (2 * (N : ℂ) + s) = (m : ℂ) + 2 * (N : ℂ) + s := by ring
    rw [hneg_den, hpos_den]
    have h1 : deriv (bn m) s * (bnt m s / (2 * Complex.I * -((m : ℂ) + 2 * (N : ℂ) + s))) +
        deriv (bnt m) s * (bn m s / (2 * Complex.I * ((m : ℂ) + 2 * (N : ℂ) + s))) =
        (deriv (bnt m) s * bn m s - deriv (bn m) s * bnt m s) /
          (2 * Complex.I * ((m : ℂ) + 2 * (N : ℂ) + s)) := by
      field_simp [h2I, hdm_ne]; ring
    rw [h1]
    have hw' : deriv (bnt m) s * bn m s - deriv (bn m) s * bnt m s =
        (Complex.I / 2) * (M2C N s) ^ 2 * (rC N s) ^ 30 * (a2C N s) ^ (2 * m.natAbs) := hw
    rw [hw']
    dsimp only [a2C]
    field_simp [h2I, hdm_ne]
    ring
  simp_rw [hcomb_term, tsum_mul_left]
  rfl

/-- System 2 constant-in-angles second-order term `v2Sys2(s, c) = -c * M(r) * r^30`. -/
noncomputable def v2Sys2 (N : ℕ) (hN : 40 ≤ N) (c₀ : ℝ) {R₀ : ℝ}
    (_hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) : WPoly (13 / 14) c₀ R₀ 0 :=
  WPoly.ofHolo0 (13 / 14) c₀ R₀ (fun s c => -c * M2C N s * (rC N s) ^ 30)
    (2 * (|c₀| + 1) * ((2 * (N : ℝ))⁻¹) ^ 30) (by positivity)
    (fun c _ => ((differentiableOn_const (-c)).mul (differentiableOn_M2C (by omega) hR₀_le)).mul
      ((differentiableOn_rC (by omega) (Or.inl rfl) hR₀_le).pow 30))
    (fun s _ => (differentiableOn_id.neg.mul (differentiableOn_const _)).mul (differentiableOn_const _))
    (fun s c _ _ => by
      rw [M2C_ofReal, rC_ofReal]
      simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal])
    (fun s hs c hc => by
      have hr := norm_rC_le_inv (by omega : 1 ≤ N) (Or.inl rfl) hR₀_le hs
      have hM := norm_M2C_le hN hR₀_le hs
      have hc_le : ‖c‖ ≤ |c₀| + 1 := by
        have h1 : ‖c - (c₀ : ℂ)‖ < R₀ := by simpa [mem_ball, dist_eq_norm] using hc
        have h2 : ‖c‖ ≤ ‖c - (c₀ : ℂ)‖ + ‖(c₀ : ℂ)‖ := by simpa using norm_add_le (c - (c₀ : ℂ)) (c₀ : ℂ)
        rw [Complex.norm_real, Real.norm_eq_abs] at h2
        linarith
      rw [norm_mul, norm_mul, norm_neg, norm_pow]
      calc ‖c‖ * ‖M2C N s‖ * ‖rC N s‖ ^ 30
          ≤ (|c₀| + 1) * 2 * ((2 * (N : ℝ))⁻¹) ^ 30 := by
            gcongr
        _ = 2 * (|c₀| + 1) * ((2 * (N : ℝ))⁻¹) ^ 30 := by ring)

lemma v2Sys2_wnorm_le (N : ℕ) (hN : 40 ≤ N) (c₀ : ℝ) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) :
    (v2Sys2 N hN c₀ hR₀ hR₀_le).wnorm ≤ 2 * (|c₀| + 1) * ((2 * (N : ℝ))⁻¹) ^ 30 :=
  WPoly.wnorm_ofHolo0_le _ _ _ _ _ _ _ _ _ _

lemma v2Sys2_eval_real (N : ℕ) (hN : 40 ≤ N) (c₀ : ℝ) {R₀ : ℝ}
    (hR₀ : 0 < R₀) (hR₀_le : R₀ ≤ 1 / 168) (θ φ s c : ℝ) :
    ((v2Sys2 N hN c₀ hR₀ hR₀_le).eval (θ : ℂ) (φ : ℂ) (s : ℂ) (c : ℂ)).re =
      -c * (1 - ((2 * (N : ℝ) + s)⁻¹) ^ 2) ^ 2 * ((2 * (N : ℝ) + s)⁻¹) ^ 30 := by
  unfold v2Sys2
  rw [WPoly.eval_ofHolo0, M2C_ofReal, rC_ofReal]
  have heq : -(c : ℂ) * (((1 - ((2 * (N : ℝ) + s)⁻¹) ^ 2) ^ 2 : ℝ) : ℂ) *
      (((2 * (N : ℝ) + s)⁻¹ : ℝ) : ℂ) ^ 30 =
      ((-c * (1 - ((2 * (N : ℝ) + s)⁻¹) ^ 2) ^ 2 * ((2 * (N : ℝ) + s)⁻¹) ^ 30 : ℝ) : ℂ) := by
    push_cast; ring
  rw [heq, Complex.ofReal_re]

lemma M2C_tendstoUniformlyOn {R₀ : ℝ} (hR₀_le : R₀ ≤ 1 / 168) :
    TendstoUniformlyOn (fun N s => M2C N s) (fun _ => (1 : ℂ)) atTop (ball ((13 / 14 : ℝ) : ℂ) R₀) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN s hs => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_gt : 1 / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have hr := norm_rC_le_inv hN1 (Or.inl rfl) hR₀_le hs
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hr_le1 : ‖rC N s‖ ≤ 1 := hr.trans (inv_le_one_of_one_le₀ (by linarith))
  rw [dist_comm, dist_eq_norm]
  unfold M2C
  have hsub : (1 - (rC N s) ^ 2) ^ 2 - 1 = (rC N s) ^ 2 * ((rC N s) ^ 2 - 2) := by ring
  rw [hsub, norm_mul, norm_pow]
  have h2 : ‖(rC N s) ^ 2 - 2‖ ≤ 3 := by
    calc ‖(rC N s) ^ 2 - 2‖ ≤ ‖(rC N s) ^ 2‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
      _ = ‖rC N s‖ ^ 2 + 2 := by rw [norm_pow, Complex.norm_ofNat]
      _ ≤ 1 ^ 2 + 2 := by gcongr
      _ = 3 := by norm_num
  calc ‖rC N s‖ ^ 2 * ‖(rC N s) ^ 2 - 2‖
      ≤ ((2 * (N : ℝ))⁻¹) ^ 2 * 3 :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr 2) h2 (norm_nonneg _) (by positivity)
    _ ≤ 1 / (N : ℝ) := by
        have heq : ((2 * (N : ℝ))⁻¹) ^ 2 * 3 = 3 / (4 * (N : ℝ) ^ 2) := by
          field_simp [ne_of_gt hNpos]; ring
        rw [heq, div_le_div_iff₀ (by positivity) hNpos]
        nlinarith
    _ < ε := (div_lt_iff₀ hNpos).mpr ((div_lt_iff₀ hε).mp hN_gt |>.trans_eq (mul_comm _ _))

/-- System 2 second-order radial drift `A_2^s` (complexified). -/
noncomputable def A2s_2 (N : ℕ) (s c : ℂ) : ℂ :=
  -(c * M2C N s * (rC N s) ^ 30) +
    (1 / 4 : ℂ) * (M2C N s) ^ 2 * (rC N s) ^ 30 * SeriesLimits6a.singleSumN N s

/-- Complexified Section 6a limiting radial drift `F_cot`. -/
noncomputable def F_cotC (c s : ℂ) : ℂ :=
  2 * (Real.pi : ℂ) *
    (-c + ((Real.pi * Real.exp (-2) : ℂ) *
      (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s)) + (C0_const : ℂ)) / 4)

lemma F_cotC_ofReal (c s : ℝ) :
    F_cotC (c : ℂ) (s : ℂ) = (SeriesLimits6a.F_cot c s : ℂ) := by
  unfold F_cotC SeriesLimits6a.F_cot
  simp_rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast; ring

/-- System 2 drift `2π A_2^s / μ_N` converges uniformly with all `(k, l)` mixed `(s, c)`-derivatives
on compact subdiscs `K_s ⊆ ball (13/14) (1/168)` and bounded `c`-discs `ball c₀ R_c` to `F_cotC`. -/
theorem sys2_drift_tendsto (c₀ : ℝ) {R_c : ℝ} {K_s : Set ℂ}
    (hK_sub : K_s ⊆ ball ((13 / 14 : ℝ) : ℂ) (1 / 168)) (hK_comp : IsCompact K_s) (k l : ℕ) :
    TendstoUniformlyOn
      (fun (N : ℕ) (p : ℂ × ℂ) =>
        iteratedDeriv l (fun c => iteratedDeriv k (fun s =>
          2 * (Real.pi : ℂ) * A2s_2 N s c / (muN N : ℂ)) p.1) p.2)
      (fun p : ℂ × ℂ =>
        iteratedDeriv l (fun c => iteratedDeriv k (fun s => F_cotC c s) p.1) p.2)
      atTop (K_s ×ˢ ball (c₀ : ℂ) R_c) := by
  have hs0_pos : (0 : ℝ) < 13 / 14 := by norm_num
  have hs0_lt1 : (13 / 14 : ℝ) < 1 := by norm_num
  have hδ1 : (1 / 168 : ℝ) < min (13 / 14 : ℝ) (1 - 13 / 14) / 2 := by norm_num
  let U : Set ℂ := ball ((13 / 14 : ℝ) : ℂ) (1 / 168)
  let P : ℕ → ℂ → ℂ := fun N s => -2 * (Real.pi : ℂ) * (M2C N s * scaleRatio N s)
  let P0 : ℂ → ℂ := fun _ => -2 * (Real.pi : ℂ) * (1 * 1)
  let G0 : ℂ → ℂ := fun s =>
    (Real.pi * Real.exp (-2) : ℂ) *
      (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s)) + (C0_const : ℂ)
  let Q : ℕ → ℂ → ℂ := fun N s =>
    ((Real.pi : ℂ) / 2) * ((M2C N s * M2C N s) * (scaleRatio N s * SeriesLimits6a.singleSumN N s))
  let Q0 : ℂ → ℂ := fun s => ((Real.pi : ℂ) / 2) * ((1 * 1) * (1 * G0 s))
  have hdecomp : ∀ N ≥ 1, ∀ s c : ℂ,
      2 * (Real.pi : ℂ) * A2s_2 N s c / (muN N : ℂ) = c * P N s + Q N s := by
    intro N hN s c
    have hmu_eq : (rC N s) ^ 30 / (muN N : ℂ) = scaleRatio N s := by
      unfold rC muN scaleRatio
      push_cast
      rw [div_pow, one_pow, inv_pow, div_inv_eq_mul, div_pow]
      ring
    unfold A2s_2
    dsimp only [P, Q]
    calc 2 * (Real.pi : ℂ) *
          (-(c * M2C N s * (rC N s) ^ 30) +
            (1 / 4 : ℂ) * (M2C N s) ^ 2 * (rC N s) ^ 30 * singleSumN N s) / (muN N : ℂ)
        = c * (-2 * (Real.pi : ℂ) * (M2C N s * ((rC N s) ^ 30 / (muN N : ℂ)))) +
            ((Real.pi : ℂ) / 2) *
              ((M2C N s * M2C N s) * (((rC N s) ^ 30 / (muN N : ℂ)) * singleSumN N s)) := by ring
      _ = c * (-2 * (Real.pi : ℂ) * (M2C N s * scaleRatio N s)) +
            ((Real.pi : ℂ) / 2) *
              ((M2C N s * M2C N s) * (scaleRatio N s * singleSumN N s)) := by rw [hmu_eq]
  have hdecomp0 : ∀ s c : ℂ, F_cotC c s = c * P0 s + Q0 s := fun s c => by
    unfold F_cotC; dsimp only [P0, Q0, G0]; ring
  have hM_diff : ∀ᶠ N in atTop, DifferentiableOn ℂ (M2C N) U :=
    Filter.eventually_atTop.mpr ⟨1, fun N hN => differentiableOn_M2C hN le_rfl⟩
  have hS_diff : ∀ᶠ N in atTop, DifferentiableOn ℂ (scaleRatio N) U :=
    Filter.eventually_atTop.mpr ⟨1, fun N hN => scaleRatio_differentiableOn hN (Or.inl rfl) le_rfl⟩
  obtain ⟨N₁, hA_diff⟩ := singleSumN_differentiableOn hs0_pos hs0_lt1 (by norm_num : (0 : ℝ) < 1 / 168) hδ1
  have hM_loc : TendstoLocallyUniformlyOn M2C (fun _ => (1 : ℂ)) atTop U :=
    (M2C_tendstoUniformlyOn le_rfl).tendstoLocallyUniformlyOn
  have hS_loc : TendstoLocallyUniformlyOn scaleRatio (fun _ => (1 : ℂ)) atTop U :=
    (scaleRatio_tendstoUniformlyOn (Or.inl rfl) le_rfl).tendstoLocallyUniformlyOn
  have hA_loc : TendstoLocallyUniformlyOn singleSumN G0 atTop U :=
    ((singleSumN_tendstoUniformlyOn hs0_pos hs0_lt1 (by norm_num : (0 : ℝ) < 1 / 168) hδ1).mono
      ball_subset_closedBall).tendstoLocallyUniformlyOn
  have hMS_k := tendstoLocallyUniformlyOn_mul_holo isOpen_ball hM_diff hS_diff hM_loc hS_loc k
  have hM2_loc : TendstoLocallyUniformlyOn (fun N z => M2C N z * M2C N z) (fun _ => (1 : ℂ) * 1) atTop U := by
    have h0 := tendstoLocallyUniformlyOn_mul_holo isOpen_ball hM_diff hM_diff hM_loc hM_loc 0
    simpa only [iteratedDeriv_zero] using h0
  have hSA_loc : TendstoLocallyUniformlyOn (fun N z => scaleRatio N z * singleSumN N z) (fun z => 1 * G0 z) atTop U := by
    have h0 := tendstoLocallyUniformlyOn_mul_holo isOpen_ball hS_diff
      (Filter.eventually_atTop.mpr ⟨N₁, hA_diff⟩) hS_loc hA_loc 0
    simpa only [iteratedDeriv_zero] using h0
  have hM2_diff : ∀ᶠ N in atTop, DifferentiableOn ℂ (fun z => M2C N z * M2C N z) U :=
    hM_diff.mono fun N hN => hN.mul hN
  have hSA_diff : ∀ᶠ N in atTop, DifferentiableOn ℂ (fun z => scaleRatio N z * singleSumN N z) U := by
    filter_upwards [hS_diff, Filter.eventually_atTop.mpr ⟨N₁, hA_diff⟩] with N h1 h2 using h1.mul h2
  have hQprod_k := tendstoLocallyUniformlyOn_mul_holo isOpen_ball hM2_diff hSA_diff hM2_loc hSA_loc k
  -- Scale by constants to get uniform convergence of iteratedDeriv k (P N) and (Q N) on K_s
  have hscale_unif : ∀ (a : ℂ) (f : ℕ → ℂ → ℂ) (f₀ : ℂ → ℂ),
      TendstoUniformlyOn f f₀ atTop K_s →
      TendstoUniformlyOn (fun N s => a * f N s) (fun s => a * f₀ s) atTop K_s := by
    intro a f f₀ hu
    by_cases ha : a = 0
    · subst ha
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      exact Filter.Eventually.of_forall fun _ _ _ => by simpa using hε
    · rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
      intro ε hε
      have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      filter_upwards [hu (ε / ‖a‖) (div_pos hε ha_pos)] with N hN s hs
      have hs_lt := hN s hs
      rw [dist_comm, dist_eq_norm] at hs_lt ⊢
      rw [← mul_sub, norm_mul]
      calc ‖a‖ * ‖f N s - f₀ s‖ < ‖a‖ * (ε / ‖a‖) := mul_lt_mul_of_pos_left hs_lt ha_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt ha_pos)
  have hPk_unif : TendstoUniformlyOn (fun N s => iteratedDeriv k (P N) s) (iteratedDeriv k P0) atTop K_s := by
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hMS_k K_s hK_sub hK_comp
    have h1 := hscale_unif (-2 * (Real.pi : ℂ)) _ _ hu
    refine h1.congr ?_ |>.congr_right ?_
    · filter_upwards with N s _; dsimp only [P]; exact (iteratedDeriv_const_mul_field _ _).symm
    · intro s _; dsimp only [P0]; exact (iteratedDeriv_const_mul_field _ _).symm
  have hQk_unif : TendstoUniformlyOn (fun N s => iteratedDeriv k (Q N) s) (iteratedDeriv k Q0) atTop K_s := by
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hQprod_k K_s hK_sub hK_comp
    have h1 := hscale_unif ((Real.pi : ℂ) / 2) _ _ hu
    refine h1.congr ?_ |>.congr_right ?_
    · filter_upwards with N s _; dsimp only [Q]; exact (iteratedDeriv_const_mul_field _ _).symm
    · intro s _; dsimp only [Q0]; exact (iteratedDeriv_const_mul_field _ _).symm
  have hiter_s_N : ∀ᶠ N in atTop, ∀ s ∈ K_s, ∀ c : ℂ,
      iteratedDeriv k (fun z => 2 * (Real.pi : ℂ) * A2s_2 N z c / (muN N : ℂ)) s =
      c * iteratedDeriv k (P N) s + iteratedDeriv k (Q N) s := by
    filter_upwards [Filter.eventually_ge_atTop (max N₁ 1)] with N hN s hs c
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
    have hs_in : s ∈ U := hK_sub hs
    have hfun : (fun z => 2 * (Real.pi : ℂ) * A2s_2 N z c / (muN N : ℂ)) =
        (fun z => c * P N z) + Q N := funext fun z => hdecomp N hN1 z c
    rw [hfun]
    have hP_cd : ContDiffAt ℂ k (P N) s :=
      (((differentiableOn_const _).mul ((differentiableOn_M2C hN1 le_rfl).mul
        (scaleRatio_differentiableOn hN1 (Or.inl rfl) le_rfl))).contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds hs_in) |>.of_le le_top
    have hQ_cd : ContDiffAt ℂ k (Q N) s :=
      (((differentiableOn_const _).mul (((differentiableOn_M2C hN1 le_rfl).mul
        (differentiableOn_M2C hN1 le_rfl)).mul ((scaleRatio_differentiableOn hN1 (Or.inl rfl) le_rfl).mul
        (hA_diff N hNN1)))).contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hs_in) |>.of_le le_top
    rw [iteratedDeriv_add (contDiffAt_const.mul hP_cd) hQ_cd, iteratedDeriv_const_mul_field]
  have hiter_s_0 : ∀ s ∈ K_s, ∀ c : ℂ,
      iteratedDeriv k (fun z => F_cotC c z) s =
      c * iteratedDeriv k P0 s + iteratedDeriv k Q0 s := by
    intro s hs c
    have hs_in : s ∈ U := hK_sub hs
    have hfun : (fun z => F_cotC c z) = (fun z => c * P0 z) + Q0 := funext fun z => hdecomp0 z c
    rw [hfun]
    have hG0_diff : DifferentiableOn ℂ G0 U := by
      refine ((differentiableOn_const _).mul
        ((Complex.differentiable_cos.comp (differentiable_id.const_mul _)).differentiableOn.div
          (Complex.differentiable_sin.comp (differentiable_id.const_mul _)).differentiableOn fun z hz => ?_)).add
        (differentiableOn_const _)
      have ⟨hz0, hz1, _⟩ := mem_ball_s0_coords (Or.inl rfl) le_rfl hz
      intro hsin
      dsimp only [Function.comp_apply] at hsin
      rw [Complex.sin_eq_zero_iff] at hsin
      obtain ⟨m, hm⟩ := hsin
      have hre := congrArg Complex.re hm
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.intCast_re, Complex.intCast_im] at hre
      have hmz : z.re = (m : ℝ) := mul_left_cancel₀ (ne_of_gt Real.pi_pos) (by linarith)
      have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1 : (m : ℝ) < 1 := by linarith
      have : (0 : ℤ) < m := by exact_mod_cast hm0
      have : m < (1 : ℤ) := by exact_mod_cast hm1
      omega
    have hP0_cd : ContDiffAt ℂ k P0 s := contDiffAt_const
    have hQ0_cd : ContDiffAt ℂ k Q0 s :=
      (((differentiableOn_const _).mul ((differentiableOn_const _).mul
        ((differentiableOn_const _).mul hG0_diff))).contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds hs_in) |>.of_le le_top
    rw [iteratedDeriv_add (contDiffAt_const.mul hP0_cd) hQ0_cd, iteratedDeriv_const_mul_field]
  rcases l with _ | _ | l'
  · rw [Metric.tendstoUniformlyOn_iff] at hPk_unif hQk_unif ⊢
    intro ε hε
    let Rc : ℝ := |c₀| + max R_c 0 + 1
    have hRc : 0 < Rc := by dsimp only [Rc]; positivity
    filter_upwards [hiter_s_N, hPk_unif (ε / (2 * Rc)) (by positivity),
      hQk_unif (ε / 2) (by positivity)] with N hdecN hPN hQN p hp
    rcases hp with ⟨hps, hpc⟩
    simp only [iteratedDeriv_zero]
    rw [hdecN p.1 hps p.2, hiter_s_0 p.1 hps p.2, dist_comm, dist_eq_norm]
    have hpc_bd : ‖p.2‖ ≤ Rc := by
      have h1 : ‖p.2 - (c₀ : ℂ)‖ < R_c := by simpa [mem_ball, dist_eq_norm] using hpc
      have h2 : ‖p.2‖ ≤ ‖p.2 - (c₀ : ℂ)‖ + ‖(c₀ : ℂ)‖ := by simpa using norm_add_le (p.2 - (c₀ : ℂ)) (c₀ : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      dsimp only [Rc]; linarith [le_max_left R_c 0]
    have h1 : ‖iteratedDeriv k (P N) p.1 - iteratedDeriv k P0 p.1‖ < ε / (2 * Rc) := by
      have := hPN p.1 hps; rwa [dist_comm, dist_eq_norm] at this
    have h2 : ‖iteratedDeriv k (Q N) p.1 - iteratedDeriv k Q0 p.1‖ < ε / 2 := by
      have := hQN p.1 hps; rwa [dist_comm, dist_eq_norm] at this
    have hsub : (p.2 * iteratedDeriv k (P N) p.1 + iteratedDeriv k (Q N) p.1) -
        (p.2 * iteratedDeriv k P0 p.1 + iteratedDeriv k Q0 p.1) =
        p.2 * (iteratedDeriv k (P N) p.1 - iteratedDeriv k P0 p.1) +
        (iteratedDeriv k (Q N) p.1 - iteratedDeriv k Q0 p.1) := by ring
    rw [hsub]
    calc ‖_‖ ≤ ‖p.2‖ * ‖iteratedDeriv k (P N) p.1 - iteratedDeriv k P0 p.1‖ +
            ‖iteratedDeriv k (Q N) p.1 - iteratedDeriv k Q0 p.1‖ := by
          simpa only [norm_mul] using norm_add_le (p.2 * (iteratedDeriv k (P N) p.1 - iteratedDeriv k P0 p.1))
            (iteratedDeriv k (Q N) p.1 - iteratedDeriv k Q0 p.1)
      _ ≤ Rc * ‖iteratedDeriv k (P N) p.1 - iteratedDeriv k P0 p.1‖ +
            ‖iteratedDeriv k (Q N) p.1 - iteratedDeriv k Q0 p.1‖ := by gcongr
      _ < Rc * (ε / (2 * Rc)) + ε / 2 := by
          have := mul_lt_mul_of_pos_left h1 hRc; linarith
      _ = ε := by field_simp [ne_of_gt hRc]; ring
  · rw [Metric.tendstoUniformlyOn_iff] at hPk_unif ⊢
    intro ε hε
    filter_upwards [hiter_s_N, hPk_unif ε hε] with N hdecN hPN p hp
    rcases hp with ⟨hps, _⟩
    have hfnN : (fun c => iteratedDeriv k (fun s => 2 * (Real.pi : ℂ) * A2s_2 N s c / (muN N : ℂ)) p.1) =
        fun c => c * iteratedDeriv k (P N) p.1 + iteratedDeriv k (Q N) p.1 :=
      funext fun c => hdecN p.1 hps c
    have hfn0 : (fun c => iteratedDeriv k (fun s => F_cotC c s) p.1) =
        fun c => c * iteratedDeriv k P0 p.1 + iteratedDeriv k Q0 p.1 :=
      funext fun c => hiter_s_0 p.1 hps c
    rw [hfnN, hfn0, iteratedDeriv_one, iteratedDeriv_one]
    have hdN : HasDerivAt (fun c : ℂ => c * iteratedDeriv k (P N) p.1 + iteratedDeriv k (Q N) p.1)
        (iteratedDeriv k (P N) p.1) p.2 := by
      simpa using ((hasDerivAt_id p.2).mul_const (iteratedDeriv k (P N) p.1)).add_const (iteratedDeriv k (Q N) p.1)
    have hd0 : HasDerivAt (fun c : ℂ => c * iteratedDeriv k P0 p.1 + iteratedDeriv k Q0 p.1)
        (iteratedDeriv k P0 p.1) p.2 := by
      simpa using ((hasDerivAt_id p.2).mul_const (iteratedDeriv k P0 p.1)).add_const (iteratedDeriv k Q0 p.1)
    rw [hdN.deriv, hd0.deriv]
    exact hPN p.1 hps
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hiter_s_N] with N hdecN p hp
    rcases hp with ⟨hps, _⟩
    have hfnN : (fun c => iteratedDeriv k (fun s => 2 * (Real.pi : ℂ) * A2s_2 N s c / (muN N : ℂ)) p.1) =
        fun c => c * iteratedDeriv k (P N) p.1 + iteratedDeriv k (Q N) p.1 :=
      funext fun c => hdecN p.1 hps c
    have hfn0 : (fun c => iteratedDeriv k (fun s => F_cotC c s) p.1) =
        fun c => c * iteratedDeriv k P0 p.1 + iteratedDeriv k Q0 p.1 :=
      funext fun c => hiter_s_0 p.1 hps c
    have hzero_aff : ∀ a b : ℂ, iteratedDeriv (l' + 2) (fun c : ℂ => c * a + b) p.2 = 0 := fun a b => by
      have hd1 : deriv (fun c : ℂ => c * a + b) = fun _ => a := funext fun c => by
        simp
      have hd2 : deriv (deriv (fun c : ℂ => c * a + b)) = fun _ => 0 := by
        rw [hd1]; ext c; exact deriv_const c a
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hd2]
      have h0 : ∀ m : ℕ, ∀ x : ℂ, iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) x = 0 := fun m => by
        induction m with
        | zero => intro x; simp
        | succ m ih => intro x; rw [iteratedDeriv_succ, show iteratedDeriv m (fun _ : ℂ => (0 : ℂ)) = fun _ => 0 from funext ih, deriv_const]
      exact h0 l' p.2
    rw [hfnN, hfn0, hzero_aff, hzero_aff, dist_self]
    exact hε

/-- System 2 angular remainder `δφ₂(s) = r(s)^119 / b_2(s)^2`. -/
noncomputable def deltaPhiSys2 (N : ℕ) (s : ℂ) : ℂ :=
  (rC N s) ^ 119 / (b2C N s) ^ 2

lemma deltaPhiSys2_differentiableOn {N : ℕ} (hN : 40 ≤ N) {R₀ : ℝ} (hR₀_le : R₀ ≤ 1 / 168) :
    DifferentiableOn ℂ (deltaPhiSys2 N) (ball ((13 / 14 : ℝ) : ℂ) R₀) := by
  unfold deltaPhiSys2
  refine ((differentiableOn_rC (by omega) (Or.inl rfl) hR₀_le).pow 119).div
    ((differentiableOn_b2C (by omega) hR₀_le).pow 2) fun s hs => ?_
  have hb := norm_b2C_ge_one hN hR₀_le hs
  have hne : b2C N s ≠ 0 := by intro h0; rw [h0, norm_zero] at hb; linarith
  exact pow_ne_zero 2 hne

lemma deltaPhiSys2_im_ofReal (N : ℕ) (s : ℝ) :
    (deltaPhiSys2 N (s : ℂ)).im = 0 := by
  unfold deltaPhiSys2
  rw [rC_ofReal, b2C_ofReal]
  set r : ℝ := (2 * (N : ℝ) + s)⁻¹
  set b : ℝ := (1 + r - r ^ 2) * (2 - r - r ^ 2 + r ^ 3)
  have heq : ((r : ℂ) ^ 119) / ((b : ℂ) ^ 2) = (((r ^ 119 / b ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
  rw [heq, Complex.ofReal_im]

lemma norm_deltaPhiSys2_le {N : ℕ} (hN : 40 ≤ N) {R₀ : ℝ} (hR₀_le : R₀ ≤ 1 / 168)
    {s : ℂ} (hs : s ∈ ball ((13 / 14 : ℝ) : ℂ) R₀) :
    ‖deltaPhiSys2 N s‖ ≤ 2 ^ 119 * ((2 * (N : ℝ))⁻¹) ^ 119 := by
  unfold deltaPhiSys2
  have hr := norm_rC_le_inv (by omega : 1 ≤ N) (Or.inl rfl) hR₀_le hs
  have hb := norm_b2C_ge_one hN hR₀_le hs
  rw [norm_div, norm_pow, norm_pow]
  have hb2 : (1 : ℝ) ≤ ‖b2C N s‖ ^ 2 := by nlinarith
  calc ‖rC N s‖ ^ 119 / ‖b2C N s‖ ^ 2
      ≤ ‖rC N s‖ ^ 119 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hb2
    _ = ‖rC N s‖ ^ 119 := div_one _
    _ ≤ ((2 * (N : ℝ))⁻¹) ^ 119 := pow_le_pow_left₀ (norm_nonneg _) hr 119
    _ ≤ 2 ^ 119 * ((2 * (N : ℝ))⁻¹) ^ 119 := by
        have : (0 : ℝ) ≤ ((2 * (N : ℝ))⁻¹) ^ 119 := by positivity
        nlinarith [show (1 : ℝ) ≤ 2 ^ 119 by norm_num]

lemma norm_deltaPhiSys2_le_pow7 {N : ℕ} (hN : 40 ≤ N) {R₀ : ℝ} (hR₀_le : R₀ ≤ 1 / 168)
    {s : ℂ} (hs : s ∈ ball ((13 / 14 : ℝ) : ℂ) R₀) :
    ‖deltaPhiSys2 N s‖ ≤ (((2 * (N : ℝ))⁻¹) ^ 13) ^ 7 := by
  unfold deltaPhiSys2
  have hr := norm_rC_le_inv (by omega : 1 ≤ N) (Or.inl rfl) hR₀_le hs
  have hb := norm_b2C_ge_one hN hR₀_le hs
  have hN40 : (40 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hρ_le1 : (2 * (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [norm_div, norm_pow, norm_pow, ← pow_mul]
  have hb2 : (1 : ℝ) ≤ ‖b2C N s‖ ^ 2 := by nlinarith
  calc ‖rC N s‖ ^ 119 / ‖b2C N s‖ ^ 2
      ≤ ‖rC N s‖ ^ 119 / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hb2
    _ = ‖rC N s‖ ^ 119 := div_one _
    _ ≤ ((2 * (N : ℝ))⁻¹) ^ 119 := pow_le_pow_left₀ (norm_nonneg _) hr 119
    _ ≤ ((2 * (N : ℝ))⁻¹) ^ (13 * 7) :=
        pow_le_pow_of_le_one (by positivity) hρ_le1 (by norm_num)

/-! ### Part 3: Multivariate Complex-to-Real Cauchy Derivative Bounds on Polydiscs -/

/-- Sharp 1D Cauchy factorial bound: if `g : ℂ → ℂ` is holomorphic on `ball z₀ R` with `‖g‖ ≤ M`,
then for `z ∈ ball z₀ r` (`r < R`), `‖iteratedDeriv k g z‖ ≤ k! * M / (R - r)^k`. -/
lemma norm_iteratedDeriv_factorial_le_of_holo_ball {g : ℂ → ℂ} {z₀ : ℂ} {R r M : ℝ}
    (hrR : r < R) (_hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (ball z₀ R))
    (hbd : ∀ z ∈ ball z₀ R, ‖g z‖ ≤ M)
    (k : ℕ) {z : ℂ} (hz : z ∈ ball z₀ r) :
    ‖iteratedDeriv k g z‖ ≤ (k.factorial : ℝ) * M / (R - r) ^ k := by
  have hρ_pos : 0 < R - r := sub_pos.mpr hrR
  have hle_ρ : ∀ ρ : ℝ, 0 < ρ → ρ < R - r → ‖iteratedDeriv k g z‖ ≤ (k.factorial : ℝ) * M / ρ ^ k := by
    intro ρ hρ hρ_lt
    have hsub : closedBall z ρ ⊆ ball z₀ R := fun w hw => by
      rw [mem_ball]
      have h1 : dist w z ≤ ρ := mem_closedBall.mp hw
      have h2 : dist z z₀ < r := mem_ball.mp hz
      linarith [dist_triangle w z z₀]
    lift ρ to NNReal using hρ.le
    have hps := (hg.mono hsub).hasFPowerSeriesOnBall hρ
    have hiter_eq : iteratedDeriv k g z = (k.factorial : ℂ) * cauchyPowerSeries g z ρ k (fun _ => 1) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, hps.iteratedFDeriv_eq_sum_of_completeSpace (fun _ => 1)]
      simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
    rw [hiter_eq, norm_mul, Complex.norm_natCast]
    have hρ_r : (0 : ℝ) < (ρ : ℝ) := hρ
    have hc_bd : ‖cauchyPowerSeries g z ρ k (fun _ => 1)‖ ≤ M / (ρ : ℝ) ^ k := by
      rw [cauchyPowerSeries_apply]
      simp_rw [one_div]
      have hsph : ∀ w ∈ Metric.sphere z ρ,
          ‖((w - z)⁻¹ ^ k • (w - z)⁻¹ • g w)‖ ≤ M / (ρ : ℝ) ^ (k + 1) := by
        intro w hw
        have hw_norm : ‖w - z‖ = (ρ : ℝ) := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hw
        have hgw : ‖g w‖ ≤ M := hbd w (hsub (Metric.sphere_subset_closedBall hw))
        rw [smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_pow, norm_inv, hw_norm]
        calc ((ρ : ℝ)⁻¹) ^ k * ((ρ : ℝ)⁻¹ * ‖g w‖) ≤ ((ρ : ℝ)⁻¹) ^ k * ((ρ : ℝ)⁻¹ * M) := by gcongr
          _ = M / (ρ : ℝ) ^ (k + 1) := by rw [pow_succ, inv_pow]; field_simp [ne_of_gt hρ_r]
      have hint := circleIntegral.norm_integral_le_of_norm_le_const hρ_r.le hsph
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have h2pi_norm : ‖((2 * Real.pi * Complex.I : ℂ)⁻¹)‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      rw [smul_eq_mul, norm_mul, h2pi_norm]
      calc (2 * Real.pi)⁻¹ * ‖∮ w in C(z, (ρ : ℝ)), (w - z)⁻¹ ^ k • (w - z)⁻¹ • g w‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (ρ : ℝ) * (M / (ρ : ℝ) ^ (k + 1))) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = M / (ρ : ℝ) ^ k := by rw [pow_succ]; field_simp [ne_of_gt h2pi_pos, ne_of_gt hρ_r]
    calc (k.factorial : ℝ) * ‖cauchyPowerSeries g z ρ k (fun _ => 1)‖
        ≤ (k.factorial : ℝ) * (M / (ρ : ℝ) ^ k) := mul_le_mul_of_nonneg_left hc_bd (Nat.cast_nonneg _)
      _ = (k.factorial : ℝ) * M / (ρ : ℝ) ^ k := by ring
  have htend : Tendsto (fun n : ℕ => (k.factorial : ℝ) * M / ((R - r) * (1 - 1 / ((n : ℝ) + 2))) ^ k)
      atTop (nhds ((k.factorial : ℝ) * M / (R - r) ^ k)) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
      refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring
    have h1 : Tendsto (fun n : ℕ => ((R - r) * (1 - 1 / ((n : ℝ) + 2))) ^ k) atTop (nhds ((R - r) ^ k)) := by
      simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)).pow k
    exact tendsto_const_nhds.div h1 (pow_ne_zero k (ne_of_gt hρ_pos))
  refine ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hfrac_lt1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one hn2]; linarith
  exact hle_ρ ((R - r) * (1 - 1 / ((n : ℝ) + 2))) (by nlinarith) (by nlinarith)

/-- 1D Taylor expansion on `ball z₀ r` for a function holomorphic on `closedBall z₀ r`. -/
lemma hasSum_taylor_of_holo_ball {g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall z₀ r)) {h : ℂ} (hh : ‖h‖ < r) :
    HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n g z₀) * h ^ n) (g (z₀ + h)) := by
  lift r to NNReal using hr.le
  have hps := hg.hasFPowerSeriesOnBall hr
  have hh_mem : h ∈ Metric.eball (0 : ℂ) (r : ENNReal) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hr)).mpr hh
  have hsum := hps.hasSum hh_mem
  refine hsum.congr_fun fun n => ?_
  have hfac : iteratedDeriv n g z₀ = (n.factorial : ℂ) * cauchyPowerSeries g z₀ r n (fun _ => 1) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, hps.iteratedFDeriv_eq_sum_of_completeSpace (fun _ => 1)]
    simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
  have hhom : cauchyPowerSeries g z₀ r n (fun _ => h) =
      h ^ n * cauchyPowerSeries g z₀ r n (fun _ => 1) := by
    have h1 := (cauchyPowerSeries g z₀ r n).map_smul_univ (fun _ : Fin n => h) (fun _ : Fin n => (1 : ℂ))
    rw [Finset.prod_const, Finset.card_fin] at h1
    simpa only [smul_eq_mul, mul_one] using h1
  have hfac_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hhom, hfac]
  field_simp [hfac_ne]

/-- If `g : ℂ → ℂ → ℂ` is separately holomorphic and uniformly bounded by `M` on
`ball z₁ R₁ ×ˢ ball z₂ R₂`, then `z₁ ↦ deriv (g z₁ ·) w₂` is holomorphic on `ball z₁ R₁`
for every `w₂ ∈ ball z₂ R₂`. -/
lemma holo_deriv_param_of_separately_holo {g : ℂ → ℂ → ℂ} {z₁ z₂ : ℂ} {R₁ R₂ M : ℝ}
    (hM : 0 ≤ M)
    (hg₁ : ∀ w₂ ∈ ball z₂ R₂, DifferentiableOn ℂ (fun w₁ => g w₁ w₂) (ball z₁ R₁))
    (hg₂ : ∀ w₁ ∈ ball z₁ R₁, DifferentiableOn ℂ (fun w₂ => g w₁ w₂) (ball z₂ R₂))
    (hbd : ∀ w₁ ∈ ball z₁ R₁, ∀ w₂ ∈ ball z₂ R₂, ‖g w₁ w₂‖ ≤ M)
    {w₂ : ℂ} (hw₂ : w₂ ∈ ball z₂ R₂) :
    DifferentiableOn ℂ (fun w₁ => deriv (fun w => g w₁ w) w₂) (ball z₁ R₁) := by
  -- Difference quotients (g w₁ (w₂ + 1/(m+1)) - g w₁ w₂) * (m + 1) are holomorphic in w₁
  -- and converge uniformly on ball z₁ R₁ to w₁ ↦ deriv (g w₁ ·) w₂!
  have hgap : 0 < R₂ - dist w₂ z₂ := sub_pos.mpr (mem_ball.mp hw₂)
  set ρ := (R₂ - dist w₂ z₂) / 2
  have hρ : 0 < ρ := by positivity
  have hdiff_quot_holo : ∀ᶠ m : ℕ in atTop,
      DifferentiableOn ℂ
        (fun w₁ => (g w₁ (w₂ + (1 / ((m : ℝ) + 1) : ℂ)) - g w₁ w₂) * ((m : ℝ) + 1 : ℂ))
        (ball z₁ R₁) := by
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 / ρ)
    filter_upwards [Filter.eventually_ge_atTop M₀] with m hm
    have hsmall : (1 : ℝ) / ((m : ℝ) + 1) < ρ := by
      have hm1 : 2 / ρ < (m : ℝ) + 1 := lt_of_lt_of_le hM₀ (by exact_mod_cast Nat.le_succ_of_le hm)
      have h1 : 1 / ((m : ℝ) + 1) < ρ / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos]
        have := (div_lt_iff₀ hρ).mp hm1; linarith
      linarith
    have hw_in : w₂ + (1 / ((m : ℝ) + 1) : ℂ) ∈ ball z₂ R₂ := by
      rw [mem_ball]
      have h1 : dist (w₂ + (1 / ((m : ℝ) + 1) : ℂ)) w₂ = 1 / ((m : ℝ) + 1) := by
        rw [dist_eq_norm, add_sub_cancel_left]
        have hcast : ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) = (1 / ((m : ℝ) + 1) : ℂ) := by push_cast; rfl
        rw [← hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hρ_def : ρ = (R₂ - dist w₂ z₂) / 2 := rfl
      linarith [dist_triangle (w₂ + (1 / ((m : ℝ) + 1) : ℂ)) w₂ z₂, mem_ball.mp hw₂]
    exact ((hg₁ _ hw_in).sub (hg₁ w₂ hw₂)).mul (differentiableOn_const _)
  have hunif : TendstoUniformlyOn
      (fun (m : ℕ) w₁ => (g w₁ (w₂ + (1 / ((m : ℝ) + 1) : ℂ)) - g w₁ w₂) * ((m : ℝ) + 1 : ℂ))
      (fun w₁ => deriv (fun w => g w₁ w) w₂) atTop (ball z₁ R₁) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let B2 : ℝ := 2 * M / (ρ / 2) ^ 2 + 1
    have hB2_pos : 0 < B2 := by positivity
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (4 / ρ) (B2 / ε))
    refine Filter.eventually_atTop.mpr ⟨M₀, fun m hm w₁ hw₁ => ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let h_r : ℝ := 1 / ((m : ℝ) + 1)
    have hh_pos : 0 < h_r := by dsimp only [h_r]; positivity
    have hm_gt1 : 4 / ρ < (m : ℝ) + 1 :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hM₀) (by exact_mod_cast Nat.le_succ_of_le hm)
    have hm_gt2 : B2 / ε < (m : ℝ) + 1 :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hM₀) (by exact_mod_cast Nat.le_succ_of_le hm)
    have hh_small : h_r < ρ / 4 := by
      dsimp only [h_r]; rw [div_lt_div_iff₀ hm_pos (by norm_num)]
      have := (div_lt_iff₀ hρ).mp hm_gt1; linarith
    have hh_eps : B2 * h_r < ε := by
      dsimp only [h_r]; rw [mul_one_div, div_lt_iff₀ hm_pos]
      have := (div_lt_iff₀ hε).mp hm_gt2; linarith
    have hball_sub : ball w₂ ρ ⊆ ball z₂ R₂ := fun z hz => by
      rw [mem_ball] at hz ⊢
      have hρ_def : ρ = (R₂ - dist w₂ z₂) / 2 := rfl
      linarith [dist_triangle z w₂ z₂]
    have hhg : DifferentiableOn ℂ (fun w => g w₁ w) (ball w₂ ρ) := (hg₂ w₁ hw₁).mono hball_sub
    have hbd2 : ∀ z ∈ ball w₂ (ρ / 2), ‖deriv (deriv (fun w => g w₁ w)) z‖ ≤ B2 := fun z hz => by
      have h2 := norm_iteratedDeriv_factorial_le_of_holo_ball (half_lt_self hρ) hM hhg
        (fun w hw => hbd w₁ hw₁ w (hball_sub hw)) 2 hz
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h2
      have hsub : ρ - ρ / 2 = ρ / 2 := by ring
      rw [hsub] at h2
      simp only [Nat.factorial_two, Nat.cast_ofNat] at h2
      dsimp only [B2]; linarith
    -- MVT on closedBall w₂ h_r for f(z) = g w₁ z - g w₁ w₂ - g'(w₁, w₂) (z - w₂)
    let ϕ : ℂ → ℂ := fun z => g w₁ z - g w₁ w₂ - deriv (fun w => g w₁ w) w₂ * (z - w₂)
    have hcb_sub : closedBall w₂ h_r ⊆ ball w₂ (ρ / 2) := fun z hz => by
      rw [mem_ball]; exact lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith)
    have hϕ_diff : ∀ z ∈ closedBall w₂ h_r,
        HasDerivAt ϕ (deriv (fun w => g w₁ w) z - deriv (fun w => g w₁ w) w₂) z := fun z hz => by
      have hzd : DifferentiableAt ℂ (fun w => g w₁ w) z :=
        (hhg z (ball_subset_ball (half_lt_self hρ).le (hcb_sub hz))).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (half_lt_self hρ).le (hcb_sub hz)))
      have hd_lin : HasDerivAt (fun z => deriv (fun w => g w₁ w) w₂ * (z - w₂))
          (deriv (fun w => g w₁ w) w₂) z := by
        simpa using ((hasDerivAt_id z).sub_const w₂).const_mul (deriv (fun w => g w₁ w) w₂)
      exact (hzd.hasDerivAt.sub_const _).sub hd_lin
    have hϕ'_bd : ∀ z ∈ closedBall w₂ h_r,
        ‖deriv (fun w => g w₁ w) z - deriv (fun w => g w₁ w) w₂‖ ≤ B2 * h_r := fun z hz => by
      have hdg : DifferentiableOn ℂ (deriv (fun w => g w₁ w)) (ball w₂ (ρ / 2)) :=
        (hhg.deriv isOpen_ball).mono (ball_subset_ball (half_lt_self hρ).le)
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv (fun w => g w₁ w))
        (fun y hy => (hdg y (hcb_sub hy)).differentiableAt (isOpen_ball.mem_nhds (hcb_sub hy)))
        (fun y hy => hbd2 y (hcb_sub hy)) (convex_closedBall w₂ h_r)
        (mem_closedBall_self hh_pos.le) hz
      calc ‖deriv (fun w => g w₁ w) z - deriv (fun w => g w₁ w) w₂‖
          ≤ B2 * ‖z - w₂‖ := hmvt
        _ ≤ B2 * h_r := mul_le_mul_of_nonneg_left (by simpa [mem_closedBall, dist_eq_norm] using hz) hB2_pos.le
    have hmvt_ϕ := Convex.norm_image_sub_le_of_norm_deriv_le (f := ϕ)
      (fun z hz => (hϕ_diff z hz).differentiableAt)
      (fun z hz => by rw [(hϕ_diff z hz).deriv]; exact hϕ'_bd z hz)
      (convex_closedBall w₂ h_r) (mem_closedBall_self hh_pos.le)
      (mem_closedBall.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos]))
    have hϕ_rew : ϕ (w₂ + (h_r : ℂ)) - ϕ w₂ =
        (g w₁ (w₂ + (h_r : ℂ)) - g w₁ w₂) - deriv (fun w => g w₁ w) w₂ * (h_r : ℂ) := by
      dsimp only [ϕ]; ring
    rw [hϕ_rew, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_pos] at hmvt_ϕ
    rw [dist_eq_norm, norm_sub_rev]
    have hcast_hr : (h_r : ℂ) = (1 / ((m : ℝ) + 1) : ℂ) := by dsimp only [h_r]; push_cast; rfl
    have hrew_mul : (g w₁ (w₂ + (1 / ((m : ℝ) + 1) : ℂ)) - g w₁ w₂) * ((m : ℝ) + 1 : ℂ) -
        deriv (fun w => g w₁ w) w₂ =
        ((g w₁ (w₂ + (h_r : ℂ)) - g w₁ w₂) - deriv (fun w => g w₁ w) w₂ * (h_r : ℂ)) *
          (((m : ℝ) + 1 : ℝ) : ℂ) := by
      rw [hcast_hr]
      have hne : (((m : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hm_pos
      push_cast at hne ⊢; field_simp [hne]
    rw [hrew_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
    have hmul_le := mul_le_mul_of_nonneg_right hmvt_ϕ hm_pos.le
    have hcancel : h_r * ((m : ℝ) + 1) = 1 := by dsimp only [h_r]; field_simp [ne_of_gt hm_pos]
    calc ‖_‖ * ((m : ℝ) + 1) ≤ (B2 * h_r * h_r) * ((m : ℝ) + 1) := hmul_le
      _ = B2 * h_r * (h_r * ((m : ℝ) + 1)) := by ring
      _ = B2 * h_r := by rw [hcancel, mul_one]
      _ < ε := hh_eps
  exact hunif.tendstoLocallyUniformlyOn.differentiableOn hdiff_quot_holo isOpen_ball

/-- Induction on `k`: for separately holomorphic uniformly bounded `g : ℂ → ℂ → ℂ` on
`ball z₁ R₁ ×ˢ ball z₂ R₂`, `w₁ ↦ iteratedDeriv k (g w₁ ·) w₂` is holomorphic on `ball z₁ R₁`
for every `w₂ ∈ ball z₂ R₂`. -/
lemma holo_iteratedDeriv_param_of_separately_holo :
    ∀ (k : ℕ) {g : ℂ → ℂ → ℂ} {z₁ z₂ : ℂ} {R₁ R₂ M : ℝ},
      0 ≤ M →
      (∀ w₂ ∈ ball z₂ R₂, DifferentiableOn ℂ (fun w₁ => g w₁ w₂) (ball z₁ R₁)) →
      (∀ w₁ ∈ ball z₁ R₁, DifferentiableOn ℂ (fun w₂ => g w₁ w₂) (ball z₂ R₂)) →
      (∀ w₁ ∈ ball z₁ R₁, ∀ w₂ ∈ ball z₂ R₂, ‖g w₁ w₂‖ ≤ M) →
      ∀ w₂ ∈ ball z₂ R₂, DifferentiableOn ℂ (fun w₁ => iteratedDeriv k (fun w => g w₁ w) w₂) (ball z₁ R₁) := by
  intro k
  induction k with
  | zero =>
    intro g z₁ z₂ R₁ R₂ M _ hg₁ _ _ w₂ hw₂
    simpa [iteratedDeriv_zero] using hg₁ w₂ hw₂
  | succ k ih =>
    intro g z₁ z₂ R₁ R₂ M hM hg₁ hg₂ hbd w₂ hw₂
    -- Shrink R₂ slightly to R₂' = (R₂ + dist w₂ z₂) / 2 so w₂ ∈ ball z₂ R₂' and deriv_2 g is bounded on ball z₂ R₂'!
    set R₂' : ℝ := (R₂ + dist w₂ z₂) / 2
    have hR₂'_lt : R₂' < R₂ := by dsimp only [R₂']; linarith [mem_ball.mp hw₂]
    have hw₂' : w₂ ∈ ball z₂ R₂' := by rw [mem_ball]; dsimp only [R₂']; linarith [mem_ball.mp hw₂]
    have hgap : 0 < R₂ - R₂' := sub_pos.mpr hR₂'_lt
    have hg'_1 : ∀ w ∈ ball z₂ R₂', DifferentiableOn ℂ (fun w₁ => deriv (fun u => g w₁ u) w) (ball z₁ R₁) :=
      fun w hw => holo_deriv_param_of_separately_holo hM hg₁ hg₂ hbd (ball_subset_ball hR₂'_lt.le hw)
    have hg'_2 : ∀ w₁ ∈ ball z₁ R₁, DifferentiableOn ℂ (fun w => deriv (fun u => g w₁ u) w) (ball z₂ R₂') :=
      fun w₁ hw₁ => ((hg₂ w₁ hw₁).deriv isOpen_ball).mono (ball_subset_ball hR₂'_lt.le)
    have hg'_bd : ∀ w₁ ∈ ball z₁ R₁, ∀ w ∈ ball z₂ R₂', ‖deriv (fun u => g w₁ u) w‖ ≤ M / (R₂ - R₂') :=
      fun w₁ hw₁ w hw => by
        have hR2_pos : 0 < R₂ := lt_of_le_of_lt dist_nonneg (mem_ball.mp hw₂)
        exact norm_deriv_le_of_holo_ball hR2_pos hR₂'_lt hM (hg₂ w₁ hw₁) (hbd w₁ hw₁) hw
    have hrec := ih (div_nonneg hM hgap.le) hg'_1 hg'_2 hg'_bd w₂ hw₂'
    simpa [iteratedDeriv_succ'] using hrec

/-- Sharp mixed partial derivative bound on a 3D complex polydisc:
if `f : ℂ → ℂ → ℂ → ℂ` is separately holomorphic and bounded by `M` on
`ball x₀ r₁ ×ˢ ball s₀ r₂ ×ˢ ball c₀ r₃`, then on the half-polydisc every mixed partial derivative
satisfies `‖∂_x^{k₁} ∂_s^{k₂} ∂_c^{k₃} f (x, s, c)‖ ≤ k₁! k₂! k₃! M / ((r₁/2)^{k₁} (r₂/2)^{k₂} (r₃/2)^{k₃})`. -/
theorem norm_holo_polydisc_pderiv_le {f : ℂ → ℂ → ℂ → ℂ} {x₀ s₀ c₀ : ℂ} {r₁ r₂ r₃ M : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hM : 0 ≤ M)
    (hf₁ : ∀ s ∈ ball s₀ r₂, ∀ c ∈ ball c₀ r₃, DifferentiableOn ℂ (fun x => f x s c) (ball x₀ r₁))
    (hf₂ : ∀ x ∈ ball x₀ r₁, ∀ c ∈ ball c₀ r₃, DifferentiableOn ℂ (fun s => f x s c) (ball s₀ r₂))
    (hf₃ : ∀ x ∈ ball x₀ r₁, ∀ s ∈ ball s₀ r₂, DifferentiableOn ℂ (fun c => f x s c) (ball c₀ r₃))
    (hbd : ∀ x ∈ ball x₀ r₁, ∀ s ∈ ball s₀ r₂, ∀ c ∈ ball c₀ r₃, ‖f x s c‖ ≤ M)
    (k₁ k₂ k₃ : ℕ) {x s c : ℂ}
    (hx : x ∈ ball x₀ (r₁ / 2)) (hs : s ∈ ball s₀ (r₂ / 2)) (hc : c ∈ ball c₀ (r₃ / 2)) :
    ‖iteratedDeriv k₁ (fun x' => iteratedDeriv k₂ (fun s' => iteratedDeriv k₃ (fun c' => f x' s' c') c) s) x‖ ≤
      (k₁.factorial : ℝ) * (k₂.factorial : ℝ) * (k₃.factorial : ℝ) * M /
        ((r₁ / 2) ^ k₁ * (r₂ / 2) ^ k₂ * (r₃ / 2) ^ k₃) := by
  have hc_in : c ∈ ball c₀ r₃ := ball_subset_ball (half_lt_self hr₃).le hc
  let g₁ : ℂ → ℂ → ℂ := fun x' s' => iteratedDeriv k₃ (fun c' => f x' s' c') c
  have hg₁_holo₁ : ∀ s' ∈ ball s₀ r₂, DifferentiableOn ℂ (fun x' => g₁ x' s') (ball x₀ r₁) :=
    fun s' hs' => holo_iteratedDeriv_param_of_separately_holo k₃ hM
      (fun c' hc' => hf₁ s' hs' c' hc') (fun x' hx' => hf₃ x' hx' s' hs')
      (fun x' hx' c' hc' => hbd x' hx' s' hs' c' hc') c hc_in
  have hg₁_holo₂ : ∀ x' ∈ ball x₀ r₁, DifferentiableOn ℂ (fun s' => g₁ x' s') (ball s₀ r₂) :=
    fun x' hx' => holo_iteratedDeriv_param_of_separately_holo k₃ hM
      (fun c' hc' => hf₂ x' hx' c' hc') (fun s' hs' => hf₃ x' hx' s' hs')
      (fun s' hs' c' hc' => hbd x' hx' s' hs' c' hc') c hc_in
  let M₁ : ℝ := (k₃.factorial : ℝ) * M / (r₃ / 2) ^ k₃
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hg₁_bd : ∀ x' ∈ ball x₀ r₁, ∀ s' ∈ ball s₀ r₂, ‖g₁ x' s'‖ ≤ M₁ := fun x' hx' s' hs' => by
    have h := norm_iteratedDeriv_factorial_le_of_holo_ball (half_lt_self hr₃) hM
      (hf₃ x' hx' s' hs') (fun c' hc' => hbd x' hx' s' hs' c' hc') k₃ hc
    rwa [sub_half] at h
  have hs_in : s ∈ ball s₀ r₂ := ball_subset_ball (half_lt_self hr₂).le hs
  let g₂ : ℂ → ℂ := fun x' => iteratedDeriv k₂ (fun s' => g₁ x' s') s
  have hg₂_holo : DifferentiableOn ℂ g₂ (ball x₀ r₁) :=
    holo_iteratedDeriv_param_of_separately_holo k₂ hM₁_nn hg₁_holo₁ hg₁_holo₂ hg₁_bd s hs_in
  let M₂ : ℝ := (k₂.factorial : ℝ) * M₁ / (r₂ / 2) ^ k₂
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hg₂_bd : ∀ x' ∈ ball x₀ r₁, ‖g₂ x'‖ ≤ M₂ := fun x' hx' => by
    have h := norm_iteratedDeriv_factorial_le_of_holo_ball (half_lt_self hr₂) hM₁_nn
      (hg₁_holo₂ x' hx') (fun s' hs' => hg₁_bd x' hx' s' hs') k₂ hs
    rwa [sub_half] at h
  have hfinal := norm_iteratedDeriv_factorial_le_of_holo_ball (half_lt_self hr₁) hM₂_nn
    hg₂_holo hg₂_bd k₁ hx
  rw [sub_half] at hfinal
  refine hfinal.trans_eq ?_
  dsimp only [M₂, M₁]
  field_simp [ne_of_gt (half_pos hr₁), ne_of_gt (half_pos hr₂), ne_of_gt (half_pos hr₃)]

/-- Coordinate projection `p ↦ (p.ofLp i : ℂ)` as an `ℝ`-continuous linear map `Euc 3 →L[ℝ] ℂ`. -/
private noncomputable def coordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

private lemma norm_coordCLM_le (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖coordCLM i v‖ ≤ ‖v‖ := by
  simp only [coordCLM, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    Complex.norm_real]
  exact PiLp.norm_apply_le v i

/-- Monomial `k`-linear continuous map `v ↦ ∏_{j < n₁} v_j(0) * ∏_{n₁ ≤ j < n₁+n₂} v_j(1) * ∏_{n₁+n₂ ≤ j < k} v_j(2)`
with operator norm `≤ 1`. -/
private noncomputable def monoMultilinear (k n₁ n₂ : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin 3)) ℂ :=
  ContinuousMultilinearMap.mkPiAlgebraFin ℝ k ℂ |>.compContinuousLinearMap fun j : Fin k =>
    if (j : ℕ) < n₁ then coordCLM 0
    else if (j : ℕ) < n₁ + n₂ then coordCLM 1
    else coordCLM 2

private lemma monoMultilinear_norm_le (k n₁ n₂ : ℕ) :
    ‖monoMultilinear k n₁ n₂‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  rw [one_mul]
  unfold monoMultilinear
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  rw [norm_prod]
  gcongr with i
  split_ifs
  · exact norm_coordCLM_le 0 (v i)
  · exact norm_coordCLM_le 1 (v i)
  · exact norm_coordCLM_le 2 (v i)

private lemma monoMultilinear_diag (k n₁ n₂ n₃ : ℕ) (hsum : n₁ + n₂ + n₃ = k)
    (v : EuclideanSpace ℝ (Fin 3)) :
    monoMultilinear k n₁ n₂ (fun _ => v) =
      ((v.ofLp 0 : ℂ)) ^ n₁ * ((v.ofLp 1 : ℂ)) ^ n₂ * ((v.ofLp 2 : ℂ)) ^ n₃ := by
  unfold monoMultilinear
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  let f : Fin k → ℂ := fun i =>
    if (i : ℕ) < n₁ then (v.ofLp 0 : ℂ)
    else if (i : ℕ) < n₁ + n₂ then (v.ofLp 1 : ℂ)
    else (v.ofLp 2 : ℂ)
  have hf_eq : ∀ i : Fin k,
      (if (i : ℕ) < n₁ then coordCLM 0 else if (i : ℕ) < n₁ + n₂ then coordCLM 1 else coordCLM 2) v = f i := fun i => by
    dsimp only [f]
    split_ifs <;> rfl
  simp_rw [hf_eq]
  have hS1 : (Finset.univ.filter fun i : Fin k => (i : ℕ) < n₁).card = n₁ := by
    have hbij : Finset.univ.filter (fun i : Fin k => (i : ℕ) < n₁) =
        (Finset.range n₁).attach.image (fun m => ⟨m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      constructor
      · intro hi; exact ⟨i.1, hi, rfl⟩
      · rintro ⟨m, hm, rfl⟩; exact hm
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by simpa [Fin.ext_iff] using h)),
      Finset.card_attach, Finset.card_range]
  have hS2 : (Finset.univ.filter fun i : Fin k => n₁ ≤ (i : ℕ) ∧ (i : ℕ) < n₁ + n₂).card = n₂ := by
    have hbij : Finset.univ.filter (fun i : Fin k => n₁ ≤ (i : ℕ) ∧ (i : ℕ) < n₁ + n₂) =
        (Finset.range n₂).attach.image (fun m => ⟨n₁ + m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨i.1 - n₁, by omega, by omega⟩
      · rintro ⟨m, hm, heq⟩; omega
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)),
      Finset.card_attach, Finset.card_range]
  have hS3 : (Finset.univ.filter fun i : Fin k => n₁ + n₂ ≤ (i : ℕ)).card = n₃ := by
    have hbij : Finset.univ.filter (fun i : Fin k => n₁ + n₂ ≤ (i : ℕ)) =
        (Finset.range n₃).attach.image (fun m => ⟨n₁ + n₂ + m.1, by have := Finset.mem_range.mp m.2; omega⟩) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.ext_iff]
      constructor
      · intro h1; exact ⟨i.1 - (n₁ + n₂), by omega, by omega⟩
      · rintro ⟨m, hm, heq⟩; omega
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by
      have := congrArg Fin.val h; dsimp only at this; omega)),
      Finset.card_attach, Finset.card_range]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => (i : ℕ) < n₁)]
  have hpart1 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => (i : ℕ) < n₁), f i = ((v.ofLp 0 : ℂ)) ^ n₁ := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin k => (i : ℕ) < n₁), f i = (v.ofLp 0 : ℂ) := by
      intro i hi; simp only [Finset.mem_filter] at hi; simp [f, hi.2]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hS1]
  rw [hpart1]
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter (fun i : Fin k => ¬(i : ℕ) < n₁))
    (fun i : Fin k => (i : ℕ) < n₁ + n₂)]
  have hfilt2 : (Finset.univ.filter (fun i : Fin k => ¬(i : ℕ) < n₁)).filter (fun i : Fin k => (i : ℕ) < n₁ + n₂) =
      Finset.univ.filter (fun i : Fin k => n₁ ≤ (i : ℕ) ∧ (i : ℕ) < n₁ + n₂) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  have hfilt3 : (Finset.univ.filter (fun i : Fin k => ¬(i : ℕ) < n₁)).filter (fun i : Fin k => ¬(i : ℕ) < n₁ + n₂) =
      Finset.univ.filter (fun i : Fin k => n₁ + n₂ ≤ (i : ℕ)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega
  rw [hfilt2, hfilt3]
  have hpart2 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => n₁ ≤ (i : ℕ) ∧ (i : ℕ) < n₁ + n₂), f i =
      ((v.ofLp 1 : ℂ)) ^ n₂ := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin k => n₁ ≤ (i : ℕ) ∧ (i : ℕ) < n₁ + n₂),
        f i = (v.ofLp 1 : ℂ) := by
      intro i hi; simp only [Finset.mem_filter] at hi
      have h1 : ¬((i : ℕ) < n₁) := not_lt.mpr hi.2.1
      simp [f, h1, hi.2.2]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hS2]
  have hpart3 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => n₁ + n₂ ≤ (i : ℕ)), f i =
      ((v.ofLp 2 : ℂ)) ^ n₃ := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin k => n₁ + n₂ ≤ (i : ℕ)),
        f i = (v.ofLp 2 : ℂ) := by
      intro i hi; simp only [Finset.mem_filter] at hi
      have h1 : ¬((i : ℕ) < n₁) := by omega
      have h2 : ¬((i : ℕ) < n₁ + n₂) := by omega
      simp [f, h1, h2]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hS3]
  rw [hpart2, hpart3, mul_assoc]

/-- Multivariate complex-to-real smoothness and `iteratedFDeriv` bound on a polydisc:
if `f : ℂ → ℂ → ℂ → ℂ` is separately holomorphic and bounded by `M` on
`ball (x₀ : ℂ) r₁ ×ˢ ball (s₀ : ℂ) r₂ ×ˢ ball (c₀ : ℂ) r₃`, then its real restriction
`f_real (p : Euc 3) := (f (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)).re` is `ContDiffOn ℝ ⊤` on the open
box `B = {p | p 0 ∈ Ioo (x₀ - r₁/2) (x₀ + r₁/2) ∧ p 1 ∈ Ioo (s₀ - r₂/2) (s₀ + r₂/2) ∧ p 2 ∈ Ioo (c₀ - r₃/2) (c₀ + r₃/2)}`,
and for every `k : ℕ` and `p ∈ B`,
`‖iteratedFDeriv ℝ k f_real p‖ ≤ k! * (k + 1)^2 * M / (min (r₁ / 2) (min (r₂ / 2) (r₃ / 2)))^k`! -/
theorem holo_polydisc_real_contDiffOn_and_iteratedFDeriv_le
    {f : ℂ → ℂ → ℂ → ℂ} {x₀ s₀ c₀ r₁ r₂ r₃ M : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hM : 0 ≤ M)
    (hf₁ : ∀ s ∈ ball (s₀ : ℂ) r₂, ∀ c ∈ ball (c₀ : ℂ) r₃, DifferentiableOn ℂ (fun x => f x s c) (ball (x₀ : ℂ) r₁))
    (hf₂ : ∀ x ∈ ball (x₀ : ℂ) r₁, ∀ c ∈ ball (c₀ : ℂ) r₃, DifferentiableOn ℂ (fun s => f x s c) (ball (s₀ : ℂ) r₂))
    (hf₃ : ∀ x ∈ ball (x₀ : ℂ) r₁, ∀ s ∈ ball (s₀ : ℂ) r₂, DifferentiableOn ℂ (fun c => f x s c) (ball (c₀ : ℂ) r₃))
    (hbd : ∀ x ∈ ball (x₀ : ℂ) r₁, ∀ s ∈ ball (s₀ : ℂ) r₂, ∀ c ∈ ball (c₀ : ℂ) r₃, ‖f x s c‖ ≤ M) :
    let B : Set (EuclideanSpace ℝ (Fin 3)) :=
      {p | p.ofLp 0 ∈ Ioo (x₀ - r₁ / 2) (x₀ + r₁ / 2) ∧
           p.ofLp 1 ∈ Ioo (s₀ - r₂ / 2) (s₀ + r₂ / 2) ∧
           p.ofLp 2 ∈ Ioo (c₀ - r₃ / 2) (c₀ + r₃ / 2)}
    let f_real : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => (f (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)).re
    ContDiffOn ℝ ⊤ f_real B ∧
    ∀ (k : ℕ), ∀ p ∈ B,
      ‖iteratedFDeriv ℝ k f_real p‖ ≤
        (k.factorial : ℝ) * ((k : ℝ) + 1) ^ 2 * M / (min (r₁ / 2) (min (r₂ / 2) (r₃ / 2))) ^ k := by
  intro B f_real
  let fC : EuclideanSpace ℝ (Fin 3) → ℂ := fun p => f (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)
  set δ : ℝ := min (r₁ / 2) (min (r₂ / 2) (r₃ / 2))
  have hδ_pos : 0 < δ := lt_min (half_pos hr₁) (lt_min (half_pos hr₂) (half_pos hr₃))
  have hδ_le1 : δ ≤ r₁ / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ r₂ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le3 : δ ≤ r₃ / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Main local claim: at every p ∈ B, fC has an explicit formal power series P with radius ≥ δ and
  -- ‖P k‖ ≤ (k + 1)^2 * M / δ^k!
  have hlocal : ∀ p ∈ B,
      ContDiffAt ℝ ⊤ f_real p ∧
      ∀ k : ℕ, ‖iteratedFDeriv ℝ k f_real p‖ ≤
        (k.factorial : ℝ) * ((k : ℝ) + 1) ^ 2 * M / δ ^ k := by
    intro p hp
    rcases hp with ⟨hp0, hp1, hp2⟩
    have hx_ball : (p.ofLp 0 : ℂ) ∈ ball (x₀ : ℂ) (r₁ / 2) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hp0.1], by linarith [hp0.2]⟩
    have hs_ball : (p.ofLp 1 : ℂ) ∈ ball (s₀ : ℂ) (r₂ / 2) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
    have hc_ball : (p.ofLp 2 : ℂ) ∈ ball (c₀ : ℂ) (r₃ / 2) := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hp2.1], by linarith [hp2.2]⟩
    have hcb1 : closedBall (p.ofLp 0 : ℂ) (r₁ / 2) ⊆ ball (x₀ : ℂ) r₁ := fun z hz => by
      rw [mem_ball]; linarith [dist_triangle z (p.ofLp 0 : ℂ) (x₀ : ℂ), mem_closedBall.mp hz, mem_ball.mp hx_ball]
    have hcb2 : closedBall (p.ofLp 1 : ℂ) (r₂ / 2) ⊆ ball (s₀ : ℂ) r₂ := fun z hz => by
      rw [mem_ball]; linarith [dist_triangle z (p.ofLp 1 : ℂ) (s₀ : ℂ), mem_closedBall.mp hz, mem_ball.mp hs_ball]
    have hcb3 : closedBall (p.ofLp 2 : ℂ) (r₃ / 2) ⊆ ball (c₀ : ℂ) r₃ := fun z hz => by
      rw [mem_ball]; linarith [dist_triangle z (p.ofLp 2 : ℂ) (c₀ : ℂ), mem_closedBall.mp hz, mem_ball.mp hc_ball]
    -- Define the 3-variable Taylor coefficients a(n₁, n₂, n₃)
    let coeff : ℕ → ℕ → ℕ → ℂ := fun n₁ n₂ n₃ =>
      ((n₁.factorial : ℂ)⁻¹ * (n₂.factorial : ℂ)⁻¹ * (n₃.factorial : ℂ)⁻¹) *
        iteratedDeriv n₁ (fun x' => iteratedDeriv n₂ (fun s' =>
          iteratedDeriv n₃ (fun c' => f x' s' c') (p.ofLp 2)) (p.ofLp 1)) (p.ofLp 0)
    have hcoeff_bd : ∀ n₁ n₂ n₃ : ℕ,
        ‖coeff n₁ n₂ n₃‖ ≤ M / ((r₁ / 2) ^ n₁ * (r₂ / 2) ^ n₂ * (r₃ / 2) ^ n₃) := fun n₁ n₂ n₃ => by
      have hpd := norm_holo_polydisc_pderiv_le hr₁ hr₂ hr₃ hM hf₁ hf₂ hf₃ hbd n₁ n₂ n₃ hx_ball hs_ball hc_ball
      dsimp only [coeff]
      rw [norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_inv,
        Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
      have hf1_pos : (0 : ℝ) < (n₁.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n₁)
      have hf2_pos : (0 : ℝ) < (n₂.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n₂)
      have hf3_pos : (0 : ℝ) < (n₃.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n₃)
      calc (n₁.factorial : ℝ)⁻¹ * (n₂.factorial : ℝ)⁻¹ * (n₃.factorial : ℝ)⁻¹ * ‖_‖
          ≤ (n₁.factorial : ℝ)⁻¹ * (n₂.factorial : ℝ)⁻¹ * (n₃.factorial : ℝ)⁻¹ *
              ((n₁.factorial : ℝ) * (n₂.factorial : ℝ) * (n₃.factorial : ℝ) * M /
                ((r₁ / 2) ^ n₁ * (r₂ / 2) ^ n₂ * (r₃ / 2) ^ n₃)) := by gcongr
        _ = M / ((r₁ / 2) ^ n₁ * (r₂ / 2) ^ n₂ * (r₃ / 2) ^ n₃) := by
            field_simp [ne_of_gt hf1_pos, ne_of_gt hf2_pos, ne_of_gt hf3_pos]
    have hcoeff_bd_δ : ∀ n₁ n₂ n₃ : ℕ, ‖coeff n₁ n₂ n₃‖ ≤ M / δ ^ (n₁ + n₂ + n₃) := fun n₁ n₂ n₃ => by
      refine (hcoeff_bd n₁ n₂ n₃).trans ?_
      rw [pow_add, pow_add]
      exact div_le_div_of_nonneg_left hM (by positivity)
        (mul_le_mul (mul_le_mul (pow_le_pow_left₀ hδ_pos.le hδ_le1 n₁)
          (pow_le_pow_left₀ hδ_pos.le hδ_le2 n₂) (by positivity) (by positivity))
          (pow_le_pow_left₀ hδ_pos.le hδ_le3 n₃) (by positivity) (by positivity))
    -- Construct FormalMultilinearSeries P for fC at p
    let P : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin 3)) ℂ := fun k =>
      ∑ n₁ ∈ Finset.range (k + 1), ∑ n₂ ∈ Finset.range (k + 1 - n₁),
        coeff n₁ n₂ (k - n₁ - n₂) • monoMultilinear k n₁ n₂
    have hP_norm : ∀ k : ℕ, ‖P k‖ ≤ ((k : ℝ) + 1) ^ 2 * M / δ ^ k := fun k => by
      dsimp only [P]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n₁ ∈ Finset.range (k + 1),
            ‖∑ n₂ ∈ Finset.range (k + 1 - n₁), coeff n₁ n₂ (k - n₁ - n₂) • monoMultilinear k n₁ n₂‖
          ≤ ∑ n₁ ∈ Finset.range (k + 1),
              ∑ n₂ ∈ Finset.range (k + 1 - n₁), ‖coeff n₁ n₂ (k - n₁ - n₂) • monoMultilinear k n₁ n₂‖ :=
            Finset.sum_le_sum fun n₁ _ => norm_sum_le _ _
        _ ≤ ∑ _n₁ ∈ Finset.range (k + 1), ∑ _n₂ ∈ Finset.range (k + 1), (M / δ ^ k) := by
            refine Finset.sum_le_sum fun n₁ hn₁ => ?_
            have hn₁_le : n₁ ≤ k := by rw [Finset.mem_range] at hn₁; omega
            refine (Finset.sum_le_sum fun n₂ hn₂ => ?_).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity))
            have hn₂_le : n₁ + n₂ ≤ k := by rw [Finset.mem_range] at hn₂; omega
            have hsum_k : n₁ + n₂ + (k - n₁ - n₂) = k := by omega
            rw [norm_smul]
            calc ‖coeff n₁ n₂ (k - n₁ - n₂)‖ * ‖monoMultilinear k n₁ n₂‖
                ≤ (M / δ ^ (n₁ + n₂ + (k - n₁ - n₂))) * 1 :=
                  mul_le_mul (hcoeff_bd_δ n₁ n₂ (k - n₁ - n₂)) (monoMultilinear_norm_le k n₁ n₂)
                    (norm_nonneg _) (by positivity)
              _ = M / δ ^ k := by rw [hsum_k, mul_one]
        _ = ((k : ℝ) + 1) ^ 2 * M / δ ^ k := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
            ring
    -- Radius of P is ≥ δ
    have hP_rad : ENNReal.ofReal δ ≤ P.radius := by
      refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
      have ha_ne_top : a ≠ ⊤ := ne_top_of_lt ha
      set r' : ℝ := a.toReal
      have hr'_nn : 0 ≤ r' := ENNReal.toReal_nonneg
      have hr'_lt : r' < δ := by
        have h1 : ENNReal.ofReal r' = a := ENNReal.ofReal_toReal ha_ne_top
        rw [← h1] at ha
        exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp ha
      have ha_eq : a = ENNReal.ofReal r' := (ENNReal.ofReal_toReal ha_ne_top).symm
      rw [ha_eq]
      by_cases hr'0 : r' = 0
      · rw [hr'0, ENNReal.ofReal_zero]; exact bot_le
      · have hr'_pos : 0 < r' := lt_of_le_of_ne hr'_nn (Ne.symm hr'0)
        set q : ℝ := r' / δ
        have hq_pos : 0 < q := div_pos hr'_pos hδ_pos
        have hq_lt1 : q < 1 := (div_lt_one hδ_pos).mpr hr'_lt
        set sq : ℝ := Real.sqrt q
        have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hq_pos
        have hsq_lt1 : sq < 1 := by
          have : Real.sqrt q < Real.sqrt 1 := Real.sqrt_lt_sqrt hq_pos.le hq_lt1
          simpa [sq] using this
        set t : ℝ := sq⁻¹ - 1
        have ht_pos : 0 < t := by
          have : 1 < sq⁻¹ := one_lt_inv₀ hsq_pos |>.mpr hsq_lt1
          dsimp only [t]; linarith
        let r'_nn : NNReal := ⟨r', hr'_nn⟩
        have hr'_nnreal : ENNReal.ofReal r' = (r'_nn : ENNReal) :=
          ENNReal.ofReal_eq_coe_nnreal hr'_nn
        rw [hr'_nnreal]
        refine P.le_radius_of_bound ((1 + 1 / t) ^ 2 * M) fun k => ?_
        have h1pt : 1 + t = sq⁻¹ := by dsimp only [t]; ring
        have hpow_ge : 1 + (k : ℝ) * t ≤ (sq⁻¹) ^ k := by
          rw [← h1pt]
          simpa [mul_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ t) k
        have hlin_le : ((k : ℝ) + 1) * sq ^ k ≤ 1 + 1 / t := by
          rw [show sq ^ k = ((sq⁻¹) ^ k)⁻¹ by rw [inv_pow, inv_inv]]
          rw [mul_inv_le_iff₀ (pow_pos (inv_pos.mpr hsq_pos) k)]
          have h1 : (k : ℝ) + 1 ≤ (1 + 1 / t) * (1 + (k : ℝ) * t) := by
            have : (1 + 1 / t) * (1 + (k : ℝ) * t) = (k : ℝ) + 1 + (k : ℝ) * t + 1 / t := by
              field_simp [ne_of_gt ht_pos]; ring
            have hnn : 0 ≤ (k : ℝ) * t + 1 / t := by positivity
            linarith
          exact h1.trans (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
        have hsq_sq : sq ^ 2 = q := Real.sq_sqrt hq_pos.le
        have hquad_le : ((k : ℝ) + 1) ^ 2 * q ^ k ≤ (1 + 1 / t) ^ 2 := by
          have hrew : ((k : ℝ) + 1) ^ 2 * q ^ k = (((k : ℝ) + 1) * sq ^ k) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, hsq_sq]
          rw [hrew]
          exact pow_le_pow_left₀ (by positivity) hlin_le 2
        have hPk := hP_norm k
        calc ‖P k‖ * r' ^ k
            ≤ (((k : ℝ) + 1) ^ 2 * M / δ ^ k) * r' ^ k :=
              mul_le_mul_of_nonneg_right hPk (pow_nonneg hr'_nn k)
          _ = (((k : ℝ) + 1) ^ 2 * q ^ k) * M := by
              dsimp only [q]; rw [div_pow]; field_simp [ne_of_gt hδ_pos]
          _ ≤ (1 + 1 / t) ^ 2 * M := mul_le_mul_of_nonneg_right hquad_le hM
    -- Show HasFPowerSeriesOnBall fC P p (ENNReal.ofReal δ)
    have hP_sum : ∀ y ∈ Metric.eball (0 : EuclideanSpace ℝ (Fin 3)) (ENNReal.ofReal δ),
        HasSum (fun k : ℕ => P k (fun _ => y)) (fC (p + y)) := by
      intro y hy
      have hy_norm : ‖y‖ < δ := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
        exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hy
      have hy0 : ‖(y.ofLp 0 : ℂ)‖ < r₁ / 2 := by
        rw [Complex.norm_real]
        exact lt_of_le_of_lt (PiLp.norm_apply_le y 0) (lt_of_lt_of_le hy_norm hδ_le1)
      have hy1 : ‖(y.ofLp 1 : ℂ)‖ < r₂ / 2 := by
        rw [Complex.norm_real]
        exact lt_of_le_of_lt (PiLp.norm_apply_le y 1) (lt_of_lt_of_le hy_norm hδ_le2)
      have hy2 : ‖(y.ofLp 2 : ℂ)‖ < r₃ / 2 := by
        rw [Complex.norm_real]
        exact lt_of_le_of_lt (PiLp.norm_apply_le y 2) (lt_of_lt_of_le hy_norm hδ_le3)
      have hpx_in : (p.ofLp 0 : ℂ) + (y.ofLp 0 : ℂ) ∈ ball (x₀ : ℂ) r₁ :=
        hcb1 (mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact hy0.le))
      have hps_in : (p.ofLp 1 : ℂ) + (y.ofLp 1 : ℂ) ∈ ball (s₀ : ℂ) r₂ :=
        hcb2 (mem_closedBall.mpr (by rw [dist_eq_norm, add_sub_cancel_left]; exact hy1.le))
      -- Step 1: 1D Taylor expansion in c
      have hT3 : HasSum (fun n₃ : ℕ =>
          ((n₃.factorial : ℂ)⁻¹ * iteratedDeriv n₃ (fun c' => f ((p.ofLp 0 : ℂ) + y.ofLp 0) ((p.ofLp 1 : ℂ) + y.ofLp 1) c') (p.ofLp 2)) *
            ((y.ofLp 2 : ℂ)) ^ n₃)
          (f ((p.ofLp 0 : ℂ) + y.ofLp 0) ((p.ofLp 1 : ℂ) + y.ofLp 1) ((p.ofLp 2 : ℂ) + y.ofLp 2)) :=
        hasSum_taylor_of_holo_ball (half_pos hr₃) ((hf₃ _ hpx_in _ hps_in).mono hcb3) hy2
      -- Step 2: 1D Taylor expansion in s for each n₃
      have hT2 : ∀ n₃ : ℕ,
          HasSum (fun n₂ : ℕ =>
            ((n₂.factorial : ℂ)⁻¹ * (n₃.factorial : ℂ)⁻¹ *
              iteratedDeriv n₂ (fun s' => iteratedDeriv n₃ (fun c' => f ((p.ofLp 0 : ℂ) + y.ofLp 0) s' c') (p.ofLp 2)) (p.ofLp 1)) *
              ((y.ofLp 1 : ℂ)) ^ n₂)
            ((n₃.factorial : ℂ)⁻¹ *
              iteratedDeriv n₃ (fun c' => f ((p.ofLp 0 : ℂ) + y.ofLp 0) ((p.ofLp 1 : ℂ) + y.ofLp 1) c') (p.ofLp 2)) := by
        intro n₃
        have hholo_s : DifferentiableOn ℂ (fun s' => iteratedDeriv n₃ (fun c' => f ((p.ofLp 0 : ℂ) + y.ofLp 0) s' c') (p.ofLp 2)) (ball (s₀ : ℂ) r₂) :=
          holo_iteratedDeriv_param_of_separately_holo n₃ hM
            (fun c' hc' => hf₂ _ hpx_in c' hc') (fun s' hs' => hf₃ _ hpx_in s' hs')
            (fun s' hs' c' hc' => hbd _ hpx_in s' hs' c' hc') (p.ofLp 2) (ball_subset_ball (half_lt_self hr₃).le hc_ball)
        have hraw := (hasSum_taylor_of_holo_ball (half_pos hr₂) (hholo_s.mono hcb2) hy1).mul_left ((n₃.factorial : ℂ)⁻¹)
        exact hraw.congr_fun fun n₂ => by ring
      -- Step 3: 1D Taylor expansion in x for each (n₂, n₃)
      have hT1 : ∀ n₂ n₃ : ℕ,
          HasSum (fun n₁ : ℕ => coeff n₁ n₂ n₃ * ((y.ofLp 0 : ℂ)) ^ n₁)
            ((n₂.factorial : ℂ)⁻¹ * (n₃.factorial : ℂ)⁻¹ *
              iteratedDeriv n₂ (fun s' => iteratedDeriv n₃ (fun c' => f ((p.ofLp 0 : ℂ) + y.ofLp 0) s' c') (p.ofLp 2)) (p.ofLp 1)) := by
        intro n₂ n₃
        let g₁ : ℂ → ℂ → ℂ := fun x' s' => iteratedDeriv n₃ (fun c' => f x' s' c') (p.ofLp 2)
        have hg₁_1 : ∀ s' ∈ ball (s₀ : ℂ) r₂, DifferentiableOn ℂ (fun x' => g₁ x' s') (ball (x₀ : ℂ) r₁) :=
          fun s' hs' => holo_iteratedDeriv_param_of_separately_holo n₃ hM
            (fun c' hc' => hf₁ s' hs' c' hc') (fun x' hx' => hf₃ x' hx' s' hs')
            (fun x' hx' c' hc' => hbd x' hx' s' hs' c' hc') (p.ofLp 2) (ball_subset_ball (half_lt_self hr₃).le hc_ball)
        have hg₁_2 : ∀ x' ∈ ball (x₀ : ℂ) r₁, DifferentiableOn ℂ (fun s' => g₁ x' s') (ball (s₀ : ℂ) r₂) :=
          fun x' hx' => holo_iteratedDeriv_param_of_separately_holo n₃ hM
            (fun c' hc' => hf₂ x' hx' c' hc') (fun s' hs' => hf₃ x' hx' s' hs')
            (fun s' hs' c' hc' => hbd x' hx' s' hs' c' hc') (p.ofLp 2) (ball_subset_ball (half_lt_self hr₃).le hc_ball)
        have hg₁_bd : ∀ x' ∈ ball (x₀ : ℂ) r₁, ∀ s' ∈ ball (s₀ : ℂ) r₂,
            ‖g₁ x' s'‖ ≤ (n₃.factorial : ℝ) * M / (r₃ / 2) ^ n₃ := fun x' hx' s' hs' => by
          have h := norm_iteratedDeriv_factorial_le_of_holo_ball (half_lt_self hr₃) hM
            (hf₃ x' hx' s' hs') (fun c' hc' => hbd x' hx' s' hs' c' hc') n₃ hc_ball
          rwa [sub_half] at h
        have hholo_x : DifferentiableOn ℂ (fun x' => iteratedDeriv n₂ (fun s' => g₁ x' s') (p.ofLp 1)) (ball (x₀ : ℂ) r₁) :=
          holo_iteratedDeriv_param_of_separately_holo n₂ (by positivity) hg₁_1 hg₁_2 hg₁_bd (p.ofLp 1)
            (ball_subset_ball (half_lt_self hr₂).le hs_ball)
        have hraw := (hasSum_taylor_of_holo_ball (half_pos hr₁) (hholo_x.mono hcb1) hy0).mul_left
          ((n₂.factorial : ℂ)⁻¹ * (n₃.factorial : ℂ)⁻¹)
        exact hraw.congr_fun fun n₁ => by dsimp only [coeff, g₁]; ring
      -- Absolute summability of the triple series
      let term : ℕ × ℕ × ℕ → ℂ := fun t =>
        coeff t.1 t.2.1 t.2.2 * ((y.ofLp 0 : ℂ)) ^ t.1 * ((y.ofLp 1 : ℂ)) ^ t.2.1 * ((y.ofLp 2 : ℂ)) ^ t.2.2
      have hq1 : ‖(y.ofLp 0 : ℂ)‖ / (r₁ / 2) < 1 := (div_lt_one (half_pos hr₁)).mpr hy0
      have hq2 : ‖(y.ofLp 1 : ℂ)‖ / (r₂ / 2) < 1 := (div_lt_one (half_pos hr₂)).mpr hy1
      have hq3 : ‖(y.ofLp 2 : ℂ)‖ / (r₃ / 2) < 1 := (div_lt_one (half_pos hr₃)).mpr hy2
      have hterm_summable : Summable term := by
        have hprod_sum : Summable (fun t : ℕ × ℕ × ℕ =>
            M * ((‖(y.ofLp 0 : ℂ)‖ / (r₁ / 2)) ^ t.1 *
              ((‖(y.ofLp 1 : ℂ)‖ / (r₂ / 2)) ^ t.2.1 * (‖(y.ofLp 2 : ℂ)‖ / (r₃ / 2)) ^ t.2.2))) :=
          ((summable_geometric_of_lt_one (by positivity) hq1).mul_of_nonneg
            ((summable_geometric_of_lt_one (by positivity) hq2).mul_of_nonneg
              (summable_geometric_of_lt_one (by positivity) hq3)
              (fun _ => by positivity) (fun _ => by positivity))
            (fun _ => by positivity) (fun _ => by positivity)).mul_left M
        refine Summable.of_norm_bounded hprod_sum fun t => ?_
        dsimp only [term]
        rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
        have hc := hcoeff_bd t.1 t.2.1 t.2.2
        calc ‖coeff t.1 t.2.1 t.2.2‖ * ‖(y.ofLp 0 : ℂ)‖ ^ t.1 * ‖(y.ofLp 1 : ℂ)‖ ^ t.2.1 * ‖(y.ofLp 2 : ℂ)‖ ^ t.2.2
            ≤ (M / ((r₁ / 2) ^ t.1 * (r₂ / 2) ^ t.2.1 * (r₃ / 2) ^ t.2.2)) *
                ‖(y.ofLp 0 : ℂ)‖ ^ t.1 * ‖(y.ofLp 1 : ℂ)‖ ^ t.2.1 * ‖(y.ofLp 2 : ℂ)‖ ^ t.2.2 := by gcongr
          _ = M * ((‖(y.ofLp 0 : ℂ)‖ / (r₁ / 2)) ^ t.1 *
                ((‖(y.ofLp 1 : ℂ)‖ / (r₂ / 2)) ^ t.2.1 * (‖(y.ofLp 2 : ℂ)‖ / (r₃ / 2)) ^ t.2.2)) := by
              have hmul_div : ∀ (M' a b c d₁ d₂ d₃ : ℝ) (n₁ n₂ n₃ : ℕ),
                  M' / (d₁ ^ n₁ * d₂ ^ n₂ * d₃ ^ n₃) * a ^ n₁ * b ^ n₂ * c ^ n₃ =
                  M' * ((a / d₁) ^ n₁ * ((b / d₂) ^ n₂ * (c / d₃) ^ n₃)) :=
                fun M' a b c d₁ d₂ d₃ n₁ n₂ n₃ => by rw [div_pow, div_pow, div_pow]; ring
              exact hmul_div M _ _ _ (r₁ / 2) (r₂ / 2) (r₃ / 2) t.1 t.2.1 t.2.2
      -- Connect the triple sum to fC (p + y)
      have hfC_eq : fC (p + y) = ∑' t : ℕ × ℕ × ℕ, term t := by
        have hpy : fC (p + y) = f ((p.ofLp 0 : ℂ) + y.ofLp 0) ((p.ofLp 1 : ℂ) + y.ofLp 1) ((p.ofLp 2 : ℂ) + y.ofLp 2) := by
          dsimp only [fC]; simp [PiLp.add_apply]
        rw [hpy, ← hT3.tsum_eq]
        have hinner3 : ∀ n₃ : ℕ,
            ((n₃.factorial : ℂ)⁻¹ *
              iteratedDeriv n₃ (fun c' => f ((p.ofLp 0 : ℂ) + y.ofLp 0) ((p.ofLp 1 : ℂ) + y.ofLp 1) c') (p.ofLp 2)) *
              ((y.ofLp 2 : ℂ)) ^ n₃ =
            ∑' n₂ : ℕ, ∑' n₁ : ℕ, term (n₁, n₂, n₃) := fun n₃ => by
          rw [← ((hT2 n₃).mul_right (((y.ofLp 2 : ℂ)) ^ n₃)).tsum_eq]
          congr 1; ext n₂
          have h1 := ((hT1 n₂ n₃).mul_right (((y.ofLp 1 : ℂ)) ^ n₂)).mul_right (((y.ofLp 2 : ℂ)) ^ n₃)
          exact (h1.congr_fun fun n₁ => rfl).tsum_eq.symm
        simp_rw [hinner3]
        -- Reorder triple sum (n₃, n₂, n₁) ↔ (n₁, n₂, n₃) via Summable.tsum_prod
        let e : (ℕ × ℕ × ℕ) ≃ (ℕ × (ℕ × ℕ)) :=
          { toFun := fun t => (t.2.2, (t.2.1, t.1))
            invFun := fun t => (t.2.2, (t.2.1, t.1))
            left_inv := fun ⟨_, _, _⟩ => rfl
            right_inv := fun ⟨_, _, _⟩ => rfl }
        have hsum_e : Summable (fun t : ℕ × (ℕ × ℕ) => term (e.symm t)) :=
          hterm_summable.comp_injective e.symm.injective
        rw [← e.symm.tsum_eq]
        rw [hsum_e.tsum_prod' (fun n₃ => hsum_e.comp_injective (Prod.mk_right_injective n₃))]
        congr 1; ext n₃
        have hsum_inner : Summable (fun p' : ℕ × ℕ => term (e.symm (n₃, p'))) :=
          hsum_e.comp_injective (Prod.mk_right_injective n₃)
        rw [hsum_inner.tsum_prod' (fun n₂ => hsum_inner.comp_injective (Prod.mk_right_injective n₂))]
        rfl
      -- Group triple sum by total degree k = n₁ + n₂ + n₃ to match P k (fun _ => y)!
      have hP_eval : ∀ k : ℕ,
          HasSum (fun t : {t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = k} => term t.1) (P k (fun _ => y)) := fun k => by
        have hfib_fin : Finite {t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = k} := by
          refine Finite.of_injective
            (fun t : {t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = k} =>
              (⟨t.1.1, by omega⟩, ⟨t.1.2.1, by omega⟩) : _ → Fin (k + 1) × Fin (k + 1)) ?_
          rintro ⟨⟨a1, a2, a3⟩, ha⟩ ⟨⟨b1, b2, b3⟩, hb⟩ h
          simp only [Prod.mk.injEq, Fin.mk.injEq] at h
          change a1 + a2 + a3 = k at ha
          change b1 + b2 + b3 = k at hb
          have ha3 : a3 = b3 := by omega
          exact Subtype.ext (Prod.ext h.1 (Prod.ext h.2 ha3))
        let _instF : Fintype {t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = k} := Fintype.ofFinite _
        have hsum_eq : ∑ t : {t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = k}, term t.1 = P k (fun _ => y) := by
          symm
          dsimp only [P]
          simp only [sum_apply, smul_apply, smul_eq_mul]
          have hsig_eq : (∑ x ∈ Finset.range (k + 1), ∑ x_1 ∈ Finset.range (k + 1 - x),
              coeff x x_1 (k - x - x_1) * monoMultilinear k x x_1 (fun _ => y)) =
            ∑ x ∈ (Finset.range (k + 1)).sigma (fun n₁ => Finset.range (k + 1 - n₁)),
              coeff x.1 x.2 (k - x.1 - x.2) * monoMultilinear k x.1 x.2 (fun _ => y) :=
            (Finset.sum_sigma (Finset.range (k + 1)) (fun n₁ => Finset.range (k + 1 - n₁))
              (fun x => coeff x.1 x.2 (k - x.1 - x.2) * monoMultilinear k x.1 x.2 (fun _ => y))).symm
          rw [hsig_eq]
          refine Finset.sum_bij
            (fun x hx => ⟨(x.1, x.2, k - x.1 - x.2), by
              simp only [Finset.mem_sigma, Finset.mem_range] at hx; dsimp only; omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb h => by
              simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
              exact Sigma.ext h.1 (heq_of_eq h.2.1))
            (fun t _ => ⟨⟨t.1.1, t.1.2.1⟩, by
              simp only [Finset.mem_sigma, Finset.mem_range]; have := t.2; omega, by
              apply Subtype.ext; rcases t with ⟨⟨t1, t2, t3⟩, ht⟩; dsimp only at ht ⊢
              have ht3 : k - t1 - t2 = t3 := by omega
              exact Prod.ext rfl (Prod.ext rfl ht3)⟩)
            fun x hx => ?_
          simp only [Finset.mem_sigma, Finset.mem_range] at hx
          rw [monoMultilinear_diag k x.1 x.2 (k - x.1 - x.2) (by omega) y]
          dsimp only [term]; ring
        rw [← hsum_eq]
        exact hasSum_fintype _
      rw [hfC_eq]
      let e_fib := Equiv.sigmaFiberEquiv (fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2)
      have hsig : HasSum (fun s : Σ k : ℕ, {t : ℕ × ℕ × ℕ // t.1 + t.2.1 + t.2.2 = k} => term (e_fib s))
          (∑' t : ℕ × ℕ × ℕ, term t) :=
        e_fib.hasSum_iff.mpr hterm_summable.hasSum
      exact hsig.sigma hP_eval
    have hps_ball : HasFPowerSeriesOnBall fC P p (ENNReal.ofReal δ) :=
      { r_le := hP_rad
        r_pos := ENNReal.ofReal_pos.mpr hδ_pos
        hasSum := fun {y} hy => hP_sum y hy }
    -- Compose with Complex.reCLM to get HasFPowerSeriesOnBall for f_real!
    have hps_real : HasFPowerSeriesOnBall f_real (Complex.reCLM.compFormalMultilinearSeries P) p (ENNReal.ofReal δ) :=
      Complex.reCLM.comp_hasFPowerSeriesOnBall hps_ball
    have hps_real_at : HasFPowerSeriesAt f_real (Complex.reCLM.compFormalMultilinearSeries P) p :=
      hps_real.hasFPowerSeriesAt
    constructor
    · exact hps_real_at.analyticAt.contDiffAt
    · intro k
      have hre_norm : ‖Complex.reCLM‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
        rw [one_mul, Complex.reCLM_apply, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm z
      have hcomp_norm : ‖Complex.reCLM.compFormalMultilinearSeries P k‖ ≤ ‖P k‖ := by
        calc ‖Complex.reCLM.compContinuousMultilinearMap (P k)‖
            ≤ ‖Complex.reCLM‖ * ‖P k‖ := ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
          _ ≤ 1 * ‖P k‖ := mul_le_mul_of_nonneg_right hre_norm (norm_nonneg _)
          _ = ‖P k‖ := one_mul _
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      rw [hps_real.iteratedFDeriv_eq_sum_of_completeSpace v]
      calc ‖∑ σ : Equiv.Perm (Fin k), (Complex.reCLM.compFormalMultilinearSeries P k) (fun i => v (σ i))‖
          ≤ ∑ σ : Equiv.Perm (Fin k), ‖(Complex.reCLM.compFormalMultilinearSeries P k) (fun i => v (σ i))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ σ : Equiv.Perm (Fin k), ‖Complex.reCLM.compFormalMultilinearSeries P k‖ * ∏ i : Fin k, ‖v (σ i)‖ :=
            Finset.sum_le_sum fun σ _ => ContinuousMultilinearMap.le_opNorm _ _
        _ = ∑ _σ : Equiv.Perm (Fin k), (‖Complex.reCLM.compFormalMultilinearSeries P k‖ * ∏ i : Fin k, ‖v i‖) := by
            congr 1; ext σ; congr 1; exact Equiv.prod_comp σ (fun i => ‖v i‖)
        _ = (k.factorial : ℝ) * ‖Complex.reCLM.compFormalMultilinearSeries P k‖ * ∏ i : Fin k, ‖v i‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        _ ≤ (k.factorial : ℝ) * ‖P k‖ * ∏ i : Fin k, ‖v i‖ := by
            gcongr
        _ ≤ (k.factorial : ℝ) * (((k : ℝ) + 1) ^ 2 * M / δ ^ k) * ∏ i : Fin k, ‖v i‖ := by
            gcongr; exact hP_norm k
        _ = (k.factorial : ℝ) * ((k : ℝ) + 1) ^ 2 * M / δ ^ k * ∏ i : Fin k, ‖v i‖ := by ring
  exact ⟨fun p hp => (hlocal p hp).1.contDiffWithinAt, fun k p hp => (hlocal p hp).2 k⟩

end AttractingTori.Proofs.SystemInstantiations

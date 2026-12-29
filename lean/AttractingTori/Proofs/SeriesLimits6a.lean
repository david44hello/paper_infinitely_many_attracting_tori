-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.SeriesLimits
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace AttractingTori.Proofs.SeriesLimits6a

open scoped Real Topology BigOperators ContDiff
open Complex Filter Metric Set MeasureTheory
open AttractingTori.Proofs.SeriesLimits

/-!
# Section 6a: Single-kernel limiting averaged-drift series

This file establishes for Section 6a ("One kernel"):
1. The weighted sum `singleSumN N s = ∑'_{n : ℤ} a^{2|n|} / (n + 2N + s)` where
   `a = (1 + r) * (1 - r)^2` and `r = 1 / (2N + s)`.
2. Integrability of the integrand of
   `C0_const = ∫ x in Ioi 0, (exp (-2|x - 1|) - exp (-2(1 + x))) / x`.
3. Holomorphicity `singleSumN_differentiableOn` on `ball (s₀ : ℂ) δ` for large `N`.
4. Uniform convergence `singleSumN_tendstoUniformlyOn` on `closedBall (s₀ : ℂ) δ` to
   `π e^{-2} cot(π s) + C0_const`.
5. `C^k` locally uniform convergence `singleSumN_tendstoLocallyUniformlyOn_iteratedDeriv`
   on `ball (s₀ : ℂ) δ`.
6. Properties of the limiting radial drift `F_cot` and critical parameter `c_star_cot`:
   `F_cot c_star_cot (13 / 14) = 0`, exact derivative formula, and `deriv (F_cot c) s < 0`
   for all `s ∈ Set.Ioo 0 1`.
-/

/-! ### 1. Definitions and integrability of `C0_const` -/

/-- The weighted single-kernel sum of Section 6a:
`singleSumN N s = ∑'_{n : ℤ} ((1 + r) * (1 - r)^2)^{2|n|} / (n + 2N + s)`
with `r = 1 / (2N + s)`. -/
noncomputable def singleSumN (N : ℕ) (s : ℂ) : ℂ :=
  let r : ℂ := 1 / (2 * (N : ℂ) + s)
  ∑' n : ℤ, ((1 + r) * (1 - r) ^ 2) ^ (2 * n.natAbs) / ((n : ℂ) + 2 * (N : ℂ) + s)

/-- The integrand `(exp (-2 |x - 1|) - exp (-2 (1 + x))) / x` of `C0_const`. -/
noncomputable def C0_integrand (x : ℝ) : ℝ :=
  (Real.exp (-2 * |x - 1|) - Real.exp (-2 * (1 + x))) / x

/-- The Section 6a constant `C_0 = ∫_0^∞ (e^{-2|x-1|} - e^{-2(1+x)}) / x dx`. -/
noncomputable def C0_const : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (Real.exp (-2 * |x - 1|) - Real.exp (-2 * (1 + x))) / x

lemma C0_integrand_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ C0_integrand x := by
  unfold C0_integrand
  apply div_nonneg _ hx.le
  have habs : |x - 1| ≤ 1 + x := abs_le.mpr ⟨by linarith, by linarith⟩
  have hexp : Real.exp (-2 * (1 + x)) ≤ Real.exp (-2 * |x - 1|) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

lemma C0_integrand_le_four {x : ℝ} (hx : 0 < x) : C0_integrand x ≤ 4 := by
  unfold C0_integrand
  by_cases hx1 : x ≤ 1
  · have habs : |x - 1| = 1 - x := by
      rw [abs_of_nonpos (by linarith)]; ring
    rw [habs]
    have hfac : Real.exp (-2 * (1 - x)) - Real.exp (-2 * (1 + x)) =
        Real.exp (2 * x - 2) * (1 - Real.exp (-4 * x)) := by
      calc Real.exp (-2 * (1 - x)) - Real.exp (-2 * (1 + x))
          = Real.exp (2 * x - 2) - Real.exp ((2 * x - 2) + (-4 * x)) := by
            congr 1 <;> congr 1 <;> ring
        _ = Real.exp (2 * x - 2) - Real.exp (2 * x - 2) * Real.exp (-4 * x) := by
            rw [Real.exp_add]
        _ = Real.exp (2 * x - 2) * (1 - Real.exp (-4 * x)) := by ring
    rw [hfac, div_le_iff₀ hx]
    have h1 : 1 - Real.exp (-4 * x) ≤ 4 * x := by
      linarith [Real.add_one_le_exp (-4 * x)]
    have h2 : Real.exp (2 * x - 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h3 : 0 ≤ 1 - Real.exp (-4 * x) := by
      have : Real.exp (-4 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    calc Real.exp (2 * x - 2) * (1 - Real.exp (-4 * x))
        ≤ 1 * (4 * x) := mul_le_mul h2 h1 h3 zero_le_one
      _ = 4 * x := one_mul _
  · have hx1' : 1 < x := lt_of_not_ge hx1
    have habs : |x - 1| = x - 1 := abs_of_pos (by linarith)
    rw [habs, div_le_iff₀ hx]
    have h1 : Real.exp (-2 * (x - 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h2 : 0 < Real.exp (-2 * (1 + x)) := Real.exp_pos _
    linarith

lemma C0_integrand_le_exp {x : ℝ} (hx : 1 ≤ x) :
    C0_integrand x ≤ Real.exp 2 * Real.exp (-2 * x) := by
  unfold C0_integrand
  have hxpos : 0 < x := by linarith
  have habs : |x - 1| = x - 1 := abs_of_nonneg (by linarith)
  rw [habs, div_le_iff₀ hxpos]
  have h1 : Real.exp (-2 * (x - 1)) = Real.exp 2 * Real.exp (-2 * x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 0 < Real.exp (-2 * (1 + x)) := Real.exp_pos _
  have h3 : 0 < Real.exp 2 * Real.exp (-2 * x) := by positivity
  nlinarith

lemma C0_integrand_le_bound {x : ℝ} (hx : 0 < x) :
    C0_integrand x ≤ (4 * Real.exp 2) * Real.exp (-2 * x) := by
  by_cases hx1 : x ≤ 1
  · have h1 : C0_integrand x ≤ 4 := C0_integrand_le_four hx
    have h2 : (1 : ℝ) ≤ Real.exp (2 - 2 * x) := Real.one_le_exp (by linarith)
    have h3 : (4 * Real.exp 2) * Real.exp (-2 * x) = 4 * Real.exp (2 - 2 * x) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    linarith
  · have hx1' : 1 < x := lt_of_not_ge hx1
    have h1 : C0_integrand x ≤ Real.exp 2 * Real.exp (-2 * x) := C0_integrand_le_exp hx1'.le
    have hpos : 0 ≤ Real.exp 2 * Real.exp (-2 * x) := by positivity
    linarith

lemma continuousOn_C0_integrand : ContinuousOn C0_integrand (Set.Ioi (0 : ℝ)) := by
  unfold C0_integrand
  refine ContinuousOn.div ?_ continuousOn_id (fun x hx => ne_of_gt hx)
  refine ContinuousOn.sub ?_ ?_
  · exact (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))))).continuousOn
  · exact (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.add continuous_id))).continuousOn

/-- The integrand of `C0_const` is integrable on `Set.Ioi (0 : ℝ)`. -/
theorem integrableOn_C0_integrand :
    IntegrableOn (fun x : ℝ => (Real.exp (-2 * |x - 1|) - Real.exp (-2 * (1 + x))) / x)
      (Set.Ioi (0 : ℝ)) volume := by
  change IntegrableOn C0_integrand (Set.Ioi (0 : ℝ)) volume
  have hdom : IntegrableOn (fun x : ℝ => (4 * Real.exp 2) * Real.exp (-2 * x))
      (Set.Ioi (0 : ℝ)) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul (4 * Real.exp 2)
  refine Integrable.mono' hdom ?_ ?_
  · exact continuousOn_C0_integrand.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (C0_integrand_nonneg hx)]
    exact C0_integrand_le_bound hx

/-! ### 2. Complex exponential Lipschitz bound on the left half-plane and disc estimates -/

/-- `Complex.exp` is 1-Lipschitz on the closed left half-plane `{z : ℂ | z.re ≤ 0}`. -/
private lemma norm_exp_sub_exp_le {u v : ℂ} (hu : u.re ≤ 0) (hv : v.re ≤ 0) :
    ‖Complex.exp u - Complex.exp v‖ ≤ ‖u - v‖ := by
  let f : ℝ → ℂ := fun t => Complex.exp (v + (t : ℂ) * (u - v))
  let f' : ℝ → ℂ := fun t => Complex.exp (v + (t : ℂ) * (u - v)) * (u - v)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => v + (x : ℂ) * (u - v)) (u - v) t := by
      have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t :=
        Complex.ofRealCLM.hasDerivAt
      simpa using (hof.mul_const (u - v)).const_add v
    exact (Complex.hasDerivAt_exp _).comp t h1
  have hcont : Continuous f' := by
    refine (Complex.continuous_exp.comp ?_).mul continuous_const
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hftc : ∫ t in (0 : ℝ)..1, f' t = Complex.exp u - Complex.exp v := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    simpa [f] using h
  rw [← hftc]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖f' t‖ ≤ ‖u - v‖ := by
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    dsimp only [f']
    rw [norm_mul, Complex.norm_exp]
    have hre : (v + (t : ℂ) * (u - v)).re = (1 - t) * v.re + t * u.re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, zero_mul, sub_zero]
      ring
    rw [hre]
    have hre_le : (1 - t) * v.re + t * u.re ≤ 0 := by
      have h1 : (1 - t) * v.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) hv
      have h2 : t * u.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1.le hu
      linarith
    have hexp1 : Real.exp ((1 - t) * v.re + t * u.re) ≤ 1 := Real.exp_le_one_iff.mpr hre_le
    calc Real.exp ((1 - t) * v.re + t * u.re) * ‖u - v‖
        ≤ 1 * ‖u - v‖ := mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _)
      _ = ‖u - v‖ := one_mul _
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hint

/-- Uniform disc estimates for `a = (1 + r) * (1 - r)^2`, `r = 1 / (2N + s)` on
`closedBall (s₀ : ℂ) δ` with `0 < s₀ < 1`. -/
lemma single_a_estimates {s₀ δ : ℝ} (hs₀ : 0 < s₀) (_hs₁ : s₀ < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < min s₀ (1 - s₀) / 2) :
    ∃ N₀ : ℕ, 20 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ s ∈ closedBall (s₀ : ℂ) δ,
      let r : ℂ := 1 / (2 * (N : ℂ) + s)
      let a : ℂ := (1 + r) * (1 - r) ^ 2
      (∀ k : ℤ, ‖(k : ℂ) + s‖ ≥ δ) ∧
      ‖2 * (N : ℂ) + s‖ ≥ (N : ℝ) ∧
      ‖a‖ ≤ 1 - 1 / (4 * (N : ℝ)) ∧
      ‖1 - a ^ 2‖ ≤ 4 / (N : ℝ) ∧
      ‖(2 * (N : ℂ)) * Complex.log a - (-1 : ℂ)‖ ≤ 22 / (N : ℝ) ∧
      a ≠ 0 := by
  have hδ_lt_s₀ : δ < s₀ / 2 := lt_of_lt_of_le hδ1 (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hδ_lt_1ms₀ : δ < (1 - s₀) / 2 := lt_of_lt_of_le hδ1 (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  refine ⟨20, le_rfl, fun N hN s hs => ?_⟩
  dsimp only
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN20 : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs_dist : ‖s - (s₀ : ℂ)‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
  have hs_re_lo : s₀ - δ ≤ s.re := by
    have h1 := Complex.abs_re_le_norm (s - (s₀ : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith [(abs_le.mp (h1.trans hs_dist)).1]
  have hs_re_hi : s.re ≤ s₀ + δ := by
    have h1 := Complex.abs_re_le_norm (s - (s₀ : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    linarith [(abs_le.mp (h1.trans hs_dist)).2]
  have hs_im : |s.im| ≤ δ := by
    have h1 := Complex.abs_im_le_norm (s - (s₀ : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h1
    exact h1.trans hs_dist
  have hs_norm : ‖s‖ ≤ 2 := by
    have h1 : ‖s‖ ≤ ‖s - (s₀ : ℂ)‖ + ‖(s₀ : ℂ)‖ := by
      simpa using norm_add_le (s - (s₀ : ℂ)) (s₀ : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hs₀.le] at h1
    linarith
  -- (1) ‖k + s‖ ≥ δ for all k ∈ ℤ
  have h1 : ∀ k : ℤ, ‖(k : ℂ) + s‖ ≥ δ := by
    intro k
    have hre := Complex.abs_re_le_norm ((k : ℂ) + s)
    simp only [Complex.add_re, Complex.intCast_re] at hre
    by_cases hk : k ≥ 0
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : δ ≤ (k : ℝ) + s.re := by linarith
      exact le_trans this (le_trans (le_abs_self _) hre)
    · have hk1 : k ≤ -1 := by omega
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      have : δ ≤ |((k : ℝ) + s.re)| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      exact le_trans this hre
  -- (2) Bounds on w = 2N + s and r = 1/w
  set w : ℂ := 2 * (N : ℂ) + s
  set r : ℂ := 1 / w
  set a : ℂ := (1 + r) * (1 - r) ^ 2
  have hw_re_lo : 2 * (N : ℝ) ≤ w.re := by
    simp only [w, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
    linarith
  have hw_re_hi : w.re ≤ 2 * (N : ℝ) + 1 := by
    simp only [w, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
    linarith
  have hw_im : |w.im| ≤ 1 := by
    have : w.im = s.im := by simp [w]
    rw [this]; linarith
  have hw_norm_lo : (N : ℝ) ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w
    linarith [le_abs_self w.re]
  have hw_ne : w ≠ 0 := by intro h; rw [h, norm_zero] at hw_norm_lo; linarith
  have hr_norm : ‖r‖ ≤ 1 / (N : ℝ) := by
    dsimp only [r]
    rw [one_div, norm_inv]
    exact (inv_anti₀ hNpos hw_norm_lo).trans_eq (one_div (N : ℝ)).symm
  have hr_le_120 : ‖r‖ ≤ 1 / 20 := by
    have : 1 / (N : ℝ) ≤ 1 / 20 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hN20
    linarith
  -- (3) ‖1 - r‖ ≤ 1 - 3/(8N) and ‖a‖ ≤ 1 - 1/(4N)
  have hnorm_sq : ‖1 - r‖ ^ 2 = 1 - (2 * w.re - 1) / ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hinv_re : r.re = w.re / Complex.normSq w := by rw [show r = w⁻¹ from one_div w, Complex.inv_re]
    have hinv_im : r.im = -w.im / Complex.normSq w := by rw [show r = w⁻¹ from one_div w, Complex.inv_im]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, hinv_re,
      hinv_im, Complex.sq_norm]
    have hns : Complex.normSq w = w.re * w.re + w.im * w.im := Complex.normSq_apply w
    have hns_ne : Complex.normSq w ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hw_ne)
    field_simp [hns_ne]
    nlinarith [hns]
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (by linarith)
  have hw_sq_tight : ‖w‖ ^ 2 ≤ 5 * (N : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have him2 : w.im * w.im ≤ 1 := by nlinarith [abs_le.mp hw_im]
    nlinarith
  have hfrac : (2 * w.re - 1) / ‖w‖ ^ 2 ≥ 3 / (4 * (N : ℝ)) := by
    rw [ge_iff_le, div_le_div_iff₀ (by positivity) hw_sq_pos]
    nlinarith
  have h1mr_le : ‖1 - r‖ ≤ 1 - 3 / (8 * (N : ℝ)) := by
    have hsq : ‖1 - r‖ ^ 2 ≤ (1 - 3 / (8 * (N : ℝ))) ^ 2 := by
      have h2 : (1 - 3 / (8 * (N : ℝ))) ^ 2 = 1 - 3 / (4 * (N : ℝ)) + 9 / (64 * (N : ℝ) ^ 2) := by
        field_simp; ring
      have h3 : 0 ≤ 9 / (64 * (N : ℝ) ^ 2) := by positivity
      linarith
    have hnn : 0 ≤ 1 - 3 / (8 * (N : ℝ)) := by
      have : 3 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    nlinarith [norm_nonneg (1 - r)]
  have ha_sub : a - (1 - r) = r ^ 2 * (r - 1) := by dsimp only [a]; ring
  have ha_sub_norm : ‖a - (1 - r)‖ ≤ 2 / (N : ℝ) ^ 2 := by
    rw [ha_sub, norm_mul, norm_pow]
    have hrm1 : ‖r - 1‖ ≤ 2 := by
      calc ‖r - 1‖ ≤ ‖r‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖r‖ + 1 := by simp
        _ ≤ 2 := by linarith
    have hr2 : ‖r‖ ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
      calc ‖r‖ ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg r) hr_norm 2
        _ = 1 / (N : ℝ) ^ 2 := by ring
    calc ‖r‖ ^ 2 * ‖r - 1‖ ≤ (1 / (N : ℝ) ^ 2) * 2 :=
          mul_le_mul hr2 hrm1 (norm_nonneg _) (by positivity)
      _ = 2 / (N : ℝ) ^ 2 := by ring
  have ha_le : ‖a‖ ≤ 1 - 1 / (4 * (N : ℝ)) := by
    have htri : ‖a‖ ≤ ‖1 - r‖ + ‖a - (1 - r)‖ := by
      simpa using norm_add_le (1 - r) (a - (1 - r))
    have h2N : 2 / (N : ℝ) ^ 2 ≤ 1 / (8 * (N : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h38 : 1 - 3 / (8 * (N : ℝ)) + 1 / (8 * (N : ℝ)) = 1 - 1 / (4 * (N : ℝ)) := by
      field_simp; ring
    linarith
  -- (4) ‖1 - a^2‖ ≤ 4 / N
  have h1ma_le : ‖1 - a‖ ≤ 2 / (N : ℝ) := by
    have hid : 1 - a = r * (1 + r - r ^ 2) := by dsimp only [a]; ring
    rw [hid, norm_mul]
    have hfac : ‖(1 : ℂ) + r - r ^ 2‖ ≤ 2 := by
      calc ‖(1 : ℂ) + r - r ^ 2‖ ≤ ‖(1 : ℂ) + r‖ + ‖r ^ 2‖ := norm_sub_le _ _
        _ ≤ ‖(1 : ℂ)‖ + ‖r‖ + ‖r‖ ^ 2 := by
            gcongr
            · exact norm_add_le _ _
            · rw [norm_pow]
        _ = 1 + ‖r‖ + ‖r‖ ^ 2 := by simp
        _ ≤ 2 := by nlinarith [norm_nonneg r]
    calc ‖r‖ * ‖(1 : ℂ) + r - r ^ 2‖ ≤ (1 / (N : ℝ)) * 2 :=
          mul_le_mul hr_norm hfac (norm_nonneg _) (by positivity)
      _ = 2 / (N : ℝ) := by ring
  have h1ma2 : ‖1 - a ^ 2‖ ≤ 4 / (N : ℝ) := by
    have hid : 1 - a ^ 2 = (1 - a) * (1 + a) := by ring
    rw [hid, norm_mul]
    have h1pa : ‖1 + a‖ ≤ 2 := by
      have ha1 : ‖a‖ ≤ 1 := by linarith [show 0 ≤ 1 / (4 * (N : ℝ)) by positivity]
      calc ‖(1 : ℂ) + a‖ ≤ ‖(1 : ℂ)‖ + ‖a‖ := norm_add_le _ _
        _ = 1 + ‖a‖ := by simp
        _ ≤ 2 := by linarith
    calc ‖1 - a‖ * ‖1 + a‖ ≤ (2 / (N : ℝ)) * 2 :=
          mul_le_mul h1ma_le h1pa (norm_nonneg _) (by positivity)
      _ = 4 / (N : ℝ) := by ring
  -- (5) ‖2N * log a - (-1)‖ ≤ 22 / N and a ≠ 0
  set z : ℂ := a - 1
  have hz_eq : a = 1 + z := by simp [z]
  have hz_norm : ‖z‖ ≤ 2 / (N : ℝ) := by
    have : z = -(1 - a) := by simp [z]
    rw [this, norm_neg]; exact h1ma_le
  have hz_half : ‖z‖ ≤ 1 / 2 := by
    have : 2 / (N : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith
    linarith
  have ha_ne : a ≠ 0 := by
    intro h0
    have : ‖z‖ = 1 := by simp [z, h0]
    linarith
  have hlog_err : ‖Complex.log a - z‖ ≤ 8 / (N : ℝ) ^ 2 := by
    rw [hz_eq]
    have h1 := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hz_half (by norm_num : (1 / 2 : ℝ) < 1))
    have hinv2 : (1 - ‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      norm_num; linarith
    have hz2 : ‖z‖ ^ 2 ≤ 4 / (N : ℝ) ^ 2 := by
      calc ‖z‖ ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
        _ = 4 / (N : ℝ) ^ 2 := by ring
    calc ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := h1
      _ ≤ (4 / (N : ℝ) ^ 2) * 2 / 2 := by
          have : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ (4 / (N : ℝ) ^ 2) * 2 :=
            mul_le_mul hz2 hinv2 (inv_nonneg.mpr (by linarith)) (by positivity)
          linarith
      _ = 4 / (N : ℝ) ^ 2 := by ring
      _ ≤ 8 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have hlog_r : ‖Complex.log a + r‖ ≤ 10 / (N : ℝ) ^ 2 := by
    have hid : Complex.log a + r = (Complex.log a - z) + (a - (1 - r)) := by simp [z]; ring
    rw [hid]
    calc ‖(Complex.log a - z) + (a - (1 - r))‖
        ≤ ‖Complex.log a - z‖ + ‖a - (1 - r)‖ := norm_add_le _ _
      _ ≤ 8 / (N : ℝ) ^ 2 + 2 / (N : ℝ) ^ 2 := add_le_add hlog_err ha_sub_norm
      _ = 10 / (N : ℝ) ^ 2 := by ring
  have h2Nlog : ‖(2 * (N : ℂ)) * Complex.log a - (-1 : ℂ)‖ ≤ 22 / (N : ℝ) := by
    have hid : (2 * (N : ℂ)) * Complex.log a - (-1 : ℂ) =
        (2 * (N : ℂ)) * (Complex.log a + r) + s / w := by
      have hrw : 1 - (2 * (N : ℂ)) * r = s / w := by
        dsimp only [r]
        field_simp [hw_ne]
        dsimp only [w]
        ring
      linear_combination hrw
    rw [hid]
    have ht1 : ‖(2 * (N : ℂ)) * (Complex.log a + r)‖ ≤ 20 / (N : ℝ) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
      calc 2 * (N : ℝ) * ‖Complex.log a + r‖
          ≤ 2 * (N : ℝ) * (10 / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hlog_r (by positivity)
        _ = 20 / (N : ℝ) := by field_simp; ring
    have ht2 : ‖s / w‖ ≤ 2 / (N : ℝ) := by
      rw [norm_div]
      exact div_le_div₀ (by positivity) hs_norm hNpos hw_norm_lo
    calc ‖(2 * (N : ℂ)) * (Complex.log a + r) + s / w‖
        ≤ ‖(2 * (N : ℂ)) * (Complex.log a + r)‖ + ‖s / w‖ := norm_add_le _ _
      _ ≤ 20 / (N : ℝ) + 2 / (N : ℝ) := add_le_add ht1 ht2
      _ = 22 / (N : ℝ) := by ring
  exact ⟨h1, hw_norm_lo, ha_le, h1ma2, h2Nlog, ha_ne⟩

/-! ### 3. Holomorphicity of `singleSumN N` on `ball (s₀ : ℂ) δ` -/

/-- Holomorphicity of `singleSumN N` on `ball (s₀ : ℂ) δ` for all sufficiently large `N`. -/
theorem singleSumN_differentiableOn {s₀ δ : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₀ < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < min s₀ (1 - s₀) / 2) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, DifferentiableOn ℂ (singleSumN N) (ball (s₀ : ℂ) δ) := by
  obtain ⟨N₀, hN₀20, hest⟩ := single_a_estimates hs₀ hs₁ hδ0 hδ1
  refine ⟨N₀, fun N hN => ?_⟩
  set q : ℝ := (1 - 1 / (4 * (N : ℝ))) ^ 2
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_nn : 0 ≤ q := sq_nonneg _
  have hq_lt1 : q < 1 := by
    have h1 : 0 < 1 / (4 * (N : ℝ)) := by positivity
    have h2 : 1 / (4 * (N : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hN₀20 hN
      linarith
    nlinarith
  have hu : Summable (fun n : ℤ => q ^ n.natAbs / δ) := by
    apply Summable.div_const
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one hq_nn hq_lt1,
           by simpa using summable_geometric_of_lt_one hq_nn hq_lt1⟩
  refine differentiableOn_tsum_of_summable_norm hu (fun n => ?_) isOpen_ball (fun n s hs => ?_)
  · have h_ne1 : ∀ s ∈ ball (s₀ : ℂ) δ, 2 * (N : ℂ) + s ≠ 0 := by
      intro s hs h0
      have hge := (hest N hN s (ball_subset_closedBall hs)).2.1
      rw [h0, norm_zero] at hge; linarith
    have h_ne2 : ∀ s ∈ ball (s₀ : ℂ) δ, (n : ℂ) + 2 * (N : ℂ) + s ≠ 0 := by
      intro s hs h0
      have hge := (hest N hN s (ball_subset_closedBall hs)).1 (n + 2 * (N : ℤ))
      have heq : ((n + 2 * (N : ℤ) : ℤ) : ℂ) + s = (n : ℂ) + 2 * (N : ℂ) + s := by push_cast; ring
      rw [heq, h0, norm_zero] at hge; linarith
    have hr_diff : DifferentiableOn ℂ (fun s : ℂ => 1 / (2 * (N : ℂ) + s)) (ball (s₀ : ℂ) δ) :=
      DifferentiableOn.div (differentiableOn_const _)
        ((differentiableOn_const _).add differentiableOn_id) h_ne1
    have ha_diff : DifferentiableOn ℂ
        (fun s : ℂ => (1 + 1 / (2 * (N : ℂ) + s)) * (1 - 1 / (2 * (N : ℂ) + s)) ^ 2)
        (ball (s₀ : ℂ) δ) :=
      ((differentiableOn_const _).add hr_diff).mul
        (((differentiableOn_const _).sub hr_diff).pow 2)
    refine DifferentiableOn.div (ha_diff.pow _) ?_ h_ne2
    exact ((differentiableOn_const _).add (differentiableOn_const _)).add differentiableOn_id
  · have ⟨hk_ge, _, ha_le, _, _, _⟩ := hest N hN s (ball_subset_closedBall hs)
    rw [norm_div, norm_pow]
    have hden : δ ≤ ‖(n : ℂ) + 2 * (N : ℂ) + s‖ := by
      have heq : ((n + 2 * (N : ℤ) : ℤ) : ℂ) + s = (n : ℂ) + 2 * (N : ℂ) + s := by push_cast; ring
      rw [← heq]; exact hk_ge (n + 2 * (N : ℤ))
    have hnum : ‖(1 + 1 / (2 * (N : ℂ) + s)) * (1 - 1 / (2 * (N : ℂ) + s)) ^ 2‖ ^ (2 * n.natAbs) ≤
        q ^ n.natAbs := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) ha_le 2) n.natAbs
    exact div_le_div₀ (by positivity) hnum hδ0 hden

/-! ### 4. Helper bounds for the Section 6a uniform limit -/

/-- Difference of powers bound: for `‖a‖ ≤ 1`, `‖a^(2p) - a^(2q)‖ ≤ |(p : ℤ) - q| * ‖1 - a^2‖`. -/
private lemma norm_pow_two_sub_le {a : ℂ} (ha : ‖a‖ ≤ 1) (p q : ℕ) :
    ‖a ^ (2 * p) - a ^ (2 * q)‖ ≤ ((p : ℤ) - (q : ℤ)).natAbs * ‖1 - a ^ 2‖ := by
  have hstep : ∀ u d : ℕ, ‖a ^ (2 * u) - a ^ (2 * (u + d))‖ ≤ (d : ℝ) * ‖1 - a ^ 2‖ := by
    intro u d
    induction d with
    | zero => simp
    | succ d ih =>
      have htri : a ^ (2 * u) - a ^ (2 * (u + (d + 1))) =
          (a ^ (2 * u) - a ^ (2 * (u + d))) + a ^ (2 * (u + d)) * (1 - a ^ 2) := by
        rw [show 2 * (u + (d + 1)) = 2 * (u + d) + 2 by omega, pow_add]; ring
      rw [htri]
      have hlast : ‖a ^ (2 * (u + d)) * (1 - a ^ 2)‖ ≤ ‖1 - a ^ 2‖ := by
        rw [norm_mul, norm_pow]
        calc ‖a‖ ^ (2 * (u + d)) * ‖1 - a ^ 2‖ ≤ 1 * ‖1 - a ^ 2‖ :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg a) ha) (norm_nonneg _)
          _ = ‖1 - a ^ 2‖ := one_mul _
      calc ‖(a ^ (2 * u) - a ^ (2 * (u + d))) + a ^ (2 * (u + d)) * (1 - a ^ 2)‖
          ≤ ‖a ^ (2 * u) - a ^ (2 * (u + d))‖ + ‖a ^ (2 * (u + d)) * (1 - a ^ 2)‖ := norm_add_le _ _
        _ ≤ (d : ℝ) * ‖1 - a ^ 2‖ + ‖1 - a ^ 2‖ := add_le_add ih hlast
        _ = ((d + 1 : ℕ) : ℝ) * ‖1 - a ^ 2‖ := by push_cast; ring
  rcases le_total p q with hpq | hqp
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    have hd : ((p : ℤ) - ((p + d : ℕ) : ℤ)).natAbs = d := by omega
    rw [hd]; exact hstep p d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
    have hd : (((q + d : ℕ) : ℤ) - (q : ℤ)).natAbs = d := by omega
    rw [hd, norm_sub_rev]; exact hstep q d

/-- Lipschitz bound for `C0_integrand` on `[c, ∞)` for `c > 0`. -/
private lemma abs_C0_integrand_sub_le {c : ℝ} (hc : 0 < c) {x y : ℝ} (hx : c ≤ x) (hy : c ≤ y) :
    |C0_integrand x - C0_integrand y| ≤ (4 / c + 1 / c ^ 2) * |x - y| := by
  have hxpos : 0 < x := lt_of_lt_of_le hc hx
  have hypos : 0 < y := lt_of_lt_of_le hc hy
  have hexp_lip : ∀ u v : ℝ, u ≤ 0 → v ≤ 0 → |Real.exp u - Real.exp v| ≤ |u - v| := by
    intro u v hu hv
    have h1 : ‖Complex.exp (u : ℂ) - Complex.exp (v : ℂ)‖ ≤ ‖(u : ℂ) - (v : ℂ)‖ :=
      norm_exp_sub_exp_le (by simpa using hu) (by simpa using hv)
    rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
    exact h1
  set fx : ℝ := Real.exp (-2 * |x - 1|) - Real.exp (-2 * (1 + x))
  set fy : ℝ := Real.exp (-2 * |y - 1|) - Real.exp (-2 * (1 + y))
  have hfy_abs : |fy| ≤ 1 := by
    have h1 : 0 ≤ fy := by
      have habs : |y - 1| ≤ 1 + y := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith [Real.exp_le_exp.mpr (show -2 * (1 + y) ≤ -2 * |y - 1| by linarith)]
    have h2 : fy ≤ 1 := by
      have : Real.exp (-2 * |y - 1|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (y - 1)])
      linarith [Real.exp_pos (-2 * (1 + y))]
    rw [abs_of_nonneg h1]; exact h2
  have hf_diff : |fx - fy| ≤ 4 * |x - y| := by
    have hsplit : fx - fy = (Real.exp (-2 * |x - 1|) - Real.exp (-2 * |y - 1|)) -
        (Real.exp (-2 * (1 + x)) - Real.exp (-2 * (1 + y))) := by dsimp only [fx, fy]; ring
    rw [hsplit]
    have hA : |Real.exp (-2 * |x - 1|) - Real.exp (-2 * |y - 1|)| ≤ 2 * |x - y| := by
      calc |Real.exp (-2 * |x - 1|) - Real.exp (-2 * |y - 1|)|
          ≤ |-2 * |x - 1| - (-2 * |y - 1|)| :=
            hexp_lip _ _ (by linarith [abs_nonneg (x - 1)]) (by linarith [abs_nonneg (y - 1)])
        _ = 2 * abs (|x - 1| - |y - 1|) := by
            rw [show -2 * |x - 1| - (-2 * |y - 1|) = -2 * (|x - 1| - |y - 1|) by ring, abs_mul]
            norm_num
        _ ≤ 2 * |(x - 1) - (y - 1)| :=
            mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub (x - 1) (y - 1)) (by norm_num)
        _ = 2 * |x - y| := by congr 2; ring
    have hB : |Real.exp (-2 * (1 + x)) - Real.exp (-2 * (1 + y))| ≤ 2 * |x - y| := by
      calc |Real.exp (-2 * (1 + x)) - Real.exp (-2 * (1 + y))|
          ≤ |-2 * (1 + x) - (-2 * (1 + y))| :=
            hexp_lip _ _ (by linarith) (by linarith)
        _ = 2 * |x - y| := by
            rw [show -2 * (1 + x) - (-2 * (1 + y)) = -2 * (x - y) by ring, abs_mul]
            norm_num
    calc |(Real.exp (-2 * |x - 1|) - Real.exp (-2 * |y - 1|)) -
            (Real.exp (-2 * (1 + x)) - Real.exp (-2 * (1 + y)))|
        ≤ |Real.exp (-2 * |x - 1|) - Real.exp (-2 * |y - 1|)| +
          |Real.exp (-2 * (1 + x)) - Real.exp (-2 * (1 + y))| := abs_sub _ _
      _ ≤ 2 * |x - y| + 2 * |x - y| := add_le_add hA hB
      _ = 4 * |x - y| := by ring
  have hid : C0_integrand x - C0_integrand y = (fx - fy) / x + fy * (y - x) / (x * y) := by
    unfold C0_integrand; dsimp only [fx, fy]
    field_simp [ne_of_gt hxpos, ne_of_gt hypos]
    ring
  rw [hid]
  have ht1 : |(fx - fy) / x| ≤ (4 / c) * |x - y| := by
    rw [abs_div, abs_of_pos hxpos]
    calc |fx - fy| / x ≤ (4 * |x - y|) / c :=
          div_le_div₀ (by positivity) hf_diff hc hx
      _ = (4 / c) * |x - y| := by ring
  have ht2 : |fy * (y - x) / (x * y)| ≤ (1 / c ^ 2) * |x - y| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hxpos hypos), abs_sub_comm y x]
    have hc2 : c ^ 2 ≤ x * y := by nlinarith
    calc |fy| * |x - y| / (x * y) ≤ (1 * |x - y|) / c ^ 2 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hfy_abs (abs_nonneg _))
            (sq_pos_of_pos hc) hc2
      _ = (1 / c ^ 2) * |x - y| := by ring
  calc |(fx - fy) / x + fy * (y - x) / (x * y)|
      ≤ |(fx - fy) / x| + |fy * (y - x) / (x * y)| := abs_add_le _ _
    _ ≤ (4 / c) * |x - y| + (1 / c ^ 2) * |x - y| := add_le_add ht1 ht2
    _ = (4 / c + 1 / c ^ 2) * |x - y| := by ring

/-- Tail summability and bound `∑'_{j : ℕ} 1 / (j + K + 1)^2 ≤ 1 / K` for `K ≥ 1`. -/
private lemma summable_and_tsum_inv_sq_tail_le {K : ℕ} (hK : 1 ≤ K) :
    Summable (fun j : ℕ => (1 : ℝ) / ((j + K + 1 : ℕ) : ℝ) ^ 2) ∧
    (∑' j : ℕ, (1 : ℝ) / ((j + K + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have htel_hasSum : HasSum (fun j : ℕ => (1 : ℝ) / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ))
      (1 / (K : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ n : ℕ, ∑ j ∈ Finset.range n,
          ((1 : ℝ) / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ)) =
          1 / (K : ℝ) - 1 / ((n + K : ℕ) : ℝ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      simp_rw [hpart]
      have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + K : ℕ) : ℝ)) atTop (nhds 0) := by
        have hcomp : Tendsto (fun n : ℕ => ((n + K : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)
        simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hcomp
      simpa using tendsto_const_nhds.sub hzero
    · intro j
      have hj1 : (0 : ℝ) < ((j + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj2 : ((j + K : ℕ) : ℝ) ≤ ((j + K + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := one_div_le_one_div_of_le hj1 hj2
      linarith
  have hle : ∀ j : ℕ, (1 : ℝ) / ((j + K + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ) := by
    intro j
    have ha : (0 : ℝ) < ((j + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hb : (0 : ℝ) < ((j + K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiff : 1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ) =
        1 / (((j + K : ℕ) : ℝ) * ((j + K + 1 : ℕ) : ℝ)) := by
      field_simp [ne_of_gt ha, ne_of_gt hb]; push_cast; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (mul_pos ha hb) (by push_cast; nlinarith)
  have hsum_sq : Summable (fun j : ℕ => (1 : ℝ) / ((j + K + 1 : ℕ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle htel_hasSum.summable
  exact ⟨hsum_sq, (hsum_sq.tsum_le_tsum hle htel_hasSum.summable).trans_eq htel_hasSum.tsum_eq⟩

private lemma summable_one_div_succ_sq :
    Summable (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by
  have h := (summable_and_tsum_inv_sq_tail_le (K := 1) le_rfl).1
  have h1 : Summable (fun j : ℕ => (1 : ℝ) / ((j + 1 + 1 : ℕ) : ℝ) ^ 2) := h
  exact (summable_nat_add_iff (f := fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) 1).mp h1

/-- Uniform `O(1 / (δ k²))` bound on `1 / (±k + s) - 1 / (±k)`. -/
private lemma norm_inv_add_sub_inv_le {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    {s : ℂ} (hs_norm : ‖s‖ ≤ 2) (hk_ge : ∀ k : ℤ, ‖(k : ℂ) + s‖ ≥ δ)
    {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) (j : ℕ) :
    ‖(1 : ℂ) / ((sgn : ℂ) * ((j + 1 : ℕ) : ℂ) + s) - 1 / ((sgn : ℂ) * ((j + 1 : ℕ) : ℂ))‖ ≤
      4 / (δ * ((j + 1 : ℕ) : ℝ) ^ 2) := by
  set k : ℕ := j + 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hsgn_abs : ‖(sgn : ℂ)‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
  have hsgn_ne : (sgn : ℂ) ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsk_norm : ‖(sgn : ℂ) * (k : ℂ)‖ = (k : ℝ) := by
    rw [norm_mul, hsgn_abs, one_mul, Complex.norm_natCast]
  have hden_ge : (δ / 2) * (k : ℝ) ≤ ‖(sgn : ℂ) * (k : ℂ) + s‖ := by
    by_cases hk2 : k ≤ 2
    · have hks_ge : δ ≤ ‖(sgn : ℂ) * (k : ℂ) + s‖ := by
        rcases hsgn with rfl | rfl
        · simpa using hk_ge (k : ℤ)
        · simpa using hk_ge (-(k : ℤ))
      have : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
      nlinarith
    · have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
      have htri := norm_sub_le ((sgn : ℂ) * (k : ℂ) + s) s
      have hsub : ((sgn : ℂ) * (k : ℂ) + s) - s = (sgn : ℂ) * (k : ℂ) := by ring
      rw [hsub, hsk_norm] at htri
      nlinarith
  have hden_ne : (sgn : ℂ) * (k : ℂ) + s ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hden_ge; nlinarith [mul_pos (half_pos hδ0) hk_pos]
  have hid : (1 : ℂ) / ((sgn : ℂ) * (k : ℂ) + s) - 1 / ((sgn : ℂ) * (k : ℂ)) =
      -s / (((sgn : ℂ) * (k : ℂ) + s) * ((sgn : ℂ) * (k : ℂ))) := by
    field_simp [hden_ne, hsgn_ne, hk_ne]
    ring
  rw [hid, norm_div, norm_neg, norm_mul, hsk_norm]
  have hprod : (δ / 2) * (k : ℝ) ^ 2 ≤ ‖(sgn : ℂ) * (k : ℂ) + s‖ * (k : ℝ) := by
    have := mul_le_mul_of_nonneg_right hden_ge hk_pos.le
    linarith
  calc ‖s‖ / (‖(sgn : ℂ) * (k : ℂ) + s‖ * (k : ℝ))
      ≤ 2 / ((δ / 2) * (k : ℝ) ^ 2) :=
        div_le_div₀ (by positivity) hs_norm (by positivity) hprod
    _ = 4 / (δ * (k : ℝ) ^ 2) := by field_simp; ring

/-! ### 5. Exact decomposition and piece bounds for `singleSumN` -/

/-- Exact decomposition of `singleSumN N s` into the cotangent part, the Riemann sum, and
the two `1/(±k+s) - 1/(±k)` remainder series. -/
private lemma singleSumN_decomp {s₀ δ : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₀ < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < min s₀ (1 - s₀) / 2) {N : ℕ} {s : ℂ}
    (hs : s ∈ closedBall (s₀ : ℂ) δ)
    (hk_ge : ∀ k : ℤ, ‖(k : ℂ) + s‖ ≥ δ)
    (ha_lt1 : ‖(1 + 1 / (2 * (N : ℂ) + s)) * (1 - 1 / (2 * (N : ℂ) + s)) ^ 2‖ < 1) :
    let a : ℂ := (1 + 1 / (2 * (N : ℂ) + s)) * (1 - 1 / (2 * (N : ℂ) + s)) ^ 2
    let w : ℤ → ℂ := fun k => a ^ (2 * (k - 2 * (N : ℤ)).natAbs)
    singleSumN N s =
      w 0 * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s))) +
      (∑' j : ℕ, (w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))) / ((j + 1 : ℕ) : ℂ)) +
      (∑' j : ℕ, (w ((j + 1 : ℕ) : ℤ) - w 0) *
        ((1 : ℂ) / (((j + 1 : ℕ) : ℂ) + s) - 1 / ((j + 1 : ℕ) : ℂ))) +
      (∑' j : ℕ, (w (-((j + 1 : ℕ) : ℤ)) - w 0) *
        ((1 : ℂ) / (-((j + 1 : ℕ) : ℂ) + s) - 1 / (-((j + 1 : ℕ) : ℂ)))) := by
  intro a w
  have ha_le1 : ‖a‖ ≤ 1 := ha_lt1.le
  have hq_lt1 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
  -- Summability of w on ℤ
  have hsum_w_norm : Summable (fun k : ℤ => ‖w k‖) := by
    let e : ℤ ≃ ℤ := Equiv.addRight (2 * (N : ℤ))
    rw [← e.summable_iff]
    change Summable (fun x : ℤ => ‖w (e x)‖)
    have hfun : (fun x : ℤ => ‖w (e x)‖) = fun x : ℤ => (‖a‖ ^ 2) ^ x.natAbs := by
      ext x
      simp only [e, w, Equiv.coe_addRight, norm_pow, pow_mul]
      congr 1; omega
    rw [hfun, summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one (sq_nonneg _) hq_lt1,
           by simpa using summable_geometric_of_lt_one (sq_nonneg _) hq_lt1⟩
  -- Summability of k ↦ w k / (k + s) on ℤ
  have hsum_k : Summable (fun k : ℤ => w k / ((k : ℂ) + s)) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hsum_w_norm.div_const δ)
    rw [norm_div]
    exact div_le_div₀ (norm_nonneg _) le_rfl hδ0 (hk_ge k)
  -- Reindex singleSumN N s by k = n + 2N
  have hreindex : singleSumN N s = ∑' k : ℤ, w k / ((k : ℂ) + s) := by
    unfold singleSumN
    dsimp only
    let e : ℤ ≃ ℤ := Equiv.addRight (2 * (N : ℤ))
    rw [← e.tsum_eq (fun k : ℤ => w k / ((k : ℂ) + s))]
    congr 1; ext n
    simp only [e, w, a, Equiv.coe_addRight, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast]
    have hsub : n + 2 * (N : ℤ) - 2 * (N : ℤ) = n := by ring
    rw [hsub]
  -- Symmetric partial sums converge to singleSumN N s
  have h_lhs_tend : Tendsto (fun L : ℕ => ∑ k ∈ Finset.Icc (-(L : ℤ)) L, w k / ((k : ℂ) + s))
      atTop (nhds (singleSumN N s)) := by
    rw [hreindex]
    have hsplit : ∀ L : ℕ, ∑ k ∈ Finset.Icc (-(L : ℤ)) L, w k / ((k : ℂ) + s) =
        w 0 / ((0 : ℂ) + s) +
        (∑ j ∈ Finset.range L, w ((j + 1 : ℕ) : ℤ) / (((j + 1 : ℕ) : ℂ) + s)) +
        (∑ j ∈ Finset.range L, w (-((j + 1 : ℕ) : ℤ)) / (-((j + 1 : ℕ) : ℂ) + s)) := by
      intro L
      induction L with
      | zero => simp
      | succ L ih =>
        have hIcc : Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) =
            insert (-((L + 1 : ℕ) : ℤ)) (insert ((L + 1 : ℕ) : ℤ) (Finset.Icc (-(L : ℤ)) L)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
          Finset.sum_range_succ, Finset.sum_range_succ]
        push_cast; ring
    rw [tsum_int_eq_zero_add_tsum_pnat hsum_k]
    have hpos_sum : Summable (fun j : ℕ => w ((j + 1 : ℕ) : ℤ) / (((j + 1 : ℕ) : ℂ) + s)) := by
      have hinj : Function.Injective (fun j : ℕ => ((j + 1 : ℕ) : ℤ)) :=
        fun x y h => Nat.succ.inj (Int.ofNat.inj h)
      refine (hsum_k.comp_injective hinj).congr fun j => by simp
    have hneg_sum : Summable (fun j : ℕ => w (-((j + 1 : ℕ) : ℤ)) / (-((j + 1 : ℕ) : ℂ) + s)) := by
      have hinj : Function.Injective (fun j : ℕ => -((j + 1 : ℕ) : ℤ)) :=
        fun x y h => Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h))
      refine (hsum_k.comp_injective hinj).congr fun j => by simp
    have h1 := (hpos_sum.hasSum.tendsto_sum_nat.const_add (w 0 / ((0 : ℂ) + s))).add
      hneg_sum.hasSum.tendsto_sum_nat
    have hval1 : (∑' n : ℕ+, w (n : ℤ) / (((n : ℤ) : ℂ) + s)) =
        ∑' j : ℕ, w ((j + 1 : ℕ) : ℤ) / (((j + 1 : ℕ) : ℂ) + s) := by
      simpa using tsum_pnat_eq_tsum_succ (f := fun j : ℕ => w (j : ℤ) / ((j : ℂ) + s))
    have hval2 : (∑' n : ℕ+, w (-(n : ℤ)) / ((-(n : ℤ) : ℂ) + s)) =
        ∑' j : ℕ, w (-((j + 1 : ℕ) : ℤ)) / (-((j + 1 : ℕ) : ℂ) + s) := by
      simpa using tsum_pnat_eq_tsum_succ (f := fun j : ℕ => w (-(j : ℤ)) / (-(j : ℂ) + s))
    simp only [Int.cast_zero, Int.cast_neg, Int.cast_natCast] at hval1 hval2 ⊢
    rw [hval1, hval2]
    exact h1.congr fun L => (hsplit L).symm
  -- Summability of the 3 RHS ℕ-series
  have hsum_R1 : Summable (fun j : ℕ => (w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))) / ((j + 1 : ℕ) : ℂ)) := by
    apply Summable.of_norm
    have hpos_w : Summable (fun j : ℕ => ‖w ((j + 1 : ℕ) : ℤ)‖) :=
      hsum_w_norm.comp_injective (fun x y h => Nat.succ.inj (Int.ofNat.inj h))
    have hneg_w : Summable (fun j : ℕ => ‖w (-((j + 1 : ℕ) : ℤ))‖) :=
      hsum_w_norm.comp_injective (fun x y h => Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h)))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (hpos_w.add hneg_w)
    rw [norm_div, Complex.norm_natCast]
    have hge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    calc ‖w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))‖ / ((j + 1 : ℕ) : ℝ)
        ≤ ‖w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hge1
      _ = ‖w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))‖ := div_one _
      _ ≤ ‖w ((j + 1 : ℕ) : ℤ)‖ + ‖w (-((j + 1 : ℕ) : ℤ))‖ := norm_sub_le _ _
  have hs_norm : ‖s‖ ≤ 2 := by
    have hs_dist : ‖s - (s₀ : ℂ)‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have h1 : ‖s‖ ≤ ‖s - (s₀ : ℂ)‖ + ‖(s₀ : ℂ)‖ := by
      simpa using norm_add_le (s - (s₀ : ℂ)) (s₀ : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hs₀.le] at h1
    have hδ_lt : δ < 1 := lt_of_lt_of_le hδ1 (by have := min_le_left s₀ (1 - s₀); linarith)
    linarith
  have hδ_lt_half : δ < 1 / 2 := lt_of_lt_of_le hδ1 (by
    have h1 := min_le_left s₀ (1 - s₀); have h2 := min_le_right s₀ (1 - s₀); linarith)
  have hsum_sq : Summable (fun j : ℕ => (8 / δ) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) :=
    summable_one_div_succ_sq.mul_left (8 / δ)
  have hsum_R2 : Summable (fun j : ℕ => (w ((j + 1 : ℕ) : ℤ) - w 0) *
      ((1 : ℂ) / (((j + 1 : ℕ) : ℂ) + s) - 1 / ((j + 1 : ℕ) : ℂ))) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hsum_sq
    rw [norm_mul]
    have hw2 : ‖w ((j + 1 : ℕ) : ℤ) - w 0‖ ≤ 2 := by
      calc ‖w ((j + 1 : ℕ) : ℤ) - w 0‖ ≤ ‖w ((j + 1 : ℕ) : ℤ)‖ + ‖w 0‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (by simp only [w, norm_pow]; exact pow_le_one₀ (norm_nonneg a) ha_le1)
            (by simp only [w, norm_pow]; exact pow_le_one₀ (norm_nonneg a) ha_le1)
        _ = 2 := by norm_num
    have hd := norm_inv_add_sub_inv_le hδ0 hδ_lt_half hs_norm hk_ge (Or.inl rfl) j
    simp only [Int.cast_one, one_mul] at hd
    calc ‖w ((j + 1 : ℕ) : ℤ) - w 0‖ * ‖(1 : ℂ) / (((j + 1 : ℕ) : ℂ) + s) - 1 / ((j + 1 : ℕ) : ℂ)‖
        ≤ 2 * (4 / (δ * ((j + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul hw2 hd (norm_nonneg _) (by norm_num)
      _ = (8 / δ) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by ring
  have hsum_R3 : Summable (fun j : ℕ => (w (-((j + 1 : ℕ) : ℤ)) - w 0) *
      ((1 : ℂ) / (-((j + 1 : ℕ) : ℂ) + s) - 1 / (-((j + 1 : ℕ) : ℂ)))) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hsum_sq
    rw [norm_mul]
    have hw2 : ‖w (-((j + 1 : ℕ) : ℤ)) - w 0‖ ≤ 2 := by
      calc ‖w (-((j + 1 : ℕ) : ℤ)) - w 0‖ ≤ ‖w (-((j + 1 : ℕ) : ℤ))‖ + ‖w 0‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (by simp only [w, norm_pow]; exact pow_le_one₀ (norm_nonneg a) ha_le1)
            (by simp only [w, norm_pow]; exact pow_le_one₀ (norm_nonneg a) ha_le1)
        _ = 2 := by norm_num
    have hd := norm_inv_add_sub_inv_le hδ0 hδ_lt_half hs_norm hk_ge (Or.inr rfl) j
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hd
    calc ‖w (-((j + 1 : ℕ) : ℤ)) - w 0‖ * ‖(1 : ℂ) / (-((j + 1 : ℕ) : ℂ) + s) - 1 / (-((j + 1 : ℕ) : ℂ))‖
        ≤ 2 * (4 / (δ * ((j + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul hw2 hd (norm_nonneg _) (by norm_num)
      _ = (8 / δ) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by ring
  -- Finite partial sum algebraic identity
  have hpart : ∀ L : ℕ, ∑ k ∈ Finset.Icc (-(L : ℤ)) L, w k / ((k : ℂ) + s) =
      w 0 * (∑ k ∈ Finset.Icc (-(L : ℤ)) L, (1 : ℂ) / ((k : ℂ) + s)) +
      (∑ j ∈ Finset.range L, (w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))) / ((j + 1 : ℕ) : ℂ)) +
      (∑ j ∈ Finset.range L, (w ((j + 1 : ℕ) : ℤ) - w 0) *
        ((1 : ℂ) / (((j + 1 : ℕ) : ℂ) + s) - 1 / ((j + 1 : ℕ) : ℂ))) +
      (∑ j ∈ Finset.range L, (w (-((j + 1 : ℕ) : ℤ)) - w 0) *
        ((1 : ℂ) / (-((j + 1 : ℕ) : ℂ) + s) - 1 / (-((j + 1 : ℕ) : ℂ)))) := by
    intro L
    induction L with
    | zero => simp; ring
    | succ L ih =>
      have hIcc : Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) =
          insert (-((L + 1 : ℕ) : ℤ)) (insert ((L + 1 : ℕ) : ℤ) (Finset.Icc (-(L : ℤ)) L)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Int.cast_neg, Int.cast_natCast, div_neg]
      ring
  -- Pass to the limit L → ∞
  have hs_ne : ∀ k : ℤ, s ≠ k := by
    intro k hk
    have hge := hk_ge (-k)
    have : ((-k : ℤ) : ℂ) + s = 0 := by rw [hk]; push_cast; ring
    rw [this, norm_zero] at hge; linarith
  have hcot_tend : Tendsto (fun L : ℕ => w 0 * ∑ k ∈ Finset.Icc (-(L : ℤ)) L, (1 : ℂ) / ((k : ℂ) + s))
      atTop (nhds (w 0 * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s))))) := by
    simpa [Complex.cot] using (tendsto_symm_partial_sum_cot hs_ne).const_mul (w 0)
  have hrhs_tend := ((hcot_tend.add hsum_R1.hasSum.tendsto_sum_nat).add
    hsum_R2.hasSum.tendsto_sum_nat).add hsum_R3.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique h_lhs_tend (hrhs_tend.congr fun L => (hpart L).symm)

/-- Quantitative bound on `∑' j, (w (±(j+1)) - w 0) * (1/(±(j+1)+s) - 1/(±(j+1)))`. -/
private lemma singleSumN_rem_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ_half : δ < 1 / 2)
    {N K : ℕ} (hNpos : 0 < N) (hK1 : 1 ≤ K) {s a : ℂ}
    (hs_norm : ‖s‖ ≤ 2) (hk_ge : ∀ k : ℤ, ‖(k : ℂ) + s‖ ≥ δ)
    (ha_le1 : ‖a‖ ≤ 1) (h1ma2 : ‖1 - a ^ 2‖ ≤ 4 / (N : ℝ))
    {sgn : ℤ} (hsgn : sgn = 1 ∨ sgn = -1) :
    let w : ℤ → ℂ := fun k => a ^ (2 * (k - 2 * (N : ℤ)).natAbs)
    ‖∑' j : ℕ, (w (sgn * ((j + 1 : ℕ) : ℤ)) - w 0) *
      ((1 : ℂ) / ((sgn : ℂ) * ((j + 1 : ℕ) : ℂ) + s) - 1 / ((sgn : ℂ) * ((j + 1 : ℕ) : ℂ)))‖ ≤
      16 * (K : ℝ) / (δ * (N : ℝ)) + 8 / (δ * (K : ℝ)) := by
  intro w
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  set f : ℕ → ℂ := fun j => (w (sgn * ((j + 1 : ℕ) : ℤ)) - w 0) *
    ((1 : ℂ) / ((sgn : ℂ) * ((j + 1 : ℕ) : ℂ) + s) - 1 / ((sgn : ℂ) * ((j + 1 : ℕ) : ℂ)))
  have hdiff_inv : ∀ j : ℕ,
      ‖(1 : ℂ) / ((sgn : ℂ) * ((j + 1 : ℕ) : ℂ) + s) - 1 / ((sgn : ℂ) * ((j + 1 : ℕ) : ℂ))‖ ≤
        4 / (δ * ((j + 1 : ℕ) : ℝ) ^ 2) :=
    fun j => norm_inv_add_sub_inv_le hδ0 hδ_half hs_norm hk_ge hsgn j
  have hf_small : ∀ j : ℕ, ‖f j‖ ≤ 16 / (δ * (N : ℝ)) := by
    intro j
    dsimp only [f]
    rw [norm_mul]
    have hw_diff : ‖w (sgn * ((j + 1 : ℕ) : ℤ)) - w 0‖ ≤ 4 * ((j + 1 : ℕ) : ℝ) / (N : ℝ) := by
      have hpq := norm_pow_two_sub_le ha_le1
        (sgn * ((j + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs ((0 : ℤ) - 2 * (N : ℤ)).natAbs
      have hnat_le : (((sgn * ((j + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs : ℤ) -
          (((0 : ℤ) - 2 * (N : ℤ)).natAbs : ℤ)).natAbs ≤ j + 1 := by
        rcases hsgn with rfl | rfl <;> omega
      have hnat_le' : ((((sgn * ((j + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs : ℤ) -
          (((0 : ℤ) - 2 * (N : ℤ)).natAbs : ℤ)).natAbs : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat_le
      calc ‖w (sgn * ((j + 1 : ℕ) : ℤ)) - w 0‖
          ≤ ((((sgn * ((j + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs : ℤ) -
              (((0 : ℤ) - 2 * (N : ℤ)).natAbs : ℤ)).natAbs : ℝ) * ‖1 - a ^ 2‖ := hpq
        _ ≤ ((j + 1 : ℕ) : ℝ) * (4 / (N : ℝ)) :=
            mul_le_mul hnat_le' h1ma2 (norm_nonneg _) (Nat.cast_nonneg _)
        _ = 4 * ((j + 1 : ℕ) : ℝ) / (N : ℝ) := by ring
    have hk1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    calc ‖w (sgn * ((j + 1 : ℕ) : ℤ)) - w 0‖ *
            ‖(1 : ℂ) / ((sgn : ℂ) * ((j + 1 : ℕ) : ℂ) + s) - 1 / ((sgn : ℂ) * ((j + 1 : ℕ) : ℂ))‖
        ≤ (4 * ((j + 1 : ℕ) : ℝ) / (N : ℝ)) * (4 / (δ * ((j + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul hw_diff (hdiff_inv j) (norm_nonneg _) (by positivity)
      _ = 16 / (δ * (N : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
          have hk_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hk_ne, ne_of_gt hδ0, ne_of_gt hNposR]; ring
      _ ≤ 16 / (δ * (N : ℝ)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hδ0 hNposR)
          nlinarith [mul_pos hδ0 hNposR]
  have hf_tail : ∀ j : ℕ, ‖f j‖ ≤ (8 / δ) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    intro j
    dsimp only [f]
    rw [norm_mul]
    have hw2 : ‖w (sgn * ((j + 1 : ℕ) : ℤ)) - w 0‖ ≤ 2 := by
      calc ‖w (sgn * ((j + 1 : ℕ) : ℤ)) - w 0‖ ≤ ‖w (sgn * ((j + 1 : ℕ) : ℤ))‖ + ‖w 0‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (by simp only [w, norm_pow]; exact pow_le_one₀ (norm_nonneg a) ha_le1)
            (by simp only [w, norm_pow]; exact pow_le_one₀ (norm_nonneg a) ha_le1)
        _ = 2 := by norm_num
    calc ‖w (sgn * ((j + 1 : ℕ) : ℤ)) - w 0‖ *
            ‖(1 : ℂ) / ((sgn : ℂ) * ((j + 1 : ℕ) : ℂ) + s) - 1 / ((sgn : ℂ) * ((j + 1 : ℕ) : ℂ))‖
        ≤ 2 * (4 / (δ * ((j + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul hw2 (hdiff_inv j) (norm_nonneg _) (by norm_num)
      _ = (8 / δ) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by ring
  have hsum_sq : Summable (fun j : ℕ => (8 / δ) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) :=
    summable_one_div_succ_sq.mul_left (8 / δ)
  have hsum_fnorm : Summable (fun j : ℕ => ‖f j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf_tail hsum_sq
  calc ‖∑' j : ℕ, f j‖ ≤ ∑' j : ℕ, ‖f j‖ := norm_tsum_le_tsum_norm hsum_fnorm
    _ = (∑ j ∈ Finset.range K, ‖f j‖) + ∑' j : ℕ, ‖f (j + K)‖ :=
        (hsum_fnorm.sum_add_tsum_nat_add K).symm
    _ ≤ 16 * (K : ℝ) / (δ * (N : ℝ)) + 8 / (δ * (K : ℝ)) := by
        gcongr
        · calc ∑ j ∈ Finset.range K, ‖f j‖ ≤ ∑ _j ∈ Finset.range K, 16 / (δ * (N : ℝ)) :=
                Finset.sum_le_sum fun j _ => hf_small j
            _ = (K : ℝ) * (16 / (δ * (N : ℝ))) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ = 16 * (K : ℝ) / (δ * (N : ℝ)) := by ring
        · have hshift_sum : Summable (fun j : ℕ => ‖f (j + K)‖) := (summable_nat_add_iff K).mpr hsum_fnorm
          have ⟨htail_base, htail_le⟩ := summable_and_tsum_inv_sq_tail_le hK1
          have htail_sum : Summable (fun j : ℕ => (8 / δ) * (1 / ((j + K + 1 : ℕ) : ℝ) ^ 2)) :=
            htail_base.mul_left (8 / δ)
          have hle_k : ∀ j : ℕ, ‖f (j + K)‖ ≤ (8 / δ) * (1 / ((j + K + 1 : ℕ) : ℝ) ^ 2) := fun j => by
            simpa [Nat.add_assoc] using hf_tail (j + K)
          calc ∑' j : ℕ, ‖f (j + K)‖
              ≤ ∑' j : ℕ, (8 / δ) * (1 / ((j + K + 1 : ℕ) : ℝ) ^ 2) :=
                hshift_sum.tsum_le_tsum hle_k htail_sum
            _ = (8 / δ) * ∑' j : ℕ, (1 : ℝ) / ((j + K + 1 : ℕ) : ℝ) ^ 2 := tsum_mul_left
            _ ≤ (8 / δ) * (1 / (K : ℝ)) :=
                mul_le_mul_of_nonneg_left htail_le (by positivity)
            _ = 8 / (δ * (K : ℝ)) := by ring

/-- Quantitative bound comparing the Riemann sum `∑' j, (w(j+1) - w(-(j+1)))/(j+1)` to `C0_const`. -/
private lemma singleSumN_riemann_bound {N A : ℕ} {η : ℝ} {a : ℂ}
    (hN20 : 20 ≤ N) (hA3 : 3 ≤ A) (hη_pos : 0 < η) (hη_le_quarter : η ≤ 1 / 4)
    (hN_eta : 2 / η < (N : ℝ))
    (ha_le : ‖a‖ ≤ 1 - 1 / (4 * (N : ℝ)))
    (h1ma2 : ‖1 - a ^ 2‖ ≤ 4 / (N : ℝ))
    (hpow_approx : ∀ d : ℕ,
      ‖a ^ (2 * d) - ((Real.exp (-2 * (d : ℝ) / ((2 * N : ℕ) : ℝ)) : ℝ) : ℂ)‖ ≤
        44 * ((d : ℝ) / ((2 * N : ℕ) : ℝ)) / (N : ℝ)) :
    let w : ℤ → ℂ := fun k => a ^ (2 * (k - 2 * (N : ℤ)).natAbs)
    let L_g : ℝ := 4 / (η / 2) + 1 / (η / 2) ^ 2
    ‖(∑' j : ℕ, (w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))) / ((j + 1 : ℕ) : ℂ)) -
      (C0_const : ℂ)‖ ≤
      20 * η + (Real.exp 2 / (4 * (A : ℝ)) + 4 / (A : ℝ)) +
      88 * (A : ℝ) * ((A : ℝ) + 1) / ((N : ℝ) * η) + (4 + (A : ℝ) * L_g) / (2 * (N : ℝ)) := by
  intro w L_g
  set m : ℕ := 2 * N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_eq : (m : ℝ) = 2 * (N : ℝ) := by push_cast [m]; ring
  have ha_lt1 : ‖a‖ < 1 := lt_of_le_of_lt ha_le (by linarith [show 0 < 1 / (4 * (N : ℝ)) by positivity])
  have ha_le1 : ‖a‖ ≤ 1 := ha_lt1.le
  have hL_g_pos : 0 < L_g := by positivity
  set term : ℕ → ℂ := fun j => (w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))) / ((j + 1 : ℕ) : ℂ)
  set K_lo : ℕ := Nat.floor (η * (m : ℝ))
  have hηm_ge4 : 4 < η * (m : ℝ) := by
    rw [hm_eq]
    have := (div_lt_iff₀ hη_pos).mp hN_eta
    linarith
  have hK_lo_le : (K_lo : ℝ) ≤ η * (m : ℝ) := Nat.floor_le (by positivity)
  have hK_lo_gt : η * (m : ℝ) - 1 < (K_lo : ℝ) := by
    have := Nat.lt_floor_add_one (η * (m : ℝ))
    linarith
  have hK_lo_div_lo : η / 2 ≤ (K_lo : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have : 1 ≤ (η / 2) * (m : ℝ) := by linarith
    linarith
  have hK_lo_div_hi : (K_lo : ℝ) / (m : ℝ) ≤ η := (div_le_iff₀ hm_pos).mpr hK_lo_le
  have hK_lo_lt_m : K_lo < m := by
    have : (K_lo : ℝ) < (m : ℝ) := by nlinarith
    exact_mod_cast this
  have hK_lo_le_Am : K_lo ≤ A * m := by
    have : m ≤ A * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  -- Summability of term
  have hsum_term : Summable term := by
    have hq_lt1 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
    have hsum_w_norm : Summable (fun k : ℤ => ‖w k‖) := by
      let e : ℤ ≃ ℤ := Equiv.addRight (2 * (N : ℤ))
      rw [← e.summable_iff]
      change Summable (fun x : ℤ => ‖w (e x)‖)
      have hfun : (fun x : ℤ => ‖w (e x)‖) = fun x : ℤ => (‖a‖ ^ 2) ^ x.natAbs := by
        ext x
        simp only [e, w, Equiv.coe_addRight, norm_pow, pow_mul]
        congr 1; omega
      rw [hfun, summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using summable_geometric_of_lt_one (sq_nonneg _) hq_lt1,
             by simpa using summable_geometric_of_lt_one (sq_nonneg _) hq_lt1⟩
    apply Summable.of_norm
    have hpos_w : Summable (fun j : ℕ => ‖w ((j + 1 : ℕ) : ℤ)‖) :=
      hsum_w_norm.comp_injective (fun x y h => Nat.succ.inj (Int.ofNat.inj h))
    have hneg_w : Summable (fun j : ℕ => ‖w (-((j + 1 : ℕ) : ℤ))‖) :=
      hsum_w_norm.comp_injective (fun x y h => Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h)))
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (hpos_w.add hneg_w)
    dsimp only [term]
    rw [norm_div, Complex.norm_natCast]
    have hge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    calc ‖w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))‖ / ((j + 1 : ℕ) : ℝ)
        ≤ ‖w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))‖ / 1 :=
          div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hge1
      _ = ‖w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))‖ := div_one _
      _ ≤ ‖w ((j + 1 : ℕ) : ℤ)‖ + ‖w (-((j + 1 : ℕ) : ℤ))‖ := norm_sub_le _ _
  -- Split the tsum into [0, K_lo), [K_lo, A*m), and [A*m, ∞)
  have htsum_split : ∑' j : ℕ, term j =
      (∑ j ∈ Finset.range K_lo, term j) +
      (∑ j ∈ Finset.Ico K_lo (A * m), term j) +
      (∑' i : ℕ, term (i + A * m)) := by
    rw [← hsum_term.sum_add_tsum_nat_add (A * m)]
    congr 1
    rw [← Finset.sum_range_add_sum_Ico term hK_lo_le_Am]
  -- Split C0_const into (0, η], (η, A], (A, ∞)
  have hint_all : IntegrableOn C0_integrand (Set.Ioi (0 : ℝ)) volume := integrableOn_C0_integrand
  have hη_lt_A : η < (A : ℝ) := by
    have : (3 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA3
    linarith
  have hC0_split : C0_const =
      (∫ x in Set.Ioc 0 η, C0_integrand x) +
      (∫ x in Set.Ioc η (A : ℝ), C0_integrand x) +
      (∫ x in Set.Ioi (A : ℝ), C0_integrand x) := by
    change ∫ x in Set.Ioi (0 : ℝ), C0_integrand x = _
    have hu1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 η ∪ Set.Ioi η := (Set.Ioc_union_Ioi_eq_Ioi hη_pos.le).symm
    have hu2 : Set.Ioi η = Set.Ioc η (A : ℝ) ∪ Set.Ioi (A : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi hη_lt_A.le).symm
    have hi1 : IntegrableOn C0_integrand (Set.Ioc 0 η) volume :=
      hint_all.mono_set Set.Ioc_subset_Ioi_self
    have hi2 : IntegrableOn C0_integrand (Set.Ioi η) volume :=
      hint_all.mono_set (Set.Ioi_subset_Ioi hη_pos.le)
    have hi3 : IntegrableOn C0_integrand (Set.Ioc η (A : ℝ)) volume :=
      hi2.mono_set Set.Ioc_subset_Ioi_self
    have hi4 : IntegrableOn C0_integrand (Set.Ioi (A : ℝ)) volume :=
      hi2.mono_set (Set.Ioi_subset_Ioi hη_lt_A.le)
    rw [hu1, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi1 hi2,
      hu2, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi3 hi4, add_assoc]
  -- (a) Small-x sum bound: ‖∑_{j < K_lo} term j‖ ≤ 16 * η
  have hS_lo : ‖∑ j ∈ Finset.range K_lo, term j‖ ≤ 16 * η := by
    calc ‖∑ j ∈ Finset.range K_lo, term j‖
        ≤ ∑ j ∈ Finset.range K_lo, ‖term j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range K_lo, 16 / (m : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < K_lo := Finset.mem_range.mp hj
          have hk_le_m : j + 1 ≤ m := by omega
          dsimp only [term]
          rw [norm_div, Complex.norm_natCast]
          have hpq := norm_pow_two_sub_le ha_le1
            (((j + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs (-((j + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs
          have hdiff_abs : (((((j + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs : ℤ) -
              ((-((j + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs : ℤ)).natAbs = 2 * (j + 1) := by omega
          rw [hdiff_abs] at hpq
          have hw_bound : ‖w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))‖ ≤
              16 * ((j + 1 : ℕ) : ℝ) / (m : ℝ) := by
            calc ‖w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))‖
                ≤ ((2 * (j + 1) : ℕ) : ℝ) * ‖1 - a ^ 2‖ := hpq
              _ ≤ ((2 * (j + 1) : ℕ) : ℝ) * (4 / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left h1ma2 (Nat.cast_nonneg _)
              _ = 16 * ((j + 1 : ℕ) : ℝ) / (m : ℝ) := by
                  rw [hm_eq]; push_cast; field_simp [ne_of_gt hNpos]; ring
          have hk_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
          calc ‖w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))‖ / ((j + 1 : ℕ) : ℝ)
              ≤ (16 * ((j + 1 : ℕ) : ℝ) / (m : ℝ)) / ((j + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right hw_bound hk_pos.le
            _ = 16 / (m : ℝ) := by field_simp [ne_of_gt hk_pos]
      _ = (K_lo : ℝ) * (16 / (m : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (η * (m : ℝ)) * (16 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_lo_le (by positivity)
      _ = 16 * η := by field_simp [ne_of_gt hm_pos]
  -- (b) Small-x integral bound: |∫_{Ioc 0 η} C0_integrand| ≤ 4 * η
  have hI_lo : |∫ x in Set.Ioc 0 η, C0_integrand x| ≤ 4 * η := by
    have hnn : 0 ≤ ∫ x in Set.Ioc 0 η, C0_integrand x :=
      setIntegral_nonneg measurableSet_Ioc fun x hx => C0_integrand_nonneg hx.1
    rw [abs_of_nonneg hnn]
    have hle : ∫ x in Set.Ioc 0 η, C0_integrand x ≤ ∫ _x in Set.Ioc 0 η, (4 : ℝ) := by
      refine setIntegral_mono_on (hint_all.mono_set Set.Ioc_subset_Ioi_self)
        (integrableOn_const (by simp)) measurableSet_Ioc fun x hx => C0_integrand_le_four hx.1
    simpa [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hη_pos.le, max_eq_left hη_pos.le,
      mul_comm] using hle
  -- (c) Large-x tail sum bound: ‖∑' i, term (i + A * m)‖ ≤ 4 / A
  have hS_hi : ‖∑' i : ℕ, term (i + A * m)‖ ≤ 4 / (A : ℝ) := by
    set q : ℝ := ‖a‖ ^ 2
    have hq_nn : 0 ≤ q := sq_nonneg _
    have hq_le1 : q ≤ 1 := by nlinarith [norm_nonneg a]
    have h1mq : 1 / (2 * (m : ℝ)) ≤ 1 - q := by
      have h1 : q ≤ (1 - 1 / (4 * (N : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg a) ha_le 2
      have h2 : (1 - 1 / (4 * (N : ℝ))) ^ 2 = 1 - 1 / (2 * (N : ℝ)) + 1 / (16 * (N : ℝ) ^ 2) := by
        field_simp; ring
      have h3 : 1 / (16 * (N : ℝ) ^ 2) ≤ 1 / (4 * (N : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN20
        nlinarith
      have h4 : 1 / (2 * (m : ℝ)) = 1 / (4 * (N : ℝ)) := by rw [hm_eq]; ring
      have h5 : 1 / (2 * (N : ℝ)) - 1 / (4 * (N : ℝ)) = 1 / (4 * (N : ℝ)) := by field_simp; ring
      linarith
    have hq_lt1 : q < 1 := by linarith [show 0 < 1 / (2 * (m : ℝ)) by positivity]
    have hinv_le : (1 - q)⁻¹ ≤ 2 * (m : ℝ) := by
      rw [inv_le_comm₀ (by linarith) (by positivity)]
      simpa [one_div] using h1mq
    have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm_le : ∀ i : ℕ, ‖term (i + A * m)‖ ≤ (2 / ((A : ℝ) * (m : ℝ))) * q ^ i := by
      intro i
      dsimp only [term]
      rw [norm_div, Complex.norm_natCast]
      have hk_ge : (A : ℝ) * (m : ℝ) ≤ ((i + A * m + 1 : ℕ) : ℝ) := by
        have : A * m ≤ i + A * m + 1 := by omega
        exact_mod_cast this
      have hAm_ge : 2 * N ≤ A * m := by
        have : m ≤ A * m := Nat.le_mul_of_pos_left m (by omega)
        omega
      have hnum : ‖w ((i + A * m + 1 : ℕ) : ℤ) - w (-((i + A * m + 1 : ℕ) : ℤ))‖ ≤ 2 * q ^ i := by
        have htri := norm_sub_le (w ((i + A * m + 1 : ℕ) : ℤ)) (w (-((i + A * m + 1 : ℕ) : ℤ)))
        have hw1 : ‖w ((i + A * m + 1 : ℕ) : ℤ)‖ ≤ q ^ i := by
          simp only [w, norm_pow, pow_mul]
          exact pow_le_pow_of_le_one hq_nn hq_le1 (by omega)
        have hw2 : ‖w (-((i + A * m + 1 : ℕ) : ℤ))‖ ≤ q ^ i := by
          simp only [w, norm_pow, pow_mul]
          exact pow_le_pow_of_le_one hq_nn hq_le1 (by omega)
        linarith
      calc ‖w ((i + A * m + 1 : ℕ) : ℤ) - w (-((i + A * m + 1 : ℕ) : ℤ))‖ /
              ((i + A * m + 1 : ℕ) : ℝ)
          ≤ (2 * q ^ i) / ((A : ℝ) * (m : ℝ)) :=
            div_le_div₀ (by positivity) hnum (mul_pos hApos hm_pos) hk_ge
        _ = (2 / ((A : ℝ) * (m : ℝ))) * q ^ i := by ring
    have hgeom : Summable (fun i : ℕ => (2 / ((A : ℝ) * (m : ℝ))) * q ^ i) :=
      (summable_geometric_of_lt_one hq_nn hq_lt1).mul_left _
    have hsum_tail : Summable (fun i : ℕ => ‖term (i + A * m)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom
    calc ‖∑' i : ℕ, term (i + A * m)‖
        ≤ ∑' i : ℕ, ‖term (i + A * m)‖ := norm_tsum_le_tsum_norm hsum_tail
      _ ≤ ∑' i : ℕ, (2 / ((A : ℝ) * (m : ℝ))) * q ^ i := hsum_tail.tsum_le_tsum hterm_le hgeom
      _ = (2 / ((A : ℝ) * (m : ℝ))) * (1 - q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt1]
      _ ≤ (2 / ((A : ℝ) * (m : ℝ))) * (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 4 / (A : ℝ) := by field_simp [ne_of_gt hApos, ne_of_gt hm_pos]; ring
  -- (d) Large-x integral bound: |∫_{Ioi A} C0_integrand| ≤ exp 2 / (4 * A)
  have hI_hi : |∫ x in Set.Ioi (A : ℝ), C0_integrand x| ≤ Real.exp 2 / (4 * (A : ℝ)) := by
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
    have hnn : 0 ≤ ∫ x in Set.Ioi (A : ℝ), C0_integrand x :=
      setIntegral_nonneg measurableSet_Ioi fun x hx => C0_integrand_nonneg (by linarith [Set.mem_Ioi.mp hx])
    rw [abs_of_nonneg hnn]
    have hdom : IntegrableOn (fun x : ℝ => Real.exp 2 * Real.exp (-2 * x)) (Set.Ioi (A : ℝ)) volume :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) (A : ℝ)).const_mul _
    have hle : ∫ x in Set.Ioi (A : ℝ), C0_integrand x ≤
        ∫ x in Set.Ioi (A : ℝ), Real.exp 2 * Real.exp (-2 * x) :=
      setIntegral_mono_on (hint_all.mono_set (Set.Ioi_subset_Ioi (by linarith))) hdom measurableSet_Ioi
        fun x hx => C0_integrand_le_exp (le_trans hA1 (Set.mem_Ioi.mp hx).le)
    have hexp_int : ∫ x in Set.Ioi (A : ℝ), Real.exp 2 * Real.exp (-2 * x) =
        Real.exp 2 * (Real.exp (-2 * (A : ℝ)) / 2) := by
      rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) (A : ℝ)]
      ring
    rw [hexp_int] at hle
    have hexp_inv : Real.exp (-2 * (A : ℝ)) ≤ 1 / (2 * (A : ℝ)) := by
      rw [show -2 * (A : ℝ) = -(2 * (A : ℝ)) by ring, Real.exp_neg, one_div]
      have h2A_le : 2 * (A : ℝ) ≤ Real.exp (2 * (A : ℝ)) := by
        linarith [Real.add_one_le_exp (2 * (A : ℝ))]
      exact inv_anti₀ (by positivity) h2A_le
    calc ∫ x in Set.Ioi (A : ℝ), C0_integrand x
        ≤ Real.exp 2 * (Real.exp (-2 * (A : ℝ)) / 2) := hle
      _ ≤ Real.exp 2 * ((1 / (2 * (A : ℝ))) / 2) := by gcongr
      _ = Real.exp 2 / (4 * (A : ℝ)) := by ring
  -- (e) Middle weights comparison
  have hMid_weights : ‖(∑ j ∈ Finset.Ico K_lo (A * m), term j) -
      ((∑ j ∈ Finset.Ico K_lo (A * m), (1 / (m : ℝ)) * C0_integrand (((j + 1 : ℕ) : ℝ) / (m : ℝ)) : ℝ) : ℂ)‖ ≤
      88 * (A : ℝ) * ((A : ℝ) + 1) / ((N : ℝ) * η) := by
    rw [Complex.ofReal_sum, ← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ Finset.Ico K_lo (A * m), _‖
        ≤ ∑ j ∈ Finset.Ico K_lo (A * m),
            ‖term j - (((1 / (m : ℝ)) * C0_integrand (((j + 1 : ℕ) : ℝ) / (m : ℝ)) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.Ico K_lo (A * m), 88 * ((A : ℝ) + 1) / ((N : ℝ) * η * (m : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have ⟨hj_lo, hj_hi⟩ := Finset.mem_Ico.mp hj
          set k : ℕ := j + 1
          have hk_gt : η * (m : ℝ) < (k : ℝ) := by
            have : (K_lo : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_succ hj_lo
            linarith
          have hk_le : (k : ℝ) ≤ (A : ℝ) * (m : ℝ) := by exact_mod_cast hj_hi
          have hC0_rew : ((1 / (m : ℝ)) * C0_integrand ((k : ℝ) / (m : ℝ))) =
              (Real.exp (-2 * |(k : ℝ) / (m : ℝ) - 1|) - Real.exp (-2 * (1 + (k : ℝ) / (m : ℝ)))) / (k : ℝ) := by
            unfold C0_integrand
            have hk_ne : (k : ℝ) ≠ 0 := by positivity
            have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
            field_simp [hk_ne, hm_ne]
          rw [hC0_rew]
          dsimp only [term]
          have hdiff_eq : (w (k : ℤ) - w (-(k : ℤ))) / (k : ℂ) -
              (((Real.exp (-2 * |(k : ℝ) / (m : ℝ) - 1|) -
                Real.exp (-2 * (1 + (k : ℝ) / (m : ℝ)))) / (k : ℝ) : ℝ) : ℂ) =
              ((w (k : ℤ) - ((Real.exp (-2 * |(k : ℝ) / (m : ℝ) - 1|) : ℝ) : ℂ)) -
               (w (-(k : ℤ)) - ((Real.exp (-2 * (1 + (k : ℝ) / (m : ℝ))) : ℝ) : ℂ))) / (k : ℂ) := by
            push_cast; ring
          rw [hdiff_eq, norm_div, Complex.norm_natCast]
          set d1 : ℕ := ((k : ℤ) - (m : ℤ)).natAbs
          set d2 : ℕ := (-(k : ℤ) - (m : ℤ)).natAbs
          have hd1_eq : |(k : ℝ) / (m : ℝ) - 1| = (d1 : ℝ) / (m : ℝ) := by
            have hsub : (k : ℝ) / (m : ℝ) - 1 = ((k : ℝ) - (m : ℝ)) / (m : ℝ) := by
              field_simp [ne_of_gt hm_pos]
            rw [hsub, abs_div, abs_of_pos hm_pos]
            congr 1
            have : |((k : ℝ) - (m : ℝ))| = (d1 : ℝ) := by
              have hcast : (k : ℝ) - (m : ℝ) = (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) := by push_cast; rfl
              rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs]; simp [d1]
            exact this
          have hd2_eq : 1 + (k : ℝ) / (m : ℝ) = (d2 : ℝ) / (m : ℝ) := by
            have hd2_nat : d2 = k + m := by omega
            rw [hd2_nat]; push_cast; field_simp [ne_of_gt hm_pos]; ring
          have hd1_le : (d1 : ℝ) / (m : ℝ) ≤ (A : ℝ) + 1 := by
            rw [← hd1_eq]
            have : (k : ℝ) / (m : ℝ) ≤ (A : ℝ) := (div_le_iff₀ hm_pos).mpr hk_le
            have : 0 ≤ (k : ℝ) / (m : ℝ) := by positivity
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          have hd2_le : (d2 : ℝ) / (m : ℝ) ≤ (A : ℝ) + 1 := by
            rw [← hd2_eq]
            have : (k : ℝ) / (m : ℝ) ≤ (A : ℝ) := (div_le_iff₀ hm_pos).mpr hk_le
            linarith
          have he1 : ‖w (k : ℤ) - ((Real.exp (-2 * |(k : ℝ) / (m : ℝ) - 1|) : ℝ) : ℂ)‖ ≤
              44 * ((A : ℝ) + 1) / (N : ℝ) := by
            rw [hd1_eq, show -2 * ((d1 : ℝ) / (m : ℝ)) = -2 * (d1 : ℝ) / (m : ℝ) by ring]
            exact (hpow_approx d1).trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd1_le (by norm_num)) hNpos.le)
          have he2 : ‖w (-(k : ℤ)) - ((Real.exp (-2 * (1 + (k : ℝ) / (m : ℝ))) : ℝ) : ℂ)‖ ≤
              44 * ((A : ℝ) + 1) / (N : ℝ) := by
            rw [hd2_eq, show -2 * ((d2 : ℝ) / (m : ℝ)) = -2 * (d2 : ℝ) / (m : ℝ) by ring]
            exact (hpow_approx d2).trans (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hd2_le (by norm_num)) hNpos.le)
          have hnum_le : ‖(w (k : ℤ) - ((Real.exp (-2 * |(k : ℝ) / (m : ℝ) - 1|) : ℝ) : ℂ)) -
              (w (-(k : ℤ)) - ((Real.exp (-2 * (1 + (k : ℝ) / (m : ℝ))) : ℝ) : ℂ))‖ ≤
              88 * ((A : ℝ) + 1) / (N : ℝ) := by
            calc _ ≤ 44 * ((A : ℝ) + 1) / (N : ℝ) + 44 * ((A : ℝ) + 1) / (N : ℝ) :=
                  le_trans (norm_sub_le _ _) (add_le_add he1 he2)
              _ = 88 * ((A : ℝ) + 1) / (N : ℝ) := by ring
          calc _ ≤ (88 * ((A : ℝ) + 1) / (N : ℝ)) / (η * (m : ℝ)) :=
                div_le_div₀ (by positivity) hnum_le (mul_pos hη_pos hm_pos) hk_gt.le
            _ = 88 * ((A : ℝ) + 1) / ((N : ℝ) * η * (m : ℝ)) := by ring
      _ = ((Finset.Ico K_lo (A * m)).card : ℝ) * (88 * ((A : ℝ) + 1) / ((N : ℝ) * η * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A : ℝ) * (m : ℝ)) * (88 * ((A : ℝ) + 1) / ((N : ℝ) * η * (m : ℝ))) := by
          have hcard : ((Finset.Ico K_lo (A * m)).card : ℝ) ≤ (A : ℝ) * (m : ℝ) := by
            rw [Nat.card_Ico]
            have : A * m - K_lo ≤ A * m := Nat.sub_le _ _
            exact_mod_cast this
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 88 * (A : ℝ) * ((A : ℝ) + 1) / ((N : ℝ) * η) := by
          field_simp [ne_of_gt hm_pos]
  -- (f) Middle Riemann sum vs integral on (η, A]
  have hMid_riemann : |(∑ j ∈ Finset.Ico K_lo (A * m),
        (1 / (m : ℝ)) * C0_integrand (((j + 1 : ℕ) : ℝ) / (m : ℝ))) -
      ∫ x in Set.Ioc η (A : ℝ), C0_integrand x| ≤ (4 + (A : ℝ) * L_g) / (2 * (N : ℝ)) := by
    have hint_sub : ∀ a b : ℝ, η / 2 ≤ a → a ≤ b → IntervalIntegrable C0_integrand volume a b := by
      intro a b ha hab
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact hint_all.mono_set fun x hx => lt_of_lt_of_le (by linarith) hx.1.le
    have hIoc_eq : ∫ x in Set.Ioc η (A : ℝ), C0_integrand x =
        ∫ x in η..(A : ℝ), C0_integrand x :=
      (intervalIntegral.integral_of_le hη_lt_A.le).symm
    rw [hIoc_eq]
    have hsplit_int : ∫ x in ((K_lo : ℝ) / (m : ℝ))..(A : ℝ), C0_integrand x =
        (∫ x in ((K_lo : ℝ) / (m : ℝ))..η, C0_integrand x) +
        (∫ x in η..(A : ℝ), C0_integrand x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_sub _ _ hK_lo_div_lo hK_lo_div_hi)
        (hint_sub _ _ (by linarith) hη_lt_A.le)).symm
    have hadj : ∑ j ∈ Finset.Ico K_lo (A * m),
          ∫ x in ((j : ℝ) / (m : ℝ))..(((j + 1 : ℕ) : ℝ) / (m : ℝ)), C0_integrand x =
        ∫ x in ((K_lo : ℝ) / (m : ℝ))..(A : ℝ), C0_integrand x := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hK_lo_le_Am
      have hsum_eq : ∑ j ∈ Finset.Ico K_lo (A * m),
            ∫ x in ((j : ℝ) / (m : ℝ))..(((j + 1 : ℕ) : ℝ) / (m : ℝ)), C0_integrand x =
          ∑ i ∈ Finset.range d,
            ∫ x in (((K_lo + i : ℕ) : ℝ) / (m : ℝ))..(((K_lo + (i + 1) : ℕ) : ℝ) / (m : ℝ)),
              C0_integrand x := by
        rw [hd]
        refine Finset.sum_bij (fun j _ => j - K_lo) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro i hi; simp only [Finset.mem_range] at hi
          exact ⟨K_lo + i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Ico] at hj
          have heq : K_lo + (j - K_lo) = j := by omega
          have heq1 : K_lo + (j - K_lo + 1) = j + 1 := by omega
          rw [heq, heq1]
      rw [hsum_eq]
      have hcomb := intervalIntegral.sum_integral_adjacent_intervals
        (f := C0_integrand) (μ := volume) (a := fun i : ℕ => ((K_lo + i : ℕ) : ℝ) / (m : ℝ))
        (n := d) (fun i _ => hint_sub _ _
          (le_trans hK_lo_div_lo (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right K_lo i) hm_pos.le))
          (div_le_div_of_nonneg_right (by push_cast; linarith) hm_pos.le))
      rw [hcomb, Nat.add_zero, ← hd]
      congr 1
      push_cast; field_simp [ne_of_gt hm_pos]
    have hedge : |∫ x in ((K_lo : ℝ) / (m : ℝ))..η, C0_integrand x| ≤ 4 / (m : ℝ) := by
      have hlen : η - (K_lo : ℝ) / (m : ℝ) ≤ 1 / (m : ℝ) := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm_pos]
        linarith
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4) (fun x hx => by
        rw [Set.uIoc_of_le hK_lo_div_hi] at hx
        have hxpos : 0 < x := lt_of_lt_of_le (by linarith) hx.1.le
        rw [Real.norm_of_nonneg (C0_integrand_nonneg hxpos)]
        exact C0_integrand_le_four hxpos)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hK_lo_div_hi)] at hnorm
      calc |∫ x in ((K_lo : ℝ) / (m : ℝ))..η, C0_integrand x|
          ≤ 4 * (η - (K_lo : ℝ) / (m : ℝ)) := hnorm
        _ ≤ 4 * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hlen (by norm_num)
        _ = 4 / (m : ℝ) := by ring
    have hriem : |(∑ j ∈ Finset.Ico K_lo (A * m),
          (1 / (m : ℝ)) * C0_integrand (((j + 1 : ℕ) : ℝ) / (m : ℝ))) -
        ∫ x in ((K_lo : ℝ) / (m : ℝ))..(A : ℝ), C0_integrand x| ≤ (A : ℝ) * L_g / (m : ℝ) := by
      rw [← hadj, ← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.Ico K_lo (A * m), _|
          ≤ ∑ j ∈ Finset.Ico K_lo (A * m),
              |(1 / (m : ℝ)) * C0_integrand (((j + 1 : ℕ) : ℝ) / (m : ℝ)) -
                ∫ x in ((j : ℝ) / (m : ℝ))..(((j + 1 : ℕ) : ℝ) / (m : ℝ)), C0_integrand x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.Ico K_lo (A * m), L_g / (m : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lo : K_lo ≤ j := (Finset.mem_Ico.mp hj).1
            set x0 : ℝ := (j : ℝ) / (m : ℝ)
            set x1 : ℝ := ((j + 1 : ℕ) : ℝ) / (m : ℝ)
            have hx0_ge : η / 2 ≤ x0 := le_trans hK_lo_div_lo
              (div_le_div_of_nonneg_right (by exact_mod_cast hj_lo) hm_pos.le)
            have hx0_le : x0 ≤ x1 := div_le_div_of_nonneg_right (by push_cast; linarith) hm_pos.le
            have hlen : x1 - x0 = 1 / (m : ℝ) := by
              dsimp only [x0, x1]; push_cast; field_simp [ne_of_gt hm_pos]; ring
            have hconst : (1 / (m : ℝ)) * C0_integrand x1 = ∫ _x in x0..x1, C0_integrand x1 := by
              rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
            rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub x0 x1 hx0_ge hx0_le)]
            have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := L_g / (m : ℝ)) (fun x hx => by
              rw [Set.uIoc_of_le hx0_le] at hx
              rw [Real.norm_eq_abs]
              have hlip := abs_C0_integrand_sub_le (half_pos hη_pos)
                (le_trans hx0_ge hx0_le) (le_trans hx0_ge hx.1.le)
              have hdist : |x1 - x| ≤ 1 / (m : ℝ) := by
                rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
                linarith [hx.1]
              calc |C0_integrand x1 - C0_integrand x| ≤ L_g * |x1 - x| := hlip
                _ ≤ L_g * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left hdist hL_g_pos.le
                _ = L_g / (m : ℝ) := by ring)
            rw [Real.norm_eq_abs, hlen, abs_of_pos (one_div_pos.mpr hm_pos)] at hnorm
            calc |∫ x in x0..x1, (C0_integrand x1 - C0_integrand x)|
                ≤ (L_g / (m : ℝ)) * (1 / (m : ℝ)) := hnorm
              _ = L_g / (m : ℝ) ^ 2 := by ring
        _ = ((Finset.Ico K_lo (A * m)).card : ℝ) * (L_g / (m : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((A : ℝ) * (m : ℝ)) * (L_g / (m : ℝ) ^ 2) := by
            have hcard : ((Finset.Ico K_lo (A * m)).card : ℝ) ≤ (A : ℝ) * (m : ℝ) := by
              rw [Nat.card_Ico]
              exact_mod_cast Nat.sub_le (A * m) K_lo
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (A : ℝ) * L_g / (m : ℝ) := by field_simp [ne_of_gt hm_pos]
    have hrearr : (∑ j ∈ Finset.Ico K_lo (A * m),
          (1 / (m : ℝ)) * C0_integrand (((j + 1 : ℕ) : ℝ) / (m : ℝ))) -
        ∫ x in η..(A : ℝ), C0_integrand x =
        ((∑ j ∈ Finset.Ico K_lo (A * m),
          (1 / (m : ℝ)) * C0_integrand (((j + 1 : ℕ) : ℝ) / (m : ℝ))) -
          ∫ x in ((K_lo : ℝ) / (m : ℝ))..(A : ℝ), C0_integrand x) +
        ∫ x in ((K_lo : ℝ) / (m : ℝ))..η, C0_integrand x := by
      linarith [hsplit_int]
    rw [hrearr]
    calc _ ≤ (A : ℝ) * L_g / (m : ℝ) + 4 / (m : ℝ) :=
          le_trans (abs_add_le _ _) (add_le_add hriem hedge)
      _ = (4 + (A : ℝ) * L_g) / (2 * (N : ℝ)) := by rw [hm_eq]; ring
  -- Combine all 6 pieces
  rw [htsum_split, hC0_split]
  set S_mid_real : ℝ := ∑ j ∈ Finset.Ico K_lo (A * m),
    (1 / (m : ℝ)) * C0_integrand (((j + 1 : ℕ) : ℝ) / (m : ℝ))
  have hrearr : (∑ j ∈ Finset.range K_lo, term j) + (∑ j ∈ Finset.Ico K_lo (A * m), term j) +
      (∑' i : ℕ, term (i + A * m)) -
      (((∫ x in Set.Ioc 0 η, C0_integrand x) + (∫ x in Set.Ioc η (A : ℝ), C0_integrand x) +
        (∫ x in Set.Ioi (A : ℝ), C0_integrand x) : ℝ) : ℂ) =
      (∑ j ∈ Finset.range K_lo, term j) +
      (∑' i : ℕ, term (i + A * m)) -
      ((∫ x in Set.Ioc 0 η, C0_integrand x : ℝ) : ℂ) -
      ((∫ x in Set.Ioi (A : ℝ), C0_integrand x : ℝ) : ℂ) +
      ((∑ j ∈ Finset.Ico K_lo (A * m), term j) - (S_mid_real : ℂ)) +
      ((S_mid_real - ∫ x in Set.Ioc η (A : ℝ), C0_integrand x : ℝ) : ℂ) := by
    push_cast; ring
  rw [hrearr]
  have htri : ∀ z1 z2 z3 z4 z5 z6 : ℂ,
      ‖z1 + z2 - z3 - z4 + z5 + z6‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ + ‖z5‖ + ‖z6‖ := by
    intro z1 z2 z3 z4 z5 z6
    have h1 := norm_add_le (z1 + z2 - z3 - z4 + z5) z6
    have h2 := norm_add_le (z1 + z2 - z3 - z4) z5
    have h3 := norm_sub_le (z1 + z2 - z3) z4
    have h4 := norm_sub_le (z1 + z2) z3
    have h5 := norm_add_le z1 z2
    linarith
  have hbound := htri (∑ j ∈ Finset.range K_lo, term j) (∑' i : ℕ, term (i + A * m))
    ((∫ x in Set.Ioc 0 η, C0_integrand x : ℝ) : ℂ) ((∫ x in Set.Ioi (A : ℝ), C0_integrand x : ℝ) : ℂ)
    ((∑ j ∈ Finset.Ico K_lo (A * m), term j) - (S_mid_real : ℂ))
    ((S_mid_real - ∫ x in Set.Ioc η (A : ℝ), C0_integrand x : ℝ) : ℂ)
  simp only [Complex.norm_real, Real.norm_eq_abs] at hbound
  change ‖(∑ j ∈ Finset.Ico K_lo (A * m), term j) - (S_mid_real : ℂ)‖ ≤ _ at hMid_weights
  change |S_mid_real - ∫ x in Set.Ioc η (A : ℝ), C0_integrand x| ≤ _ at hMid_riemann
  linarith

/-- Uniform convergence of `singleSumN N s → π e^{-2} cot(π s) + C_0` on `closedBall (s₀ : ℂ) δ`. -/
theorem singleSumN_tendstoUniformlyOn {s₀ δ : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₀ < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < min s₀ (1 - s₀) / 2) :
    TendstoUniformlyOn (fun N s => singleSumN N s)
      (fun s => (Real.pi * Real.exp (-2) : ℂ) *
        (Complex.cos (Real.pi * s) / Complex.sin (Real.pi * s)) + (C0_const : ℂ))
      Filter.atTop (Metric.closedBall (s₀ : ℂ) δ) := by
  obtain ⟨N₀, hN₀20, hest⟩ := single_a_estimates hs₀ hs₁ hδ0 hδ1
  have hδ_lt_half : δ < 1 / 2 := lt_of_lt_of_le hδ1 (by
    have h1 := min_le_left s₀ (1 - s₀); have h2 := min_le_right s₀ (1 - s₀); linarith)
  -- Uniform bound M_cot for ‖π * cot(π s)‖ on the compact disc closedBall (s₀ : ℂ) δ
  have hcot_bdd : ∃ M_cot : ℝ, 0 ≤ M_cot ∧ ∀ s ∈ closedBall (s₀ : ℂ) δ,
      ‖(Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s))‖ ≤ M_cot := by
    have hsin_ne : ∀ s ∈ closedBall (s₀ : ℂ) δ, Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
      intro s hs h0
      rw [Complex.sin_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hsk : s = (k : ℂ) := mul_left_cancel₀ hpi (by linear_combination hk)
      have hge := (hest N₀ le_rfl s hs).1 (-k)
      have hzero : ((-k : ℤ) : ℂ) + s = 0 := by rw [hsk]; push_cast; ring
      rw [hzero, norm_zero] at hge; linarith
    have hcont : ContinuousOn
        (fun s : ℂ => (Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s)))
        (closedBall (s₀ : ℂ) δ) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.div ?_ ?_ hsin_ne)
      · exact (Complex.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
      · exact (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    obtain ⟨C, hC⟩ := (isCompact_closedBall (s₀ : ℂ) δ).exists_bound_of_continuousOn hcont
    exact ⟨max C 0, le_max_right _ _, fun s hs => (hC s hs).trans (le_max_left _ _)⟩
  obtain ⟨M_cot, hM_cot_nn, hM_cot⟩ := hcot_bdd
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- Fix cutoffs depending only on ε, δ, M_cot
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (128 / (δ * ε) + 1)
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (by linarith [div_pos (by norm_num : (0 : ℝ) < 128) (mul_pos hδ0 hε)]) hK_gt
    exact_mod_cast this.le
  have hK_eps : 16 / (δ * (K : ℝ)) < ε / 8 := by
    have hpos : 0 < δ * (K : ℝ) := mul_pos hδ0 (Nat.cast_pos.mpr (by omega))
    rw [div_lt_iff₀ hpos]
    have h1 : 128 / (δ * ε) < (K : ℝ) := by linarith
    have h2 : 128 < (K : ℝ) * (δ * ε) := (div_lt_iff₀ (mul_pos hδ0 hε)).mp h1
    linarith
  set η : ℝ := min (1 / 4) (ε / 200)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_eps : 20 * η < ε / 8 := by
    have h1 : η ≤ ε / 200 := min_le_right _ _
    linarith
  obtain ⟨A, hA_gt⟩ := exists_nat_gt (8 * (Real.exp 2 / 4 + 4) / ε + 3)
  have hA3 : 3 ≤ A := by
    have hpos : 0 < 8 * (Real.exp 2 / 4 + 4) / ε := by positivity
    have : (3 : ℝ) < (A : ℝ) := by linarith
    exact_mod_cast this.le
  have hA_eps : Real.exp 2 / (4 * (A : ℝ)) + 4 / (A : ℝ) < ε / 8 := by
    have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 8 * (Real.exp 2 / 4 + 4) / ε < (A : ℝ) := by linarith
    have h2 : 8 * (Real.exp 2 / 4 + 4) < (A : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    have h3 : Real.exp 2 / (4 * (A : ℝ)) + 4 / (A : ℝ) = (Real.exp 2 / 4 + 4) / (A : ℝ) := by ring
    rw [h3, div_lt_iff₀ hApos]
    linarith
  set L_g : ℝ := 4 / (η / 2) + 1 / (η / 2) ^ 2
  set C_N : ℝ := 44 * M_cot + 32 * (K : ℝ) / δ + 88 * (A : ℝ) * ((A : ℝ) + 1) / η +
      (4 + (A : ℝ) * L_g) / 2
  have hC_N_pos : 0 < C_N := by positivity
  obtain ⟨N_big, hN_big⟩ := exists_nat_gt (max (4 * C_N / ε + 1) (2 / η + 1))
  refine Filter.eventually_atTop.mpr ⟨max N₀ N_big, fun N hN s hs => ?_⟩
  have hN_N₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN_big' : N_big ≤ N := le_trans (le_max_right _ _) hN
  have hN20 : 20 ≤ N := le_trans hN₀20 hN_N₀
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_CN : C_N / (N : ℝ) < ε / 4 := by
    have h1 : 4 * C_N / ε < (N : ℝ) := by
      have : 4 * C_N / ε + 1 < (N_big : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_big
      have : (N_big : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big'
      linarith
    have h2 : 4 * C_N < (N : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ hNpos]; linarith
  have hN_eta : 2 / η < (N : ℝ) := by
    have : 2 / η + 1 < (N_big : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN_big
    have : (N_big : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big'
    linarith
  have ⟨hk_ge, _, ha_le, h1ma2, h2Nlog, ha_ne⟩ := hest N hN_N₀ s hs
  set a : ℂ := (1 + 1 / (2 * (N : ℂ) + s)) * (1 - 1 / (2 * (N : ℂ) + s)) ^ 2
  set w : ℤ → ℂ := fun k => a ^ (2 * (k - 2 * (N : ℤ)).natAbs)
  set m : ℕ := 2 * N
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_lt1 : ‖a‖ < 1 := lt_of_le_of_lt ha_le (by linarith [show 0 < 1 / (4 * (N : ℝ)) by positivity])
  have ha_le1 : ‖a‖ ≤ 1 := ha_lt1.le
  have hs_norm : ‖s‖ ≤ 2 := by
    have hs_dist : ‖s - (s₀ : ℂ)‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have h1 : ‖s‖ ≤ ‖s - (s₀ : ℂ)‖ + ‖(s₀ : ℂ)‖ := by
      simpa using norm_add_le (s - (s₀ : ℂ)) (s₀ : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg hs₀.le] at h1
    linarith
  -- Quantitative approximation ‖a^(2d) - exp(-2 d / m)‖ ≤ 44 * (d / m) / N
  have hpow_approx : ∀ d : ℕ,
      ‖a ^ (2 * d) - ((Real.exp (-2 * (d : ℝ) / (m : ℝ)) : ℝ) : ℂ)‖ ≤
        44 * ((d : ℝ) / (m : ℝ)) / (N : ℝ) := by
    intro d
    have hpow : a ^ (2 * d) = Complex.exp (((2 * d : ℕ) : ℂ) * Complex.log a) := by
      rw [Complex.exp_natCast_mul, Complex.exp_log ha_ne]
    rw [hpow, Complex.ofReal_exp]
    have hu_re : (((2 * d : ℕ) : ℂ) * Complex.log a).re ≤ 0 := by
      rw [show (((2 * d : ℕ) : ℂ) * Complex.log a).re = ((2 * d : ℕ) : ℝ) * (Complex.log a).re by
        simp [Complex.mul_re]]
      rw [Complex.log_re]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (Real.log_nonpos (norm_nonneg a) ha_le1)
    have hv_re : ((-2 * (d : ℝ) / (m : ℝ) : ℝ) : ℂ).re ≤ 0 := by
      rw [Complex.ofReal_re]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d)) hm_pos.le
    have hlip := norm_exp_sub_exp_le hu_re hv_re
    have hdiff : ((2 * d : ℕ) : ℂ) * Complex.log a - ((-2 * (d : ℝ) / (m : ℝ) : ℝ) : ℂ) =
        ((2 * ((d : ℝ) / (m : ℝ)) : ℝ) : ℂ) * ((2 * (N : ℂ)) * Complex.log a - (-1 : ℂ)) := by
      have hm_ne : (m : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hm_pos
      have hm_c : (m : ℂ) = 2 * (N : ℂ) := by push_cast [m]; ring
      push_cast
      rw [← hm_c]
      field_simp [hm_ne]
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hlip
    calc ‖Complex.exp (((2 * d : ℕ) : ℂ) * Complex.log a) -
            Complex.exp ((-2 * (d : ℝ) / (m : ℝ) : ℝ) : ℂ)‖
        ≤ 2 * ((d : ℝ) / (m : ℝ)) * ‖(2 * (N : ℂ)) * Complex.log a - (-1 : ℂ)‖ := hlip
      _ ≤ 2 * ((d : ℝ) / (m : ℝ)) * (22 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h2Nlog (by positivity)
      _ = 44 * ((d : ℝ) / (m : ℝ)) / (N : ℝ) := by ring
  -- Piece 1: Cotangent coefficient error
  have hP1 : ‖w 0 * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s))) -
      (Real.pi * Real.exp (-2) : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s))‖ ≤
      44 * M_cot / (N : ℝ) := by
    have hfac : w 0 * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s))) -
        (Real.pi * Real.exp (-2) : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s)) =
        (w 0 - ((Real.exp (-2) : ℝ) : ℂ)) *
          ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s))) := by
      push_cast; ring
    rw [hfac, norm_mul]
    have hw0_eq : w 0 = a ^ (2 * m) := by simp only [w, m]; congr 1; omega
    have hw0_err : ‖w 0 - ((Real.exp (-2) : ℝ) : ℂ)‖ ≤ 44 / (N : ℝ) := by
      rw [hw0_eq]
      have h := hpow_approx m
      have hm_div : -2 * (m : ℝ) / (m : ℝ) = -2 := by field_simp [ne_of_gt hm_pos]
      have hm_div1 : (m : ℝ) / (m : ℝ) = 1 := div_self (ne_of_gt hm_pos)
      rw [hm_div, hm_div1, mul_one] at h
      exact h
    calc ‖w 0 - ((Real.exp (-2) : ℝ) : ℂ)‖ *
            ‖(Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s))‖
        ≤ (44 / (N : ℝ)) * M_cot := mul_le_mul hw0_err (hM_cot s hs) (norm_nonneg _) (by positivity)
      _ = 44 * M_cot / (N : ℝ) := by ring
  -- Piece 2: Riemann sum bound
  have hP2 : ‖(∑' j : ℕ, (w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))) / ((j + 1 : ℕ) : ℂ)) -
      (C0_const : ℂ)‖ ≤
      20 * η + (Real.exp 2 / (4 * (A : ℝ)) + 4 / (A : ℝ)) +
      88 * (A : ℝ) * ((A : ℝ) + 1) / ((N : ℝ) * η) + (4 + (A : ℝ) * L_g) / (2 * (N : ℝ)) :=
    singleSumN_riemann_bound hN20 hA3 hη_pos hη_le_quarter hN_eta ha_le h1ma2 hpow_approx
  -- Pieces 3 & 4: Remainder bounds
  have hP3 : ‖∑' j : ℕ, (w ((j + 1 : ℕ) : ℤ) - w 0) *
      ((1 : ℂ) / (((j + 1 : ℕ) : ℂ) + s) - 1 / ((j + 1 : ℕ) : ℂ))‖ ≤
      16 * (K : ℝ) / (δ * (N : ℝ)) + 8 / (δ * (K : ℝ)) := by
    have h := singleSumN_rem_bound hδ0 hδ_lt_half (by omega : 0 < N) hK1 hs_norm hk_ge ha_le1 h1ma2 (Or.inl rfl)
    dsimp only at h
    simpa only [one_mul, Int.cast_one] using h
  have hP4 : ‖∑' j : ℕ, (w (-((j + 1 : ℕ) : ℤ)) - w 0) *
      ((1 : ℂ) / (-((j + 1 : ℕ) : ℂ) + s) - 1 / (-((j + 1 : ℕ) : ℂ)))‖ ≤
      16 * (K : ℝ) / (δ * (N : ℝ)) + 8 / (δ * (K : ℝ)) := by
    have h := singleSumN_rem_bound hδ0 hδ_lt_half (by omega : 0 < N) hK1 hs_norm hk_ge ha_le1 h1ma2 (Or.inr rfl)
    dsimp only at h
    simpa only [neg_one_mul, Int.cast_neg, Int.cast_one] using h
  -- Combine via exact decomposition
  have hdecomp := singleSumN_decomp hs₀ hs₁ hδ0 hδ1 hs hk_ge ha_lt1
  dsimp only at hdecomp
  rw [dist_comm, dist_eq_norm, hdecomp]
  have hrearr :
      w 0 * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s))) +
      (∑' j : ℕ, (w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))) / ((j + 1 : ℕ) : ℂ)) +
      (∑' j : ℕ, (w ((j + 1 : ℕ) : ℤ) - w 0) *
        ((1 : ℂ) / (((j + 1 : ℕ) : ℂ) + s) - 1 / ((j + 1 : ℕ) : ℂ))) +
      (∑' j : ℕ, (w (-((j + 1 : ℕ) : ℤ)) - w 0) *
        ((1 : ℂ) / (-((j + 1 : ℕ) : ℂ) + s) - 1 / (-((j + 1 : ℕ) : ℂ)))) -
      ((Real.pi * Real.exp (-2) : ℂ) *
        (Complex.cos (Real.pi * s) / Complex.sin (Real.pi * s)) + (C0_const : ℂ)) =
      (w 0 * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s))) -
        (Real.pi * Real.exp (-2) : ℂ) *
          (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s))) +
      ((∑' j : ℕ, (w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))) / ((j + 1 : ℕ) : ℂ)) -
        (C0_const : ℂ)) +
      (∑' j : ℕ, (w ((j + 1 : ℕ) : ℤ) - w 0) *
        ((1 : ℂ) / (((j + 1 : ℕ) : ℂ) + s) - 1 / ((j + 1 : ℕ) : ℂ))) +
      (∑' j : ℕ, (w (-((j + 1 : ℕ) : ℤ)) - w 0) *
        ((1 : ℂ) / (-((j + 1 : ℕ) : ℂ) + s) - 1 / (-((j + 1 : ℕ) : ℂ)))) := by
    ring
  rw [hrearr]
  have htri4 : ∀ z1 z2 z3 z4 : ℂ, ‖z1 + z2 + z3 + z4‖ ≤ ‖z1‖ + ‖z2‖ + ‖z3‖ + ‖z4‖ := by
    intro z1 z2 z3 z4
    have h1 := norm_add_le (z1 + z2 + z3) z4
    have h2 := norm_add_le (z1 + z2) z3
    have h3 := norm_add_le z1 z2
    linarith
  have hsum_CN : 44 * M_cot / (N : ℝ) +
      (16 * (K : ℝ) / (δ * (N : ℝ)) + 16 * (K : ℝ) / (δ * (N : ℝ))) +
      88 * (A : ℝ) * ((A : ℝ) + 1) / ((N : ℝ) * η) +
      (4 + (A : ℝ) * L_g) / (2 * (N : ℝ)) = C_N / (N : ℝ) := by
    dsimp only [C_N]; ring
  have hsum_K : 8 / (δ * (K : ℝ)) + 8 / (δ * (K : ℝ)) = 16 / (δ * (K : ℝ)) := by ring
  have h4 := htri4
    (w 0 * ((Real.pi : ℂ) * (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s))) -
      (Real.pi * Real.exp (-2) : ℂ) *
        (Complex.cos ((Real.pi : ℂ) * s) / Complex.sin ((Real.pi : ℂ) * s)))
    ((∑' j : ℕ, (w ((j + 1 : ℕ) : ℤ) - w (-((j + 1 : ℕ) : ℤ))) / ((j + 1 : ℕ) : ℂ)) -
      (C0_const : ℂ))
    (∑' j : ℕ, (w ((j + 1 : ℕ) : ℤ) - w 0) *
      ((1 : ℂ) / (((j + 1 : ℕ) : ℂ) + s) - 1 / ((j + 1 : ℕ) : ℂ)))
    (∑' j : ℕ, (w (-((j + 1 : ℕ) : ℤ)) - w 0) *
      ((1 : ℂ) / (-((j + 1 : ℕ) : ℂ) + s) - 1 / (-((j + 1 : ℕ) : ℂ))))
  linarith

/-- `C^k` locally uniform convergence of `singleSumN N` on `ball (s₀ : ℂ) δ`. -/
theorem singleSumN_tendstoLocallyUniformlyOn_iteratedDeriv {s₀ δ : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₀ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < min s₀ (1 - s₀) / 2) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun N s => iteratedDeriv k (singleSumN N) s)
      (iteratedDeriv k (fun s => (Real.pi * Real.exp (-2) : ℂ) *
        (Complex.cos (Real.pi * s) / Complex.sin (Real.pi * s)) + (C0_const : ℂ)))
      Filter.atTop (Metric.ball (s₀ : ℂ) δ) := by
  obtain ⟨N₀, hdiff⟩ := singleSumN_differentiableOn hs₀ hs₁ hδ0 hδ1
  have hunif := (singleSumN_tendstoUniformlyOn hs₀ hs₁ hδ0 hδ1).mono ball_subset_closedBall
  exact tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball
    (Filter.eventually_atTop.mpr ⟨N₀, hdiff⟩) hunif.tendstoLocallyUniformlyOn k

/-! ### 6. Section 6a limiting drift `F_cot`: zero at `13/14` and negative derivative on `(0, 1)` -/

/-- Limiting radial drift of Section 6a:
`F_cot c s = 2π (-c + (π e^{-2} cot(π s) + C_0) / 4)`. -/
noncomputable def F_cot (c s : ℝ) : ℝ :=
  2 * Real.pi * (-c + (Real.pi * Real.exp (-2) * (Real.cos (Real.pi * s) / Real.sin (Real.pi * s)) + C0_const) / 4)

/-- Critical parameter `c_* = (π e^{-2} cot(13π/14) + C_0) / 4`. -/
noncomputable def c_star_cot : ℝ :=
  (Real.pi * Real.exp (-2) * (Real.cos (Real.pi * (13 / 14 : ℝ)) / Real.sin (Real.pi * (13 / 14 : ℝ))) + C0_const) / 4

theorem F_cot_zero_13_14 : F_cot c_star_cot (13 / 14 : ℝ) = 0 := by
  unfold F_cot c_star_cot; ring

theorem hasDerivAt_F_cot (c : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasDerivAt (F_cot c) (-Real.pi ^ 3 * Real.exp (-2) / (2 * Real.sin (Real.pi * s) ^ 2)) s := by
  unfold F_cot
  have hsin_pos : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs0) (by nlinarith [Real.pi_pos])
  have hsin_ne : Real.sin (Real.pi * s) ≠ 0 := ne_of_gt hsin_pos
  have h1 : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi s := by
    simpa using (hasDerivAt_id s).const_mul Real.pi
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x)) (-Real.sin (Real.pi * s) * Real.pi) s :=
    (Real.hasDerivAt_cos (Real.pi * s)).comp s h1
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x)) (Real.cos (Real.pi * s) * Real.pi) s :=
    (Real.hasDerivAt_sin (Real.pi * s)).comp s h1
  have hcot : HasDerivAt (fun x : ℝ => Real.cos (Real.pi * x) / Real.sin (Real.pi * x))
      ((-Real.sin (Real.pi * s) * Real.pi * Real.sin (Real.pi * s) -
        Real.cos (Real.pi * s) * (Real.cos (Real.pi * s) * Real.pi)) / Real.sin (Real.pi * s) ^ 2) s :=
    hcos.div hsin hsin_ne
  have h2 := (((hcot.const_mul (Real.pi * Real.exp (-2))).add_const C0_const).div_const 4).const_add (-c)
  have h3 := h2.const_mul (2 * Real.pi)
  convert h3 using 1
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * s)
  field_simp [hsin_ne]
  nlinarith [hsc]

theorem deriv_F_cot_neg (c : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (F_cot c) s < 0 := by
  rw [(hasDerivAt_F_cot c hs.1 hs.2).deriv]
  have hsin_pos : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1) (by nlinarith [Real.pi_pos, hs.2])
  have hnum : -Real.pi ^ 3 * Real.exp (-2) < 0 := by
    have : 0 < Real.pi ^ 3 * Real.exp (-2) := by positivity
    linarith
  exact div_neg_of_neg_of_pos hnum (by positivity)

end AttractingTori.Proofs.SeriesLimits6a

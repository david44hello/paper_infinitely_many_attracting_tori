-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.SeriesLimits

open scoped Real Topology BigOperators ContDiff
open Complex Filter Metric Set

/-!
# Sections 2b & 6a: Poisson kernel and limiting averaged-drift series

This file establishes:
1. The exact Poisson kernel Fourier expansion `P_a(t) = ∑'_{n : ℤ} a^{|n|} e^{i n t}` for `|a| < 1`.
2. Complex holomorphic `C^k` transfer: locally uniform convergence of holomorphic functions on
   an open set `U ⊆ ℂ` implies locally uniform convergence of all `k`-th derivatives (and of
   real `iteratedDeriv k` along real segments inside `U`).
3. The exact alternating partial-fraction limit `∑_{|k| ≤ M} (-1)^|k| / (k + s) → π / sin(π s)`.
4. Locally uniform (hence `C^k`) convergence on small complex discs around `s_* ∈ (0, 1)` of:
   - the Section 2b alternating weighted sum `altSumN N s → π e^{-2} / sin(π s)`, and
   - the Section 6a single-kernel weighted sum `singleSumN N s → π e^{-2} cot(π s) + C_0`.
5. Simple zeros and derivative signs of the limiting radial drifts `F_alt` (at `13/14` and `1/14`)
   and `F_cot` (at `13/14`).
-/

/-! ### 1. Poisson kernel Fourier series -/

/-- The Poisson kernel `P_a(t) = (1 - a²) / (1 - 2 a cos t + a²)`. -/
noncomputable def poissonKernel (a t : ℝ) : ℝ :=
  (1 - a ^ 2) / (1 - 2 * a * Real.cos t + a ^ 2)

lemma poissonKernel_denom_pos {a : ℝ} (ha : |a| < 1) (t : ℝ) :
    0 < 1 - 2 * a * Real.cos t + a ^ 2 := by
  have h1 : |a| ^ 2 < 1 := by nlinarith [abs_nonneg a]
  have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have h2 : 2 * a * Real.cos t ≤ 2 * |a| := by
    have := mul_le_mul_of_nonneg_left hcos (abs_nonneg a)
    have hab : a * Real.cos t ≤ |a * Real.cos t| := le_abs_self _
    rw [abs_mul] at hab
    linarith
  have hsq : (1 - |a|) ^ 2 > 0 := sq_pos_of_pos (by linarith)
  have ha2 : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  nlinarith

lemma summable_poisson_terms {a : ℝ} (ha : |a| < 1) (t : ℝ) :
    Summable (fun n : ℤ => (a : ℂ) ^ n.natAbs * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) := by
  apply Summable.of_norm
  have hnorm : (fun n : ℤ => ‖(a : ℂ) ^ n.natAbs * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))‖) =
      fun n : ℤ => |a| ^ n.natAbs := by
    ext n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))‖ = 1 := by
      have harg : Complex.I * (n : ℂ) * (t : ℂ) = (((n : ℝ) * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp, mul_one]
  rw [hnorm]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa using summable_geometric_of_lt_one (abs_nonneg a) ha
  · simpa using summable_geometric_of_lt_one (abs_nonneg a) ha

/-- Exact Fourier series of the Poisson kernel for `|a| < 1`. -/
theorem poissonKernel_eq_tsum {a : ℝ} (ha : |a| < 1) (t : ℝ) :
    (poissonKernel a t : ℂ) =
      ∑' n : ℤ, (a : ℂ) ^ n.natAbs * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) := by
  set z : ℂ := (a : ℂ) * Complex.exp (Complex.I * (t : ℂ))
  set w : ℂ := (a : ℂ) * Complex.exp (-(Complex.I * (t : ℂ)))
  have hz_norm : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
    rw [hexp, mul_one]; exact ha
  have hw_norm : ‖w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp : ‖Complex.exp (-(Complex.I * (t : ℂ)))‖ = 1 := by
      have : -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; exact Complex.norm_exp_ofReal_mul_I (-t)
    rw [hexp, mul_one]; exact ha
  have hsum := summable_poisson_terms ha t
  rw [tsum_int_eq_zero_add_tsum_pnat hsum]
  have hpos : (∑' n : ℕ, (a : ℂ) ^ (n + 1) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (t : ℂ))) =
      z / (1 - z) := by
    have hterm : ∀ n : ℕ, (a : ℂ) ^ (n + 1) * Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) =
        z * z ^ n := by
      intro n
      have hexp : Complex.exp (Complex.I * ((n + 1 : ℕ) : ℂ) * (t : ℂ)) =
          (Complex.exp (Complex.I * (t : ℂ))) ^ (n + 1) := by
        rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
      rw [hexp, ← mul_pow, pow_succ']
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hz_norm, div_eq_mul_inv]
  have hneg : (∑' n : ℕ, (a : ℂ) ^ (-(n + 1 : ℤ)).natAbs *
        Complex.exp (Complex.I * ((-(n + 1 : ℤ) : ℤ) : ℂ) * (t : ℂ))) =
      w / (1 - w) := by
    have hterm : ∀ n : ℕ, (a : ℂ) ^ (-(n + 1 : ℤ)).natAbs *
          Complex.exp (Complex.I * ((-(n + 1 : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
        w * w ^ n := by
      intro n
      have habs : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
      rw [habs]
      have hexp : Complex.exp (Complex.I * ((-(n + 1 : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
          (Complex.exp (-(Complex.I * (t : ℂ)))) ^ (n + 1) := by
        rw [← Complex.exp_natCast_mul]; congr 1; push_cast; ring
      rw [hexp, ← mul_pow, pow_succ']
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_norm_lt_one hw_norm, div_eq_mul_inv]
  have hpos' : (∑' n : ℕ+, (a : ℂ) ^ (n : ℤ).natAbs * Complex.exp (Complex.I * ((n : ℤ) : ℂ) * (t : ℂ))) =
      z / (1 - z) := by
    have := tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (a : ℂ) ^ n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
    simpa using this.trans hpos
  have hneg' : (∑' n : ℕ+, (a : ℂ) ^ (-(n : ℤ)).natAbs * Complex.exp (Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (t : ℂ))) =
      w / (1 - w) := by
    have := tsum_pnat_eq_tsum_succ (f := fun n : ℕ =>
      (a : ℂ) ^ (-(n : ℤ)).natAbs * Complex.exp (Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (t : ℂ)))
    simpa [Nat.cast_add, Nat.cast_one] using this.trans hneg
  simp only [Int.natAbs_zero, pow_zero, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul]
  rw [hpos', hneg']
  have h1z : 1 - z ≠ 0 := by
    intro h; have := sub_eq_zero.mp h; rw [← this, norm_one] at hz_norm; exact lt_irrefl _ hz_norm
  have h1w : 1 - w ≠ 0 := by
    intro h; have := sub_eq_zero.mp h; rw [← this, norm_one] at hw_norm; exact lt_irrefl _ hw_norm
  have hzw : z * w = (a : ℂ) ^ 2 := by
    dsimp only [z, w]
    calc (a : ℂ) * Complex.exp (Complex.I * t) * ((a : ℂ) * Complex.exp (-(Complex.I * t)))
        = (a : ℂ) ^ 2 * (Complex.exp (Complex.I * t) * Complex.exp (-(Complex.I * t))) := by ring
      _ = (a : ℂ) ^ 2 * Complex.exp (Complex.I * t + -(Complex.I * t)) := by rw [← Complex.exp_add]
      _ = (a : ℂ) ^ 2 := by simp
  have hzp : z + w = 2 * (a : ℂ) * (Real.cos t : ℂ) := by
    dsimp only [z, w]
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : (t : ℂ) * Complex.I = Complex.I * (t : ℂ) := mul_comm _ _
    have h2 : -(t : ℂ) * Complex.I = -(Complex.I * (t : ℂ)) := by ring
    rw [h1, h2]
    ring
  have hden : (1 - z) * (1 - w) = ((1 - 2 * a * Real.cos t + a ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc (1 - z) * (1 - w) = 1 - (z + w) + z * w := by ring
      _ = 1 - 2 * (a : ℂ) * (Real.cos t : ℂ) + (a : ℂ) ^ 2 := by rw [hzp, hzw]
      _ = 1 - 2 * (a : ℂ) * Complex.cos (t : ℂ) + (a : ℂ) ^ 2 := by rw [Complex.ofReal_cos]
  have hden_ne : (1 - z) * (1 - w) ≠ 0 := mul_ne_zero h1z h1w
  unfold poissonKernel
  rw [Complex.ofReal_div, ← hden]
  push_cast
  field_simp [h1z, h1w]
  rw [← hzw]
  ring

/-! ### 2. Complex holomorphic `C^k` transfer -/

lemma differentiableOn_iteratedDeriv_of_differentiableOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k f) U
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiableOn_iteratedDeriv_of_differentiableOn hU hf k).deriv hU

/-- Locally uniform convergence of holomorphic functions on an open set `U ⊆ ℂ` implies
locally uniform convergence of every `k`-th complex derivative `iteratedDeriv k`. -/
theorem tendstoLocallyUniformlyOn_iteratedDeriv {ι : Type*} {φ : Filter ι} [φ.NeBot]
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ᶠ n in φ, DifferentiableOn ℂ (F n) U)
    (hlim : TendstoLocallyUniformlyOn F f φ U) :
    ∀ k : ℕ, TendstoLocallyUniformlyOn (fun n z => iteratedDeriv k (F n) z) (iteratedDeriv k f) φ U
  | 0 => by simpa [iteratedDeriv_zero] using hlim
  | k + 1 => by
    have ih := tendstoLocallyUniformlyOn_iteratedDeriv hU hF hlim k
    have hFk : ∀ᶠ n in φ, DifferentiableOn ℂ (iteratedDeriv k (F n)) U :=
      hF.mono fun n hn => differentiableOn_iteratedDeriv_of_differentiableOn hU hn k
    have hres := ih.deriv hFk hU
    simpa only [Function.comp_def, iteratedDeriv_succ] using hres

/-- Real restriction of a complex holomorphic function has real `iteratedDeriv k` equal to
the complex `iteratedDeriv k`. -/
lemma iteratedDeriv_comp_ofReal {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    ∀ (k : ℕ) (x : ℝ), (x : ℂ) ∈ U →
      iteratedDeriv k (fun t : ℝ => f (t : ℂ)) x = iteratedDeriv k f (x : ℂ)
  | 0, x, _ => by simp [iteratedDeriv_zero]
  | k + 1, x, hx => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hnhds : {t : ℝ | (t : ℂ) ∈ U} ∈ 𝓝 x :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)
    have heq : (fun t : ℝ => iteratedDeriv k (fun u : ℝ => f (u : ℂ)) t) =ᶠ[𝓝 x]
        (fun t : ℝ => iteratedDeriv k f (t : ℂ)) :=
      Filter.eventually_of_mem hnhds fun t ht => iteratedDeriv_comp_ofReal hU hf k t ht
    rw [heq.deriv_eq]
    have hdk : DifferentiableAt ℂ (iteratedDeriv k f) (x : ℂ) :=
      (differentiableOn_iteratedDeriv_of_differentiableOn hU hf k).differentiableAt (hU.mem_nhds hx)
    exact (hdk.hasDerivAt.comp_ofReal).deriv

/-! ### 3. Symmetric cotangent and alternating cosecant partial-fraction limits -/

lemma mem_integerComplement_of_forall_ne {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) : s ∈ integerComplement := by
  intro ⟨n, hn⟩
  exact hs n hn.symm

/-- Symmetric partial sums `∑_{k=-M}^M 1/(k+s)` converge to `π cot(π s)`. -/
theorem tendsto_symm_partial_sum_cot {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (1 : ℂ) / ((k : ℂ) + s))
      atTop (nhds ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * s))) := by
  have hmem : s ∈ integerComplement := mem_integerComplement_of_forall_ne hs
  have hrep := cot_series_rep' hmem
  have hsum : Summable (fun n : ℕ => (1 : ℂ) / (s - (n + 1 : ℕ)) + 1 / (s + (n + 1 : ℕ))) := by
    have h1 := summable_cotTerm hmem
    refine h1.congr fun n => ?_
    simp [cotTerm, Nat.cast_add, Nat.cast_one]
  have htend : Tendsto (fun M : ℕ =>
      (1 : ℂ) / s + ∑ n ∈ Finset.range M, ((1 : ℂ) / (s - (n + 1 : ℕ)) + 1 / (s + (n + 1 : ℕ))))
      atTop (nhds ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * s))) := by
    have h0 := hsum.hasSum.tendsto_sum_nat.const_add ((1 : ℂ) / s)
    have hval : (1 : ℂ) / s + ∑' n : ℕ, ((1 : ℂ) / (s - (n + 1 : ℕ)) + 1 / (s + (n + 1 : ℕ))) =
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * s) := by
      have hrep' : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * s) - 1 / s =
          ∑' n : ℕ, ((1 : ℂ) / (s - (n + 1 : ℕ)) + 1 / (s + (n + 1 : ℕ))) := by
        simpa [Nat.cast_add, Nat.cast_one] using hrep
      linear_combination -hrep'
    rwa [hval] at h0
  refine htend.congr fun M => ?_
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have hIcc : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) M)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert, Finset.sum_insert]
    · push_cast; ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

/-- Symmetric alternating partial sums `∑_{k=-M}^M (-1)^|k| / (k+s)` converge to `π / sin(π s)`. -/
theorem tendsto_alternating_partial_sum {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s))
      atTop (nhds ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s))) := by
  have hs_half : ∀ n : ℤ, s / 2 ≠ n := by
    intro n h
    apply hs (2 * n)
    push_cast
    linear_combination 2 * h
  have hs_shift : ∀ n : ℤ, (s - 1) / 2 ≠ n := by
    intro n h
    apply hs (2 * n + 1)
    push_cast
    linear_combination 2 * h
  have h1 := (tendsto_symm_partial_sum_cot hs_half).const_mul ((1 / 2 : ℂ))
  have h2 := (tendsto_symm_partial_sum_cot hs_shift).const_mul ((1 / 2 : ℂ))
  -- Identify the algebraic limit (1/2) π cot(π s / 2) - (1/2) π cot(π (s - 1) / 2) = π / sin(π s)
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro h0
    rw [Complex.sin_eq_zero_iff] at h0
    rcases h0 with ⟨k, hk⟩
    apply hs k
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have heq : (Real.pi : ℂ) * s = (Real.pi : ℂ) * (k : ℂ) := by linear_combination hk
    exact mul_left_cancel₀ hpi heq
  have hsin_half_ne : Complex.sin ((Real.pi : ℂ) * (s / 2)) ≠ 0 := by
    intro h0
    apply hsin_ne
    have : (Real.pi : ℂ) * s = 2 * ((Real.pi : ℂ) * (s / 2)) := by ring
    rw [this, Complex.sin_two_mul, h0]; ring
  have hcos_half_ne : Complex.cos ((Real.pi : ℂ) * (s / 2)) ≠ 0 := by
    intro h0
    apply hsin_ne
    have : (Real.pi : ℂ) * s = 2 * ((Real.pi : ℂ) * (s / 2)) := by ring
    rw [this, Complex.sin_two_mul, h0]; ring
  have htrig : (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * (s / 2))) -
      (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((s - 1) / 2))) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
    set u : ℂ := (Real.pi : ℂ) * (s / 2)
    have hu_sin : Complex.sin u ≠ 0 := hsin_half_ne
    have hu_cos : Complex.cos u ≠ 0 := hcos_half_ne
    have hshift_eq : (Real.pi : ℂ) * ((s - 1) / 2) = u - (Real.pi : ℂ) / 2 := by dsimp only [u]; ring
    have h2u : (Real.pi : ℂ) * s = 2 * u := by dsimp only [u]; ring
    rw [hshift_eq, h2u,
      Complex.cot, Complex.cot, Complex.cos_sub_pi_div_two, Complex.sin_sub_pi_div_two,
      Complex.sin_two_mul]
    have hsc := Complex.sin_sq_add_cos_sq u
    have hcos2 : Complex.cos u ^ 2 = 1 - Complex.sin u ^ 2 := by linear_combination hsc
    field_simp [hu_sin, hu_cos]
    rw [hcos2]; ring
  -- Show the even-length partial sum equals the difference of even and odd sums plus a vanishing edge term
  have hdiff := h1.sub h2
  rw [htrig] at hdiff
  -- Relate general M to M / 2
  have h_even_sum : ∀ m : ℕ,
      ∑ k ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m : ℤ), ((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s) =
      (1 / 2 : ℂ) * (∑ j ∈ Finset.Icc (-(m : ℤ)) m, (1 : ℂ) / ((j : ℂ) + s / 2)) -
      (1 / 2 : ℂ) * (∑ j ∈ Finset.Icc (-(m : ℤ)) m, (1 : ℂ) / ((j : ℂ) + (s - 1) / 2)) +
      (1 / 2 : ℂ) * ((1 : ℂ) / ((-(m : ℤ) : ℂ) + (s - 1) / 2)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
        Int.natAbs_zero, pow_zero, Int.cast_zero, zero_add]
      have hs0 : s ≠ 0 := by simpa using hs 0
      field_simp [hs0]
      ring
    | succ m ih =>
      have hIcc2 : Finset.Icc (-(2 * (m + 1 : ℕ) : ℤ)) (2 * (m + 1 : ℕ) : ℤ) =
          insert (-(2 * (m + 1 : ℕ) : ℤ))
            (insert (-(2 * (m : ℤ) + 1))
              (insert (2 * (m : ℤ) + 1)
                (insert (2 * (m + 1 : ℕ) : ℤ) (Finset.Icc (-(2 * m : ℤ)) (2 * m : ℤ))))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIcc1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) m)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc2, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, ih,
        hIcc1, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert]
      · have hp1 : (-(2 * (m + 1 : ℕ) : ℤ)).natAbs = 2 * (m + 1) := by omega
        have hp2 : (-(2 * (m : ℤ) + 1)).natAbs = 2 * m + 1 := by omega
        have hp3 : (2 * (m : ℤ) + 1).natAbs = 2 * m + 1 := by omega
        have hp4 : (2 * (m + 1 : ℕ) : ℤ).natAbs = 2 * (m + 1) := by omega
        rw [hp1, hp2, hp3, hp4]
        have hneg1_even : (-1 : ℂ) ^ (2 * (m + 1)) = 1 := by
          rw [pow_mul]; norm_num
        have hneg1_odd : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
          rw [pow_succ, pow_mul]; norm_num
        rw [hneg1_even, hneg1_odd]
        push_cast
        have hd1 : (-((m : ℂ) + 1) + s / 2) ≠ 0 := by
          have := hs_half ((m + 1 : ℕ) : ℤ); push_cast at this; intro h; apply this; linear_combination h
        have hd2 : ((m : ℂ) + 1 + s / 2) ≠ 0 := by
          have := hs_half (-((m + 1 : ℕ) : ℤ)); push_cast at this; intro h; apply this; linear_combination h
        have hd3 : ((m : ℂ) + 1 + (s - 1) / 2) ≠ 0 := by
          have := hs_shift (-((m + 1 : ℕ) : ℤ)); push_cast at this; intro h; apply this; linear_combination h
        have hd4 : (-(m : ℂ) + (s - 1) / 2) ≠ 0 := by
          have := hs_shift ((m : ℕ) : ℤ); push_cast at this; intro h; apply this; linear_combination h
        have hd5 : (-((m : ℂ) + 1) + (s - 1) / 2) ≠ 0 := by
          have := hs_shift ((m + 1 : ℕ) : ℤ); push_cast at this; intro h; apply this; linear_combination h
        have h1e : (1 : ℂ) / (-(2 * ((m : ℂ) + 1)) + s) = (1 / 2) * (1 / (-((m : ℂ) + 1) + s / 2)) := by
          have : -(2 * ((m : ℂ) + 1)) + s = 2 * (-((m : ℂ) + 1) + s / 2) := by ring
          rw [this]; field_simp [hd1]
        have h2e : (1 : ℂ) / (2 * ((m : ℂ) + 1) + s) = (1 / 2) * (1 / ((m : ℂ) + 1 + s / 2)) := by
          have : 2 * ((m : ℂ) + 1) + s = 2 * ((m : ℂ) + 1 + s / 2) := by ring
          rw [this]; field_simp [hd2]
        have h3e : (-1 : ℂ) / (2 * (m : ℂ) + 1 + s) = -(1 / 2) * (1 / ((m : ℂ) + 1 + (s - 1) / 2)) := by
          have : 2 * (m : ℂ) + 1 + s = 2 * ((m : ℂ) + 1 + (s - 1) / 2) := by ring
          rw [this]; field_simp [hd3]
        have h4e : (-1 : ℂ) / (-(2 * (m : ℂ) + 1) + s) = -(1 / 2) * (1 / (-(m : ℂ) + (s - 1) / 2)) := by
          have : -(2 * (m : ℂ) + 1) + s = 2 * (-(m : ℂ) + (s - 1) / 2) := by ring
          rw [this]; field_simp [hd4]
        have h_eq : (1 : ℂ) / (-(2 * ((m : ℂ) + 1)) + s) +
            (-1 : ℂ) / (-(2 * (m : ℂ) + 1) + s) +
            ((-1 : ℂ) / (2 * (m : ℂ) + 1 + s) +
            ((1 : ℂ) / (2 * ((m : ℂ) + 1) + s) +
            ((1 / 2 : ℂ) * (∑ j ∈ Finset.Icc (-(m : ℤ)) m, (1 : ℂ) / ((j : ℂ) + s / 2)) -
             (1 / 2 : ℂ) * (∑ j ∈ Finset.Icc (-(m : ℤ)) m, (1 : ℂ) / ((j : ℂ) + (s - 1) / 2)) +
             (1 / 2 : ℂ) * ((1 : ℂ) / (-(m : ℂ) + (s - 1) / 2))))) =
            (1 / 2 : ℂ) * ((1 : ℂ) / (-((m : ℂ) + 1) + s / 2) +
              ((1 : ℂ) / ((m : ℂ) + 1 + s / 2) + ∑ j ∈ Finset.Icc (-(m : ℤ)) m, (1 : ℂ) / ((j : ℂ) + s / 2))) -
            (1 / 2 : ℂ) * ((1 : ℂ) / (-((m : ℂ) + 1) + (s - 1) / 2) +
              ((1 : ℂ) / ((m : ℂ) + 1 + (s - 1) / 2) + ∑ j ∈ Finset.Icc (-(m : ℤ)) m, (1 : ℂ) / ((j : ℂ) + (s - 1) / 2))) +
            (1 / 2 : ℂ) * ((1 : ℂ) / (-((m : ℂ) + 1) + (s - 1) / 2)) := by
          rw [h1e, h2e, h3e, h4e]; ring
        simpa [add_assoc] using h_eq
      all_goals (simp only [Finset.mem_insert, Finset.mem_Icc]; omega)
  -- Helper: 1 / (k + z) → 0 as |k| → ∞
  have h_inv_zero : ∀ z : ℂ, Tendsto (fun m : ℕ => (1 : ℂ) / ((m : ℂ) + z)) atTop (nhds 0) := by
    intro z
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (‖z‖ + ε⁻¹)
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_zero_right, norm_div, norm_one]
    have hm' : ‖z‖ + ε⁻¹ < (m : ℝ) := hN.trans_le (Nat.cast_le.mpr hm)
    have hlb : ε⁻¹ < ‖(m : ℂ) + z‖ := by
      have htri := norm_sub_norm_le ((m : ℂ) + z) z
      have hsub : ((m : ℂ) + z) - z = (m : ℂ) := by ring
      have hnorm_m : ‖(m : ℂ)‖ = (m : ℝ) := Complex.norm_natCast m
      rw [← hsub] at hnorm_m
      have htri2 := norm_sub_le ((m : ℂ) + z) z
      linarith
    have hpos : 0 < ‖(m : ℂ) + z‖ := lt_trans (inv_pos.mpr hε) hlb
    rw [div_lt_iff₀ hpos]
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ (ne_of_gt hε)).symm
      _ < ε * ‖(m : ℂ) + z‖ := mul_lt_mul_of_pos_left hlb hε
  have h_inv_neg_zero : ∀ z : ℂ, Tendsto (fun m : ℕ => (1 : ℂ) / (-(m : ℂ) + z)) atTop (nhds 0) := by
    intro z
    have h := (h_inv_zero (-z)).neg
    simp only [neg_zero] at h
    refine h.congr fun m => ?_
    have : -((1 : ℂ) / ((m : ℂ) + -z)) = (1 : ℂ) / (-(m : ℂ) + z) := by
      rw [← div_neg]; congr 1; ring
    exact this
  have heven_lim : Tendsto
      (fun m : ℕ => ∑ k ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m : ℤ), ((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s))
      atTop (nhds ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s))) := by
    have htail : Tendsto (fun m : ℕ => (1 / 2 : ℂ) * ((1 : ℂ) / ((-(m : ℤ) : ℂ) + (s - 1) / 2)))
        atTop (nhds 0) := by
      simpa using (h_inv_neg_zero ((s - 1) / 2)).const_mul (1 / 2 : ℂ)
    have hcomb := hdiff.add htail
    rw [add_zero] at hcomb
    exact hcomb.congr fun m => (h_even_sum m).symm
  -- Extend from 2m to all M (odd M = 2m+1 differs by two terms of size O(1/m))
  have hodd_lim : Tendsto
      (fun m : ℕ => ∑ k ∈ Finset.Icc (-(2 * m + 1 : ℤ)) (2 * m + 1 : ℤ), ((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s))
      atTop (nhds ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s))) := by
    have hstep : ∀ m : ℕ,
        ∑ k ∈ Finset.Icc (-(2 * m + 1 : ℤ)) (2 * m + 1 : ℤ), ((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s) =
        (∑ k ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m : ℤ), ((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s)) +
        (-((1 : ℂ) / ((2 * m + 1 : ℕ) + s)) - (1 : ℂ) / (-(2 * m + 1 : ℕ) + s)) := by
      intro m
      have hIcc : Finset.Icc (-(2 * m + 1 : ℤ)) (2 * m + 1 : ℤ) =
          insert (-(2 * m + 1 : ℤ)) (insert (2 * m + 1 : ℤ) (Finset.Icc (-(2 * m : ℤ)) (2 * m : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert, Finset.sum_insert]
      · have ha1 : (-(2 * m + 1 : ℤ)).natAbs = 2 * m + 1 := by omega
        have ha2 : (2 * m + 1 : ℤ).natAbs = 2 * m + 1 := by omega
        have hodd : (-1 : ℂ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [ha1, ha2, hodd]
        push_cast; ring
      · simp only [Finset.mem_Icc]; omega
      · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hcomp : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      exact fun b => ⟨b, fun a ha => by omega⟩
    have ht1 := ((h_inv_zero s).comp hcomp).neg
    have ht2 := (h_inv_neg_zero s).comp hcomp
    have htot := heven_lim.add (ht1.sub ht2)
    simp only [neg_zero, sub_zero, add_zero] at htot
    exact htot.congr fun m => (hstep m).symm
  rw [Metric.tendsto_atTop] at heven_lim hodd_lim ⊢
  intro ε hε
  obtain ⟨N1, hN1⟩ := heven_lim ε hε
  obtain ⟨N2, hN2⟩ := hodd_lim ε hε
  refine ⟨2 * max N1 N2 + 1, fun M hM => ?_⟩
  rcases Nat.even_or_odd M with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hm1 : N1 ≤ m := by omega
    simpa [two_mul] using hN1 m hm1
  · subst hm
    have hm2 : N2 ≤ m := by omega
    simpa using hN2 m hm2

/-! ### 4. Section 2b alternating weighted sum: locally uniform & `C^k` convergence -/

/-- The weighted alternating sum of Section 2b:
`altSumN N s = ∑'_{n : ℤ} (-1)^|n| * (1 - 1/(2N+s))^{2|n|} / (n + 2N + s)`. -/
noncomputable def altSumN (N : ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℤ, ((-1 : ℂ) ^ n.natAbs) * (1 - 1 / (2 * (N : ℂ) + s)) ^ (2 * n.natAbs) /
    ((n : ℂ) + 2 * (N : ℂ) + s)

/-- Uniform disc estimates for `a = 1 - 1/(2N+s)` on `closedBall (s₀ : ℂ) δ` with `0 < s₀ < 1`. -/
lemma alt_a_estimates {s₀ δ : ℝ} (hs₀ : 0 < s₀) (_hs₁ : s₀ < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < min s₀ (1 - s₀) / 2) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ s ∈ closedBall (s₀ : ℂ) δ,
      (∀ k : ℤ, ‖(k : ℂ) + s‖ ≥ δ) ∧
      ‖2 * (N : ℂ) + s‖ ≥ (N : ℝ) ∧
      ‖1 - 1 / (2 * (N : ℂ) + s)‖ ≤ 1 - 1 / (4 * (N : ℝ)) ∧
      ‖1 - (1 - 1 / (2 * (N : ℂ) + s)) ^ 2‖ ≤ 3 / (N : ℝ) ∧
      (1 - ‖1 - 1 / (2 * (N : ℂ) + s)‖ ^ 2) ≥ 1 / (4 * (N : ℝ)) := by
  have hδ_lt_s₀ : δ < s₀ / 2 := lt_of_lt_of_le hδ1 (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hδ_lt_1ms₀ : δ < (1 - s₀) / 2 := lt_of_lt_of_le hδ1 (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  refine ⟨10, by omega, fun N hN s hs => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN10 : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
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
      have : (k : ℝ) + s.re ≤ -δ := by linarith
      have : δ ≤ |((k : ℝ) + s.re)| := by
        rw [abs_of_nonpos (by linarith)]; linarith
      exact le_trans this hre
  -- (2) ‖2N + s‖ ≥ N and ≤ 3N
  set w : ℂ := 2 * (N : ℂ) + s
  have hw_re_lo : (3 / 2 : ℝ) * (N : ℝ) ≤ w.re := by
    simp only [w, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
    linarith
  have hw_re_hi : w.re ≤ (5 / 2 : ℝ) * (N : ℝ) := by
    simp only [w, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
    linarith
  have hw_im : |w.im| ≤ 1 := by
    have : w.im = s.im := by simp [w]
    rw [this]; linarith
  have hw_norm_lo : (N : ℝ) ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w
    linarith [le_abs_self w.re]
  have hw_norm_hi : ‖w‖ ≤ 3 * (N : ℝ) := by
    have htri := norm_add_le (2 * (N : ℂ)) s
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast] at htri
    linarith
  have hw_ne : w ≠ 0 := by intro h; rw [h, norm_zero] at hw_norm_lo; linarith
  -- (3) ‖1 - 1/w‖² = 1 - 2 Re(1/w) + 1/‖w‖² ≤ (1 - 1/(4N))²
  have hnorm_sq : ‖1 - 1 / w‖ ^ 2 = 1 - 2 * w.re / ‖w‖ ^ 2 + 1 / ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hinv_re : (1 / w).re = w.re / Complex.normSq w := by
      rw [one_div, Complex.inv_re]
    have hinv_im : (1 / w).im = -w.im / Complex.normSq w := by
      rw [one_div, Complex.inv_im]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub, hinv_re,
      hinv_im, Complex.sq_norm]
    have hns : Complex.normSq w = w.re * w.re + w.im * w.im := Complex.normSq_apply w
    have hns_ne : Complex.normSq w ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hw_ne)
    field_simp [hns_ne]
    nlinarith [hns]
  have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (by linarith)
  have hw_sq_hi : ‖w‖ ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by nlinarith
  have hw_sq_lo : (N : ℝ) ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith
  have hfrac : (2 * w.re - 1) / ‖w‖ ^ 2 ≥ 1 / (4 * (N : ℝ)) := by
    rw [ge_iff_le, div_le_div_iff₀ (by positivity) hw_sq_pos]
    nlinarith
  have ha_sq_le : ‖1 - 1 / w‖ ^ 2 ≤ 1 - 1 / (4 * (N : ℝ)) := by
    have : 1 - 2 * w.re / ‖w‖ ^ 2 + 1 / ‖w‖ ^ 2 = 1 - (2 * w.re - 1) / ‖w‖ ^ 2 := by ring
    linarith
  have ha_le : ‖1 - 1 / w‖ ≤ 1 - 1 / (4 * (N : ℝ)) := by
    -- Actually 1 - 2 w.re / ‖w‖² + 1 / ‖w‖² ≤ (1 - 1/(4N))² since 2 w.re - 1 ≥ 3N - 1 ≥ 2.9 N
    -- and ‖w‖² ≤ 9N², wait: 2.9 N / (9 N²) = 0.322 / N, while 1/(2N) = 0.5/N!
    -- Careful! Use ‖w‖² = w.re² + w.im² ≤ (2.5 N)² + 1 ≤ 6.3 N², and 2 w.re - 1 ≥ 3 N - 1 ≥ 2.9 N!
    -- No wait: w.re = 2N + s.re ∈ [2N, 2N + 1], so 2 w.re - 1 ≥ 4N - 1 ≥ 3.9 N,
    -- and ‖w‖² ≤ (2N + 1)² + 1 ≤ (2.1 N)² + 1 ≤ 4.5 N²!
    -- Then (2 w.re - 1) / ‖w‖² ≥ 3.9 / (4.5 N) > 0.86 / N > 1/(2N)!
    have hw_re_lo' : 2 * (N : ℝ) ≤ w.re := by
      simp only [w, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
        Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
      linarith
    have hw_re_hi' : w.re ≤ 2 * (N : ℝ) + 1 := by
      simp only [w, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
        Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
      linarith
    have hw_sq_tight : ‖w‖ ^ 2 ≤ 5 * (N : ℝ) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have him2 : w.im * w.im ≤ 1 := by nlinarith [abs_le.mp hw_im]
      nlinarith
    have hfrac2 : (2 * w.re - 1) / ‖w‖ ^ 2 ≥ 3 / (5 * (N : ℝ)) := by
      rw [ge_iff_le, div_le_div_iff₀ (by positivity) hw_sq_pos]
      nlinarith
    have ha_sq_tight : ‖1 - 1 / w‖ ^ 2 ≤ (1 - 1 / (4 * (N : ℝ))) ^ 2 := by
      have h1 : 1 - 2 * w.re / ‖w‖ ^ 2 + 1 / ‖w‖ ^ 2 = 1 - (2 * w.re - 1) / ‖w‖ ^ 2 := by ring
      have h2 : (1 - 1 / (4 * (N : ℝ))) ^ 2 = 1 - 1 / (2 * (N : ℝ)) + 1 / (16 * (N : ℝ) ^ 2) := by
        field_simp; ring
      have h3 : 1 / (2 * (N : ℝ)) ≤ 3 / (5 * (N : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have h4 : 0 ≤ 1 / (16 * (N : ℝ) ^ 2) := by positivity
      linarith
    have hnn : 0 ≤ 1 - 1 / (4 * (N : ℝ)) := by
      have : 1 / (4 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    nlinarith [norm_nonneg (1 - 1 / w)]
  have h1ma2 : ‖1 - (1 - 1 / w) ^ 2‖ ≤ 3 / (N : ℝ) := by
    have heq : 1 - (1 - 1 / w) ^ 2 = (2 - 1 / w) * (1 / w) := by ring
    rw [heq, norm_mul, one_div, norm_inv]
    have hinv : ‖w‖⁻¹ ≤ (N : ℝ)⁻¹ := inv_anti₀ hNpos hw_norm_lo
    have h2 : ‖(2 : ℂ) - w⁻¹‖ ≤ 3 := by
      calc ‖(2 : ℂ) - w⁻¹‖ ≤ ‖(2 : ℂ)‖ + ‖w⁻¹‖ := norm_sub_le _ _
        _ = 2 + ‖w‖⁻¹ := by simp
        _ ≤ 2 + (N : ℝ)⁻¹ := by linarith
        _ ≤ 3 := by
          have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          linarith
    calc ‖(2 : ℂ) - w⁻¹‖ * ‖w‖⁻¹ ≤ 3 * (N : ℝ)⁻¹ :=
          mul_le_mul h2 hinv (inv_nonneg.mpr (norm_nonneg w)) (by norm_num)
      _ = 3 / (N : ℝ) := by rw [div_eq_mul_inv]
  refine ⟨h1, hw_norm_lo, ha_le, h1ma2, ?_⟩
  linarith

/-- Summation by parts bound for `∑_{k=M+1}^L (-1)^k * (w k / (k + s))` (and negative tail). -/
private lemma norm_sum_alt_by_parts {L M : ℕ} (hML : M < L) (b : ℕ → ℂ) :
    ‖∑ k ∈ Finset.Ioc M L, ((-1 : ℂ) ^ k) * b k‖ ≤
      ‖b L‖ + ∑ k ∈ Finset.Ico (M + 1) L, ‖b k - b (k + 1)‖ := by
  -- Define partial sums of (-1)^k: A(m) = ∑_{k=M+1}^m (-1)^k, so ‖A(m)‖ ≤ 1
  let A : ℕ → ℂ := fun m => ∑ k ∈ Finset.Ioc M m, (-1 : ℂ) ^ k
  have hA_bound : ∀ m, ‖A m‖ ≤ 1 := by
    intro m
    dsimp only [A]
    induction m with
    | zero => simp
    | succ m ih =>
      by_cases hm : M ≤ m
      · have hsplit : Finset.Ioc M (m + 1) = insert (m + 1) (Finset.Ioc M m) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        -- Direct value: ∑_{k=M+1}^{m+1} (-1)^k is 0 if (m+1 - M) is even, else ±1
        have hval : ∑ k ∈ Finset.Ioc M (m + 1), (-1 : ℂ) ^ k =
            if Even (m + 1 - M) then 0 else (-1 : ℂ) ^ (M + 1) := by
          clear ih hsplit
          set d := m + 1 - M
          have hm1 : m + 1 = M + d := by omega
          rw [hm1]
          induction d with
          | zero => simp
          | succ d ihd =>
            have hI : Finset.Ioc M (M + (d + 1)) = insert (M + (d + 1)) (Finset.Ioc M (M + d)) := by
              ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), ihd]
            by_cases hd : Even d
            · have hd1 : ¬ Even (d + 1) := by rwa [Nat.even_add_one, not_not]
              simp only [hd, hd1, ↓reduceIte, add_zero]
              rcases hd with ⟨r, hr⟩
              have heq : M + (d + 1) = (M + 1) + 2 * r := by omega
              rw [heq, pow_add, pow_mul]; norm_num
            · have hd1 : Even (d + 1) := by rwa [Nat.even_add_one]
              simp only [hd, hd1, ↓reduceIte]
              rcases Nat.not_even_iff_odd.mp hd with ⟨r, hr⟩
              have heq : M + (d + 1) = (M + 1) + (2 * r + 1) := by omega
              rw [heq, pow_add, show (-1 : ℂ) ^ (2 * r + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
              ring
        rw [hval]
        split_ifs
        · simp
        · simp
      · have : Finset.Ioc M (m + 1) = ∅ := by
          ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and, not_le]; omega
        rw [this]; simp
  -- Abel summation identity by induction on L ≥ M + 1
  have h_abel : ∑ k ∈ Finset.Ioc M L, ((-1 : ℂ) ^ k) * b k =
      A L * b L + ∑ k ∈ Finset.Ico (M + 1) L, A k * (b k - b (k + 1)) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hML)
    induction d with
    | zero =>
      have hIoc : Finset.Ioc M (M + 1) = {M + 1} := by ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
      simp [A, hIoc]
    | succ d ih =>
      have hL1 : M < M + 1 + d := by omega
      have hIoc : Finset.Ioc M (M + 1 + (d + 1)) =
          insert (M + 1 + d + 1) (Finset.Ioc M (M + 1 + d)) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco : Finset.Ico (M + 1) (M + 1 + (d + 1)) =
          insert (M + 1 + d) (Finset.Ico (M + 1) (M + 1 + d)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hAstep : A (M + 1 + d + 1) = A (M + 1 + d) + (-1 : ℂ) ^ (M + 1 + d + 1) := by
        dsimp only [A]
        rw [show M + 1 + d + 1 = M + 1 + (d + 1) by omega, hIoc, Finset.sum_insert (by simp)]
        ring
      rw [hIoc, Finset.sum_insert (by simp), ih hL1, hIco, Finset.sum_insert (by simp)]
      have h1 : M + 1 + (d + 1) = M + 1 + d + 1 := by omega
      rw [h1, hAstep]
      ring
  rw [h_abel]
  calc ‖A L * b L + ∑ k ∈ Finset.Ico (M + 1) L, A k * (b k - b (k + 1))‖
      ≤ ‖A L * b L‖ + ‖∑ k ∈ Finset.Ico (M + 1) L, A k * (b k - b (k + 1))‖ := norm_add_le _ _
    _ ≤ ‖A L‖ * ‖b L‖ + ∑ k ∈ Finset.Ico (M + 1) L, ‖A k * (b k - b (k + 1))‖ := by
        gcongr
        · exact norm_mul_le _ _
        · exact norm_sum_le _ _
    _ ≤ 1 * ‖b L‖ + ∑ k ∈ Finset.Ico (M + 1) L, 1 * ‖b k - b (k + 1)‖ := by
        gcongr
        · exact hA_bound L
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hA_bound _) (norm_nonneg _)
    _ = ‖b L‖ + ∑ k ∈ Finset.Ico (M + 1) L, ‖b k - b (k + 1)‖ := by simp

/-- Holomorphicity of `altSumN N` on `ball (s₀ : ℂ) δ` for all sufficiently large `N`. -/
theorem altSumN_differentiableOn {s₀ δ : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₀ < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < min s₀ (1 - s₀) / 2) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, DifferentiableOn ℂ (altSumN N) (ball (s₀ : ℂ) δ) := by
  obtain ⟨N₀, hN₀1, hest⟩ := alt_a_estimates hs₀ hs₁ hδ0 hδ1
  refine ⟨N₀, fun N hN => ?_⟩
  set q : ℝ := (1 - 1 / (4 * (N : ℝ))) ^ 2
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_nn : 0 ≤ q := sq_nonneg _
  have hq_lt1 : q < 1 := by
    have h1 : 0 < 1 / (4 * (N : ℝ)) := by positivity
    have h2 : 1 / (4 * (N : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans hN₀1 hN
      linarith
    nlinarith
  have hu : Summable (fun n : ℤ => q ^ n.natAbs / δ) := by
    apply Summable.div_const
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one hq_nn hq_lt1,
           by simpa using summable_geometric_of_lt_one hq_nn hq_lt1⟩
  refine differentiableOn_tsum_of_summable_norm hu (fun n => ?_) isOpen_ball (fun n s hs => ?_)
  · -- Each term is differentiable on ball s₀ δ
    have h_ne1 : ∀ s ∈ ball (s₀ : ℂ) δ, 2 * (N : ℂ) + s ≠ 0 := by
      intro s hs h0
      have hge := (hest N hN s (ball_subset_closedBall hs)).2.1
      rw [h0, norm_zero] at hge; linarith
    have h_ne2 : ∀ s ∈ ball (s₀ : ℂ) δ, (n : ℂ) + 2 * (N : ℂ) + s ≠ 0 := by
      intro s hs h0
      have hge := (hest N hN s (ball_subset_closedBall hs)).1 (n + 2 * (N : ℤ))
      have heq : ((n + 2 * (N : ℤ) : ℤ) : ℂ) + s = (n : ℂ) + 2 * (N : ℂ) + s := by push_cast; ring
      rw [heq, h0, norm_zero] at hge; linarith
    refine DifferentiableOn.div ?_ ?_ h_ne2
    · refine DifferentiableOn.const_mul ?_ _
      refine DifferentiableOn.pow ?_ _
      refine DifferentiableOn.const_sub ?_ _
      refine DifferentiableOn.div (differentiableOn_const _) ?_ h_ne1
      exact (differentiableOn_const _).add differentiableOn_id
    · exact ((differentiableOn_const _).add (differentiableOn_const _)).add differentiableOn_id
  · -- Norm bound on ball s₀ δ
    have ⟨hk_ge, _, ha_le, _, _⟩ := hest N hN s (ball_subset_closedBall hs)
    rw [norm_div, norm_mul, norm_pow, norm_pow]
    have hneg1 : ‖(-1 : ℂ)‖ = 1 := by simp
    rw [hneg1, one_pow, one_mul]
    have hden : δ ≤ ‖(n : ℂ) + 2 * (N : ℂ) + s‖ := by
      have heq : ((n + 2 * (N : ℤ) : ℤ) : ℂ) + s = (n : ℂ) + 2 * (N : ℂ) + s := by push_cast; ring
      rw [← heq]; exact hk_ge (n + 2 * (N : ℤ))
    have hnum : ‖1 - 1 / (2 * (N : ℂ) + s)‖ ^ (2 * n.natAbs) ≤ q ^ n.natAbs := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) ha_le 2) n.natAbs
    exact div_le_div₀ (by positivity) hnum hδ0 hden

/-- Uniform convergence of `altSumN N s → π e^{-2} / sin(π s)` on `closedBall (s₀ : ℂ) δ`. -/
theorem altSumN_tendstoUniformlyOn {s₀ δ : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₀ < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < min s₀ (1 - s₀) / 2) :
    TendstoUniformlyOn altSumN
      (fun s => ((Real.pi * Real.exp (-2) : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s))
      atTop (closedBall (s₀ : ℂ) δ) := by
  obtain ⟨N₀, hN₀1, hest⟩ := alt_a_estimates hs₀ hs₁ hδ0 hδ1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- Step 1: Uniform tail bound O(1/M) for both altSumN N and the unweighted alternating sum
  -- Choose M large enough that 40 / (M - 2) < ε / 3
  obtain ⟨M, hM⟩ := exists_nat_gt (120 / ε + 10)
  have hM3 : 3 ≤ M := by
    have : (10 : ℝ) < (M : ℝ) := lt_of_le_of_lt (by linarith [div_pos (by norm_num : (0 : ℝ) < 120) hε]) hM
    exact_mod_cast (by linarith : (3 : ℝ) ≤ (M : ℝ))
  have hM_eps : (40 : ℝ) / ((M : ℝ) - 2) < ε / 3 := by
    have hpos : (0 : ℝ) < (M : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
      linarith
    rw [div_lt_iff₀ hpos]
    have h1 : 120 / ε < (M : ℝ) - 2 := by linarith
    have h2 : 120 < ((M : ℝ) - 2) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  -- Helper: bound for weighted alternating tail on [M+1, L] with weights satisfying ‖w k‖ ≤ 1 and ∑ ‖w k - w (k+1)‖ ≤ V
  have h_tail_bound : ∀ (w : ℕ → ℂ) (V : ℝ) (s : ℂ),
      s ∈ closedBall (s₀ : ℂ) δ →
      (∀ k, ‖w k‖ ≤ 1) →
      (∀ L > M, ∑ k ∈ Finset.Ico (M + 1) L, ‖w k - w (k + 1)‖ ≤ V) →
      (∀ L > M, ‖∑ k ∈ Finset.Ioc M L, ((-1 : ℂ) ^ k) * (w k / ((k : ℂ) + s))‖ ≤
        (V + 3) / ((M : ℝ) - 2)) ∧
      (∀ L > M, ‖∑ k ∈ Finset.Ioc M L, ((-1 : ℂ) ^ k) * (w k / (-(k : ℂ) + s))‖ ≤
        (V + 3) / ((M : ℝ) - 2)) := by
    intro w V s hs hw_le hV
    have hs_norm : ‖s‖ ≤ 2 := by
      have hs_dist : ‖s - (s₀ : ℂ)‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
      have h1 : ‖s‖ ≤ ‖s - (s₀ : ℂ)‖ + ‖(s₀ : ℂ)‖ := by
        simpa using norm_add_le (s - (s₀ : ℂ)) (s₀ : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hs₀.le] at h1
      have hδ_lt : δ < 1 := lt_of_lt_of_le hδ1 (by
        have := min_le_left s₀ (1 - s₀); linarith)
      linarith
    have hM2_pos : (0 : ℝ) < (M : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
      linarith
    have h_gen : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
        ∀ L > M, ‖∑ k ∈ Finset.Ioc M L, ((-1 : ℂ) ^ k) * (w k / ((sgn : ℂ) * (k : ℂ) + s))‖ ≤
          (V + 3) / ((M : ℝ) - 2) := by
      intro sgn hsgn L hML
      have hden_ge : ∀ k ≥ M + 1, ((k : ℝ) - 2) ≤ ‖(sgn : ℂ) * (k : ℂ) + s‖ := by
        intro k hk
        have htri := norm_sub_norm_le ((sgn : ℂ) * (k : ℂ) + s) s
        have hsub : ((sgn : ℂ) * (k : ℂ) + s) - s = (sgn : ℂ) * (k : ℂ) := by ring
        have hnorm_sk : ‖(sgn : ℂ) * (k : ℂ)‖ = (k : ℝ) := by
          rw [norm_mul, Complex.norm_real, Complex.norm_natCast]
          have hsgn_abs : ‖sgn‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
          rw [hsgn_abs, one_mul]
        have htri2 := norm_sub_le ((sgn : ℂ) * (k : ℂ) + s) s
        rw [hsub, hnorm_sk] at htri2
        linarith
      have hb := norm_sum_alt_by_parts hML (fun k => w k / ((sgn : ℂ) * (k : ℂ) + s))
      have hbL : ‖w L / ((sgn : ℂ) * (L : ℂ) + s)‖ ≤ 1 / ((M : ℝ) - 2) := by
        rw [norm_div]
        have hLge : (M : ℝ) - 2 ≤ ‖(sgn : ℂ) * (L : ℂ) + s‖ := by
          have := hden_ge L (by omega)
          have hML' : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt hML
          linarith
        exact div_le_div₀ zero_le_one (hw_le L) hM2_pos hLge
      have hsum_diff : ∑ k ∈ Finset.Ico (M + 1) L,
          ‖w k / ((sgn : ℂ) * (k : ℂ) + s) - w (k + 1) / ((sgn : ℂ) * ((k + 1 : ℕ) : ℂ) + s)‖ ≤
          (V + 2) / ((M : ℝ) - 2) := by
        have hterm : ∀ k ∈ Finset.Ico (M + 1) L,
            ‖w k / ((sgn : ℂ) * (k : ℂ) + s) - w (k + 1) / ((sgn : ℂ) * ((k + 1 : ℕ) : ℂ) + s)‖ ≤
            ‖w k - w (k + 1)‖ / ((M : ℝ) - 2) +
              (1 / ((k : ℝ) - 2) - 1 / (((k + 1 : ℕ) : ℝ) - 2)) := by
          intro k hk
          have hk1 : M + 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hk_ge : (k : ℝ) - 2 ≥ (M : ℝ) - 2 := by
            have : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : M ≤ k)
            linarith
          have hk_pos : (0 : ℝ) < (k : ℝ) - 2 := lt_of_lt_of_le hM2_pos hk_ge
          have hd1 := hden_ge k hk1
          have hd2 := hden_ge (k + 1) (by omega)
          have hd1_pos : 0 < ‖(sgn : ℂ) * (k : ℂ) + s‖ := lt_of_lt_of_le hk_pos hd1
          have hd2_pos : 0 < ‖(sgn : ℂ) * ((k + 1 : ℕ) : ℂ) + s‖ := by
            have : (k : ℝ) - 2 < ((k + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
            linarith
          have hd1_ne : (sgn : ℂ) * (k : ℂ) + s ≠ 0 := norm_pos_iff.mp hd1_pos
          have hd2_ne : (sgn : ℂ) * ((k + 1 : ℕ) : ℂ) + s ≠ 0 := norm_pos_iff.mp hd2_pos
          have hid : w k / ((sgn : ℂ) * (k : ℂ) + s) -
              w (k + 1) / ((sgn : ℂ) * ((k + 1 : ℕ) : ℂ) + s) =
              (w k - w (k + 1)) / ((sgn : ℂ) * (k : ℂ) + s) +
              w (k + 1) * (sgn : ℂ) /
                (((sgn : ℂ) * (k : ℂ) + s) * ((sgn : ℂ) * ((k + 1 : ℕ) : ℂ) + s)) := by
            field_simp [hd1_ne, hd2_ne]
            push_cast; ring
          rw [hid]
          calc ‖(w k - w (k + 1)) / ((sgn : ℂ) * (k : ℂ) + s) +
                  w (k + 1) * (sgn : ℂ) /
                    (((sgn : ℂ) * (k : ℂ) + s) * ((sgn : ℂ) * ((k + 1 : ℕ) : ℂ) + s))‖
              ≤ ‖(w k - w (k + 1)) / ((sgn : ℂ) * (k : ℂ) + s)‖ +
                ‖w (k + 1) * (sgn : ℂ) /
                  (((sgn : ℂ) * (k : ℂ) + s) * ((sgn : ℂ) * ((k + 1 : ℕ) : ℂ) + s))‖ :=
                norm_add_le _ _
            _ ≤ ‖w k - w (k + 1)‖ / ((M : ℝ) - 2) +
                1 / (((k : ℝ) - 2) * (((k + 1 : ℕ) : ℝ) - 2)) := by
                gcongr
                · rw [norm_div]
                  exact div_le_div₀ (norm_nonneg _) le_rfl hM2_pos (le_trans hk_ge hd1)
                · rw [norm_div, norm_mul, norm_mul, Complex.norm_real]
                  have hsgn1 : ‖sgn‖ = 1 := by rcases hsgn with rfl | rfl <;> simp
                  rw [hsgn1, mul_one]
                  have hprod : ((k : ℝ) - 2) * (((k + 1 : ℕ) : ℝ) - 2) ≤
                      ‖(sgn : ℂ) * (k : ℂ) + s‖ * ‖(sgn : ℂ) * ((k + 1 : ℕ) : ℂ) + s‖ :=
                    mul_le_mul hd1 hd2 (by push_cast; linarith) hd1_pos.le
                  exact div_le_div₀ zero_le_one (hw_le (k + 1))
                    (mul_pos hk_pos (by push_cast; linarith)) hprod
            _ = ‖w k - w (k + 1)‖ / ((M : ℝ) - 2) +
                (1 / ((k : ℝ) - 2) - 1 / (((k + 1 : ℕ) : ℝ) - 2)) := by
                congr 1
                have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
                field_simp [ne_of_gt hk_pos, ne_of_gt hk1_pos]
                push_cast; ring
        calc ∑ k ∈ Finset.Ico (M + 1) L,
              ‖w k / ((sgn : ℂ) * (k : ℂ) + s) - w (k + 1) / ((sgn : ℂ) * ((k + 1 : ℕ) : ℂ) + s)‖
            ≤ ∑ k ∈ Finset.Ico (M + 1) L,
                (‖w k - w (k + 1)‖ / ((M : ℝ) - 2) +
                  (1 / ((k : ℝ) - 2) - 1 / (((k + 1 : ℕ) : ℝ) - 2))) :=
              Finset.sum_le_sum hterm
          _ = (∑ k ∈ Finset.Ico (M + 1) L, ‖w k - w (k + 1)‖) / ((M : ℝ) - 2) +
              ∑ k ∈ Finset.Ico (M + 1) L, (1 / ((k : ℝ) - 2) - 1 / (((k + 1 : ℕ) : ℝ) - 2)) := by
              rw [Finset.sum_add_distrib, Finset.sum_div]
          _ ≤ V / ((M : ℝ) - 2) + 1 / (((M + 1 : ℕ) : ℝ) - 2) := by
              gcongr
              · exact hV L hML
              · -- Telescoping sum
                have htel : ∀ d : ℕ, ∑ k ∈ Finset.Ico (M + 1) (M + 1 + d),
                    (1 / ((k : ℝ) - 2) - 1 / (((k + 1 : ℕ) : ℝ) - 2)) =
                    1 / (((M + 1 : ℕ) : ℝ) - 2) - 1 / (((M + 1 + d : ℕ) : ℝ) - 2) := by
                  intro d
                  induction d with
                  | zero => simp
                  | succ d ih =>
                    have hIco : Finset.Ico (M + 1) (M + 1 + (d + 1)) =
                        insert (M + 1 + d) (Finset.Ico (M + 1) (M + 1 + d)) := by
                      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                    have hnotmem : M + 1 + d ∉ Finset.Ico (M + 1) (M + 1 + d) := by simp
                    rw [hIco, Finset.sum_insert hnotmem, ih]
                    push_cast; ring
                obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hML)
                have htelL : ∑ k ∈ Finset.Ico (M + 1) L,
                    (1 / ((k : ℝ) - 2) - 1 / (((k + 1 : ℕ) : ℝ) - 2)) =
                    1 / (((M + 1 : ℕ) : ℝ) - 2) - 1 / ((L : ℝ) - 2) := by
                  rw [hd_eq]; exact htel d
                rw [htelL]
                have hL_pos : 0 ≤ 1 / ((L : ℝ) - 2) := by
                  have : (M : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_of_lt hML
                  have : (0 : ℝ) < (L : ℝ) - 2 := by linarith
                  positivity
                linarith
          _ ≤ V / ((M : ℝ) - 2) + 2 / ((M : ℝ) - 2) := by
              have h1 : (M : ℝ) - 2 ≤ ((M + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
              have h2 : 1 / (((M + 1 : ℕ) : ℝ) - 2) ≤ 2 / ((M : ℝ) - 2) :=
                calc 1 / (((M + 1 : ℕ) : ℝ) - 2) ≤ 1 / ((M : ℝ) - 2) :=
                      div_le_div_of_nonneg_left zero_le_one hM2_pos h1
                  _ ≤ 2 / ((M : ℝ) - 2) := div_le_div_of_nonneg_right (by norm_num) hM2_pos.le
              linarith
          _ = (V + 2) / ((M : ℝ) - 2) := by ring
      have h3 : (V + 2) / ((M : ℝ) - 2) + 1 / ((M : ℝ) - 2) = (V + 3) / ((M : ℝ) - 2) := by ring
      linarith
    exact ⟨by simpa using h_gen 1 (Or.inl rfl), by simpa using h_gen (-1) (Or.inr rfl)⟩
  -- Step 2: Uniform convergence on the finite window |k| ≤ M: a_N(s)^{2|k-2N|} → e^{-2}
  have hfin_lim : ∃ N₁ ≥ max N₀ (M + 1), ∀ N ≥ N₁, ∀ s ∈ closedBall (s₀ : ℂ) δ,
      ∀ k ∈ Finset.Icc (-(M : ℤ)) M,
        ‖(1 - 1 / (2 * (N : ℂ) + s)) ^ (2 * (k - 2 * (N : ℤ)).natAbs) -
          (Real.exp (-2) : ℂ)‖ ≤ (ε / 3) * δ / (2 * (M : ℝ) + 1) := by
    set η_fin : ℝ := (ε / 3) * δ / (2 * (M : ℝ) + 1)
    have hη_pos : 0 < η_fin := by positivity
    -- For 2N > M, (k - 2N).natAbs = 2N - k, so exponent is 4N - 2k.
    -- Using Complex.exp_log: a^{4N-2k} = exp((4N-2k) * log(1 - 1/(2N+s))).
    -- Since log(1 + z) = z + O(|z|²) for |z| ≤ 1/2, (4N-2k) * log(1 - 1/(2N+s)) = -2 + O((M+1)/N).
    -- Pick δ_exp > 0 such that |w + 2| ≤ δ_exp ⇒ ‖exp w - exp(-2)‖ ≤ η_fin.
    have hcont : ContinuousAt Complex.exp ((-2 : ℝ) : ℂ) := Complex.continuous_exp.continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ_exp, hδ_exp_pos, hδ_exp⟩ := hcont η_fin hη_pos
    obtain ⟨N_big, hN_big⟩ := exists_nat_gt ((8 * (M : ℝ) + 40) / δ_exp + 20)
    refine ⟨max (max N₀ (M + 1)) N_big, le_max_left _ _, fun N hN s hs k hk => ?_⟩
    have hN_N₀ : N₀ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN)
    have hN_M : M + 1 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
    have hN_big' : N_big ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN20 : (20 : ℝ) < (N : ℝ) := by
      have : (20 : ℝ) < (N_big : ℝ) := lt_of_le_of_lt (by linarith [div_pos (by positivity : (0 : ℝ) < 8 * (M : ℝ) + 40) hδ_exp_pos]) hN_big
      exact lt_of_lt_of_le this (by exact_mod_cast hN_big')
    have ⟨_, hw_ge, _, _, _⟩ := hest N hN_N₀ s hs
    set z : ℂ := -(1 / (2 * (N : ℂ) + s))
    have hz_norm : ‖z‖ ≤ 1 / (N : ℝ) := by
      rw [norm_neg, one_div, norm_inv]
      exact (inv_anti₀ hNpos hw_ge).trans_eq (one_div (N : ℝ)).symm
    have hz_half : ‖z‖ ≤ 1 / 2 := le_trans hz_norm (by rw [div_le_div_iff₀ hNpos (by norm_num)]; linarith)
    have h1z_ne : (1 : ℂ) + z ≠ 0 := by
      intro h0
      have : ‖z‖ = 1 := by
        have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h0
        rw [hz1, norm_neg, norm_one]
      linarith
    have hpow_eq : (1 - 1 / (2 * (N : ℂ) + s)) ^ (2 * (k - 2 * (N : ℤ)).natAbs) =
        Complex.exp (((2 * (k - 2 * (N : ℤ)).natAbs : ℕ) : ℂ) * Complex.log (1 + z)) := by
      rw [show (1 : ℂ) - 1 / (2 * (N : ℂ) + s) = 1 + z by simp [z, sub_eq_add_neg]]
      rw [Complex.exp_natCast_mul, Complex.exp_log h1z_ne]
    rw [hpow_eq, Complex.ofReal_exp, ← dist_eq_norm]
    apply le_of_lt
    refine hδ_exp ?_
    rw [dist_eq_norm]
    have hk_le : |k| ≤ M := by
      have ⟨hkl, hkr⟩ := Finset.mem_Icc.mp hk
      exact abs_le.mpr ⟨hkl, hkr⟩
    have hcast_eq : ((2 * (k - 2 * (N : ℤ)).natAbs : ℕ) : ℂ) = 4 * (N : ℂ) - 2 * (k : ℂ) := by
      have hk_hi : k ≤ M := (Finset.mem_Icc.mp hk).2
      have hpos_int : 0 ≤ 2 * (N : ℤ) - k := by omega
      have h2_int : ((2 * (k - 2 * (N : ℤ)).natAbs : ℕ) : ℤ) = 4 * (N : ℤ) - 2 * k := by omega
      have h2_c : (((2 * (k - 2 * (N : ℤ)).natAbs : ℕ) : ℤ) : ℂ) = ((4 * (N : ℤ) - 2 * k : ℤ) : ℂ) :=
        congrArg (Int.cast : ℤ → ℂ) h2_int
      rw [Int.cast_natCast] at h2_c
      simpa [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h2_c
    rw [hcast_eq]
    have hlog_err : ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2 := by
      have h1 := Complex.norm_log_one_add_sub_self_le (lt_of_le_of_lt hz_half (by norm_num : (1/2 : ℝ) < 1))
      have hinv2 : (1 - ‖z‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        norm_num; linarith
      have hnn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
      have hstep : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ ‖z‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv2 hnn
      linarith
    have h_alg : (4 * (N : ℂ) - 2 * (k : ℂ)) * Complex.log (1 + z) - ((-2 : ℝ) : ℂ) =
        (4 * (N : ℂ) - 2 * (k : ℂ)) * (Complex.log (1 + z) - z) +
        (2 * (k : ℂ) + 2 * s) / (2 * (N : ℂ) + s) := by
      have hw_ne : 2 * (N : ℂ) + s ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hw_ge; linarith
      have hz_part : (4 * (N : ℂ) - 2 * (k : ℂ)) * z - ((-2 : ℝ) : ℂ) =
          (2 * (k : ℂ) + 2 * s) / (2 * (N : ℂ) + s) := by
        have hw_ne' : (N : ℂ) * 2 + s ≠ 0 := by rwa [mul_comm]
        simp only [z, Complex.ofReal_neg, Complex.ofReal_ofNat]
        field_simp [hw_ne, hw_ne']
        ring
      linear_combination hz_part
    rw [h_alg]
    have hs_norm : ‖s‖ ≤ 2 := by
      have hs_dist : ‖s - (s₀ : ℂ)‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
      have h1 : ‖s‖ ≤ ‖s - (s₀ : ℂ)‖ + ‖(s₀ : ℂ)‖ := by
        simpa using norm_add_le (s - (s₀ : ℂ)) (s₀ : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hs₀.le] at h1
      have hδ_lt : δ < 1 := lt_of_lt_of_le hδ1 (by have := min_le_left s₀ (1 - s₀); linarith)
      linarith
    have h4N2k : ‖4 * (N : ℂ) - 2 * (k : ℂ)‖ ≤ 6 * (N : ℝ) := by
      have h1 := norm_sub_le (4 * (N : ℂ)) (2 * (k : ℂ))
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_natCast, norm_mul, Complex.norm_ofNat,
        Complex.norm_intCast] at h1
      have hk_real : |(k : ℝ)| ≤ (N : ℝ) := by
        have : |k| ≤ (N : ℤ) := by omega
        exact_mod_cast this
      linarith
    have hterm1 : ‖(4 * (N : ℂ) - 2 * (k : ℂ)) * (Complex.log (1 + z) - z)‖ ≤ 6 / (N : ℝ) := by
      rw [norm_mul]
      calc ‖4 * (N : ℂ) - 2 * (k : ℂ)‖ * ‖Complex.log (1 + z) - z‖
          ≤ (6 * (N : ℝ)) * (1 / (N : ℝ)) ^ 2 := by
            gcongr
            exact hlog_err.trans (pow_le_pow_left₀ (norm_nonneg z) hz_norm 2)
        _ = 6 / (N : ℝ) := by field_simp
    have hterm2 : ‖(2 * (k : ℂ) + 2 * s) / (2 * (N : ℂ) + s)‖ ≤ (2 * (M : ℝ) + 4) / (N : ℝ) := by
      rw [norm_div]
      have hnum : ‖2 * (k : ℂ) + 2 * s‖ ≤ 2 * (M : ℝ) + 4 := by
        calc ‖2 * (k : ℂ) + 2 * s‖ ≤ ‖2 * (k : ℂ)‖ + ‖2 * s‖ := norm_add_le _ _
          _ = 2 * |(k : ℝ)| + 2 * ‖s‖ := by
              rw [norm_mul, Complex.norm_ofNat, Complex.norm_intCast, norm_mul, Complex.norm_ofNat]
          _ ≤ 2 * (M : ℝ) + 4 := by
              have : |(k : ℝ)| ≤ (M : ℝ) := by exact_mod_cast hk_le
              linarith
      exact div_le_div₀ (by positivity) hnum hNpos hw_ge
    calc ‖(4 * (N : ℂ) - 2 * (k : ℂ)) * (Complex.log (1 + z) - z) +
            (2 * (k : ℂ) + 2 * s) / (2 * (N : ℂ) + s)‖
        ≤ 6 / (N : ℝ) + (2 * (M : ℝ) + 4) / (N : ℝ) := le_trans (norm_add_le _ _) (add_le_add hterm1 hterm2)
      _ = (2 * (M : ℝ) + 10) / (N : ℝ) := by ring
      _ < δ_exp := by
          rw [div_lt_iff₀ hNpos]
          have h1 : (8 * (M : ℝ) + 40) / δ_exp < (N : ℝ) := by
            have : (8 * (M : ℝ) + 40) / δ_exp + 20 < (N_big : ℝ) := hN_big
            have : (N_big : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_big'
            linarith
          have h2 : 8 * (M : ℝ) + 40 < δ_exp * (N : ℝ) := by
            have := (div_lt_iff₀ hδ_exp_pos).mp h1
            linarith
          linarith
  obtain ⟨N₁, hN₁_ge, hfin⟩ := hfin_lim
  refine Filter.eventually_atTop.mpr ⟨N₁, fun N hN s hs => ?_⟩
  have hN_N₀ : N₀ ≤ N := le_trans (le_max_left _ _) (le_trans hN₁_ge hN)
  have ⟨hk_ge, _, ha_le, h1ma2, h1ma2_den⟩ := hest N hN_N₀ s hs
  set a : ℂ := 1 - 1 / (2 * (N : ℂ) + s)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Reindex altSumN N s by k = n + 2N (note (-1)^|k - 2N| = (-1)^|k|)
  have hreindex : altSumN N s =
      ∑' k : ℤ, ((-1 : ℂ) ^ k.natAbs) * a ^ (2 * (k - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s) := by
    unfold altSumN
    let e : ℤ ≃ ℤ := Equiv.addRight (2 * (N : ℤ))
    rw [← e.tsum_eq (fun k : ℤ => ((-1 : ℂ) ^ k.natAbs) * a ^ (2 * (k - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s))]
    congr 1; ext n
    simp only [e, Equiv.coe_addRight, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, a]
    have hsub : n + 2 * (N : ℤ) - 2 * (N : ℤ) = n := by ring
    rw [hsub]
    have hpar : (-1 : ℂ) ^ (n + 2 * (N : ℤ)).natAbs = (-1 : ℂ) ^ n.natAbs := by
      have h1 : (n + 2 * (N : ℤ)).natAbs % 2 = n.natAbs % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one n.natAbs with h0 | h1'
      · rw [(Nat.even_iff.mpr (by omega : (n + 2 * (N : ℤ)).natAbs % 2 = 0)).neg_one_pow,
            (Nat.even_iff.mpr h0).neg_one_pow]
      · rw [(Nat.odd_iff.mpr (by omega : (n + 2 * (N : ℤ)).natAbs % 2 = 1)).neg_one_pow,
            (Nat.odd_iff.mpr h1').neg_one_pow]
    rw [hpar]
  -- Summability of the reindexed series
  have hsum_k : Summable (fun k : ℤ =>
      ((-1 : ℂ) ^ k.natAbs) * a ^ (2 * (k - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s)) := by
    have ha_lt1 : ‖a‖ < 1 := lt_of_le_of_lt ha_le (by
      have : 0 < 1 / (4 * (N : ℝ)) := by positivity
      linarith)
    apply Summable.of_norm
    have hle : ∀ k : ℤ, ‖((-1 : ℂ) ^ k.natAbs) * a ^ (2 * (k - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s)‖ ≤
        (‖a‖ ^ 2) ^ (k - 2 * (N : ℤ)).natAbs / δ := by
      intro k
      rw [norm_div, norm_mul, norm_pow, norm_pow]
      simp only [norm_neg, norm_one, one_pow, one_mul]
      rw [pow_mul]
      exact div_le_div₀ (by positivity) le_rfl hδ0 (hk_ge k)
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) hle ?_
    let e : ℤ ≃ ℤ := Equiv.addRight (2 * (N : ℤ))
    rw [← e.summable_iff]
    change Summable (fun x : ℤ => (‖a‖ ^ 2) ^ (e x - 2 * (N : ℤ)).natAbs / δ)
    have hfun : (fun x : ℤ => (‖a‖ ^ 2) ^ (e x - 2 * (N : ℤ)).natAbs / δ) =
        fun x : ℤ => (‖a‖ ^ 2) ^ x.natAbs / δ := by
      ext x; simp [e]
    rw [hfun]
    apply Summable.div_const
    rw [summable_int_iff_summable_nat_and_neg]
    have hq_lt1 : ‖a‖ ^ 2 < 1 := by nlinarith [norm_nonneg a]
    exact ⟨by simpa using summable_geometric_of_lt_one (sq_nonneg _) hq_lt1,
           by simpa using summable_geometric_of_lt_one (sq_nonneg _) hq_lt1⟩
  -- Compare altSumN N s and e^{-2} π / sin(π s) via symmetric partial sums L → ∞
  have h_weighted_tend : Tendsto
      (fun L : ℕ => ∑ k ∈ Finset.Icc (-(L : ℤ)) L,
        ((-1 : ℂ) ^ k.natAbs) * a ^ (2 * (k - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s))
      atTop (nhds (altSumN N s)) := by
    rw [hreindex]
    have hsplit : ∀ L : ℕ,
        ∑ k ∈ Finset.Icc (-(L : ℤ)) L,
          ((-1 : ℂ) ^ k.natAbs) * a ^ (2 * (k - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s) =
        (((-1 : ℂ) ^ (0 : ℤ).natAbs) * a ^ (2 * ((0 : ℤ) - 2 * (N : ℤ)).natAbs) / ((0 : ℂ) + s)) +
        (∑ k ∈ Finset.range L,
          ((-1 : ℂ) ^ (k + 1)) * a ^ (2 * (((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs) / (((k + 1 : ℕ) : ℂ) + s)) +
        (∑ k ∈ Finset.range L,
          ((-1 : ℂ) ^ (k + 1)) * a ^ (2 * (-((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs) / (-((k + 1 : ℕ) : ℂ) + s)) := by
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
        have ha1 : (-((L + 1 : ℕ) : ℤ)).natAbs = L + 1 := by omega
        have ha2 : (((L + 1 : ℕ) : ℤ)).natAbs = L + 1 := by omega
        rw [ha1, ha2]; push_cast; ring
    have htsum_split := tsum_int_eq_zero_add_tsum_pnat hsum_k
    rw [htsum_split]
    have hpos_sum : Summable (fun k : ℕ =>
        ((-1 : ℂ) ^ (k + 1)) * a ^ (2 * (((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs) / (((k + 1 : ℕ) : ℂ) + s)) := by
      have hinj : Function.Injective (fun k : ℕ => ((k + 1 : ℕ) : ℤ)) :=
        fun x y h => Nat.succ.inj (Int.ofNat.inj h)
      refine (hsum_k.comp_injective hinj).congr fun k => ?_
      dsimp only [Function.comp_def]
      have ha1 : (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := Int.natAbs_natCast (k + 1)
      rw [ha1, Int.cast_natCast]
    have hneg_sum : Summable (fun k : ℕ =>
        ((-1 : ℂ) ^ (k + 1)) * a ^ (2 * (-((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs) / (-((k + 1 : ℕ) : ℂ) + s)) := by
      have hinj : Function.Injective (fun k : ℕ => -((k + 1 : ℕ) : ℤ)) :=
        fun x y h => Nat.succ.inj (Int.ofNat.inj (neg_inj.mp h))
      refine (hsum_k.comp_injective hinj).congr fun k => ?_
      dsimp only [Function.comp_def]
      have ha1 : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
      rw [ha1, Int.cast_neg, Int.cast_natCast]
    have h1 := (hpos_sum.hasSum.tendsto_sum_nat.const_add
      (((-1 : ℂ) ^ (0 : ℤ).natAbs) * a ^ (2 * ((0 : ℤ) - 2 * (N : ℤ)).natAbs) / ((0 : ℂ) + s))).add
      hneg_sum.hasSum.tendsto_sum_nat
    have hval1 : (∑' n : ℕ+, ((-1 : ℂ) ^ (n : ℤ).natAbs) * a ^ (2 * ((n : ℤ) - 2 * (N : ℤ)).natAbs) / (((n : ℤ) : ℂ) + s)) =
        ∑' k : ℕ, ((-1 : ℂ) ^ (k + 1)) * a ^ (2 * (((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs) / (((k + 1 : ℕ) : ℂ) + s) := by
      simpa using tsum_pnat_eq_tsum_succ (f := fun k : ℕ =>
        ((-1 : ℂ) ^ k) * a ^ (2 * ((k : ℤ) - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s))
    have hval2 : (∑' n : ℕ+, ((-1 : ℂ) ^ (-(n : ℤ)).natAbs) * a ^ (2 * (-(n : ℤ) - 2 * (N : ℤ)).natAbs) / ((-(n : ℤ) : ℂ) + s)) =
        ∑' k : ℕ, ((-1 : ℂ) ^ (k + 1)) * a ^ (2 * (-((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs) / (-((k + 1 : ℕ) : ℂ) + s) := by
      have := tsum_pnat_eq_tsum_succ (f := fun k : ℕ =>
        ((-1 : ℂ) ^ (-(k : ℤ)).natAbs) * a ^ (2 * (-(k : ℤ) - 2 * (N : ℤ)).natAbs) / (-(k : ℂ) + s))
      refine this.trans ?_
      congr 1
    simp only [Int.cast_zero, Int.cast_neg, Int.cast_natCast] at hval1 hval2 ⊢
    rw [hval1, hval2]
    exact h1.congr fun L => (hsplit L).symm
  have hs_ne : ∀ k : ℤ, s ≠ k := by
    intro k hk
    have hge := hk_ge (-k)
    have : ((-k : ℤ) : ℂ) + s = 0 := by rw [hk]; push_cast; ring
    rw [this, norm_zero] at hge; linarith
  have h_unw_tend : Tendsto
      (fun L : ℕ => ((Real.exp (-2) : ℝ) : ℂ) *
        ∑ k ∈ Finset.Icc (-(L : ℤ)) L, ((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s))
      atTop (nhds (((Real.pi * Real.exp (-2) : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s))) := by
    have h := (tendsto_alternating_partial_sum hs_ne).const_mul ((Real.exp (-2) : ℝ) : ℂ)
    have hlim_eq : ((Real.exp (-2) : ℝ) : ℂ) * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s)) =
        ((Real.pi * Real.exp (-2) : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := by
      push_cast; ring
    rwa [hlim_eq] at h
  -- For every L > M, bound ‖S_weighted(L) - e^{-2} S_unweighted(L)‖ ≤ ε/3 + 33/(M-2) + 6/(M-2) < ε
  have hbound_L : ∀ L > M,
      ‖(∑ k ∈ Finset.Icc (-(L : ℤ)) L,
          ((-1 : ℂ) ^ k.natAbs) * a ^ (2 * (k - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s)) -
        ((Real.exp (-2) : ℝ) : ℂ) *
          (∑ k ∈ Finset.Icc (-(L : ℤ)) L, ((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s))‖ ≤
        ε / 3 + 33 / ((M : ℝ) - 2) + 6 / ((M : ℝ) - 2) := by
    intro L hML
    have hsplit_sum : ∀ f : ℤ → ℂ,
        ∑ k ∈ Finset.Icc (-(L : ℤ)) L, f k =
        (∑ k ∈ Finset.Icc (-(M : ℤ)) M, f k) +
        (∑ k ∈ Finset.Ioc M L, f (k : ℤ)) +
        (∑ k ∈ Finset.Ioc M L, f (-(k : ℤ))) := by
      intro f
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hML)
      induction d with
      | zero =>
        have hIoc : Finset.Ioc M (M + 1) = {M + 1} := by ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
        have hIcc : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
            insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) M)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hIoc]
        simp; ring
      | succ d ih =>
        have hIoc : Finset.Ioc M (M + 1 + (d + 1)) =
            insert (M + 1 + d + 1) (Finset.Ioc M (M + 1 + d)) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hIcc : Finset.Icc (-((M + 1 + (d + 1) : ℕ) : ℤ)) ((M + 1 + (d + 1) : ℕ) : ℤ) =
            insert (-((M + 1 + d + 1 : ℕ) : ℤ))
              (insert ((M + 1 + d + 1 : ℕ) : ℤ)
                (Finset.Icc (-((M + 1 + d : ℕ) : ℤ)) ((M + 1 + d : ℕ) : ℤ))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (by omega),
          hIoc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        ring
    rw [hsplit_sum, hsplit_sum]
    -- Central part ≤ ε/3
    have hcent : ‖(∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          ((-1 : ℂ) ^ k.natAbs) * a ^ (2 * (k - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s)) -
        ((Real.exp (-2) : ℝ) : ℂ) *
          (∑ k ∈ Finset.Icc (-(M : ℤ)) M, ((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s))‖ ≤ ε / 3 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ Finset.Icc (-(M : ℤ)) M, _‖
          ≤ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
              ‖((-1 : ℂ) ^ k.natAbs) * a ^ (2 * (k - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s) -
                ((Real.exp (-2) : ℝ) : ℂ) * (((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc (-(M : ℤ)) M, (ε / 3) / (2 * (M : ℝ) + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hfac : ((-1 : ℂ) ^ k.natAbs) * a ^ (2 * (k - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s) -
                ((Real.exp (-2) : ℝ) : ℂ) * (((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s)) =
                ((-1 : ℂ) ^ k.natAbs) * (a ^ (2 * (k - 2 * (N : ℤ)).natAbs) - (Real.exp (-2) : ℂ)) /
                  ((k : ℂ) + s) := by ring
            rw [hfac, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
            have hnum := hfin N hN s hs k hk
            calc ‖a ^ (2 * (k - 2 * (N : ℤ)).natAbs) - (Real.exp (-2) : ℂ)‖ / ‖(k : ℂ) + s‖
                ≤ ((ε / 3) * δ / (2 * (M : ℝ) + 1)) / δ :=
                  div_le_div₀ (by positivity) hnum hδ0 (hk_ge k)
              _ = (ε / 3) / (2 * (M : ℝ) + 1) := by field_simp [ne_of_gt hδ0]
        _ = ((Finset.Icc (-(M : ℤ)) M).card : ℝ) * ((ε / 3) / (2 * (M : ℝ) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ε / 3 := by
            have hcard_nat : (Finset.Icc (-(M : ℤ)) M).card = 2 * M + 1 := by
              rw [Int.card_Icc]; omega
            rw [hcard_nat]; push_cast
            have hne : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
    have hha2 : 1 - ‖a‖ ^ 2 ≥ 3 / (8 * (N : ℝ)) := by
      have hN10' : (10 : ℝ) ≤ (N : ℝ) := by
        have : (10 : ℝ) < (M : ℝ) := lt_of_le_of_lt (by linarith [div_pos (by norm_num : (0 : ℝ) < 120) hε]) hM
        have hMN : M ≤ N := by
          have : M + 1 ≤ N₁ := le_trans (le_max_right _ _) hN₁_ge
          omega
        have : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMN
        linarith
      have h1 : ‖a‖ ^ 2 ≤ (1 - 1 / (4 * (N : ℝ))) ^ 2 := pow_le_pow_left₀ (norm_nonneg a) ha_le 2
      have h2 : (1 - 1 / (4 * (N : ℝ))) ^ 2 = 1 - 1 / (2 * (N : ℝ)) + 1 / (16 * (N : ℝ) ^ 2) := by
        field_simp; ring
      have h3 : 1 / (16 * (N : ℝ) ^ 2) ≤ 1 / (8 * (N : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h4 : 1 / (2 * (N : ℝ)) - 1 / (8 * (N : ℝ)) = 3 / (8 * (N : ℝ)) := by field_simp; ring
      linarith
    have hTV_pos16 : ∀ L' > M, ∑ k ∈ Finset.Ico (M + 1) L',
        ‖a ^ (2 * ((k : ℤ) - 2 * (N : ℤ)).natAbs) -
         a ^ (2 * (((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs)‖ ≤ 16 := by
      intro L' _
      have hstep : ∀ k : ℕ,
          ‖a ^ (2 * ((k : ℤ) - 2 * (N : ℤ)).natAbs) -
           a ^ (2 * (((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs)‖ ≤
          ‖1 - a ^ 2‖ * (‖a‖ ^ 2) ^ (min ((k : ℤ) - 2 * (N : ℤ)).natAbs (((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs) := by
        intro k
        set p := ((k : ℤ) - 2 * (N : ℤ)).natAbs
        set q := (((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs
        have hcases : q = p + 1 ∨ p = q + 1 := by omega
        rcases hcases with hqp | hpq
        · rw [hqp, min_eq_left (by omega : p ≤ p + 1)]
          have hfac : a ^ (2 * p) - a ^ (2 * (p + 1)) = (1 - a ^ 2) * (a ^ 2) ^ p := by
            rw [mul_add, pow_add, pow_mul]; ring
          rw [hfac, norm_mul, norm_pow, norm_pow]
        · rw [hpq, min_eq_right (by omega : q ≤ q + 1)]
          have hfac : a ^ (2 * (q + 1)) - a ^ (2 * q) = -(1 - a ^ 2) * (a ^ 2) ^ q := by
            rw [mul_add, pow_add, pow_mul]; ring
          rw [hfac, norm_mul, norm_neg, norm_pow, norm_pow]
      have hq_lt1 : ‖a‖ ^ 2 < 1 := by linarith [show 0 < 3 / (8 * (N : ℝ)) by positivity]
      have hsum_geom : ∀ S : Finset ℕ, ∀ f : ℕ → ℕ, Set.InjOn f S →
          ∑ k ∈ S, (‖a‖ ^ 2) ^ (f k) ≤ 1 / (1 - ‖a‖ ^ 2) := by
        intro S f hinj
        rw [(Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)).symm]
        rw [one_div]
        exact (Summable.sum_le_tsum (S.image f) (fun _ _ => by positivity)
          (summable_geometric_of_lt_one (sq_nonneg _) hq_lt1)).trans_eq
          (tsum_geometric_of_lt_one (sq_nonneg _) hq_lt1)
      set S1 := (Finset.Ico (M + 1) L').filter (fun k => k < 2 * N)
      set S2 := (Finset.Ico (M + 1) L').filter (fun k => ¬ k < 2 * N)
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico (M + 1) L') (fun k => k < 2 * N)]
      have hS1 : ∑ k ∈ S1, ‖a ^ (2 * ((k : ℤ) - 2 * (N : ℤ)).natAbs) -
          a ^ (2 * (((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs)‖ ≤ ‖1 - a ^ 2‖ / (1 - ‖a‖ ^ 2) := by
        calc ∑ k ∈ S1, _ ≤ ∑ k ∈ S1, ‖1 - a ^ 2‖ * (‖a‖ ^ 2) ^ (2 * N - k - 1) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hlt : k < 2 * N := (Finset.mem_filter.mp hk).2
              have heq : min ((k : ℤ) - 2 * (N : ℤ)).natAbs (((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs =
                  2 * N - k - 1 := by omega
              exact (hstep k).trans_eq (by rw [heq])
          _ = ‖1 - a ^ 2‖ * ∑ k ∈ S1, (‖a‖ ^ 2) ^ (2 * N - k - 1) := (Finset.mul_sum _ _ _).symm
          _ ≤ ‖1 - a ^ 2‖ * (1 / (1 - ‖a‖ ^ 2)) := by
              gcongr
              exact hsum_geom S1 (fun k => 2 * N - k - 1) fun x hx y hy hxy => by
                dsimp only at hxy
                have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2; omega
          _ = ‖1 - a ^ 2‖ / (1 - ‖a‖ ^ 2) := by ring
      have hS2 : ∑ k ∈ S2, ‖a ^ (2 * ((k : ℤ) - 2 * (N : ℤ)).natAbs) -
          a ^ (2 * (((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs)‖ ≤ ‖1 - a ^ 2‖ / (1 - ‖a‖ ^ 2) := by
        calc ∑ k ∈ S2, _ ≤ ∑ k ∈ S2, ‖1 - a ^ 2‖ * (‖a‖ ^ 2) ^ (k - 2 * N) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hge : 2 * N ≤ k := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
              have heq : min ((k : ℤ) - 2 * (N : ℤ)).natAbs (((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs =
                  k - 2 * N := by omega
              exact (hstep k).trans_eq (by rw [heq])
          _ = ‖1 - a ^ 2‖ * ∑ k ∈ S2, (‖a‖ ^ 2) ^ (k - 2 * N) := (Finset.mul_sum _ _ _).symm
          _ ≤ ‖1 - a ^ 2‖ * (1 / (1 - ‖a‖ ^ 2)) := by
              gcongr
              exact hsum_geom S2 (fun k => k - 2 * N) fun x hx y hy hxy => by
                dsimp only at hxy
                have hx' := Nat.le_of_not_lt (Finset.mem_filter.mp hx).2
                have hy' := Nat.le_of_not_lt (Finset.mem_filter.mp hy).2; omega
          _ = ‖1 - a ^ 2‖ / (1 - ‖a‖ ^ 2) := by ring
      have hrat : ‖1 - a ^ 2‖ / (1 - ‖a‖ ^ 2) ≤ 8 := by
        calc ‖1 - a ^ 2‖ / (1 - ‖a‖ ^ 2) ≤ (3 / (N : ℝ)) / (3 / (8 * (N : ℝ))) :=
              div_le_div₀ (by positivity) h1ma2 (by positivity) hha2
          _ = 8 := by field_simp
      linarith
    have hTV_neg8 : ∀ L' > M, ∑ k ∈ Finset.Ico (M + 1) L',
        ‖a ^ (2 * (-(k : ℤ) - 2 * (N : ℤ)).natAbs) -
         a ^ (2 * (-((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs)‖ ≤ 8 := by
      intro L' _
      have hq_lt1 : ‖a‖ ^ 2 < 1 := by linarith [show 0 < 3 / (8 * (N : ℝ)) by positivity]
      calc ∑ k ∈ Finset.Ico (M + 1) L', _
          ≤ ∑ k ∈ Finset.Ico (M + 1) L', ‖1 - a ^ 2‖ * (‖a‖ ^ 2) ^ (k + 2 * N) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hp : (-(k : ℤ) - 2 * (N : ℤ)).natAbs = k + 2 * N := by omega
            have hq : (-((k + 1 : ℕ) : ℤ) - 2 * (N : ℤ)).natAbs = k + 2 * N + 1 := by omega
            rw [hp, hq]
            have hfac : a ^ (2 * (k + 2 * N)) - a ^ (2 * (k + 2 * N + 1)) =
                (1 - a ^ 2) * (a ^ 2) ^ (k + 2 * N) := by
              rw [show 2 * (k + 2 * N + 1) = 2 * (k + 2 * N) + 2 by omega, pow_add, pow_mul]; ring
            rw [hfac, norm_mul, norm_pow, norm_pow]
        _ = ‖1 - a ^ 2‖ * ∑ k ∈ Finset.Ico (M + 1) L', (‖a‖ ^ 2) ^ (k + 2 * N) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ‖1 - a ^ 2‖ * (1 / (1 - ‖a‖ ^ 2)) := by
            gcongr
            have hsum_img : ∑ k ∈ Finset.Ico (M + 1) L', (‖a‖ ^ 2) ^ (k + 2 * N) =
                ∑ m ∈ (Finset.Ico (M + 1) L').image (fun k => k + 2 * N), (‖a‖ ^ 2) ^ m :=
              (Finset.sum_image (f := fun m => (‖a‖ ^ 2) ^ m) (fun x _ y _ hxy => by omega)).symm
            rw [hsum_img, one_div]
            exact (Summable.sum_le_tsum _ (fun _ _ => by positivity)
              (summable_geometric_of_lt_one (sq_nonneg _) hq_lt1)).trans_eq
              (tsum_geometric_of_lt_one (sq_nonneg _) hq_lt1)
        _ = ‖1 - a ^ 2‖ / (1 - ‖a‖ ^ 2) := by ring
        _ ≤ (3 / (N : ℝ)) / (3 / (8 * (N : ℝ))) :=
            div_le_div₀ (by positivity) h1ma2 (by positivity) hha2
        _ = 8 := by field_simp [ne_of_gt hNpos]
    have ha_le1 : ‖a‖ ≤ 1 := by
      have h0 : 0 ≤ 1 / (4 * (N : ℝ)) := by positivity
      linarith
    have hwp := (h_tail_bound (fun k => a ^ (2 * ((k : ℤ) - 2 * (N : ℤ)).natAbs)) 16 s hs
      (fun k => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg a) ha_le1) hTV_pos16).1 L hML
    have hwn := (h_tail_bound (fun k => a ^ (2 * (-(k : ℤ) - 2 * (N : ℤ)).natAbs)) 8 s hs
      (fun k => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg a) ha_le1) hTV_neg8).2 L hML
    have hup := (h_tail_bound (fun _ => (1 : ℂ)) 0 s hs (fun _ => by simp)
      (fun _ _ => by simp)).1 L hML
    have hun := (h_tail_bound (fun _ => (1 : ℂ)) 0 s hs (fun _ => by simp)
      (fun _ _ => by simp)).2 L hML
    have he2_le : ‖((Real.exp (-2) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by norm_num)
    -- Put the 5 pieces together with triangle inequality
    have hrearr : ∀ A B C A' B' C' : ℂ,
        (A + B + C) - ((Real.exp (-2) : ℝ) : ℂ) * (A' + B' + C') =
        (A - ((Real.exp (-2) : ℝ) : ℂ) * A') + (B + C) -
          ((Real.exp (-2) : ℝ) : ℂ) * (B' + C') := by intros; ring
    rw [hrearr]
    have hB : ‖∑ k ∈ Finset.Ioc M L,
        ((-1 : ℂ) ^ (k : ℤ).natAbs) * a ^ (2 * ((k : ℤ) - 2 * (N : ℤ)).natAbs) / (((k : ℤ) : ℂ) + s)‖ ≤
        (16 + 3) / ((M : ℝ) - 2) := by
      simpa [mul_div_assoc] using hwp
    have hC : ‖∑ k ∈ Finset.Ioc M L,
        ((-1 : ℂ) ^ (-(k : ℤ)).natAbs) * a ^ (2 * (-(k : ℤ) - 2 * (N : ℤ)).natAbs) / ((-(k : ℤ) : ℂ) + s)‖ ≤
        (8 + 3) / ((M : ℝ) - 2) := by
      simpa [mul_div_assoc] using hwn
    have hB' : ‖∑ k ∈ Finset.Ioc M L, ((-1 : ℂ) ^ (k : ℤ).natAbs) / (((k : ℤ) : ℂ) + s)‖ ≤
        (0 + 3) / ((M : ℝ) - 2) := by
      simpa [div_eq_mul_inv] using hup
    have hC' : ‖∑ k ∈ Finset.Ioc M L, ((-1 : ℂ) ^ (-(k : ℤ)).natAbs) / ((-(k : ℤ) : ℂ) + s)‖ ≤
        (0 + 3) / ((M : ℝ) - 2) := by
      simpa [div_eq_mul_inv] using hun
    have hM2_pos : (0 : ℝ) < (M : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
      linarith
    have htri1 := norm_sub_le
      ((∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          ((-1 : ℂ) ^ k.natAbs) * a ^ (2 * (k - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s)) -
        ((Real.exp (-2) : ℝ) : ℂ) *
          (∑ k ∈ Finset.Icc (-(M : ℤ)) M, ((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s)) +
        ((∑ k ∈ Finset.Ioc M L,
          ((-1 : ℂ) ^ (k : ℤ).natAbs) * a ^ (2 * ((k : ℤ) - 2 * (N : ℤ)).natAbs) / (((k : ℤ) : ℂ) + s)) +
         (∑ k ∈ Finset.Ioc M L,
          ((-1 : ℂ) ^ (-(k : ℤ)).natAbs) * a ^ (2 * (-(k : ℤ) - 2 * (N : ℤ)).natAbs) / ((-(k : ℤ) : ℂ) + s))))
      (((Real.exp (-2) : ℝ) : ℂ) *
        ((∑ k ∈ Finset.Ioc M L, ((-1 : ℂ) ^ (k : ℤ).natAbs) / (((k : ℤ) : ℂ) + s)) +
         (∑ k ∈ Finset.Ioc M L, ((-1 : ℂ) ^ (-(k : ℤ)).natAbs) / ((-(k : ℤ) : ℂ) + s))))
    have htri2 := norm_add_le
      ((∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          ((-1 : ℂ) ^ k.natAbs) * a ^ (2 * (k - 2 * (N : ℤ)).natAbs) / ((k : ℂ) + s)) -
        ((Real.exp (-2) : ℝ) : ℂ) *
          (∑ k ∈ Finset.Icc (-(M : ℤ)) M, ((-1 : ℂ) ^ k.natAbs) / ((k : ℂ) + s)))
      ((∑ k ∈ Finset.Ioc M L,
          ((-1 : ℂ) ^ (k : ℤ).natAbs) * a ^ (2 * ((k : ℤ) - 2 * (N : ℤ)).natAbs) / (((k : ℤ) : ℂ) + s)) +
         (∑ k ∈ Finset.Ioc M L,
          ((-1 : ℂ) ^ (-(k : ℤ)).natAbs) * a ^ (2 * (-(k : ℤ) - 2 * (N : ℤ)).natAbs) / ((-(k : ℤ) : ℂ) + s)))
    have hBC : ‖(∑ k ∈ Finset.Ioc M L,
          ((-1 : ℂ) ^ (k : ℤ).natAbs) * a ^ (2 * ((k : ℤ) - 2 * (N : ℤ)).natAbs) / (((k : ℤ) : ℂ) + s)) +
        (∑ k ∈ Finset.Ioc M L,
          ((-1 : ℂ) ^ (-(k : ℤ)).natAbs) * a ^ (2 * (-(k : ℤ) - 2 * (N : ℤ)).natAbs) / ((-(k : ℤ) : ℂ) + s))‖ ≤
        (16 + 3) / ((M : ℝ) - 2) + (8 + 3) / ((M : ℝ) - 2) :=
      le_trans (norm_add_le _ _) (add_le_add hB hC)
    have hBC' : ‖((Real.exp (-2) : ℝ) : ℂ) *
        ((∑ k ∈ Finset.Ioc M L, ((-1 : ℂ) ^ (k : ℤ).natAbs) / (((k : ℤ) : ℂ) + s)) +
         (∑ k ∈ Finset.Ioc M L, ((-1 : ℂ) ^ (-(k : ℤ)).natAbs) / ((-(k : ℤ) : ℂ) + s)))‖ ≤
        (0 + 3) / ((M : ℝ) - 2) + (0 + 3) / ((M : ℝ) - 2) := by
      rw [norm_mul]
      calc ‖((Real.exp (-2) : ℝ) : ℂ)‖ * _ ≤ 1 * ((0 + 3) / ((M : ℝ) - 2) + (0 + 3) / ((M : ℝ) - 2)) :=
            mul_le_mul he2_le (le_trans (norm_add_le _ _) (add_le_add hB' hC')) (norm_nonneg _) zero_le_one
        _ = (0 + 3) / ((M : ℝ) - 2) + (0 + 3) / ((M : ℝ) - 2) := one_mul _
    have h30 : (16 + 3) / ((M : ℝ) - 2) + (8 + 3) / ((M : ℝ) - 2) ≤ 33 / ((M : ℝ) - 2) := by
      have : (16 + 3) / ((M : ℝ) - 2) + (8 + 3) / ((M : ℝ) - 2) = 30 / ((M : ℝ) - 2) := by ring
      rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hM2_pos.le
    have h6 : (0 + 3) / ((M : ℝ) - 2) + (0 + 3) / ((M : ℝ) - 2) = 6 / ((M : ℝ) - 2) := by ring
    push_cast at hcent htri1 htri2 hBC hBC' ⊢
    linarith
  -- Pass to L → ∞
  have hlim_diff := (h_weighted_tend.sub h_unw_tend).norm
  have hdist_le : ‖altSumN N s - ((Real.pi * Real.exp (-2) : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s)‖ ≤
      ε / 3 + 33 / ((M : ℝ) - 2) + 6 / ((M : ℝ) - 2) :=
    le_of_tendsto hlim_diff (Filter.eventually_atTop.mpr ⟨M + 1, fun L hL => hbound_L L hL⟩)
  rw [dist_comm, dist_eq_norm]
  have hM2_pos : (0 : ℝ) < (M : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
    linarith
  have h39 : 33 / ((M : ℝ) - 2) + 6 / ((M : ℝ) - 2) < 40 / ((M : ℝ) - 2) := by
    have : 33 / ((M : ℝ) - 2) + 6 / ((M : ℝ) - 2) = 39 / ((M : ℝ) - 2) := by ring
    rw [this]; exact div_lt_div_of_pos_right (by norm_num) hM2_pos
  linarith

/-- `C^k` locally uniform convergence of `altSumN N` on `ball (s₀ : ℂ) δ`. -/
theorem altSumN_tendstoLocallyUniformlyOn_iteratedDeriv {s₀ δ : ℝ} (hs₀ : 0 < s₀) (hs₁ : s₀ < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < min s₀ (1 - s₀) / 2) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun N s => iteratedDeriv k (altSumN N) s)
      (iteratedDeriv k (fun s => ((Real.pi * Real.exp (-2) : ℝ) : ℂ) / Complex.sin ((Real.pi : ℂ) * s)))
      atTop (ball (s₀ : ℂ) δ) := by
  obtain ⟨N₀, hdiff⟩ := altSumN_differentiableOn hs₀ hs₁ hδ0 hδ1
  have hunif := (altSumN_tendstoUniformlyOn hs₀ hs₁ hδ0 hδ1).mono ball_subset_closedBall
  exact tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball
    (Filter.eventually_atTop.mpr ⟨N₀, hdiff⟩) hunif.tendstoLocallyUniformlyOn k

/-! ### 5. Section 2b limiting drift `F_alt`: zeros and derivative signs at `13/14` and `1/14` -/

/-- Limiting radial drift of Section 2b:
`F_alt c s = -2π (c + π e^{-2} / (4 sin(π s)))`. -/
noncomputable def F_alt (c s : ℝ) : ℝ :=
  -2 * Real.pi * (c + Real.pi * Real.exp (-2) / (4 * Real.sin (Real.pi * s)))

/-- Critical parameter `c_* = -π e^{-2} / (4 sin(13π/14))`. -/
noncomputable def c_star_alt : ℝ :=
  -(Real.pi * Real.exp (-2) / (4 * Real.sin (Real.pi * (13 / 14 : ℝ))))

lemma sin_pi_13_14_eq : Real.sin (Real.pi * (13 / 14 : ℝ)) = Real.sin (Real.pi * (1 / 14 : ℝ)) := by
  have : Real.pi * (13 / 14 : ℝ) = Real.pi - Real.pi * (1 / 14 : ℝ) := by ring
  rw [this, Real.sin_pi_sub]

lemma sin_pi_13_14_pos : 0 < Real.sin (Real.pi * (13 / 14 : ℝ)) := by
  apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos]

lemma sin_pi_1_14_pos : 0 < Real.sin (Real.pi * (1 / 14 : ℝ)) := by
  rw [← sin_pi_13_14_eq]; exact sin_pi_13_14_pos

lemma F_alt_zero_13_14 : F_alt c_star_alt (13 / 14 : ℝ) = 0 := by
  unfold F_alt c_star_alt; ring

lemma F_alt_zero_1_14 : F_alt c_star_alt (1 / 14 : ℝ) = 0 := by
  unfold F_alt c_star_alt; rw [sin_pi_13_14_eq]; ring

lemma hasDerivAt_F_alt (c s : ℝ) (hsin : Real.sin (Real.pi * s) ≠ 0) :
    HasDerivAt (F_alt c)
      (Real.pi ^ 3 * Real.exp (-2) * Real.cos (Real.pi * s) / (2 * Real.sin (Real.pi * s) ^ 2)) s := by
  unfold F_alt
  have h1 : HasDerivAt (fun x : ℝ => Real.pi * x) Real.pi s := by
    simpa using (hasDerivAt_id s).const_mul Real.pi
  have h2 : HasDerivAt (fun x : ℝ => Real.sin (Real.pi * x)) (Real.cos (Real.pi * s) * Real.pi) s :=
    (Real.hasDerivAt_sin (Real.pi * s)).comp s h1
  have h3 : HasDerivAt (fun x : ℝ => 4 * Real.sin (Real.pi * x))
      (4 * (Real.cos (Real.pi * s) * Real.pi)) s := h2.const_mul 4
  have h4 : HasDerivAt (fun x : ℝ => Real.pi * Real.exp (-2) / (4 * Real.sin (Real.pi * x)))
      (-(Real.pi * Real.exp (-2)) * (4 * (Real.cos (Real.pi * s) * Real.pi)) /
        (4 * Real.sin (Real.pi * s)) ^ 2) s := by
    have h4ne : 4 * Real.sin (Real.pi * s) ≠ 0 := mul_ne_zero (by norm_num) hsin
    convert (h3.inv h4ne).const_mul (Real.pi * Real.exp (-2)) using 1
    · ext x; simp [div_eq_mul_inv]
    · ring
  have h5 := (h4.const_add c).const_mul (-2 * Real.pi)
  convert h5 using 1
  field_simp [hsin]
  ring

theorem deriv_F_alt_13_14_neg : deriv (F_alt c_star_alt) (13 / 14 : ℝ) < 0 := by
  have hsin := ne_of_gt sin_pi_13_14_pos
  rw [(hasDerivAt_F_alt c_star_alt (13 / 14 : ℝ) hsin).deriv]
  have hcos : Real.cos (Real.pi * (13 / 14 : ℝ)) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> nlinarith [Real.pi_pos]
  have hnum : Real.pi ^ 3 * Real.exp (-2) * Real.cos (Real.pi * (13 / 14 : ℝ)) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hcos
  exact div_neg_of_neg_of_pos hnum (by positivity)

theorem deriv_F_alt_1_14_pos : 0 < deriv (F_alt c_star_alt) (1 / 14 : ℝ) := by
  have hsin := ne_of_gt sin_pi_1_14_pos
  rw [(hasDerivAt_F_alt c_star_alt (1 / 14 : ℝ) hsin).deriv]
  have hcos : 0 < Real.cos (Real.pi * (1 / 14 : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo; constructor <;> nlinarith [Real.pi_pos]
  exact div_pos (by positivity) (by positivity)

end AttractingTori.Proofs.SeriesLimits

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.CircleKAM
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.PSeries
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

namespace AttractingTori.Proofs.CircleKAM2

open scoped Real Topology BigOperators ContDiff ENNReal NNReal
open Set Metric Filter MeasureTheory AttractingTori AttractingTori.Proofs.CircleKAM

/-!
# Section 4 (continued): Fourier analysis, cohomological equations, Borel-Cantelli, and KAM linearization

1. 1D and 2D Fourier analysis & smooth cohomological equations (`exists_smooth_cohomological_1D`,
   `exists_smooth_cohomological_2D`).
2. Borel-Cantelli Diophantine measure estimates (`volume_badDiophantine_le`,
   `exists_good_param_ae`, `exists_good_param_ae_pair`).
3. Quantitative local circle linearization (`circle_linearization_C1`, `circle_linearization_Cinfty`).
-/

/-! ### 1. 1D Fourier analysis and smooth cohomological equations -/

/-- Complex-valued 1D Fourier coefficient on `[0, 1]`. -/
noncomputable def fourierCoeff1DC (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∫ u in (0 : ℝ)..1, f u * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))

/-- Real-valued 1D Fourier coefficient on `[0, 1]`. -/
noncomputable def fourierCoeff1D (f : ℝ → ℝ) (k : ℤ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (f u : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))

lemma fourierCoeff1D_eq_fourierCoeff1DC (f : ℝ → ℝ) (k : ℤ) :
    fourierCoeff1D f k = fourierCoeff1DC (fun u => (f u : ℂ)) k := rfl

lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ u, f (u + 1) = f u) :
    ∀ u, deriv f (u + 1) = deriv f u := by
  intro u
  have h1 : (fun t => f (t + 1)) = f := funext hf
  have h2 : deriv (fun t => f (t + 1)) u = deriv f (u + 1) := by
    simpa using (deriv_comp_add_const f (1 : ℝ) u)
  rw [← h2, h1]

lemma periodic_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ u, f (u + 1) = f u) :
    ∀ (r : ℕ) (u : ℝ), iteratedDeriv r f (u + 1) = iteratedDeriv r f u := by
  intro r
  induction r with
  | zero => intro u; simpa using hf u
  | succ r ih =>
    intro u
    rw [iteratedDeriv_succ]
    exact periodic_deriv ih u

lemma periodic_add_int {α : Type*} {f : ℝ → α} (hf : ∀ u, f (u + 1) = f u) (u : ℝ) (k : ℤ) :
    f (u + (k : ℝ)) = f u := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : u + ((n + 1 : ℤ) : ℝ) = (u + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [h1, hf, ih]
  | pred n ih =>
    have h1 : (u + ((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 = u + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    have h2 := hf (u + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    rw [h1] at h2
    exact h2.symm.trans ih

lemma norm_exp_two_pi_I_mul (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have h : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma norm_exp_neg_two_pi_I_mul (x : ℝ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * (x : ℂ))‖ = 1 := by
  have h : (-2 : ℂ) * Real.pi * Complex.I * (x : ℂ) = ((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma exp_two_pi_I_int (k : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  have h : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma exp_neg_two_pi_I_int (k : ℤ) :
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
  have h : (-2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma hasDerivAt_cexp_linear (c : ℂ) (u : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (u : ℂ))) u := by
  have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul c
  simpa [mul_comm] using h1.cexp

/-- One-step integration by parts for complex 1D Fourier coefficients. -/
lemma fourierCoeff1DC_ibp_one {f : ℝ → ℂ} (hf_per : ∀ u, f (u + 1) = f u)
    (hf_c1 : ContDiff ℝ 1 f) {k : ℤ} (hk : k ≠ 0) :
    fourierCoeff1DC f k =
      fourierCoeff1DC (deriv f) k / (2 * Real.pi * Complex.I * (k : ℂ)) := by
  set c : ℂ := -2 * Real.pi * Complex.I * (k : ℂ) with hc_def
  have hc_ne : c ≠ 0 := by
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp [c, hk', hpi, Complex.I_ne_zero]
  let v : ℝ → ℂ := fun u => Complex.exp (c * (u : ℂ)) / c
  have hv_deriv : ∀ u : ℝ, HasDerivAt v (Complex.exp (c * (u : ℂ))) u := by
    intro u
    have h := (hasDerivAt_cexp_linear c u).div_const c
    rwa [mul_div_cancel_left₀ _ hc_ne] at h
  have hf_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (deriv f u) u := fun u _ =>
    (hf_c1.differentiable one_ne_zero u).hasDerivAt
  have hf'_cont : Continuous (deriv f) := hf_c1.continuous_deriv le_rfl
  have hv'_cont : Continuous (fun u : ℝ => Complex.exp (c * (u : ℂ))) := by fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (v := v) (u' := deriv f) (v' := fun u : ℝ => Complex.exp (c * (u : ℂ)))
    (a := (0 : ℝ)) (b := (1 : ℝ))
    hf_deriv (fun u _ => hv_deriv u)
    (hf'_cont.intervalIntegrable 0 1) (hv'_cont.intervalIntegrable 0 1)
  -- Boundary term vanishes because f(1) = f(0) and exp(c) = 1
  have hfc1 : f 1 = f 0 := by simpa using hf_per 0
  have hexp1 : Complex.exp (c * (1 : ℂ)) = 1 := by
    simp only [c, mul_one]; exact exp_neg_two_pi_I_int k
  have hbdry : f 1 * v 1 - f 0 * v 0 = 0 := by
    simp only [v, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hexp1, hfc1,
      sub_self]
  rw [hbdry, zero_sub] at hibp
  have hlhs : fourierCoeff1DC f k = ∫ x in (0 : ℝ)..1, f x * Complex.exp (c * (x : ℂ)) := rfl
  rw [hlhs, hibp]
  have hpull : (∫ x in (0 : ℝ)..1, deriv f x * v x) =
      (∫ x in (0 : ℝ)..1, deriv f x * Complex.exp (c * (x : ℂ))) / c := by
    have hfun : (fun x : ℝ => deriv f x * v x) =
        fun x => (deriv f x * Complex.exp (c * (x : ℂ))) / c := by
      ext x; simp [v, mul_div_assoc]
    rw [hfun]
    exact intervalIntegral.integral_div c _
  rw [hpull]
  have hnegc : c = -(2 * Real.pi * Complex.I * (k : ℂ)) := by simp [c]
  rw [hnegc, div_neg, neg_neg]
  congr 1
  unfold fourierCoeff1DC
  congr 1; ext x; congr 2; ring

/-- `r`-step integration by parts for complex 1D Fourier coefficients. -/
lemma fourierCoeff1DC_ibp {f : ℝ → ℂ} (hf_per : ∀ u, f (u + 1) = f u)
    {r : ℕ} (hf_cr : ContDiff ℝ r f) {k : ℤ} (hk : k ≠ 0) :
    fourierCoeff1DC f k =
      fourierCoeff1DC (iteratedDeriv r f) k / (2 * Real.pi * Complex.I * (k : ℂ)) ^ r := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    have hf_c1 : ContDiff ℝ 1 f := hf_cr.of_le (by exact_mod_cast Nat.succ_pos r)
    have hf'_cr : ContDiff ℝ r (deriv f) := by
      have := (contDiff_succ_iff_deriv (n := (r : ℕ∞))).mp (by simpa using hf_cr)
      exact this.2.2
    rw [fourierCoeff1DC_ibp_one hf_per hf_c1 hk, ih (periodic_deriv hf_per) hf'_cr]
    rw [iteratedDeriv_succ', div_div, pow_succ]

lemma iteratedDeriv_ofReal_of_contDiff {m : ℕ} {f : ℝ → ℝ} (hm : ContDiff ℝ m f) :
    iteratedDeriv m (fun u : ℝ => (f u : ℂ)) = fun u : ℝ => ((iteratedDeriv m f u : ℝ) : ℂ) := by
  induction m generalizing f with
  | zero => ext u; simp
  | succ m ihm =>
    have hm1 : ContDiff ℝ 1 f := hm.of_le (by exact_mod_cast Nat.succ_pos m)
    have hm' : ContDiff ℝ m (deriv f) :=
      ((contDiff_succ_iff_deriv (n := (m : ℕ∞))).mp (by simpa using hm)).2.2
    have hderiv : deriv (fun u : ℝ => (f u : ℂ)) = fun u : ℝ => ((deriv f u : ℝ) : ℂ) := by
      ext u
      have hd := (hm1.differentiable one_ne_zero u).hasDerivAt
      change deriv (Complex.ofRealCLM ∘ f) u = ((deriv f u : ℝ) : ℂ)
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp u hd.hasFDerivAt).hasDerivAt.deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hderiv, ihm hm']

/-- Real-valued `r`-step integration by parts for `fourierCoeff1D`. -/
lemma fourierCoeff1D_ibp {f : ℝ → ℝ} (hf_per : ∀ u, f (u + 1) = f u)
    {r : ℕ} (hf_cr : ContDiff ℝ r f) {k : ℤ} (hk : k ≠ 0) :
    fourierCoeff1D f k =
      fourierCoeff1D (iteratedDeriv r f) k / (2 * Real.pi * Complex.I * (k : ℂ)) ^ r := by
  have hofReal : ContDiff ℝ r (fun u : ℝ => (f u : ℂ)) := Complex.ofRealCLM.contDiff.comp hf_cr
  have hperC : ∀ u, ((f (u + 1) : ℂ)) = (f u : ℂ) := fun u => congrArg (fun x : ℝ => (x : ℂ)) (hf_per u)
  rw [fourierCoeff1D_eq_fourierCoeff1DC, fourierCoeff1DC_ibp hperC hofReal hk,
    iteratedDeriv_ofReal_of_contDiff hf_cr]
  rfl

lemma norm_fourierCoeff1DC_le {f : ℝ → ℂ} (hf_cont : Continuous f) {B : ℝ}
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, ‖f u‖ ≤ B) (k : ℤ) :
    ‖fourierCoeff1DC f k‖ ≤ B := by
  unfold fourierCoeff1DC
  calc ‖∫ u in (0 : ℝ)..1, f u * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))‖
      ≤ ∫ u in (0 : ℝ)..1, ‖f u * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ = ∫ u in (0 : ℝ)..1, ‖f u‖ := by
        congr 1; ext u
        rw [norm_mul, show (-2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) =
          -2 * Real.pi * Complex.I * (((k : ℝ) * u : ℝ) : ℂ) by push_cast; ring,
          norm_exp_neg_two_pi_I_mul, mul_one]
    _ ≤ ∫ _ in (0 : ℝ)..1, B := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hf_cont.norm.intervalIntegrable 0 1) intervalIntegrable_const hB
    _ = B := by simp

lemma norm_fourierCoeff1D_le {f : ℝ → ℝ} (hf_cont : Continuous f) {B : ℝ}
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ B) (k : ℤ) :
    ‖fourierCoeff1D f k‖ ≤ B :=
  norm_fourierCoeff1DC_le (Complex.continuous_ofReal.comp hf_cont)
    (fun u hu => by simpa [Complex.norm_real] using hB u hu) k

lemma norm_two_pi_I_mul_int (k : ℤ) :
    ‖(2 : ℂ) * Real.pi * Complex.I * (k : ℂ)‖ = 2 * Real.pi * |(k : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]

/-- Integration-by-parts decay of 1D Fourier coefficients with any uniform bound `B` on `f^(r)`. -/
theorem norm_fourierCoeff1D_le_of_iteratedDeriv_bound {f : ℝ → ℝ}
    (hf_per : ∀ u, f (u + 1) = f u) {r : ℕ} (hf_cr : ContDiff ℝ r f)
    {B : ℝ} (hB : ∀ u ∈ Icc (0 : ℝ) 1, |iteratedDeriv r f u| ≤ B)
    {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeff1D f k‖ ≤ B / (2 * Real.pi * |(k : ℝ)|) ^ r := by
  rw [fourierCoeff1D_ibp hf_per hf_cr hk, norm_div, norm_pow, norm_two_pi_I_mul_int]
  have hcont : Continuous (iteratedDeriv r f) := hf_cr.continuous_iteratedDeriv r le_rfl
  exact div_le_div_of_nonneg_right (norm_fourierCoeff1D_le hcont hB k) (by positivity)

/-- Integration-by-parts decay of 1D Fourier coefficients in terms of `sup_{[0,1]} |iteratedDeriv r f|`. -/
theorem norm_fourierCoeff1D_le_sSup {f : ℝ → ℝ}
    (hf_per : ∀ u, f (u + 1) = f u) {r : ℕ} (hf_cr : ContDiff ℝ r f)
    {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeff1D f k‖ ≤
      sSup ((fun u => |iteratedDeriv r f u|) '' Icc (0 : ℝ) 1) /
        (2 * Real.pi * |(k : ℝ)|) ^ r := by
  have hcont : Continuous (fun u => |iteratedDeriv r f u|) :=
    (hf_cr.continuous_iteratedDeriv r le_rfl).abs
  have hbdd : BddAbove ((fun u => |iteratedDeriv r f u|) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image hcont).bddAbove
  exact norm_fourierCoeff1D_le_of_iteratedDeriv_bound hf_per hf_cr
    (fun u hu => le_csSup hbdd ⟨u, hu, rfl⟩) hk

/-- 1D Fourier inversion for complex-valued 1-periodic continuous functions with summable coefficients. -/
theorem hasSum_fourier1DC {f : ℝ → ℂ} (hf_per : ∀ u, f (u + 1) = f u)
    (hf_cont : Continuous f) (hsum : Summable (fourierCoeff1DC f)) (u : ℝ) :
    HasSum (fun k : ℤ => fourierCoeff1DC f k *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) (f u) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hper : Function.Periodic f 1 := hf_per
  let g : AddCircle (1 : ℝ) → ℂ := hper.lift
  have hg_cont : Continuous g := by
    refine continuous_quot_lift _ ?_
    simpa using hf_cont
  let G : C(AddCircle (1 : ℝ), ℂ) := ⟨g, hg_cont⟩
  have hcoeff : ∀ k : ℤ, AddCircle.fourierCoeff G k = fourierCoeff1DC f k := by
    intro k
    rw [AddCircle.fourierCoeff_eq_intervalIntegral (T := (1 : ℝ)) G k 0]
    simp only [one_div, inv_one, one_smul, zero_add]
    unfold fourierCoeff1DC
    congr 1; ext x
    rw [AddCircle.fourier_coe_apply, smul_eq_mul, mul_comm]
    have hGx : G (x : AddCircle (1 : ℝ)) = f x := hper.lift_coe x
    rw [hGx]
    congr 2
    push_cast
    ring
  have hsumG : Summable (AddCircle.fourierCoeff G) := by
    have heq : AddCircle.fourierCoeff G = fourierCoeff1DC f := funext hcoeff
    rwa [heq]
  have hinv := AddCircle.hasSum_fourier_series_apply_of_summable hsumG (u : AddCircle (1 : ℝ))
  have hGu : G (u : AddCircle (1 : ℝ)) = f u := hper.lift_coe u
  rw [hGu] at hinv
  refine hinv.congr_fun ?_
  intro k
  rw [hcoeff, smul_eq_mul, AddCircle.fourier_coe_apply]
  congr 2
  push_cast
  ring

/-- 1D Fourier inversion for real-valued 1-periodic continuous functions with summable coefficients. -/
theorem hasSum_fourier1D {f : ℝ → ℝ} (hf_per : ∀ u, f (u + 1) = f u)
    (hf_cont : Continuous f) (hsum : Summable (fourierCoeff1D f)) (u : ℝ) :
    HasSum (fun k : ℤ => fourierCoeff1D f k *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) (f u : ℂ) :=
  hasSum_fourier1DC (f := fun t : ℝ => (f t : ℂ))
    (fun t => congrArg (fun x : ℝ => (x : ℂ)) (hf_per t))
    (Complex.ofRealCLM.continuous.comp hf_cont) hsum u

lemma summable_inv_int_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else |(k : ℝ)| ^ (-p)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-p)) := by
    have := Real.summable_nat_rpow_inv.mpr hp
    refine this.congr fun n => ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n)]
  constructor
  · refine hnat.congr_cofinite ?_
    change ∀ᶠ n : ℕ in cofinite, _
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℕ)).subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
    by_contra hne
    exact hn (by simp [hne])
  · refine hnat.congr_cofinite ?_
    change ∀ᶠ n : ℕ in cofinite, _
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℕ)).subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hn ⊢
    by_contra hne
    exact hn (by simp [hne])

lemma summable_inv_int_pow {r : ℕ} (hr : 2 ≤ r) :
    Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else ((|(k : ℝ)|) ^ r)⁻¹) := by
  have hp : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r by omega)
  refine (summable_inv_int_rpow hp).congr fun k => ?_
  split_ifs with hk
  · rfl
  · rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast]

lemma summable_fourierCoeff1D_of_contDiff {f : ℝ → ℝ} (hf_per : ∀ u, f (u + 1) = f u)
    (hf_c2 : ContDiff ℝ 2 f) : Summable (fourierCoeff1D f) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := iteratedDeriv 2 f) (hf_c2.continuous_iteratedDeriv 2 le_rfl).continuousOn
  have hB' : ∀ u ∈ Icc (0 : ℝ) 1, |iteratedDeriv 2 f u| ≤ max B 0 := fun u hu =>
    le_trans (by simpa [Real.norm_eq_abs] using hB u hu) (le_max_left _ _)
  have hdom : Summable (fun k : ℤ =>
      if k = 0 then ‖fourierCoeff1D f 0‖
      else max B 0 / (2 * Real.pi) ^ 2 * ((|(k : ℝ)|) ^ 2)⁻¹) := by
    have h1 := (summable_inv_int_pow (r := 2) le_rfl).mul_left (max B 0 / (2 * Real.pi) ^ 2)
    refine h1.congr_cofinite ?_
    change ∀ᶠ k : ℤ in cofinite, _
    rw [Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset fun k hk => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hk ⊢
    by_contra hne
    exact hk (by simp [hne])
  refine Summable.of_norm_bounded (g := fun k : ℤ =>
      if k = 0 then ‖fourierCoeff1D f 0‖
      else max B 0 / (2 * Real.pi) ^ 2 * ((|(k : ℝ)|) ^ 2)⁻¹) hdom fun k => ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have h := norm_fourierCoeff1D_le_of_iteratedDeriv_bound hf_per hf_c2 hB' hk
    rw [mul_pow, ← div_div, div_eq_mul_inv] at h
    exact h

/-! ### Diophantine divisor lower bound -/

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  have h1 : distInt (-x) ≤ distInt x := by
    have := distInt_le_abs_sub_int (-x) (-round x)
    push_cast at this
    calc distInt (-x) ≤ |-x - -(round x : ℝ)| := this
      _ = |-(x - (round x : ℝ))| := by congr 1; ring
      _ = |x - (round x : ℝ)| := abs_neg _
      _ = distInt x := rfl
  have h2 : distInt x ≤ distInt (-x) := by
    have := distInt_le_abs_sub_int x (-round (-x))
    push_cast at this
    calc distInt x ≤ |x - -(round (-x) : ℝ)| := this
      _ = |-(-x - (round (-x) : ℝ))| := by congr 1; ring
      _ = |-x - (round (-x) : ℝ)| := abs_neg _
      _ = distInt (-x) := rfl
  exact le_antisymm h1 h2

lemma four_mul_distInt_le_norm_exp_sub_one (x : ℝ) :
    4 * distInt x ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) - 1‖ := by
  set t : ℝ := x - (round x : ℝ)
  have ht_abs : |t| = distInt x := rfl
  have ht_le : |t| ≤ 1 / 2 := abs_sub_round x
  have hexp_eq : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) := by
    have hdecomp : (2 : ℂ) * Real.pi * Complex.I * (x : ℂ) =
        2 * Real.pi * Complex.I * (t : ℂ) + 2 * Real.pi * Complex.I * (round x : ℂ) := by
      simp only [t]; push_cast; ring
    rw [hdecomp, Complex.exp_add, exp_two_pi_I_int, mul_one]
  rw [hexp_eq]
  -- exp(2πi t) - 1 = exp(πi t) * (2 i sin(π t))
  have hfact : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1 =
      Complex.exp (Real.pi * Complex.I * (t : ℂ)) * (2 * Complex.I * (Real.sin (Real.pi * t) : ℂ)) := by
    have he1 : Complex.exp (Real.pi * Complex.I * (t : ℂ)) =
        (Real.cos (Real.pi * t) : ℂ) + (Real.sin (Real.pi * t) : ℂ) * Complex.I := by
      have h := Complex.exp_mul_I ((Real.pi * t : ℝ) : ℂ)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
      convert h using 2; push_cast; ring
    have he2 : Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) =
        (Real.cos (Real.pi * t) : ℂ) - (Real.sin (Real.pi * t) : ℂ) * Complex.I := by
      have h := Complex.exp_mul_I ((-(Real.pi * t) : ℝ) : ℂ)
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg] at h
      have harg : -(Real.pi * Complex.I * (t : ℂ)) = -((Real.pi * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, h, Complex.ofReal_neg]; ring
    have hdiff : Complex.exp (Real.pi * Complex.I * (t : ℂ)) -
        Complex.exp (-(Real.pi * Complex.I * (t : ℂ))) =
        2 * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
      rw [he1, he2]; ring
    rw [← hdiff, mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 2; ring
  rw [hfact, norm_mul, norm_mul, norm_mul]
  have hnorm1 : ‖Complex.exp (Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
    have : (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm1, one_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  -- Now need 4 * |t| ≤ 2 * |sin (π * t)|, i.e., 2 * |t| ≤ sin (π * |t|)
  have hsin_abs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht0)
        (by nlinarith [Real.pi_pos, abs_of_nonneg ht0])
    · have hneg : 0 ≤ -t := by linarith
      rw [abs_of_neg ht0, show Real.pi * t = -(Real.pi * (-t)) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hneg)
        (by nlinarith [Real.pi_pos, abs_of_neg ht0])
  rw [hsin_abs, ← ht_abs]
  have hmul : (2 / Real.pi) * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) :=
    Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg t))
      (by nlinarith [Real.pi_pos])
  have hsimp : (2 / Real.pi) * (Real.pi * |t|) = 2 * |t| := by
    field_simp [Real.pi_ne_zero]
  linarith

/-! ### Smoothness of 1D Fourier series -/

lemma norm_iteratedFDeriv_cexp_linear (c : ℂ) (k : ℕ) (u : ℝ) :
    ‖iteratedFDeriv ℝ k (fun t : ℝ => Complex.exp (c * (t : ℂ))) u‖ =
      ‖c‖ ^ k * ‖Complex.exp (c * (u : ℂ))‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hiter : ∀ m : ℕ, ∀ x : ℝ,
      iteratedDeriv m (fun t : ℝ => Complex.exp (c * (t : ℂ))) x =
        c ^ m * Complex.exp (c * (x : ℂ)) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv m (fun t : ℝ => Complex.exp (c * (t : ℂ))) =
          fun t : ℝ => c ^ m * Complex.exp (c * (t : ℂ)) := funext ih
      rw [hfun]
      have hd := (hasDerivAt_cexp_linear c x).const_mul (c ^ m)
      rw [hd.deriv, pow_succ]; ring
  rw [hiter k u, norm_mul, norm_pow]

/-- A 1D Fourier series `∑' k, a k * exp(2πi k u)` whose coefficients satisfy
`Summable (fun k => ‖a k‖ * (2π |k|)^m)` for every `m : ℕ` is `ContDiff ℝ ∞`. -/
lemma contDiff_fourierSeries1D {a : ℤ → ℂ}
    (ha : ∀ m : ℕ, Summable (fun k : ℤ => ‖a k‖ * (2 * Real.pi * |(k : ℝ)|) ^ m)) :
    ContDiff ℝ ∞ (fun u : ℝ => ∑' k : ℤ, a k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) := by
  have hexp_cd : ∀ k : ℤ, ContDiff ℝ ∞
      (fun u : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) := fun k =>
    ContDiff.cexp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  refine contDiff_tsum (v := fun m k => ‖a k‖ * (2 * Real.pi * |(k : ℝ)|) ^ m)
    (fun k => contDiff_const.mul (hexp_cd k)) (fun m _ => ha m) ?_
  intro m k u _
  have h1 : (fun t : ℝ => a k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
      a k • (fun t : ℝ => Complex.exp ((2 * Real.pi * Complex.I * (k : ℂ)) * (t : ℂ))) := by
    ext t; simp [smul_eq_mul, mul_assoc]
  rw [h1, iteratedFDeriv_const_smul_apply (((hexp_cd k).of_le (by simp)).contDiffAt), norm_smul,
    norm_iteratedFDeriv_cexp_linear, norm_two_pi_I_mul_int]
  have hnorm_exp : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))‖ = 1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) =
      2 * Real.pi * Complex.I * (((k : ℝ) * u : ℝ) : ℂ) by push_cast; ring]
    exact norm_exp_two_pi_I_mul _
  rw [hnorm_exp, mul_one]

/-- 1D smooth cohomological equation: for Diophantine `α` and `1`-periodic `C^∞` function `τ`,
there exists a `1`-periodic `C^∞` function `v` solving `v (u + α) - v u = τ u - ∫₀¹ τ`. -/
theorem exists_smooth_cohomological_1D {α M₀ : ℝ} (hM₀ : 1 ≤ M₀)
    (hdioph : ∀ k : ℕ, 1 ≤ k → M₀⁻¹ * ((k : ℝ) ^ (-2 : ℝ)) ≤ distInt ((k : ℝ) * α))
    {τ : ℝ → ℝ} (hτ_per : ∀ u, τ (u + 1) = τ u) (hτ_smooth : ContDiff ℝ ∞ τ) :
    let τbar : ℝ := ∫ u in (0 : ℝ)..1, τ u
    ∃ v : ℝ → ℝ,
      (∀ u, v (u + 1) = v u) ∧
      ContDiff ℝ ∞ v ∧
      ∀ u : ℝ, v (u + α) - v u = τ u - τbar := by
  intro τbar
  -- Define Fourier coefficients a k = τ̂(k) / (exp(2πi k α) - 1) for k ≠ 0, a 0 = 0
  let a : ℤ → ℂ := fun k =>
    if k = 0 then 0
    else fourierCoeff1D τ k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1)
  have hdiv_lb : ∀ k : ℤ, k ≠ 0 →
      4 * M₀⁻¹ * (|(k : ℝ)|) ^ (-2 : ℝ) ≤
        ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1‖ := by
    intro k hk
    have h1 := four_mul_distInt_le_norm_exp_sub_one ((k : ℝ) * α)
    rw [show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (α : ℂ) =
      2 * Real.pi * Complex.I * (((k : ℝ) * α : ℝ) : ℂ) by push_cast; ring]
    have hm1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
    have hm_eq : (k.natAbs : ℝ) = |(k : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hdist_eq : distInt ((k : ℝ) * α) = distInt ((k.natAbs : ℝ) * α) := by
      rcases le_or_gt 0 k with hk0 | hk0
      · have hcast : (k.natAbs : ℝ) = (k : ℝ) := by
          rw [hm_eq, abs_of_nonneg (by exact_mod_cast hk0)]
        rw [hcast]
      · have hcast : (k.natAbs : ℝ) = -(k : ℝ) := by
          rw [hm_eq, abs_of_neg (by exact_mod_cast hk0)]
        rw [hcast, neg_mul, distInt_neg]
    have hd := hdioph k.natAbs hm1
    rw [← hdist_eq, hm_eq] at hd
    linarith
  have ha_summable : ∀ m : ℕ, Summable (fun k : ℤ => ‖a k‖ * (2 * Real.pi * |(k : ℝ)|) ^ m) := by
    intro m
    set r : ℕ := m + 4
    have hcr : ContDiff ℝ r τ := hτ_smooth.of_le (by simp)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := iteratedDeriv r τ) (hcr.continuous_iteratedDeriv r le_rfl).continuousOn
    have hB' : ∀ u ∈ Icc (0 : ℝ) 1, |iteratedDeriv r τ u| ≤ max B 0 := fun u hu =>
      le_trans (by simpa [Real.norm_eq_abs] using hB u hu) (le_max_left _ _)
    set C : ℝ := max B 0 * M₀ / (4 * (2 * Real.pi) ^ 4)
    have hdom : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else C * ((|(k : ℝ)|) ^ 2)⁻¹) := by
      simpa [mul_ite] using (summable_inv_int_pow (r := 2) le_rfl).mul_left C
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
    by_cases hk : k = 0
    · simp [a, hk]
    · simp only [a, hk, ↓reduceIte, norm_div]
      have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
      have hM₀_pos : (0 : ℝ) < M₀ := by linarith
      have hlb := hdiv_lb k hk
      have hlb_pos : 0 < 4 * M₀⁻¹ * |(k : ℝ)| ^ (-2 : ℝ) := by positivity
      have hdecay := norm_fourierCoeff1D_le_of_iteratedDeriv_bound hτ_per hcr hB' hk
      have hdiv_le : ‖fourierCoeff1D τ k‖ /
          ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1‖ ≤
          (max B 0 / (2 * Real.pi * |(k : ℝ)|) ^ r) / (4 * M₀⁻¹ * |(k : ℝ)| ^ (-2 : ℝ)) := by
        exact div_le_div₀ (by positivity) hdecay hlb_pos hlb
      calc ‖fourierCoeff1D τ k‖ /
            ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1‖ *
            (2 * Real.pi * |(k : ℝ)|) ^ m
          ≤ (max B 0 / (2 * Real.pi * |(k : ℝ)|) ^ r) / (4 * M₀⁻¹ * |(k : ℝ)| ^ (-2 : ℝ)) *
              (2 * Real.pi * |(k : ℝ)|) ^ m := by gcongr
        _ = C * ((|(k : ℝ)|) ^ 2)⁻¹ := by
            have hpow : (2 * Real.pi * |(k : ℝ)|) ^ r =
                (2 * Real.pi * |(k : ℝ)|) ^ m * (2 * Real.pi) ^ 4 * |(k : ℝ)| ^ 4 := by
              simp only [r, pow_add, mul_pow]; ring
            have hrpow : |(k : ℝ)| ^ (-2 : ℝ) = (|(k : ℝ)| ^ 2)⁻¹ := by
              rw [Real.rpow_neg hk_pos.le, Real.rpow_two]
            rw [hpow, hrpow]
            simp only [C]
            have h2pi_ne : (2 * Real.pi * |(k : ℝ)|) ^ m ≠ 0 := by positivity
            have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
            field_simp [hk_pos.ne', hM₀_pos.ne', hpi_ne]
  -- Define g(u) = ∑' k, a k * exp(2πi k u) and v(u) = (g u).re
  let g : ℝ → ℂ := fun u =>
    ∑' k : ℤ, a k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
  have hg_smooth : ContDiff ℝ ∞ g := contDiff_fourierSeries1D ha_summable
  have hg_per : ∀ u, g (u + 1) = g u := by
    intro u
    dsimp only [g]
    congr 1; ext k
    rw [show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * ((u + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) + 2 * Real.pi * Complex.I * (k : ℂ) by
      push_cast; ring, Complex.exp_add, exp_two_pi_I_int, mul_one]
  have ha_sum0 : Summable a := by
    refine Summable.of_norm ?_
    simpa using ha_summable 0
  have hterm_sum : ∀ u : ℝ,
      Summable (fun k : ℤ => a k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))) := by
    intro u
    refine Summable.of_norm_bounded (g := fun k => ‖a k‖) ha_sum0.norm fun k => ?_
    rw [norm_mul, show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) =
      2 * Real.pi * Complex.I * (((k : ℝ) * u : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul, mul_one]
  have hcohomC : ∀ u : ℝ, g (u + α) - g u = ((τ u - τbar : ℝ) : ℂ) := by
    intro u
    dsimp only [g]
    rw [← (hterm_sum (u + α)).tsum_sub (hterm_sum u)]
    have hsimpl : ∀ k : ℤ,
        a k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((u + α : ℝ) : ℂ)) -
        a k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) =
        if k = 0 then 0
        else fourierCoeff1D τ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) := by
      intro k
      by_cases hk : k = 0
      · simp [a, hk]
      · simp only [a, hk, ↓reduceIte]
        have hden : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1 ≠ 0 := by
          have hlb := hdiv_lb k hk
          have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
          have hpos : (0 : ℝ) < 4 * M₀⁻¹ * |(k : ℝ)| ^ (-2 : ℝ) := by positivity
          exact norm_pos_iff.mp (lt_of_lt_of_le hpos hlb)
        have hexp_add :
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((u + α : ℝ) : ℂ)) =
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp_add]
        field_simp [hden]
    simp_rw [hsimpl]
    have hτ_sum : Summable (fourierCoeff1D τ) :=
      summable_fourierCoeff1D_of_contDiff hτ_per (hτ_smooth.of_le (by simp))
    have hinv := hasSum_fourier1D hτ_per hτ_smooth.continuous hτ_sum u
    have h0 : fourierCoeff1D τ 0 = (τbar : ℂ) := by
      unfold fourierCoeff1D
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
      exact intervalIntegral.integral_ofReal
    have hsub : HasSum (fun k : ℤ => if k = 0 then (0 : ℂ)
        else fourierCoeff1D τ k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)))
        ((τ u : ℂ) - fourierCoeff1D τ 0 * Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ) * (u : ℂ))) := by
      have hsing : HasSum (fun k : ℤ => if k = 0 then
          fourierCoeff1D τ 0 * Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ) * (u : ℂ)) else 0)
          (fourierCoeff1D τ 0 * Complex.exp (2 * Real.pi * Complex.I * (0 : ℂ) * (u : ℂ))) :=
        hasSum_ite_eq 0 _
      have := hinv.sub hsing
      refine this.congr_fun fun k => ?_
      by_cases hk : k = 0 <;> simp [hk]
    rw [hsub.tsum_eq, h0]
    simp [Complex.ofReal_sub]
  refine ⟨fun u => (g u).re, fun u => congrArg Complex.re (hg_per u),
    Complex.reCLM.contDiff.comp hg_smooth, fun u => ?_⟩
  have h := congrArg Complex.re (hcohomC u)
  simpa using h

/-! ### 2. 2D Fourier analysis and 2D smooth cohomological equation -/

/-- 2D Fourier coefficient on `[0, 1]^2`. -/
noncomputable def fourierCoeff2D (f : Euc 2 → ℝ) (k : ℤ × ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
    (f (WithLp.toLp 2 ![x, y]) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ)))

/-- Coordinate embedding `(x, y) ↦ WithLp.toLp 2 ![x, y]` as a smooth map `ℝ × ℝ → Euc 2`. -/
noncomputable def pairToEuc2 (p : ℝ × ℝ) : Euc 2 := WithLp.toLp 2 ![p.1, p.2]

lemma contDiff_pairToEuc2 : ContDiff ℝ ∞ pairToEuc2 := by
  have h : pairToEuc2 = fun p : ℝ × ℝ =>
      p.1 • (WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)) +
      p.2 • (WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)) := by
    ext p i
    fin_cases i <;> simp [pairToEuc2]
  rw [h]
  fun_prop

lemma pairToEuc2_apply (θ : Euc 2) : pairToEuc2 (θ.ofLp 0, θ.ofLp 1) = θ := by
  ext i; fin_cases i <;> rfl

/-- Differentiation under the `[0, 1]`-interval integral for a `C^1` function `ℝ × ℝ → ℂ`. -/
lemma hasDerivAt_integral_param {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ 1 F) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ y in (0 : ℝ)..1, F (x, y))
      (∫ y in (0 : ℝ)..1, fderiv ℝ F (x₀, y) (1, 0)) x₀ := by
  have hF'_cont : Continuous (fun p : ℝ × ℝ => fderiv ℝ F p (1, 0)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hF'_cont.continuousOn
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (fun y => F (x, y)) (volume.restrict (uIoc 0 1)) :=
    Eventually.of_forall fun x =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hF_int : IntervalIntegrable (fun y => F (x₀, y)) volume 0 1 :=
    (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hF'_meas : AEStronglyMeasurable (fun y => fderiv ℝ F (x₀, y) (1, 0)) (volume.restrict (uIoc 0 1)) :=
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂volume, y ∈ uIoc (0 : ℝ) 1 →
      ∀ x ∈ Metric.ball x₀ 1, ‖fderiv ℝ F (x, y) (1, 0)‖ ≤ max B 0 := by
    refine Eventually.of_forall fun y hy x hx => ?_
    have hy' : y ∈ Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at hy; exact ⟨hy.1.le, hy.2⟩
    have hx' : x ∈ Icc (x₀ - 1) (x₀ + 1) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx; constructor <;> linarith
    exact le_trans (hB (x, y) ⟨hx', hy'⟩) (le_max_left _ _)
  have hderiv : ∀ᵐ y ∂volume, y ∈ uIoc (0 : ℝ) 1 →
      ∀ x ∈ Metric.ball x₀ 1, HasDerivAt (fun t => F (t, y)) (fderiv ℝ F (x, y) (1, 0)) x := by
    refine Eventually.of_forall fun y _ x _ => ?_
    have h1 : HasFDerivAt (fun t : ℝ => (t, y)) (ContinuousLinearMap.inl ℝ ℝ ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
    have h2 : HasFDerivAt F (fderiv ℝ F (x, y)) (x, y) :=
      (hF.differentiable one_ne_zero (x, y)).hasFDerivAt
    have h3 := (h2.comp x h1).hasDerivAt
    change HasDerivAt (F ∘ fun t : ℝ => (t, y)) _ x
    simpa using h3
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball x₀ 1) (Metric.ball_mem_nhds x₀ zero_lt_one)
    hF_meas hF_int hF'_meas hbound intervalIntegrable_const hderiv).2

/-- Iterated differentiation under the `[0, 1]`-interval integral for a `C^r` function `ℝ × ℝ → ℂ`. -/
lemma contDiff_and_iteratedDeriv_integral_param {r : ℕ} {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ r F) :
    ContDiff ℝ r (fun x : ℝ => ∫ y in (0 : ℝ)..1, F (x, y)) ∧
    ∀ x : ℝ, iteratedDeriv r (fun x : ℝ => ∫ y in (0 : ℝ)..1, F (x, y)) x =
      ∫ y in (0 : ℝ)..1, iteratedDeriv r (fun t => F (t, y)) x := by
  induction r generalizing F with
  | zero =>
    constructor
    · rw [Nat.cast_zero, contDiff_zero]
      -- Continuous by dominated convergence / uniform continuity on compact rectangles
      refine continuous_iff_continuousAt.mpr fun x₀ => ?_
      have hF_cont : Continuous F := hF.continuous
      refine Metric.continuousAt_iff.mpr fun ε hε => ?_
      have hK : IsCompact (Icc (x₀ - 1) (x₀ + 1) ×ˢ Icc (0 : ℝ) 1) :=
        isCompact_Icc.prod isCompact_Icc
      have huc := hK.uniformContinuousOn_of_continuous hF_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
      refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun x hx => ?_⟩
      have hx_ball : |x - x₀| < min δ 1 := by simpa [Real.dist_eq] using hx
      have hx_mem : x ∈ Icc (x₀ - 1) (x₀ + 1) := by
        have := (lt_of_lt_of_le hx_ball (min_le_right _ _))
        rw [abs_lt] at this; constructor <;> linarith
      have hx0_mem : x₀ ∈ Icc (x₀ - 1) (x₀ + 1) := ⟨by linarith, by linarith⟩
      have hint_x : IntervalIntegrable (fun y : ℝ => F (x, y)) volume 0 1 :=
        (hF_cont.comp (continuous_const.prodMk continuous_id) : Continuous (fun y => F (x, y))).intervalIntegrable 0 1
      have hint_x0 : IntervalIntegrable (fun y : ℝ => F (x₀, y)) volume 0 1 :=
        (hF_cont.comp (continuous_const.prodMk continuous_id) : Continuous (fun y => F (x₀, y))).intervalIntegrable 0 1
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_x hint_x0]
      calc ‖∫ y in (0 : ℝ)..1, (F (x, y) - F (x₀, y))‖
          ≤ ∫ y in (0 : ℝ)..1, ‖F (x, y) - F (x₀, y)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, ε / 2 := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (((hF_cont.comp (continuous_const.prodMk continuous_id)).sub
                (hF_cont.comp (continuous_const.prodMk continuous_id))).norm.intervalIntegrable 0 1)
              intervalIntegrable_const fun y hy => ?_
            have hdist : dist (x, y) (x₀, y) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
              exact lt_of_lt_of_le hx_ball (min_le_left _ _)
            rw [← dist_eq_norm]
            exact (hδ (x, y) ⟨hx_mem, hy⟩ (x₀, y) ⟨hx0_mem, hy⟩ hdist).le
        _ = ε / 2 := by simp
        _ < ε := half_lt_self hε
    · intro x; simp
  | succ r ih =>
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.succ_pos r)
    let G : ℝ × ℝ → ℂ := fun p => fderiv ℝ F p (1, 0)
    have hG_cr : ContDiff ℝ r G := by
      have hfd : ContDiff ℝ r (fderiv ℝ F) :=
        ((contDiff_succ_iff_fderiv (n := (r : ℕ∞))).mp (by simpa using hF)).2.2
      exact hfd.clm_apply contDiff_const
    have hderiv_eq : deriv (fun x : ℝ => ∫ y in (0 : ℝ)..1, F (x, y)) =
        fun x => ∫ y in (0 : ℝ)..1, G (x, y) := by
      ext x; exact (hasDerivAt_integral_param hF1 x).deriv
    have hderiv_pt : ∀ y : ℝ, deriv (fun t : ℝ => F (t, y)) = fun t => G (t, y) := by
      intro y; ext t
      have h1 : HasFDerivAt (fun s : ℝ => (s, y)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
        (hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)
      have h2 : HasFDerivAt F (fderiv ℝ F (t, y)) (t, y) :=
        (hF1.differentiable one_ne_zero (t, y)).hasFDerivAt
      change deriv (F ∘ fun s : ℝ => (s, y)) t = G (t, y)
      simpa [G] using (h2.comp t h1).hasDerivAt.deriv
    obtain ⟨hcd_G, hiter_G⟩ := ih hG_cr
    constructor
    · rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : ℕ∞) + 1 by norm_cast]
      rw [contDiff_succ_iff_deriv]
      refine ⟨fun x => (hasDerivAt_integral_param hF1 x).differentiableAt, by simp, ?_⟩
      rw [hderiv_eq]; exact hcd_G
    · intro x
      rw [iteratedDeriv_succ', hderiv_eq, hiter_G x]
      congr 1; ext y
      rw [iteratedDeriv_succ', hderiv_pt y]

lemma summable_prod_inv_rpow {p : ℝ} (hp : 2 < p) :
    Summable (fun k : ℤ × ℤ =>
      if k = (0, 0) then (0 : ℝ) else (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-p)) := by
  have hp1 : (1 : ℝ) < p / 2 := by linarith
  have h1 : Summable (fun m : ℤ => (|(m : ℝ)| + 1) ^ (-(p / 2))) := by
    have hdom : Summable (fun m : ℤ => if m = 0 then (1 : ℝ) else |(m : ℝ)| ^ (-(p / 2))) := by
      have h0 := summable_inv_int_rpow hp1
      refine h0.congr_cofinite ?_
      change ∀ᶠ m : ℤ in cofinite, _
      rw [Filter.eventually_cofinite]
      refine (Set.finite_singleton (0 : ℤ)).subset fun m hm => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm ⊢
      by_contra hne
      exact hm (by simp [hne])
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hdom
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
      exact Real.rpow_le_rpow_of_nonpos hm_pos (by linarith) (by linarith)
  have hprod : Summable (fun k : ℤ × ℤ =>
      (|(k.1 : ℝ)| + 1) ^ (-(p / 2)) * (|(k.2 : ℝ)| + 1) ^ (-(p / 2))) :=
    h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
    (hprod.mul_left ((2 : ℝ) ^ p))
  by_cases hk : k = (0, 0)
  · simp [hk]; positivity
  · simp only [hk, ↓reduceIte]
    have hge1 : (1 : ℝ) ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
      by_contra hlt; push Not at hlt
      have h1 : k.1 = 0 := by
        have := abs_lt.mp (show |(k.1 : ℝ)| < 1 by linarith [abs_nonneg (k.2 : ℝ)])
        have hl : (-1 : ℤ) < k.1 := by exact_mod_cast this.1
        have hr : k.1 < (1 : ℤ) := by exact_mod_cast this.2
        omega
      have h2 : k.2 = 0 := by
        have := abs_lt.mp (show |(k.2 : ℝ)| < 1 by linarith [abs_nonneg (k.1 : ℝ)])
        have hl : (-1 : ℤ) < k.2 := by exact_mod_cast this.1
        have hr : k.2 < (1 : ℤ) := by exact_mod_cast this.2
        omega
      exact hk (Prod.ext h1 h2)
    have hprod_le : (|(k.1 : ℝ)| + 1) * (|(k.2 : ℝ)| + 1) ≤
        (2 * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ 2 := by
      have ha : |(k.1 : ℝ)| + 1 ≤ 2 * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) := by
        linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]
      have hb : |(k.2 : ℝ)| + 1 ≤ 2 * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) := by
        linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]
      nlinarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]
    have h1_pos : (0 : ℝ) < (|(k.1 : ℝ)| + 1) * (|(k.2 : ℝ)| + 1) := by positivity
    have hpow_ge : (2 * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ (-p) ≤
        ((|(k.1 : ℝ)| + 1) * (|(k.2 : ℝ)| + 1)) ^ (-(p / 2)) := by
      calc (2 * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ (-p)
          = ((2 * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ 2) ^ (-(p / 2)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; ring
        _ ≤ ((|(k.1 : ℝ)| + 1) * (|(k.2 : ℝ)| + 1)) ^ (-(p / 2)) :=
            Real.rpow_le_rpow_of_nonpos h1_pos hprod_le (by linarith)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by linarith),
      Real.mul_rpow (by positivity) (by positivity)] at hpow_ge
    have h2p : (2 : ℝ) ^ p * (2 : ℝ) ^ (-p) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    calc (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-p)
        = (2 : ℝ) ^ p * ((2 : ℝ) ^ (-p) * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-p)) := by
          rw [← mul_assoc, h2p, one_mul]
      _ ≤ (2 : ℝ) ^ p * ((|(k.1 : ℝ)| + 1) ^ (-(p / 2)) * (|(k.2 : ℝ)| + 1) ^ (-(p / 2))) := by
          gcongr

lemma norm_iteratedFDeriv_cexp_2D (k : ℤ × ℤ) (m : ℕ) (θ : Euc 2) :
    ‖iteratedFDeriv ℝ m
      (fun w : Euc 2 => Complex.exp (2 * Real.pi * Complex.I *
        ((k.1 : ℂ) * (w.ofLp 0 : ℂ) + (k.2 : ℂ) * (w.ofLp 1 : ℂ)))) θ‖ ≤
      (2 * Real.pi * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ m := by
  let L : Euc 2 →L[ℝ] ℂ :=
    (2 * Real.pi * Complex.I * (k.1 : ℂ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))) +
    (2 * Real.pi * Complex.I * (k.2 : ℂ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2)))
  have hfun : (fun w : Euc 2 => Complex.exp (2 * Real.pi * Complex.I *
      ((k.1 : ℂ) * (w.ofLp 0 : ℂ) + (k.2 : ℂ) * (w.ofLp 1 : ℂ)))) =
      fun w => Complex.exp (L w) := by
    ext w
    congr 1
    have hLw : L w = (2 * Real.pi * Complex.I * (k.1 : ℂ)) * (w.ofLp 0 : ℂ) +
        (2 * Real.pi * Complex.I * (k.2 : ℂ)) * (w.ofLp 1 : ℂ) := by
      simp [L, smul_eq_mul]
    rw [hLw]; ring
  rw [hfun]
  have hL_norm : ‖L‖ ≤ 2 * Real.pi * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) := by
    refine ContinuousLinearMap.opNorm_le_bound L (by positivity) fun w => ?_
    have h0 : |w.ofLp 0| ≤ ‖w‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (0 : Fin 2)
    have h1 : |w.ofLp 1| ≤ ‖w‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (1 : Fin 2)
    have hLw : L w = (2 * Real.pi * Complex.I * (k.1 : ℂ)) * (w.ofLp 0 : ℂ) +
        (2 * Real.pi * Complex.I * (k.2 : ℂ)) * (w.ofLp 1 : ℂ) := by
      simp [L, smul_eq_mul]
    rw [hLw]
    calc ‖(2 * Real.pi * Complex.I * (k.1 : ℂ)) * (w.ofLp 0 : ℂ) +
          (2 * Real.pi * Complex.I * (k.2 : ℂ)) * (w.ofLp 1 : ℂ)‖
        ≤ ‖(2 * Real.pi * Complex.I * (k.1 : ℂ)) * (w.ofLp 0 : ℂ)‖ +
          ‖(2 * Real.pi * Complex.I * (k.2 : ℂ)) * (w.ofLp 1 : ℂ)‖ := norm_add_le _ _
      _ = 2 * Real.pi * |(k.1 : ℝ)| * |w.ofLp 0| + 2 * Real.pi * |(k.2 : ℝ)| * |w.ofLp 1| := by
          rw [norm_mul ((2 : ℂ) * Real.pi * Complex.I * (k.1 : ℂ)),
            norm_mul ((2 : ℂ) * Real.pi * Complex.I * (k.2 : ℂ)),
            norm_two_pi_I_mul_int, norm_two_pi_I_mul_int,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 * Real.pi * |(k.1 : ℝ)| * ‖w‖ + 2 * Real.pi * |(k.2 : ℝ)| * ‖w‖ := by gcongr
      _ = 2 * Real.pi * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖w‖ := by ring
  have hcomp : ∀ m : ℕ, ∀ x : Euc 2, ∀ v : Fin m → Euc 2,
      iteratedFDeriv ℝ m (fun w => Complex.exp (L w)) x v =
        Complex.exp (L x) * ∏ i : Fin m, L (v i) := by
    intro m
    induction m with
    | zero => intro x v; simp
    | succ m ih =>
      intro x v
      rw [iteratedFDeriv_succ_apply_left]
      have hfd : HasFDerivAt (iteratedFDeriv ℝ m (fun w => Complex.exp (L w)))
          (ContinuousLinearMap.smulRight L (iteratedFDeriv ℝ m (fun w => Complex.exp (L w)) x)) x := by
        let M₀ : ContinuousMultilinearMap ℝ (fun _ : Fin m => Euc 2) ℂ :=
          (ContinuousMultilinearMap.mkPiAlgebraFin ℝ m ℂ).compContinuousLinearMap (fun _ => L)
        have hEq : iteratedFDeriv ℝ m (fun w => Complex.exp (L w)) =
            fun w => Complex.exp (L w) • M₀ := by
          ext w u
          rw [ih w u]
          simp [M₀, smul_eq_mul, Fin.prod_ofFn]
        have hcexp : HasFDerivAt (fun w => Complex.exp (L w))
            (Complex.exp (L x) • L) x := by
          have h1 : HasFDerivAt Complex.exp
              ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L x))).restrictScalars ℝ)
              (L x) := (Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ
          have h2 : HasFDerivAt (fun w => Complex.exp (L w))
              (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L x))).restrictScalars ℝ).comp L) x :=
            h1.comp x L.hasFDerivAt
          convert h2 using 1
          ext y; simp [smul_eq_mul, mul_comm]
        have hsmul : HasFDerivAt (fun w => Complex.exp (L w) • M₀)
            ((Complex.exp (L x) • L).smulRight M₀) x :=
          hcexp.smul_const M₀
        rw [hEq]
        convert hsmul using 1
        ext y u
        simp [M₀, smul_eq_mul]; ring
      rw [hfd.fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
        ih x (Fin.tail v), smul_eq_mul, Fin.prod_univ_succ, Fin.tail]
      ring
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  rw [hcomp m θ v, norm_mul, norm_prod]
  have hnorm_exp : ‖Complex.exp (L θ)‖ = 1 := by
    have hLw : L θ = 2 * Real.pi * Complex.I *
        (((k.1 : ℝ) * θ.ofLp 0 + (k.2 : ℝ) * θ.ofLp 1 : ℝ) : ℂ) := by
      have h1 : L θ = (2 * Real.pi * Complex.I * (k.1 : ℂ)) * (θ.ofLp 0 : ℂ) +
          (2 * Real.pi * Complex.I * (k.2 : ℂ)) * (θ.ofLp 1 : ℂ) := by
        simp [L, smul_eq_mul]
      rw [h1]; push_cast; ring
    rw [hLw]
    exact norm_exp_two_pi_I_mul _
  rw [hnorm_exp, one_mul]
  calc ∏ i : Fin m, ‖L (v i)‖
      ≤ ∏ i : Fin m, (2 * Real.pi * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * ‖v i‖) := by
        gcongr with i
        exact (L.le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))
    _ = (2 * Real.pi * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ m * ∏ i : Fin m, ‖v i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- 2D Fourier coefficient rapid decay for a `ℤ²`-periodic `C^∞` function `f : Euc 2 → ℝ`. -/
lemma fourierCoeff2D_rapid_decay {f : Euc 2 → ℝ}
    (hf_per : ∀ (θ : Euc 2) (k : Fin 2 → ℤ),
      f (θ + WithLp.toLp 2 (fun i => (k i : ℝ))) = f θ)
    (hf_smooth : ContDiff ℝ ∞ f) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ × ℤ, k ≠ (0, 0) →
      ‖fourierCoeff2D f k‖ ≤ C * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-(r : ℝ)) := by
  let F : ℝ × ℝ → ℂ := fun p => (f (pairToEuc2 p) : ℂ)
  have hF_smooth : ContDiff ℝ ∞ F :=
    Complex.ofRealCLM.contDiff.comp (hf_smooth.comp contDiff_pairToEuc2)
  have hF_per1 : ∀ x y : ℝ, F (x + 1, y) = F (x, y) := by
    intro x y
    dsimp only [F, pairToEuc2]
    congr 1
    have := hf_per (WithLp.toLp 2 ![x, y]) ![1, 0]
    convert this using 2
    ext i; fin_cases i <;> simp
  have hF_per2 : ∀ x y : ℝ, F (x, y + 1) = F (x, y) := by
    intro x y
    dsimp only [F, pairToEuc2]
    congr 1
    have := hf_per (WithLp.toLp 2 ![x, y]) ![0, 1]
    convert this using 2
    ext i; fin_cases i <;> simp
  -- Bound the r-th partial derivatives in x and y on [0, 1] × [0, 1]
  have hFx_cont : Continuous (fun p : ℝ × ℝ => iteratedDeriv r (fun t => F (t, p.2)) p.1) := by
    have hiter_eq : ∀ n : ℕ, ∀ G : ℝ × ℝ → ℂ, ContDiff ℝ n G →
        Continuous (fun p : ℝ × ℝ => iteratedDeriv n (fun t => G (t, p.2)) p.1) := by
      intro n
      induction n with
      | zero => intro G hG; simpa using hG.continuous
      | succ n ihn =>
        intro G hG
        have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast Nat.succ_pos n)
        let G' : ℝ × ℝ → ℂ := fun p => fderiv ℝ G p (1, 0)
        have hG'_cn : ContDiff ℝ n G' :=
          (((contDiff_succ_iff_fderiv (n := (n : ℕ∞))).mp (by simpa using hG)).2.2).clm_apply
            contDiff_const
        have hpt : ∀ y, deriv (fun t => G (t, y)) = fun t => G' (t, y) := by
          intro y; ext t
          have h1 : HasFDerivAt (fun s : ℝ => (s, y)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
            (hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)
          have h2 : HasFDerivAt G (fderiv ℝ G (t, y)) (t, y) :=
            (hG1.differentiable one_ne_zero (t, y)).hasFDerivAt
          change deriv (G ∘ fun s : ℝ => (s, y)) t = G' (t, y)
          simpa [G'] using (h2.comp t h1).hasDerivAt.deriv
        simpa [iteratedDeriv_succ', hpt] using ihn G' hG'_cn
    exact hiter_eq r F (hF_smooth.of_le (by simp))
  have hFy_cont : Continuous (fun p : ℝ × ℝ => iteratedDeriv r (fun s => F (p.1, s)) p.2) := by
    let Fswap : ℝ × ℝ → ℂ := fun p => F (p.2, p.1)
    have hFswap : ContDiff ℝ ∞ Fswap := hF_smooth.comp (contDiff_snd.prodMk contDiff_fst)
    have hiter_eq : ∀ n : ℕ, ∀ G : ℝ × ℝ → ℂ, ContDiff ℝ n G →
        Continuous (fun p : ℝ × ℝ => iteratedDeriv n (fun t => G (t, p.2)) p.1) := by
      intro n
      induction n with
      | zero => intro G hG; simpa using hG.continuous
      | succ n ihn =>
        intro G hG
        have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast Nat.succ_pos n)
        let G' : ℝ × ℝ → ℂ := fun p => fderiv ℝ G p (1, 0)
        have hG'_cn : ContDiff ℝ n G' :=
          (((contDiff_succ_iff_fderiv (n := (n : ℕ∞))).mp (by simpa using hG)).2.2).clm_apply
            contDiff_const
        have hpt : ∀ y, deriv (fun t => G (t, y)) = fun t => G' (t, y) := by
          intro y; ext t
          have h1 : HasFDerivAt (fun s : ℝ => (s, y)) (ContinuousLinearMap.inl ℝ ℝ ℝ) t :=
            (hasFDerivAt_id t).prodMk (hasFDerivAt_const y t)
          have h2 : HasFDerivAt G (fderiv ℝ G (t, y)) (t, y) :=
            (hG1.differentiable one_ne_zero (t, y)).hasFDerivAt
          change deriv (G ∘ fun s : ℝ => (s, y)) t = G' (t, y)
          simpa [G'] using (h2.comp t h1).hasDerivAt.deriv
        simpa [iteratedDeriv_succ', hpt] using ihn G' hG'_cn
    exact (hiter_eq r Fswap (hFswap.of_le (by simp))).comp continuous_swap
  obtain ⟨Bx, hBx⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hFx_cont.continuousOn
  obtain ⟨By, hBy⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hFy_cont.continuousOn
  set B : ℝ := max (max Bx By) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hBx' : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv r (fun t => F (t, y)) x‖ ≤ B := fun x hx y hy =>
    (hBx (x, y) ⟨hx, hy⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hBy' : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv r (fun s => F (x, s)) y‖ ≤ B := fun x hx y hy =>
    (hBy (x, y) ⟨hx, hy⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  -- Decay in k.1 when k.1 ≠ 0
  have hdecay1 : ∀ k : ℤ × ℤ, k.1 ≠ 0 →
      ‖fourierCoeff2D f k‖ ≤ B / (2 * Real.pi * |(k.1 : ℝ)|) ^ r := by
    intro k hk1
    let c : ℝ → ℂ := fun x =>
      ∫ y in (0 : ℝ)..1, F (x, y) * Complex.exp (-2 * Real.pi * Complex.I * (k.2 : ℂ) * (y : ℂ))
    have hcoeff_eq : fourierCoeff2D f k = fourierCoeff1DC c k.1 := by
      unfold fourierCoeff2D fourierCoeff1DC
      congr 1; ext x
      simp only [c]
      rw [← intervalIntegral.integral_mul_const]
      congr 1; ext y
      simp only [F, pairToEuc2]
      rw [mul_assoc (f (WithLp.toLp 2 ![x, y]) : ℂ), ← Complex.exp_add]
      congr 2; ring
    have hc_per : ∀ x, c (x + 1) = c x := by
      intro x; dsimp only [c]; congr 1; ext y; rw [hF_per1]
    let G : ℝ × ℝ → ℂ := fun p =>
      F p * Complex.exp (-2 * Real.pi * Complex.I * (k.2 : ℂ) * (p.2 : ℂ))
    have hG_cr : ContDiff ℝ r G :=
      (hF_smooth.of_le (by simp)).mul
        ((ContDiff.cexp (n := ∞) (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).of_le (by simp))
    obtain ⟨hc_cr, hc_iter⟩ := contDiff_and_iteratedDeriv_integral_param hG_cr
    rw [hcoeff_eq, fourierCoeff1DC_ibp hc_per hc_cr hk1, norm_div, norm_pow, norm_two_pi_I_mul_int]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine norm_fourierCoeff1DC_le (hc_cr.continuous_iteratedDeriv r le_rfl) (fun x hx => ?_) k.1
    rw [hc_iter x]
    have hiter_mul : ∀ y : ℝ,
        iteratedDeriv r (fun t => G (t, y)) x =
        iteratedDeriv r (fun t => F (t, y)) x *
          Complex.exp (-2 * Real.pi * Complex.I * (k.2 : ℂ) * (y : ℂ)) := by
      intro y
      simp [G, mul_comm]
    simp_rw [hiter_mul]
    calc ‖∫ y in (0 : ℝ)..1, iteratedDeriv r (fun t => F (t, y)) x *
            Complex.exp (-2 * Real.pi * Complex.I * (k.2 : ℂ) * (y : ℂ))‖
        ≤ ∫ y in (0 : ℝ)..1, ‖iteratedDeriv r (fun t => F (t, y)) x *
            Complex.exp (-2 * Real.pi * Complex.I * (k.2 : ℂ) * (y : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ y in (0 : ℝ)..1, ‖iteratedDeriv r (fun t => F (t, y)) x‖ := by
          congr 1; ext y
          rw [norm_mul, show (-2 : ℂ) * Real.pi * Complex.I * (k.2 : ℂ) * (y : ℂ) =
            -2 * Real.pi * Complex.I * (((k.2 : ℝ) * y : ℝ) : ℂ) by push_cast; ring,
            norm_exp_neg_two_pi_I_mul, mul_one]
      _ ≤ ∫ _ in (0 : ℝ)..1, B := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((hFx_cont.comp (continuous_const.prodMk continuous_id)).norm.intervalIntegrable 0 1)
            intervalIntegrable_const fun y hy => hBx' x hx y hy
      _ = B := by simp
  -- Decay in k.2 when k.2 ≠ 0
  have hdecay2 : ∀ k : ℤ × ℤ, k.2 ≠ 0 →
      ‖fourierCoeff2D f k‖ ≤ B / (2 * Real.pi * |(k.2 : ℝ)|) ^ r := by
    intro k hk2
    have hcoeff_eq : fourierCoeff2D f k =
        ∫ x in (0 : ℝ)..1, fourierCoeff1DC (fun y => F (x, y)) k.2 *
          Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (x : ℂ)) := by
      unfold fourierCoeff2D fourierCoeff1DC
      congr 1; ext x
      rw [← intervalIntegral.integral_mul_const]
      congr 1; ext y
      simp only [F, pairToEuc2]
      rw [mul_assoc (f (WithLp.toLp 2 ![x, y]) : ℂ), ← Complex.exp_add]
      congr 2; ring
    rw [hcoeff_eq]
    have hinner_bd : ∀ x ∈ Icc (0 : ℝ) 1,
        ‖fourierCoeff1DC (fun y => F (x, y)) k.2‖ ≤ B / (2 * Real.pi * |(k.2 : ℝ)|) ^ r := by
      intro x hx
      have hcr : ContDiff ℝ r (fun y => F (x, y)) :=
        (hF_smooth.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
      rw [fourierCoeff1DC_ibp (hF_per2 x) hcr hk2, norm_div, norm_pow, norm_two_pi_I_mul_int]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact norm_fourierCoeff1DC_le (hcr.continuous_iteratedDeriv r le_rfl)
        (fun y hy => hBy' x hx y hy) k.2
    have hcont_c : Continuous (fun x : ℝ => fourierCoeff1DC (fun y => F (x, y)) k.2) := by
      have hG : ContDiff ℝ (0 : ℕ) (fun p : ℝ × ℝ =>
          F p * Complex.exp (-2 * Real.pi * Complex.I * (k.2 : ℂ) * (p.2 : ℂ))) :=
        (hF_smooth.of_le (by simp)).mul
          ((ContDiff.cexp (n := ∞) (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).of_le (by simp))
      exact (contDiff_and_iteratedDeriv_integral_param hG).1.continuous
    calc ‖∫ x in (0 : ℝ)..1, fourierCoeff1DC (fun y => F (x, y)) k.2 *
            Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (x : ℂ))‖
        ≤ ∫ x in (0 : ℝ)..1, ‖fourierCoeff1DC (fun y => F (x, y)) k.2 *
            Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (x : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ x in (0 : ℝ)..1, ‖fourierCoeff1DC (fun y => F (x, y)) k.2‖ := by
          congr 1; ext x
          rw [norm_mul, show (-2 : ℂ) * Real.pi * Complex.I * (k.1 : ℂ) * (x : ℂ) =
            -2 * Real.pi * Complex.I * (((k.1 : ℝ) * x : ℝ) : ℂ) by push_cast; ring,
            norm_exp_neg_two_pi_I_mul, mul_one]
      _ ≤ ∫ _ in (0 : ℝ)..1, B / (2 * Real.pi * |(k.2 : ℝ)|) ^ r := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_c.norm.intervalIntegrable 0 1) intervalIntegrable_const hinner_bd
      _ = B / (2 * Real.pi * |(k.2 : ℝ)|) ^ r := by simp
  -- Combine k.1 and k.2 bounds using max(|k.1|, |k.2|) ≥ (|k.1| + |k.2|) / 2
  refine ⟨B / Real.pi ^ r, by positivity, fun k hk => ?_⟩
  have hsum_pos : (0 : ℝ) < |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
    by_contra hle; push Not at hle
    have h1 : k.1 = 0 := by
      have : |(k.1 : ℝ)| = 0 := by linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]
      exact Int.cast_eq_zero.mp (abs_eq_zero.mp this)
    have h2 : k.2 = 0 := by
      have : |(k.2 : ℝ)| = 0 := by linarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]
      exact Int.cast_eq_zero.mp (abs_eq_zero.mp this)
    exact hk (Prod.ext h1 h2)
  rw [Real.rpow_neg hsum_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, div_div, ← mul_pow]
  rcases le_or_gt |(k.2 : ℝ)| |(k.1 : ℝ)| with h12 | h21
  · have hk1 : k.1 ≠ 0 := by
      intro h0; simp only [h0, Int.cast_zero, abs_zero] at h12 hsum_pos; linarith [abs_nonneg (k.2 : ℝ)]
    have hge : Real.pi * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ≤ 2 * Real.pi * |(k.1 : ℝ)| := by
      nlinarith [Real.pi_pos]
    exact (hdecay1 k hk1).trans (div_le_div_of_nonneg_left hB_nn (by positivity)
      (pow_le_pow_left₀ (by positivity) hge r))
  · have hk2 : k.2 ≠ 0 := by
      intro h0; simp only [h0, Int.cast_zero, abs_zero] at h21; linarith [abs_nonneg (k.1 : ℝ)]
    have hge : Real.pi * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ≤ 2 * Real.pi * |(k.2 : ℝ)| := by
      nlinarith [Real.pi_pos]
    exact (hdecay2 k hk2).trans (div_le_div_of_nonneg_left hB_nn (by positivity)
      (pow_le_pow_left₀ (by positivity) hge r))

/-- 2D Fourier inversion for `ℤ²`-periodic `C^∞` functions on `Euc 2`. -/
theorem hasSum_fourier2D {f : Euc 2 → ℝ}
    (hf_per : ∀ (θ : Euc 2) (k : Fin 2 → ℤ),
      f (θ + WithLp.toLp 2 (fun i => (k i : ℝ))) = f θ)
    (hf_smooth : ContDiff ℝ ∞ f) (θ : Euc 2) :
    HasSum (fun k : ℤ × ℤ => fourierCoeff2D f k *
      Complex.exp (2 * Real.pi * Complex.I *
        ((k.1 : ℂ) * (θ.ofLp 0 : ℂ) + (k.2 : ℂ) * (θ.ofLp 1 : ℂ))))
      (f θ : ℂ) := by
  set x := θ.ofLp 0
  set y := θ.ofLp 1
  have hθ_eq : θ = WithLp.toLp 2 ![x, y] := (pairToEuc2_apply θ).symm
  -- First show the 2D series is absolutely summable
  obtain ⟨C, hC_nn, hC⟩ := fourierCoeff2D_rapid_decay hf_per hf_smooth 4
  have hsum2D : Summable (fun k : ℤ × ℤ => fourierCoeff2D f k *
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ)))) := by
    have hdom : Summable (fun k : ℤ × ℤ =>
        if k = (0, 0) then ‖fourierCoeff2D f (0, 0)‖
        else C * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-(4 : ℝ))) := by
      have h0 := (summable_prod_inv_rpow (p := 4) (by norm_num)).mul_left C
      refine h0.congr_cofinite ?_
      change ∀ᶠ k : ℤ × ℤ in cofinite, _
      rw [Filter.eventually_cofinite]
      refine (Set.finite_singleton ((0 : ℤ), (0 : ℤ))).subset fun k hk => ?_
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hk ⊢
      by_contra hne
      exact hk (by simp [hne])
    refine Summable.of_norm_bounded hdom fun k => ?_
    rw [norm_mul, show (2 : ℂ) * Real.pi * Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ)) =
      2 * Real.pi * Complex.I * (((k.1 : ℝ) * x + (k.2 : ℝ) * y : ℝ) : ℂ) by push_cast; ring,
      norm_exp_two_pi_I_mul, mul_one]
    by_cases hk : k = (0, 0)
    · simp [hk]
    · simp only [hk, ↓reduceIte]
      simpa using hC k hk
  -- Apply 1D Fourier inversion in y, then in x, and combine via Summable.tsum_prod
  let c : ℤ → ℝ → ℂ := fun k₂ t =>
    ∫ s in (0 : ℝ)..1, (f (WithLp.toLp 2 ![t, s]) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (k₂ : ℂ) * (s : ℂ))
  have hc_inv : ∀ k₂ : ℤ,
      HasSum (fun k₁ : ℤ => fourierCoeff2D f (k₁, k₂) *
        Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * (x : ℂ))) (c k₂ x) := by
    intro k₂
    have hper : ∀ t, c k₂ (t + 1) = c k₂ t := by
      intro t; dsimp only [c]; congr 1; ext s; congr 2
      have := hf_per (WithLp.toLp 2 ![t, s]) ![1, 0]
      convert this using 2; ext i; fin_cases i <;> simp
    have hG : ContDiff ℝ (0 : ℕ) (fun p : ℝ × ℝ =>
        (f (pairToEuc2 p) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k₂ : ℂ) * (p.2 : ℂ))) :=
      (Complex.ofRealCLM.contDiff.comp (hf_smooth.comp contDiff_pairToEuc2) |>.of_le (by simp)).mul
        ((ContDiff.cexp (n := ∞) (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd))).of_le (by simp))
    have hc_cont : Continuous (c k₂) := (contDiff_and_iteratedDeriv_integral_param hG).1.continuous
    have hcoeff : ∀ k₁ : ℤ, fourierCoeff1DC (c k₂) k₁ = fourierCoeff2D f (k₁, k₂) := by
      intro k₁
      unfold fourierCoeff1DC fourierCoeff2D
      congr 1; ext t; dsimp only [c]
      rw [← intervalIntegral.integral_mul_const]
      congr 1; ext s; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hsum_k1 : Summable (fourierCoeff1DC (c k₂)) := by
      have hslice : Summable (fun k₁ : ℤ => fourierCoeff2D f (k₁, k₂) *
          Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (y : ℂ)))) :=
        hsum2D.comp_injective (fun a b h => by simpa using h)
      refine Summable.of_norm ?_
      refine hslice.norm.congr fun k₁ => ?_
      rw [hcoeff, norm_mul,
        show (2 : ℂ) * Real.pi * Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (y : ℂ)) =
          2 * Real.pi * Complex.I * (((k₁ : ℝ) * x + (k₂ : ℝ) * y : ℝ) : ℂ) by push_cast; ring,
        norm_exp_two_pi_I_mul, mul_one]
    simpa [hcoeff] using hasSum_fourier1DC hper hc_cont hsum_k1 x
  -- 1D Fourier inversion in y for f(x, ·)
  let fy : ℝ → ℝ := fun s => f (WithLp.toLp 2 ![x, s])
  have hfy_per : ∀ s, fy (s + 1) = fy s := by
    intro s; dsimp only [fy]
    have := hf_per (WithLp.toLp 2 ![x, s]) ![0, 1]
    convert this using 2; ext i; fin_cases i <;> simp
  have hfy_smooth : ContDiff ℝ ∞ fy :=
    hf_smooth.comp (contDiff_pairToEuc2.comp (contDiff_const.prodMk contDiff_id))
  have hfy_inv := hasSum_fourier1D hfy_per hfy_smooth.continuous
    (summable_fourierCoeff1D_of_contDiff hfy_per (hfy_smooth.of_le (by simp))) y
  -- Compute tsum of the 2D series via tsum_prod'
  have htsum_eq : (∑' k : ℤ × ℤ, fourierCoeff2D f k *
      Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ)))) =
      (f θ : ℂ) := by
    -- Swap summation order to sum over k₁ first, then k₂
    have hsum_swap : Summable (fun p : ℤ × ℤ => fourierCoeff2D f (p.2, p.1) *
        Complex.exp (2 * Real.pi * Complex.I * ((p.2 : ℂ) * (x : ℂ) + (p.1 : ℂ) * (y : ℂ)))) :=
      hsum2D.comp_injective Prod.swap_injective
    have heq_swap : (∑' k : ℤ × ℤ, fourierCoeff2D f k *
        Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * (x : ℂ) + (k.2 : ℂ) * (y : ℂ)))) =
        ∑' k₂ : ℤ, ∑' k₁ : ℤ, fourierCoeff2D f (k₁, k₂) *
          Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (y : ℂ))) := by
      rw [← Equiv.tsum_eq (Equiv.prodComm ℤ ℤ)]
      exact hsum_swap.tsum_prod' fun k₂ => hsum_swap.comp_injective (fun a b h => by simpa using h)
    rw [heq_swap]
    have hinner : ∀ k₂ : ℤ,
        (∑' k₁ : ℤ, fourierCoeff2D f (k₁, k₂) *
          Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (y : ℂ)))) =
        fourierCoeff1D fy k₂ * Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * (y : ℂ)) := by
      intro k₂
      have hfactor : ∀ k₁ : ℤ,
          fourierCoeff2D f (k₁, k₂) *
            Complex.exp (2 * Real.pi * Complex.I * ((k₁ : ℂ) * (x : ℂ) + (k₂ : ℂ) * (y : ℂ))) =
          (fourierCoeff2D f (k₁, k₂) *
            Complex.exp (2 * Real.pi * Complex.I * (k₁ : ℂ) * (x : ℂ))) *
            Complex.exp (2 * Real.pi * Complex.I * (k₂ : ℂ) * (y : ℂ)) := by
        intro k₁; rw [mul_assoc (fourierCoeff2D f (k₁, k₂)), ← Complex.exp_add]; congr 2; ring
      simp_rw [hfactor]
      rw [tsum_mul_right, (hc_inv k₂).tsum_eq]
      rfl
    simp_rw [hinner]
    rw [hfy_inv.tsum_eq]
    dsimp only [fy]
    rw [← hθ_eq]
  rw [← htsum_eq]
  exact hsum2D.hasSum

/-- 2D smooth cohomological equation on `𝕋²`: for Diophantine `freq : Fin 2 → ℝ` and
`ℤ²`-periodic `C^∞` function `f : Euc 2 → ℝ`, there exists a `ℤ²`-periodic `C^∞` function
`v : Euc 2 → ℝ` solving `Df(θ)(freq) = f(θ) - ∫₀¹ ∫₀¹ f`. -/
theorem exists_smooth_cohomological_2D {freq : Fin 2 → ℝ} (hdioph : IsDiophantine freq)
    {f : Euc 2 → ℝ}
    (hf_per : ∀ (θ : Euc 2) (k : Fin 2 → ℤ),
      f (θ + WithLp.toLp 2 (fun i => (k i : ℝ))) = f θ)
    (hf_smooth : ContDiff ℝ ∞ f) :
    let fbar : ℝ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (WithLp.toLp 2 ![x, y])
    ∃ v : Euc 2 → ℝ,
      (∀ (θ : Euc 2) (k : Fin 2 → ℤ),
        v (θ + WithLp.toLp 2 (fun i => (k i : ℝ))) = v θ) ∧
      ContDiff ℝ ∞ v ∧
      ∀ θ : Euc 2, fderiv ℝ v θ (WithLp.toLp 2 freq) = f θ - fbar := by
  intro fbar
  rcases hdioph with ⟨γ, τ, hγ, hτ, hdi⟩
  let ωdot : ℤ × ℤ → ℝ := fun k => (k.1 : ℝ) * freq 0 + (k.2 : ℝ) * freq 1
  have hωdot_lb : ∀ k : ℤ × ℤ, k ≠ (0, 0) →
      γ * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-τ) ≤ |ωdot k| := by
    intro k hk
    let kv : Fin 2 → ℤ := ![k.1, k.2]
    have hkv : kv ≠ 0 := by
      intro h0
      apply hk
      exact Prod.ext (by simpa [kv] using congrFun h0 0) (by simpa [kv] using congrFun h0 1)
    have h := hdi kv hkv
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at h
    simpa [kv, ωdot] using h
  let a : ℤ × ℤ → ℂ := fun k =>
    if k = (0, 0) then 0
    else fourierCoeff2D f k / (2 * Real.pi * Complex.I * (ωdot k : ℂ))
  have ha_summable : ∀ m : ℕ, Summable (fun k : ℤ × ℤ =>
      ‖a k‖ * (2 * Real.pi * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ m) := by
    intro m
    set r : ℕ := m + Nat.ceil τ + 3
    obtain ⟨C, hC_nn, hC⟩ := fourierCoeff2D_rapid_decay hf_per hf_smooth r
    have hdom : Summable (fun k : ℤ × ℤ =>
        if k = (0, 0) then (0 : ℝ)
        else (C * (2 * Real.pi) ^ m / (2 * Real.pi * γ)) *
          (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-(3 : ℝ))) := by
      simpa [mul_ite] using (summable_prod_inv_rpow (p := 3) (by norm_num)).mul_left
        (C * (2 * Real.pi) ^ m / (2 * Real.pi * γ))
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hdom
    by_cases hk : k = (0, 0)
    · simp [a, hk]
    · simp only [a, hk, ↓reduceIte, norm_div]
      have hge1 : (1 : ℝ) ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
        by_contra hlt; push Not at hlt
        have h1 : k.1 = 0 := by
          have := abs_lt.mp (show |(k.1 : ℝ)| < 1 by linarith [abs_nonneg (k.2 : ℝ)])
          have hl : (-1 : ℤ) < k.1 := by exact_mod_cast this.1
          have hr : k.1 < (1 : ℤ) := by exact_mod_cast this.2
          omega
        have h2 : k.2 = 0 := by
          have := abs_lt.mp (show |(k.2 : ℝ)| < 1 by linarith [abs_nonneg (k.1 : ℝ)])
          have hl : (-1 : ℤ) < k.2 := by exact_mod_cast this.1
          have hr : k.2 < (1 : ℤ) := by exact_mod_cast this.2
          omega
        exact hk (Prod.ext h1 h2)
      set S : ℝ := |(k.1 : ℝ)| + |(k.2 : ℝ)|
      have hS_pos : 0 < S := by linarith
      have hnorm_den : ‖(2 : ℂ) * Real.pi * Complex.I * (ωdot k : ℂ)‖ = 2 * Real.pi * |ωdot k| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs]
      rw [hnorm_den]
      have hlb : 2 * Real.pi * γ * S ^ (-τ) ≤ 2 * Real.pi * |ωdot k| := by
        have := hωdot_lb k hk
        nlinarith [Real.pi_pos]
      have hlb_pos : 0 < 2 * Real.pi * γ * S ^ (-τ) := by positivity
      have hdecay := hC k hk
      have hdiv_le : ‖fourierCoeff2D f k‖ / (2 * Real.pi * |ωdot k|) ≤
          (C * S ^ (-(r : ℝ))) / (2 * Real.pi * γ * S ^ (-τ)) :=
        div_le_div₀ (by positivity) hdecay hlb_pos hlb
      calc ‖fourierCoeff2D f k‖ / (2 * Real.pi * |ωdot k|) * (2 * Real.pi * S) ^ m
          ≤ (C * S ^ (-(r : ℝ))) / (2 * Real.pi * γ * S ^ (-τ)) * (2 * Real.pi * S) ^ m := by
            gcongr
        _ = (C * (2 * Real.pi) ^ m / (2 * Real.pi * γ)) * S ^ ((m : ℝ) + τ - (r : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast S m]
            have hS_rpow : S ^ (-(r : ℝ)) / S ^ (-τ) * S ^ (m : ℝ) =
                S ^ ((m : ℝ) + τ - (r : ℝ)) := by
              rw [← Real.rpow_sub hS_pos, ← Real.rpow_add hS_pos]; congr 1; ring
            rw [← hS_rpow]; ring
        _ ≤ (C * (2 * Real.pi) ^ m / (2 * Real.pi * γ)) * S ^ (-(3 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Real.rpow_le_rpow_of_exponent_le hge1 ?_
            have hceil : τ ≤ (Nat.ceil τ : ℝ) := Nat.le_ceil τ
            simp only [r, Nat.cast_add, Nat.cast_ofNat]
            linarith
  -- Define complex solution g(θ) = ∑' k, a k * exp(2πi (k.1 θ₀ + k.2 θ₁))
  let term : ℤ × ℤ → Euc 2 → ℂ := fun k θ =>
    a k * Complex.exp (2 * Real.pi * Complex.I * ((k.1 : ℂ) * (θ.ofLp 0 : ℂ) + (k.2 : ℂ) * (θ.ofLp 1 : ℂ)))
  let g : Euc 2 → ℂ := fun θ => ∑' k : ℤ × ℤ, term k θ
  have hcoord0 : ContDiff ℝ ∞ (fun θ : Euc 2 => (θ.ofLp 0 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
  have hcoord1 : ContDiff ℝ ∞ (fun θ : Euc 2 => (θ.ofLp 1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
  have hexp2D_smooth : ∀ k : ℤ × ℤ, ContDiff ℝ ∞ (fun w : Euc 2 =>
      Complex.exp (2 * Real.pi * Complex.I *
        ((k.1 : ℂ) * (w.ofLp 0 : ℂ) + (k.2 : ℂ) * (w.ofLp 1 : ℂ)))) := fun k =>
    ContDiff.cexp (contDiff_const.mul
      ((contDiff_const.mul hcoord0).add (contDiff_const.mul hcoord1)))
  have hterm_smooth : ∀ k : ℤ × ℤ, ContDiff ℝ ∞ (term k) := fun k =>
    contDiff_const.mul (hexp2D_smooth k)
  have hg_smooth : ContDiff ℝ ∞ g := by
    refine contDiff_tsum (v := fun m k => ‖a k‖ * (2 * Real.pi * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ m)
      hterm_smooth (fun m _ => ha_summable m) ?_
    intro m k θ _
    have hEq : term k = a k • (fun w : Euc 2 => Complex.exp (2 * Real.pi * Complex.I *
        ((k.1 : ℂ) * (w.ofLp 0 : ℂ) + (k.2 : ℂ) * (w.ofLp 1 : ℂ)))) := by
      ext w; simp [term, smul_eq_mul]
    rw [hEq, iteratedFDeriv_const_smul_apply (((hexp2D_smooth k).of_le (by simp)).contDiffAt),
      norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_cexp_2D k m θ) (norm_nonneg _)
  have hg_per : ∀ (θ : Euc 2) (n : Fin 2 → ℤ),
      g (θ + WithLp.toLp 2 (fun i => (n i : ℝ))) = g θ := by
    intro θ n
    dsimp only [g, term]
    congr 1; ext k
    congr 1
    have h0 : (θ + WithLp.toLp 2 (fun i => (n i : ℝ))).ofLp 0 = θ.ofLp 0 + (n 0 : ℝ) := rfl
    have h1 : (θ + WithLp.toLp 2 (fun i => (n i : ℝ))).ofLp 1 = θ.ofLp 1 + (n 1 : ℝ) := rfl
    rw [h0, h1]
    have hsplit : (2 : ℂ) * Real.pi * Complex.I *
        ((k.1 : ℂ) * ((θ.ofLp 0 + (n 0 : ℝ) : ℝ) : ℂ) +
         (k.2 : ℂ) * ((θ.ofLp 1 + (n 1 : ℝ) : ℝ) : ℂ)) =
        2 * Real.pi * Complex.I * ((k.1 : ℂ) * (θ.ofLp 0 : ℂ) + (k.2 : ℂ) * (θ.ofLp 1 : ℂ)) +
        2 * Real.pi * Complex.I * (((k.1 * n 0 + k.2 * n 1 : ℤ) : ℂ)) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, exp_two_pi_I_int, mul_one]
  -- Compute directional derivative of g along WithLp.toLp 2 freq
  have hg_deriv : ∀ θ : Euc 2,
      fderiv ℝ g θ (WithLp.toLp 2 freq) = ((f θ - fbar : ℝ) : ℂ) := by
    intro θ
    let L : ℤ × ℤ → Euc 2 →L[ℝ] ℂ := fun k =>
      (2 * Real.pi * Complex.I * (k.1 : ℂ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))) +
      (2 * Real.pi * Complex.I * (k.2 : ℂ)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2)))
    have hterm_fd : ∀ k θ', HasFDerivAt (term k) (term k θ' • L k) θ' := by
      intro k θ'
      have harg : ∀ w : Euc 2, 2 * Real.pi * Complex.I *
          ((k.1 : ℂ) * (w.ofLp 0 : ℂ) + (k.2 : ℂ) * (w.ofLp 1 : ℂ)) = L k w := by
        intro w
        have hLw : L k w = (2 * Real.pi * Complex.I * (k.1 : ℂ)) * (w.ofLp 0 : ℂ) +
            (2 * Real.pi * Complex.I * (k.2 : ℂ)) * (w.ofLp 1 : ℂ) := by
          simp [L, smul_eq_mul]
        rw [hLw]; ring
      have hcexp : HasFDerivAt (fun w => Complex.exp (L k w))
          (Complex.exp (L k θ') • L k) θ' := by
        have h1 : HasFDerivAt Complex.exp
            ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L k θ'))).restrictScalars ℝ)
            (L k θ') := (Complex.hasDerivAt_exp (L k θ')).hasFDerivAt.restrictScalars ℝ
        have h2 : HasFDerivAt (fun w => Complex.exp (L k w))
            (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (L k θ'))).restrictScalars ℝ).comp (L k)) θ' :=
          h1.comp θ' (L k).hasFDerivAt
        convert h2 using 1
        ext y; simp [smul_eq_mul, mul_comm]
      have hmul := hcexp.const_mul (a k)
      have hEq : term k = fun w => a k * Complex.exp (L k w) := by
        ext w; simp only [term, harg]
      rw [hEq]
      convert hmul using 1
      ext y; simp [smul_eq_mul, mul_assoc]
    have hterm_fd_bd : ∀ k θ',
        ‖term k θ' • L k‖ ≤ ‖a k‖ * (2 * Real.pi * (|(k.1 : ℝ)| + |(k.2 : ℝ)|)) ^ 1 := by
      intro k θ'
      have h1 : ‖fderiv ℝ (term k) θ'‖ = ‖term k θ' • L k‖ := by rw [(hterm_fd k θ').fderiv]
      rw [← h1, ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      have hEq : term k = a k • (fun w : Euc 2 => Complex.exp (2 * Real.pi * Complex.I *
          ((k.1 : ℂ) * (w.ofLp 0 : ℂ) + (k.2 : ℂ) * (w.ofLp 1 : ℂ)))) := by
        ext w; simp [term, smul_eq_mul]
      rw [hEq, iteratedFDeriv_const_smul_apply (((hexp2D_smooth k).of_le (by simp)).contDiffAt),
        norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_cexp_2D k 1 θ') (norm_nonneg _)
    have hterm_sum0 : Summable (fun k => term k 0) := by
      refine Summable.of_norm_bounded (g := fun k => ‖a k‖)
        (by simpa using ha_summable 0) fun k => ?_
      simp [term]
    have hfd_g := hasFDerivAt_tsum (ha_summable 1) hterm_fd hterm_fd_bd hterm_sum0 θ
    rw [hfd_g.fderiv]
    -- Evaluate (∑' k, term k θ • L k) at WithLp.toLp 2 freq
    have hsum_clm : Summable (fun k => term k θ • L k) :=
      Summable.of_norm_bounded (ha_summable 1) (fun k => hterm_fd_bd k θ)
    have heval : (∑' k, term k θ • L k) (WithLp.toLp 2 freq) =
        ∑' k, (term k θ • L k) (WithLp.toLp 2 freq) := by
      let ev : (Euc 2 →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (WithLp.toLp 2 freq)
      exact ev.map_tsum hsum_clm
    rw [heval]
    have hsimpl : ∀ k : ℤ × ℤ, (term k θ • L k) (WithLp.toLp 2 freq) =
        if k = (0, 0) then 0
        else fourierCoeff2D f k * Complex.exp (2 * Real.pi * Complex.I *
          ((k.1 : ℂ) * (θ.ofLp 0 : ℂ) + (k.2 : ℂ) * (θ.ofLp 1 : ℂ))) := by
      intro k
      by_cases hk : k = (0, 0)
      · simp [term, a, hk]
      · simp only [hk, ↓reduceIte]
        have hLk : L k (WithLp.toLp 2 freq) = 2 * Real.pi * Complex.I * (ωdot k : ℂ) := by
          have h1 : L k (WithLp.toLp 2 freq) =
              (2 * Real.pi * Complex.I * (k.1 : ℂ)) * (freq 0 : ℂ) +
              (2 * Real.pi * Complex.I * (k.2 : ℂ)) * (freq 1 : ℂ) := by
            simp [L, smul_eq_mul]
          rw [h1]; simp only [ωdot]; push_cast; ring
        have hsmul_apply : (term k θ • L k) (WithLp.toLp 2 freq) =
            term k θ * (L k (WithLp.toLp 2 freq)) := rfl
        rw [hsmul_apply, hLk]
        simp only [term, a, hk, ↓reduceIte]
        have hω : ωdot k ≠ 0 := by
          have hge : 0 < |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
            by_contra hle; push Not at hle
            have h1 : k.1 = 0 := Int.cast_eq_zero.mp (abs_eq_zero.mp
              (le_antisymm (by linarith [abs_nonneg (k.2 : ℝ)]) (abs_nonneg (k.1 : ℝ))))
            have h2 : k.2 = 0 := Int.cast_eq_zero.mp (abs_eq_zero.mp
              (le_antisymm (by linarith [abs_nonneg (k.1 : ℝ)]) (abs_nonneg (k.2 : ℝ))))
            exact hk (Prod.ext h1 h2)
          have hpos : 0 < γ * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ (-τ) := by positivity
          exact abs_pos.mp (lt_of_lt_of_le hpos (hωdot_lb k hk))
        have hden : (2 : ℂ) * Real.pi * Complex.I * (ωdot k : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
            (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
            (Complex.ofReal_ne_zero.mpr hω)
        have hωC : (ωdot k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
        field_simp [hden, hωC]
    simp_rw [hsimpl]
    have hinv := hasSum_fourier2D hf_per hf_smooth θ
    have h0 : fourierCoeff2D f (0, 0) = (fbar : ℂ) := by
      unfold fourierCoeff2D
      simp only [Int.cast_zero, zero_mul, add_zero, mul_zero, Complex.exp_zero, mul_one]
      have h1 : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, (f (WithLp.toLp 2 ![x, y]) : ℂ)) =
          ((∫ y in (0 : ℝ)..1, f (WithLp.toLp 2 ![x, y]) : ℝ) : ℂ) := fun x =>
        intervalIntegral.integral_ofReal
      simp_rw [h1]
      exact intervalIntegral.integral_ofReal
    have hsub : HasSum (fun k : ℤ × ℤ => if k = (0, 0) then (0 : ℂ)
        else fourierCoeff2D f k * Complex.exp (2 * Real.pi * Complex.I *
          ((k.1 : ℂ) * (θ.ofLp 0 : ℂ) + (k.2 : ℂ) * (θ.ofLp 1 : ℂ))))
        ((f θ : ℂ) - fourierCoeff2D f (0, 0) *
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ℂ) * (θ.ofLp 0 : ℂ) + (0 : ℂ) * (θ.ofLp 1 : ℂ)))) := by
      have hsing := hasSum_ite_eq ((0 : ℤ), (0 : ℤ))
        (fourierCoeff2D f (0, 0) *
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ℂ) * (θ.ofLp 0 : ℂ) + (0 : ℂ) * (θ.ofLp 1 : ℂ))))
      exact (hinv.sub hsing).congr_fun fun k => by by_cases hk : k = (0, 0) <;> simp [hk]
    rw [hsub.tsum_eq, h0]
    simp [Complex.ofReal_sub]
  refine ⟨fun θ => (g θ).re, fun θ k => congrArg Complex.re (hg_per θ k),
    Complex.reCLM.contDiff.comp hg_smooth, fun θ => ?_⟩
  have hcomp : HasFDerivAt (fun w => Complex.reCLM (g w))
      (Complex.reCLM.comp (fderiv ℝ g θ)) θ :=
    Complex.reCLM.hasFDerivAt.comp θ (hg_smooth.differentiable (by simp) θ).hasFDerivAt
  have hv_fd : fderiv ℝ (fun w => (g w).re) θ = Complex.reCLM.comp (fderiv ℝ g θ) := hcomp.fderiv
  rw [hv_fd, ContinuousLinearMap.comp_apply, hg_deriv θ]
  simp

/-! ### 3. Borel-Cantelli Diophantine measure estimates -/

/-- 1D quadratic Diophantine condition with constant `M₀`:
`‖k α‖_ℤ ≥ M₀⁻¹ k⁻²` for all `k ≥ 1`. -/
def IsDioph1D (M₀ α : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → M₀⁻¹ * ((k : ℝ) ^ (-2 : ℝ)) ≤ distInt ((k : ℝ) * α)

lemma distInt_sub_le (x y : ℝ) : |distInt x - distInt y| ≤ |x - y| := by
  have h1 : distInt x ≤ |x - y| + distInt y := by
    calc distInt x ≤ |x - (round y : ℝ)| := distInt_le_abs_sub_int x (round y)
      _ = |(x - y) + (y - (round y : ℝ))| := by ring_nf
      _ ≤ |x - y| + |y - (round y : ℝ)| := abs_add_le _ _
      _ = |x - y| + distInt y := rfl
  have h2 : distInt y ≤ |x - y| + distInt x := by
    calc distInt y ≤ |y - (round x : ℝ)| := distInt_le_abs_sub_int y (round x)
      _ = |(y - x) + (x - (round x : ℝ))| := by ring_nf
      _ ≤ |y - x| + |x - (round x : ℝ)| := abs_add_le _ _
      _ = |x - y| + distInt x := by rw [abs_sub_comm]; rfl
  rw [abs_le]
  constructor <;> linarith

lemma continuous_distInt : Continuous distInt := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε =>
    ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (distInt_sub_le y x) hy

lemma isClosed_isDioph1D (M₀ : ℝ) : IsClosed {α : ℝ | IsDioph1D M₀ α} := by
  have hEq : {α : ℝ | IsDioph1D M₀ α} =
      ⋂ k : ℕ, ⋂ (_ : 1 ≤ k), {α : ℝ | M₀⁻¹ * ((k : ℝ) ^ (-2 : ℝ)) ≤ distInt ((k : ℝ) * α)} := by
    ext α; simp [IsDioph1D]
  rw [hEq]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (continuous_distInt.comp (continuous_const.mul continuous_id))

/-- Lebesgue measure image bound for Lipschitz functions on a subset of `ℝ`. -/
lemma volume_image_le_mul_of_lipschitzOn {f : ℝ → ℝ} {s : Set ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ K * |x - y|) :
    volume (f '' s) ≤ ENNReal.ofReal K * volume s := by
  let Knn : ℝ≥0 := Real.toNNReal K
  have hlip : LipschitzOnWith Knn f s := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_
    simpa [Knn, Real.coe_toNNReal K hK, Real.dist_eq] using hf x hx y hy
  have h := hlip.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [MeasureTheory.hausdorffMeasure_real] at h
  simpa [Knn, Real.rpow_one, ENNReal.ofReal] using h

/-- Measure bound for the bad Diophantine set on a compact interval `[a, b]`:
`volume {α ∈ [a, b] | ∃ k ≥ 1, distInt (k α) < M₀⁻¹ k⁻²} ≤ 4 (b - a + 2) (π² / 6) M₀⁻¹`. -/
theorem volume_badDiophantine_le {a b M₀ : ℝ} (hab : a ≤ b) (hM₀ : 1 ≤ M₀) :
    volume {α ∈ Icc a b | ∃ k : ℕ, 1 ≤ k ∧
      distInt ((k : ℝ) * α) < M₀⁻¹ * ((k : ℝ) ^ (-2 : ℝ))} ≤
      ENNReal.ofReal (4 * (b - a + 2) * (Real.pi ^ 2 / 6) * M₀⁻¹) := by
  have hM₀_pos : 0 < M₀ := by linarith
  let BadK : ℕ → Set ℝ := fun k =>
    if 1 ≤ k then
      {α ∈ Icc a b | distInt ((k : ℝ) * α) < M₀⁻¹ * ((k : ℝ) ^ (-2 : ℝ))}
    else ∅
  have hsub : {α ∈ Icc a b | ∃ k : ℕ, 1 ≤ k ∧
      distInt ((k : ℝ) * α) < M₀⁻¹ * ((k : ℝ) ^ (-2 : ℝ))} ⊆ ⋃ k : ℕ, BadK k := by
    rintro α ⟨hα, k, hk1, hlt⟩
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    simp only [BadK, hk1, ↓reduceIte]
    exact ⟨hα, hlt⟩
  have hBadK_vol : ∀ k : ℕ, volume (BadK k) ≤
      ENNReal.ofReal (2 * (b - a + 2) * M₀⁻¹ * (1 / (k : ℝ) ^ 2)) := by
    intro k
    by_cases hk : 1 ≤ k
    · simp only [BadK, hk, ↓reduceIte]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      set δ : ℝ := M₀⁻¹ * ((k : ℝ) ^ (-2 : ℝ)) with hδ_def
      have hδ_pos : 0 < δ := by positivity
      set mLo : ℤ := ⌈(k : ℝ) * a - 1 / 2⌉
      set mHi : ℤ := ⌊(k : ℝ) * b + 1 / 2⌋
      have hcover : {α ∈ Icc a b | distInt ((k : ℝ) * α) < δ} ⊆
          ⋃ m ∈ Finset.Icc mLo mHi, Ioo (((m : ℝ) - δ) / (k : ℝ)) (((m : ℝ) + δ) / (k : ℝ)) := by
        rintro α ⟨⟨ha, hb⟩, hlt⟩
        set m : ℤ := round ((k : ℝ) * α)
        have hround : |(k : ℝ) * α - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
        have hm_lo : mLo ≤ m := by
          refine Int.ceil_le.mpr ?_
          have h1 : (k : ℝ) * a ≤ (k : ℝ) * α := by nlinarith
          have h2 := (abs_le.mp hround).2
          linarith
        have hm_hi : m ≤ mHi := by
          refine Int.le_floor.mpr ?_
          have h1 : (k : ℝ) * α ≤ (k : ℝ) * b := by nlinarith
          have h2 := (abs_le.mp hround).1
          linarith
        refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩) ?_
        have hdist : |(k : ℝ) * α - (m : ℝ)| < δ := hlt
        rw [abs_lt] at hdist
        refine ⟨?_, ?_⟩
        · rw [div_lt_iff₀ hk_pos]; linarith
        · rw [lt_div_iff₀ hk_pos]; linarith
      calc volume {α ∈ Icc a b | distInt ((k : ℝ) * α) < δ}
          ≤ volume (⋃ m ∈ Finset.Icc mLo mHi,
              Ioo (((m : ℝ) - δ) / (k : ℝ)) (((m : ℝ) + δ) / (k : ℝ))) := measure_mono hcover
        _ ≤ ∑ m ∈ Finset.Icc mLo mHi,
              volume (Ioo (((m : ℝ) - δ) / (k : ℝ)) (((m : ℝ) + δ) / (k : ℝ))) :=
            measure_biUnion_finset_le _ _
        _ = ∑ _m ∈ Finset.Icc mLo mHi, ENNReal.ofReal (2 * δ / (k : ℝ)) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Real.volume_Ioo]
            congr 1; ring
        _ = ((Finset.Icc mLo mHi).card : ℝ≥0∞) * ENNReal.ofReal (2 * δ / (k : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal (((Finset.Icc mLo mHi).card : ℝ) * (2 * δ / (k : ℝ))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (2 * (b - a + 2) * M₀⁻¹ * (1 / (k : ℝ) ^ 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hcard_le : ((Finset.Icc mLo mHi).card : ℝ) ≤ (k : ℝ) * (b - a + 2) := by
              rw [Int.card_Icc]
              have hle_toNat : ((mHi + 1 - mLo).toNat : ℝ) ≤ max ((mHi + 1 - mLo : ℤ) : ℝ) 0 := by
                rcases le_or_gt 0 (mHi + 1 - mLo) with h0 | h0
                · rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
                  exact le_max_left _ _
                · rw [Int.toNat_of_nonpos h0.le, Nat.cast_zero]
                  exact le_max_right _ _
              have hdiff_le : ((mHi + 1 - mLo : ℤ) : ℝ) ≤ (k : ℝ) * (b - a + 2) := by
                push_cast
                have h1 : (mHi : ℝ) ≤ (k : ℝ) * b + 1 / 2 := Int.floor_le _
                have h2 : (k : ℝ) * a - 1 / 2 ≤ (mLo : ℝ) := Int.le_ceil _
                have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
                nlinarith
              exact hle_toNat.trans (max_le hdiff_le (by positivity))
            have hmul : ((Finset.Icc mLo mHi).card : ℝ) * (2 * δ / (k : ℝ)) ≤
                ((k : ℝ) * (b - a + 2)) * (2 * δ / (k : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le (by positivity)
            refine hmul.trans_eq ?_
            simp only [hδ_def]
            rw [Real.rpow_neg hk_pos.le, Real.rpow_two]
            field_simp [hk_pos.ne', hM₀_pos.ne']
    · simp only [BadK, hk, ↓reduceIte, measure_empty]
      exact bot_le
  have hsum_zeta : HasSum (fun k : ℕ => 2 * (b - a + 2) * M₀⁻¹ * (1 / (k : ℝ) ^ 2))
      (2 * (b - a + 2) * M₀⁻¹ * (Real.pi ^ 2 / 6)) :=
    hasSum_zeta_two.mul_left _
  calc volume {α ∈ Icc a b | ∃ k : ℕ, 1 ≤ k ∧
          distInt ((k : ℝ) * α) < M₀⁻¹ * ((k : ℝ) ^ (-2 : ℝ))}
      ≤ volume (⋃ k : ℕ, BadK k) := measure_mono hsub
    _ ≤ ∑' k : ℕ, volume (BadK k) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * (b - a + 2) * M₀⁻¹ * (1 / (k : ℝ) ^ 2)) :=
        tsum_le_tsum hBadK_vol
    _ = ENNReal.ofReal (∑' k : ℕ, 2 * (b - a + 2) * M₀⁻¹ * (1 / (k : ℝ) ^ 2)) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_zeta.summable]
    _ = ENNReal.ofReal (2 * (b - a + 2) * M₀⁻¹ * (Real.pi ^ 2 / 6)) := by
        rw [hsum_zeta.tsum_eq]
    _ ≤ ENNReal.ofReal (4 * (b - a + 2) * (Real.pi ^ 2 / 6) * M₀⁻¹) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hba : 0 ≤ b - a + 2 := by linarith
        have hpi2 : 0 ≤ Real.pi ^ 2 / 6 := by positivity
        have hinv : 0 ≤ M₀⁻¹ := inv_nonneg.mpr hM₀_pos.le
        calc 2 * (b - a + 2) * M₀⁻¹ * (Real.pi ^ 2 / 6)
            = 2 * (b - a + 2) * (Real.pi ^ 2 / 6) * M₀⁻¹ := by ring
          _ ≤ 4 * (b - a + 2) * (Real.pi ^ 2 / 6) * M₀⁻¹ := by gcongr; norm_num

/-- Explicit constant `8 * (b - a + 2)` corollary of `volume_badDiophantine_le`. -/
theorem volume_badDiophantine_le_eight {a b M₀ : ℝ} (hab : a ≤ b) (hM₀ : 1 ≤ M₀) :
    volume {α ∈ Icc a b | ∃ k : ℕ, 1 ≤ k ∧
      distInt ((k : ℝ) * α) < M₀⁻¹ * ((k : ℝ) ^ (-2 : ℝ))} ≤
      ENNReal.ofReal (8 * (b - a + 2) * M₀⁻¹) := by
  refine (volume_badDiophantine_le hab hM₀).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
    have hlt : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hM₀_pos : 0 < M₀ := by linarith
  have hba : 0 ≤ b - a + 2 := by linarith
  have hinv : 0 ≤ M₀⁻¹ := inv_nonneg.mpr hM₀_pos.le
  calc 4 * (b - a + 2) * (Real.pi ^ 2 / 6) * M₀⁻¹
      ≤ 4 * (b - a + 2) * 2 * M₀⁻¹ := by gcongr
    _ = 8 * (b - a + 2) * M₀⁻¹ := by ring

/-- Borel-Cantelli almost-everywhere Diophantine parameter theorem:
if `α_N` approximates a uniformly bi-Lipschitz coordinate `β_N` within `O(N⁻²)` on `[c₁, c₂]`
and has Lipschitz constant `1 + O(N⁻²)` with respect to `β_N` at every `(N^2)`-Diophantine
parameter `c`, then for Lebesgue a.e. `c ∈ [c₁, c₂]`, `α_N c` is `(N^2)`-Diophantine for all
sufficiently large `N`. -/
theorem exists_good_param_ae {c₁ c₂ : ℝ} (hc : c₁ < c₂) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {α β : ℕ → ℝ → ℝ} {l u C_err C_lip : ℝ}
    (hl : 0 < l) (hu : 0 ≤ u) (hCerr : 0 ≤ C_err) (hClip : 0 ≤ C_lip)
    (hα_cont : ∀ N ≥ N₀, ContinuousOn (α N) (Icc c₁ c₂))
    (hβ_lip : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, ∀ c' ∈ Icc c₁ c₂,
      l * |c' - c| ≤ |β N c' - β N c| ∧ |β N c' - β N c| ≤ u * |c' - c|)
    (hαβ : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, |α N c - β N c| ≤ C_err * (N : ℝ) ^ (-2 : ℝ))
    (hα_lip : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, IsDioph1D ((N : ℝ) ^ 2) (α N c) →
      ∀ c' ∈ Icc c₁ c₂,
        |α N c' - α N c| ≤ (1 + C_lip * (N : ℝ) ^ (-2 : ℝ)) * |β N c' - β N c|) :
    ∀ᵐ c ∂(volume.restrict (Icc c₁ c₂)),
      ∃ N₁ : ℕ, ∀ N ≥ N₁, IsDioph1D ((N : ℝ) ^ 2) (α N c) := by
  let Bad : ℕ → Set ℝ := fun N =>
    if N₀ ≤ N then {c ∈ Icc c₁ c₂ | ¬ IsDioph1D ((N : ℝ) ^ 2) (α N c)} else ∅
  -- Prove volume (Bad N) ≤ C_tot * N⁻² for all N
  set C_tot : ℝ := l⁻¹ * (2 * C_err + 8 * (u * (c₂ - c₁) + 2 * C_err + 2) + C_lip * (u * (c₂ - c₁)))
  have hC_tot_nn : 0 ≤ C_tot := by
    have : 0 ≤ c₂ - c₁ := by linarith
    positivity
  have hBad_vol : ∀ N : ℕ, volume (Bad N) ≤ ENNReal.ofReal (C_tot * (1 / (N : ℝ) ^ 2)) := by
    intro N
    by_cases hN : N₀ ≤ N
    · simp only [Bad, hN, ↓reduceIte]
      have hN1 : 1 ≤ N := le_trans hN₀ hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have hNsq_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      have hNinv2 : (N : ℝ) ^ (-2 : ℝ) = 1 / (N : ℝ) ^ 2 := by
        rw [Real.rpow_neg hN_pos.le, Real.rpow_two, one_div]
      have hNinv2_le1 : (N : ℝ) ^ (-2 : ℝ) ≤ 1 := by
        rw [hNinv2, one_div]; exact inv_le_one_of_one_le₀ hNsq_ge1
      have hβ_cont : ContinuousOn (β N) (Icc c₁ c₂) := by
        refine Metric.continuousOn_iff.mpr fun x hx ε hε => ?_
        refine ⟨ε / (u + 1), by positivity, fun y hy hxy => ?_⟩
        rw [Real.dist_eq] at hxy ⊢
        have hbd := (hβ_lip N hN x hx y hy).2
        calc |β N y - β N x| ≤ u * |y - x| := hbd
          _ ≤ (u + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
          _ < (u + 1) * (ε / (u + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
          _ = ε := mul_div_cancel₀ ε (by linarith)
      have hI_nonempty : (Icc c₁ c₂).Nonempty := ⟨c₁, left_mem_Icc.mpr hc.le⟩
      obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn hI_nonempty hβ_cont
      obtain ⟨x_max, hx_max, hmax⟩ := isCompact_Icc.exists_isMaxOn hI_nonempty hβ_cont
      set aN : ℝ := β N x_min
      set bN : ℝ := β N x_max
      have hab : aN ≤ bN := hmin hx_max
      have hwidth_le : bN - aN ≤ u * (c₂ - c₁) := by
        have h1 := (hβ_lip N hN x_min hx_min x_max hx_max).2
        have h2 : |x_max - x_min| ≤ c₂ - c₁ := by
          rw [abs_le]; constructor <;> linarith [hx_min.1, hx_min.2, hx_max.1, hx_max.2]
        calc bN - aN = |β N x_max - β N x_min| := (abs_of_nonneg (sub_nonneg.mpr hab)).symm
          _ ≤ u * |x_max - x_min| := h1
          _ ≤ u * (c₂ - c₁) := mul_le_mul_of_nonneg_left h2 hu
      have hβ_img : β N '' Icc c₁ c₂ = Icc aN bN := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨hmin hx, hmax hx⟩
        · intro hy
          have hsub_uIcc : uIcc x_min x_max ⊆ Icc c₁ c₂ :=
            uIcc_subset_Icc hx_min hx_max
          have hcont_u : ContinuousOn (β N) (uIcc x_min x_max) := hβ_cont.mono hsub_uIcc
          obtain ⟨x, hx, hxy⟩ := intermediate_value_uIcc hcont_u (Icc_subset_uIcc hy)
          exact ⟨x, hsub_uIcc hx, hxy⟩
      -- Good_N is compact, hence Good_β = β N '' Good_N is compact (and measurable)
      let GoodN : Set ℝ := {c ∈ Icc c₁ c₂ | IsDioph1D ((N : ℝ) ^ 2) (α N c)}
      have hGoodN_closed : IsClosed GoodN := by
        have hpre : GoodN = Icc c₁ c₂ ∩ (α N) ⁻¹' {y | IsDioph1D ((N : ℝ) ^ 2) y} := rfl
        rw [hpre]
        exact (hα_cont N hN).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_isDioph1D _)
      have hGoodN_compact : IsCompact GoodN :=
        isCompact_Icc.of_isClosed_subset hGoodN_closed (fun _ hx => hx.1)
      let Goodβ : Set ℝ := β N '' GoodN
      have hGoodβ_compact : IsCompact Goodβ :=
        hGoodN_compact.image_of_continuousOn (hβ_cont.mono fun _ hx => hx.1)
      have hGoodβ_sub : Goodβ ⊆ Icc aN bN := by
        rw [← hβ_img]; exact Set.image_mono fun _ hx => hx.1
      -- Inverse of β N on Icc c₁ c₂
      have hβ_inj : Set.InjOn (β N) (Icc c₁ c₂) := by
        intro x hx y hy hxy
        have h0 := (hβ_lip N hN x hx y hy).1
        rw [hxy, sub_self, abs_zero] at h0
        have : |y - x| = 0 := le_antisymm (by nlinarith) (abs_nonneg _)
        linarith [abs_eq_zero.mp this]
      let β_inv : ℝ → ℝ := Function.invFunOn (β N) (Icc c₁ c₂)
      have hβ_inv_mem : ∀ y ∈ Icc aN bN, β_inv y ∈ Icc c₁ c₂ ∧ β N (β_inv y) = y := by
        intro y hy
        rw [← hβ_img] at hy
        exact ⟨Function.invFunOn_mem hy, Function.invFunOn_eq hy⟩
      have hβ_inv_lip : ∀ y₁ ∈ Icc aN bN, ∀ y₂ ∈ Icc aN bN,
          |β_inv y₁ - β_inv y₂| ≤ l⁻¹ * |y₁ - y₂| := by
        intro y₁ hy₁ y₂ hy₂
        obtain ⟨hx₁, heq₁⟩ := hβ_inv_mem y₁ hy₁
        obtain ⟨hx₂, heq₂⟩ := hβ_inv_mem y₂ hy₂
        have h1 := (hβ_lip N hN (β_inv y₂) hx₂ (β_inv y₁) hx₁).1
        rw [heq₁, heq₂] at h1
        rw [inv_mul_eq_div, le_div_iff₀' hl]
        exact h1
      -- Bound volume (Bad N) via volume (Icc aN bN \ Goodβ)
      have hBad_img : {c ∈ Icc c₁ c₂ | ¬ IsDioph1D ((N : ℝ) ^ 2) (α N c)} ⊆
          β_inv '' (Icc aN bN \ Goodβ) := by
        rintro c ⟨hc_mem, hnot⟩
        refine ⟨β N c, ⟨?_, ?_⟩, ?_⟩
        · rw [← hβ_img]; exact ⟨c, hc_mem, rfl⟩
        · rintro ⟨c', ⟨hc'_mem, hc'_good⟩, hEq⟩
          have hcc' : c' = c := hβ_inj hc'_mem hc_mem hEq
          exact hnot (hcc' ▸ hc'_good)
        · obtain ⟨hx, hEq⟩ := hβ_inv_mem (β N c) (by rw [← hβ_img]; exact ⟨c, hc_mem, rfl⟩)
          exact hβ_inj hx hc_mem hEq
      have hvol_Bad_le : volume {c ∈ Icc c₁ c₂ | ¬ IsDioph1D ((N : ℝ) ^ 2) (α N c)} ≤
          ENNReal.ofReal l⁻¹ * volume (Icc aN bN \ Goodβ) := by
        calc volume {c ∈ Icc c₁ c₂ | ¬ IsDioph1D ((N : ℝ) ^ 2) (α N c)}
            ≤ volume (β_inv '' (Icc aN bN \ Goodβ)) := measure_mono hBad_img
          _ ≤ ENNReal.ofReal l⁻¹ * volume (Icc aN bN \ Goodβ) :=
              volume_image_le_mul_of_lipschitzOn (inv_nonneg.mpr hl.le)
                (fun y₁ hy₁ y₂ hy₂ => hβ_inv_lip y₁ hy₁.1 y₂ hy₂.1)
      -- Now bound volume (Icc aN bN \ Goodβ) using inner interval and α N '' GoodN
      set δ : ℝ := C_err * (N : ℝ) ^ (-2 : ℝ)
      let I_inner : Set ℝ := Icc (aN + δ) (bN - δ)
      let I_outer : Set ℝ := Icc (aN - δ) (bN + δ)
      have hinner_sub : I_inner ⊆
          (α N '' GoodN) ∪ {y ∈ I_outer | ∃ k : ℕ, 1 ≤ k ∧
            distInt ((k : ℝ) * y) < ((N : ℝ) ^ 2)⁻¹ * ((k : ℝ) ^ (-2 : ℝ))} := by
        intro y hy
        have hα_min : α N x_min ≤ aN + δ := by
          have := (abs_le.mp (hαβ N hN x_min hx_min)).2; linarith
        have hα_max : bN - δ ≤ α N x_max := by
          have := (abs_le.mp (hαβ N hN x_max hx_max)).1; linarith
        have hy_range : y ∈ Icc (α N x_min) (α N x_max) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hsub_uIcc : uIcc x_min x_max ⊆ Icc c₁ c₂ := uIcc_subset_Icc hx_min hx_max
        obtain ⟨c, hc_u, hαc⟩ :=
          intermediate_value_uIcc ((hα_cont N hN).mono hsub_uIcc) (Icc_subset_uIcc hy_range)
        have hc_mem : c ∈ Icc c₁ c₂ := hsub_uIcc hc_u
        by_cases hgood : IsDioph1D ((N : ℝ) ^ 2) (α N c)
        · left; exact ⟨c, ⟨hc_mem, hgood⟩, hαc⟩
        · right
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have h1 := (abs_le.mp (hαβ N hN c hc_mem)).1
            have h2 : aN ≤ β N c := hmin hc_mem
            linarith
          · have h1 := (abs_le.mp (hαβ N hN c hc_mem)).2
            have h2 : β N c ≤ bN := hmax hc_mem
            linarith
          · unfold IsDioph1D at hgood
            push Not at hgood
            rw [← hαc]; exact hgood
      -- Measure of α N '' GoodN is at most (1 + C_lip N⁻²) * volume Goodβ
      have hα_img_eq : α N '' GoodN = (α N ∘ β_inv) '' Goodβ := by
        ext y
        constructor
        · rintro ⟨c, hc_g, rfl⟩
          refine ⟨β N c, ⟨c, hc_g, rfl⟩, ?_⟩
          simp only [Function.comp_apply]
          obtain ⟨hx, hEq⟩ := hβ_inv_mem (β N c) (by rw [← hβ_img]; exact ⟨c, hc_g.1, rfl⟩)
          rw [hβ_inj hx hc_g.1 hEq]
        · rintro ⟨z, ⟨c, hc_g, rfl⟩, rfl⟩
          refine ⟨c, hc_g, ?_⟩
          simp only [Function.comp_apply]
          obtain ⟨hx, hEq⟩ := hβ_inv_mem (β N c) (by rw [← hβ_img]; exact ⟨c, hc_g.1, rfl⟩)
          rw [hβ_inj hx hc_g.1 hEq]
      have hvol_Good_img : volume (α N '' GoodN) ≤
          ENNReal.ofReal (1 + C_lip * (N : ℝ) ^ (-2 : ℝ)) * volume Goodβ := by
        rw [hα_img_eq]
        refine volume_image_le_mul_of_lipschitzOn (by positivity) fun y₁ hy₁ y₂ hy₂ => ?_
        rcases hy₁ with ⟨c₁', hc₁', rfl⟩
        rcases hy₂ with ⟨c₂', hc₂', rfl⟩
        simp only [Function.comp_apply]
        obtain ⟨hx₁, hEq₁⟩ := hβ_inv_mem (β N c₁') (by rw [← hβ_img]; exact ⟨c₁', hc₁'.1, rfl⟩)
        obtain ⟨hx₂, hEq₂⟩ := hβ_inv_mem (β N c₂') (by rw [← hβ_img]; exact ⟨c₂', hc₂'.1, rfl⟩)
        rw [hβ_inj hx₁ hc₁'.1 hEq₁, hβ_inj hx₂ hc₂'.1 hEq₂]
        have h := hα_lip N hN c₂' hc₂'.1 hc₂'.2 c₁' hc₁'.1
        exact h
      -- Measure of bad Diophantine set on I_outer
      have hvol_dioph := volume_badDiophantine_le_eight (a := aN - δ) (b := bN + δ)
        (M₀ := (N : ℝ) ^ 2) (by linarith [show 0 ≤ δ by positivity]) hNsq_ge1
      have hvol_dioph' : volume {y ∈ I_outer | ∃ k : ℕ, 1 ≤ k ∧
            distInt ((k : ℝ) * y) < ((N : ℝ) ^ 2)⁻¹ * ((k : ℝ) ^ (-2 : ℝ))} ≤
          ENNReal.ofReal (8 * (u * (c₂ - c₁) + 2 * C_err + 2) * (N : ℝ) ^ (-2 : ℝ)) := by
        refine hvol_dioph.trans (ENNReal.ofReal_le_ofReal ?_)
        have hδ_le : δ ≤ C_err := by
          calc δ = C_err * (N : ℝ) ^ (-2 : ℝ) := rfl
            _ ≤ C_err * 1 := mul_le_mul_of_nonneg_left hNinv2_le1 hCerr
            _ = C_err := mul_one _
        have hinv_eq : ((N : ℝ) ^ 2)⁻¹ = (N : ℝ) ^ (-2 : ℝ) := by
          rw [hNinv2, one_div]
        rw [hinv_eq]
        have hfac : bN + δ - (aN - δ) + 2 ≤ u * (c₂ - c₁) + 2 * C_err + 2 := by linarith
        nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ (-2 : ℝ) by positivity]
      -- Combine via ENNReal.toReal arithmetic
      have hGoodβ_fin : volume Goodβ ≠ ⊤ :=
        (measure_mono hGoodβ_sub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) |>.ne
      have hIβ_fin : volume (Icc aN bN) ≠ ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne
      have hdiff_eq : (volume (Icc aN bN \ Goodβ)).toReal =
          (bN - aN) - (volume Goodβ).toReal := by
        rw [measure_sdiff hGoodβ_sub hGoodβ_compact.measurableSet.nullMeasurableSet hGoodβ_fin,
          ENNReal.toReal_sub_of_le (measure_mono hGoodβ_sub) hIβ_fin,
          Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      have hGoodβ_le : (volume Goodβ).toReal ≤ u * (c₂ - c₁) := by
        have h1 : (volume Goodβ).toReal ≤ (volume (Icc aN bN)).toReal :=
          ENNReal.toReal_mono hIβ_fin (measure_mono hGoodβ_sub)
        rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h1
        exact h1.trans hwidth_le
      have hvol_ineq : volume I_inner ≤
          ENNReal.ofReal (1 + C_lip * (N : ℝ) ^ (-2 : ℝ)) * volume Goodβ +
          ENNReal.ofReal (8 * (u * (c₂ - c₁) + 2 * C_err + 2) * (N : ℝ) ^ (-2 : ℝ)) := by
        calc volume I_inner
            ≤ volume ((α N '' GoodN) ∪ {y ∈ I_outer | ∃ k : ℕ, 1 ≤ k ∧
                distInt ((k : ℝ) * y) < ((N : ℝ) ^ 2)⁻¹ * ((k : ℝ) ^ (-2 : ℝ))}) :=
              measure_mono hinner_sub
          _ ≤ volume (α N '' GoodN) + volume {y ∈ I_outer | ∃ k : ℕ, 1 ≤ k ∧
                distInt ((k : ℝ) * y) < ((N : ℝ) ^ 2)⁻¹ * ((k : ℝ) ^ (-2 : ℝ))} :=
              measure_union_le _ _
          _ ≤ ENNReal.ofReal (1 + C_lip * (N : ℝ) ^ (-2 : ℝ)) * volume Goodβ +
              ENNReal.ofReal (8 * (u * (c₂ - c₁) + 2 * C_err + 2) * (N : ℝ) ^ (-2 : ℝ)) :=
              add_le_add hvol_Good_img hvol_dioph'
      have hrhs_ne_top : ENNReal.ofReal (1 + C_lip * (N : ℝ) ^ (-2 : ℝ)) * volume Goodβ +
          ENNReal.ofReal (8 * (u * (c₂ - c₁) + 2 * C_err + 2) * (N : ℝ) ^ (-2 : ℝ)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGoodβ_fin,
          ENNReal.ofReal_ne_top⟩
      have hc_diff_nn : 0 ≤ c₂ - c₁ := by linarith
      have hrhs2_nn : 0 ≤ 8 * (u * (c₂ - c₁) + 2 * C_err + 2) * (N : ℝ) ^ (-2 : ℝ) := by positivity
      have htoReal := ENNReal.toReal_mono hrhs_ne_top hvol_ineq
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hGoodβ_fin)
          ENNReal.ofReal_ne_top,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal hrhs2_nn,
        Real.volume_Icc] at htoReal
      have hinner_lb : (bN - aN) - 2 * δ ≤ (ENNReal.ofReal ((bN - δ) - (aN + δ))).toReal := by
        rcases le_or_gt 0 ((bN - δ) - (aN + δ)) with h0 | h0
        · rw [ENNReal.toReal_ofReal h0]; linarith
        · rw [ENNReal.ofReal_of_nonpos h0.le, ENNReal.toReal_zero]; linarith
      have hdiff_bd : (volume (Icc aN bN \ Goodβ)).toReal ≤
          (2 * C_err + 8 * (u * (c₂ - c₁) + 2 * C_err + 2) + C_lip * (u * (c₂ - c₁))) *
            (N : ℝ) ^ (-2 : ℝ) := by
        have h1 : (bN - aN) - (volume Goodβ).toReal ≤
            2 * δ + C_lip * (N : ℝ) ^ (-2 : ℝ) * (volume Goodβ).toReal +
            8 * (u * (c₂ - c₁) + 2 * C_err + 2) * (N : ℝ) ^ (-2 : ℝ) := by
          linarith
        have h2 : C_lip * (N : ℝ) ^ (-2 : ℝ) * (volume Goodβ).toReal ≤
            C_lip * (N : ℝ) ^ (-2 : ℝ) * (u * (c₂ - c₁)) :=
          mul_le_mul_of_nonneg_left hGoodβ_le (by positivity)
        rw [hdiff_eq]
        dsimp only [δ] at h1
        linarith
      have hdiff_fin : volume (Icc aN bN \ Goodβ) ≠ ⊤ :=
        (measure_mono Set.sdiff_subset).trans_lt (lt_top_iff_ne_top.mpr hIβ_fin) |>.ne
      calc volume {c ∈ Icc c₁ c₂ | ¬ IsDioph1D ((N : ℝ) ^ 2) (α N c)}
          ≤ ENNReal.ofReal l⁻¹ * volume (Icc aN bN \ Goodβ) := hvol_Bad_le
        _ = ENNReal.ofReal (l⁻¹ * (volume (Icc aN bN \ Goodβ)).toReal) := by
            rw [ENNReal.ofReal_mul (inv_nonneg.mpr hl.le), ENNReal.ofReal_toReal hdiff_fin]
        _ ≤ ENNReal.ofReal (C_tot * (1 / (N : ℝ) ^ 2)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← hNinv2]
            calc l⁻¹ * (volume (Icc aN bN \ Goodβ)).toReal
                ≤ l⁻¹ * ((2 * C_err + 8 * (u * (c₂ - c₁) + 2 * C_err + 2) +
                    C_lip * (u * (c₂ - c₁))) * (N : ℝ) ^ (-2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hdiff_bd (inv_nonneg.mpr hl.le)
              _ = C_tot * (N : ℝ) ^ (-2 : ℝ) := by simp only [C_tot]; ring
    · simp only [Bad, hN, ↓reduceIte, measure_empty]
      exact bot_le
  -- Apply first Borel-Cantelli lemma: ∑' N, volume (Bad N) < ⊤
  have hsum_fin : ∑' N : ℕ, volume (Bad N) ≠ ⊤ := by
    have hsum_real : Summable (fun N : ℕ => C_tot * (1 / (N : ℝ) ^ 2)) :=
      hasSum_zeta_two.summable.mul_left C_tot
    have hle : ∑' N : ℕ, volume (Bad N) ≤
        ENNReal.ofReal (∑' N : ℕ, C_tot * (1 / (N : ℝ) ^ 2)) := by
      calc ∑' N : ℕ, volume (Bad N)
          ≤ ∑' N : ℕ, ENNReal.ofReal (C_tot * (1 / (N : ℝ) ^ 2)) :=
            tsum_le_tsum hBad_vol
        _ = ENNReal.ofReal (∑' N : ℕ, C_tot * (1 / (N : ℝ) ^ 2)) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) hsum_real]
    exact (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
  have hlimsup0 : volume (limsup Bad atTop) = 0 :=
    MeasureTheory.measure_limsup_atTop_eq_zero hsum_fin
  -- Translate to ae on volume.restrict (Icc c₁ c₂)
  rw [ae_restrict_iff' measurableSet_Icc]
  have hzero : volume {c | ¬ (c ∈ Icc c₁ c₂ → ∃ N₁ : ℕ, ∀ N ≥ N₁, IsDioph1D ((N : ℝ) ^ 2) (α N c))} = 0 := by
    refine measure_mono_null ?_ hlimsup0
    intro c hc_bad
    simp only [Set.mem_ofPred_eq, not_imp, not_exists, not_forall] at hc_bad
    rcases hc_bad with ⟨hc_mem, hinf⟩
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
    intro k
    obtain ⟨N, hNk, hnot⟩ := hinf (max k N₀)
    refine ⟨N, le_trans (le_max_left _ _) hNk, ?_⟩
    simp only [Bad, le_trans (le_max_right _ _) hNk, ↓reduceIte]
    exact ⟨hc_mem, hnot⟩
  exact mem_ae_iff.mpr hzero

/-- Paired Borel-Cantelli almost-everywhere theorem for TWO simultaneous parameter sequences
`(α₁, β₁)` and `(α₂, β₂)`. -/
theorem exists_good_param_ae_pair {c₁ c₂ : ℝ} (hc : c₁ < c₂) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {α₁ β₁ α₂ β₂ : ℕ → ℝ → ℝ} {l u C_err C_lip : ℝ}
    (hl : 0 < l) (hu : 0 ≤ u) (hCerr : 0 ≤ C_err) (hClip : 0 ≤ C_lip)
    (hα₁_cont : ∀ N ≥ N₀, ContinuousOn (α₁ N) (Icc c₁ c₂))
    (hβ₁_lip : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, ∀ c' ∈ Icc c₁ c₂,
      l * |c' - c| ≤ |β₁ N c' - β₁ N c| ∧ |β₁ N c' - β₁ N c| ≤ u * |c' - c|)
    (hαβ₁ : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, |α₁ N c - β₁ N c| ≤ C_err * (N : ℝ) ^ (-2 : ℝ))
    (hα₁_lip : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, IsDioph1D ((N : ℝ) ^ 2) (α₁ N c) →
      ∀ c' ∈ Icc c₁ c₂,
        |α₁ N c' - α₁ N c| ≤ (1 + C_lip * (N : ℝ) ^ (-2 : ℝ)) * |β₁ N c' - β₁ N c|)
    (hα₂_cont : ∀ N ≥ N₀, ContinuousOn (α₂ N) (Icc c₁ c₂))
    (hβ₂_lip : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, ∀ c' ∈ Icc c₁ c₂,
      l * |c' - c| ≤ |β₂ N c' - β₂ N c| ∧ |β₂ N c' - β₂ N c| ≤ u * |c' - c|)
    (hαβ₂ : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, |α₂ N c - β₂ N c| ≤ C_err * (N : ℝ) ^ (-2 : ℝ))
    (hα₂_lip : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, IsDioph1D ((N : ℝ) ^ 2) (α₂ N c) →
      ∀ c' ∈ Icc c₁ c₂,
        |α₂ N c' - α₂ N c| ≤ (1 + C_lip * (N : ℝ) ^ (-2 : ℝ)) * |β₂ N c' - β₂ N c|) :
    ∀ᵐ c ∂(volume.restrict (Icc c₁ c₂)),
      ∃ N₁ : ℕ, ∀ N ≥ N₁,
        IsDioph1D ((N : ℝ) ^ 2) (α₁ N c) ∧ IsDioph1D ((N : ℝ) ^ 2) (α₂ N c) := by
  have h1 := exists_good_param_ae hc hN₀ hl hu hCerr hClip hα₁_cont hβ₁_lip hαβ₁ hα₁_lip
  have h2 := exists_good_param_ae hc hN₀ hl hu hCerr hClip hα₂_cont hβ₂_lip hαβ₂ hα₂_lip
  filter_upwards [h1, h2] with c ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
  exact ⟨max N₁ N₂, fun N hN =>
    ⟨hN₁ N (le_trans (le_max_left _ _) hN), hN₂ N (le_trans (le_max_right _ _) hN)⟩⟩

/-- Existence of at least one parameter `c ∈ [c₁, c₂]` that is eventually `(N^2)`-Diophantine
for both sequences simultaneously. -/
theorem exists_good_param_pair {c₁ c₂ : ℝ} (hc : c₁ < c₂) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    {α₁ β₁ α₂ β₂ : ℕ → ℝ → ℝ} {l u C_err C_lip : ℝ}
    (hl : 0 < l) (hu : 0 ≤ u) (hCerr : 0 ≤ C_err) (hClip : 0 ≤ C_lip)
    (hα₁_cont : ∀ N ≥ N₀, ContinuousOn (α₁ N) (Icc c₁ c₂))
    (hβ₁_lip : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, ∀ c' ∈ Icc c₁ c₂,
      l * |c' - c| ≤ |β₁ N c' - β₁ N c| ∧ |β₁ N c' - β₁ N c| ≤ u * |c' - c|)
    (hαβ₁ : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, |α₁ N c - β₁ N c| ≤ C_err * (N : ℝ) ^ (-2 : ℝ))
    (hα₁_lip : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, IsDioph1D ((N : ℝ) ^ 2) (α₁ N c) →
      ∀ c' ∈ Icc c₁ c₂,
        |α₁ N c' - α₁ N c| ≤ (1 + C_lip * (N : ℝ) ^ (-2 : ℝ)) * |β₁ N c' - β₁ N c|)
    (hα₂_cont : ∀ N ≥ N₀, ContinuousOn (α₂ N) (Icc c₁ c₂))
    (hβ₂_lip : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, ∀ c' ∈ Icc c₁ c₂,
      l * |c' - c| ≤ |β₂ N c' - β₂ N c| ∧ |β₂ N c' - β₂ N c| ≤ u * |c' - c|)
    (hαβ₂ : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, |α₂ N c - β₂ N c| ≤ C_err * (N : ℝ) ^ (-2 : ℝ))
    (hα₂_lip : ∀ N ≥ N₀, ∀ c ∈ Icc c₁ c₂, IsDioph1D ((N : ℝ) ^ 2) (α₂ N c) →
      ∀ c' ∈ Icc c₁ c₂,
        |α₂ N c' - α₂ N c| ≤ (1 + C_lip * (N : ℝ) ^ (-2 : ℝ)) * |β₂ N c' - β₂ N c|) :
    ∃ c ∈ Icc c₁ c₂, ∃ N₁ : ℕ, ∀ N ≥ N₁,
      IsDioph1D ((N : ℝ) ^ 2) (α₁ N c) ∧ IsDioph1D ((N : ℝ) ^ 2) (α₂ N c) := by
  have hae := exists_good_param_ae_pair hc hN₀ hl hu hCerr hClip
    hα₁_cont hβ₁_lip hαβ₁ hα₁_lip hα₂_cont hβ₂_lip hαβ₂ hα₂_lip
  have hpos : volume.restrict (Icc c₁ c₂) (Icc c₁ c₂) ≠ 0 := by
    rw [Measure.restrict_apply_self, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc)).ne'
  have hfreq : ∃ᶠ c in ae (volume.restrict (Icc c₁ c₂)),
      c ∈ Icc c₁ c₂ ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
        IsDioph1D ((N : ℝ) ^ 2) (α₁ N c) ∧ IsDioph1D ((N : ℝ) ^ 2) (α₂ N c) := by
    have hmem : ∀ᵐ c ∂(volume.restrict (Icc c₁ c₂)), c ∈ Icc c₁ c₂ :=
      ae_restrict_mem measurableSet_Icc
    have hall : ∀ᵐ c ∂(volume.restrict (Icc c₁ c₂)),
        c ∈ Icc c₁ c₂ ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
          IsDioph1D ((N : ℝ) ^ 2) (α₁ N c) ∧ IsDioph1D ((N : ℝ) ^ 2) (α₂ N c) :=
      hmem.and hae
    have hne : (ae (volume.restrict (Icc c₁ c₂))).NeBot := by
      rw [MeasureTheory.ae_neBot]
      intro h0
      apply hpos
      rw [h0]; simp
    exact hall.frequently
  obtain ⟨c, hc_mem, hN₁⟩ := hfreq.exists
  exact ⟨c, hc_mem, hN₁⟩

/-! ### 4. Derivative interpolation, weighted chain rule, and KAM linearization -/

/-! #### 4.1 Leibniz rule, inverse regularity, and degree-1 circle lift inverses -/

/-- Leibniz rule for `iteratedDeriv n (f * g)` on `ℝ`. -/
lemma iteratedDeriv_mul_eq {n : ℕ} {f g : ℝ → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (x : ℝ) :
    iteratedDeriv n (fun t => f t * g t) x =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos n)
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_pos n)
    have hfn : ContDiff ℝ n f := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hgn : ContDiff ℝ n g := hg.of_le (by exact_mod_cast Nat.le_succ n)
    have hf' : ContDiff ℝ n (deriv f) :=
      ((contDiff_succ_iff_deriv (n := (n : ℕ∞))).mp (by simpa using hf)).2.2
    have hg' : ContDiff ℝ n (deriv g) :=
      ((contDiff_succ_iff_deriv (n := (n : ℕ∞))).mp (by simpa using hg)).2.2
    have hderiv_mul : deriv (fun t => f t * g t) =
        fun t => deriv f t * g t + f t * deriv g t := by
      ext t
      exact deriv_mul (hf1.differentiable one_ne_zero t) (hg1.differentiable one_ne_zero t)
    rw [iteratedDeriv_succ', hderiv_mul]
    have hcd1 : ContDiff ℝ n (fun t => deriv f t * g t) := hf'.mul hgn
    have hcd2 : ContDiff ℝ n (fun t => f t * deriv g t) := hfn.mul hg'
    rw [iteratedDeriv_fun_add hcd1.contDiffAt hcd2.contDiffAt, ih hf' hgn, ih hfn hg']
    -- Simplify iteratedDeriv i (deriv f) = iteratedDeriv (i + 1) f and combine via Pascal's rule
    simp_rw [← iteratedDeriv_succ']
    have hsplit1 : (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv (i + 1) f x * iteratedDeriv (n - i) g x) =
        (∑ j ∈ Finset.range n,
          (n.choose j : ℝ) * iteratedDeriv (j + 1) f x * iteratedDeriv (n - j) g x) +
        iteratedDeriv (n + 1) f x * g x := by
      rw [Finset.sum_range_succ]
      simp
    have hsplit2 : (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i + 1) g x) =
        f x * iteratedDeriv (n + 1) g x +
        ∑ j ∈ Finset.range n,
          (n.choose (j + 1) : ℝ) * iteratedDeriv (j + 1) f x * iteratedDeriv (n - j) g x := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := Finset.mem_range.mp hj
      have hsub : n - (j + 1) + 1 = n - j := by omega
      rw [hsub]
    have hrhs : (∑ i ∈ Finset.range (n + 2),
        ((n + 1).choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n + 1 - i) g x) =
        f x * iteratedDeriv (n + 1) g x +
        (∑ j ∈ Finset.range n,
          ((n + 1).choose (j + 1) : ℝ) * iteratedDeriv (j + 1) f x * iteratedDeriv (n - j) g x) +
        iteratedDeriv (n + 1) f x * g x := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
        Nat.choose_self, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
      ring
    rw [hsplit1, hsplit2, hrhs]
    have hcomb : (∑ j ∈ Finset.range n,
        (n.choose j : ℝ) * iteratedDeriv (j + 1) f x * iteratedDeriv (n - j) g x) +
        (∑ j ∈ Finset.range n,
          (n.choose (j + 1) : ℝ) * iteratedDeriv (j + 1) f x * iteratedDeriv (n - j) g x) =
        ∑ j ∈ Finset.range n,
          ((n + 1).choose (j + 1) : ℝ) * iteratedDeriv (j + 1) f x * iteratedDeriv (n - j) g x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    linarith

/-- Global inverse of a `C^1` degree-1 circle lift with derivative `≥ 1/2`. -/
lemma exists_inv_of_degree_one_deriv_ge_half {h : ℝ → ℝ} (hh_c1 : ContDiff ℝ 1 h)
    (hh_per : ∀ u, h (u + 1) = h u + 1) (hh_deriv : ∀ u, (1 : ℝ) / 2 ≤ deriv h u) :
    ∃ h_inv : ℝ → ℝ,
      (∀ u, h_inv (h u) = u) ∧
      (∀ v, h (h_inv v) = v) ∧
      StrictMono h ∧
      StrictMono h_inv ∧
      Continuous h_inv ∧
      (∀ v, h_inv (v + 1) = h_inv v + 1) ∧
      (∀ v₁ v₂, |h_inv v₁ - h_inv v₂| ≤ 2 * |v₁ - v₂|) := by
  have hh_diff : Differentiable ℝ h := hh_c1.differentiable one_ne_zero
  have hh_lb : ∀ u₁ u₂ : ℝ, u₁ ≤ u₂ → (1 / 2 : ℝ) * (u₂ - u₁) ≤ h u₂ - h u₁ := by
    intro u₁ u₂ hu
    rcases eq_or_lt_of_le hu with rfl | hlt
    · simp
    · obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope h hlt hh_c1.continuous.continuousOn
        hh_diff.differentiableOn
      have hpos : 0 < u₂ - u₁ := sub_pos.mpr hlt
      have h1 := hh_deriv c
      rw [hc, le_div_iff₀ hpos] at h1
      linarith
  have hh_mono : StrictMono h := by
    intro u₁ u₂ hlt
    have := hh_lb u₁ u₂ hlt.le
    linarith
  have hadd_int : ∀ u (k : ℤ), h (u + (k : ℝ)) = h u + (k : ℝ) := by
    intro u k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : u + ((n + 1 : ℤ) : ℝ) = (u + ((n : ℤ) : ℝ)) + 1 := by push_cast; ring
      rw [h1, hh_per, ih]; push_cast; ring
    | pred n ih =>
      have h1 : (u + ((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 = u + ((-(n : ℤ) : ℤ) : ℝ) := by push_cast; ring
      have h2 := hh_per (u + ((-(n : ℤ) - 1 : ℤ) : ℝ))
      rw [h1] at h2
      have ih' : h (u + ((-(n : ℤ) : ℤ) : ℝ)) = h u + ((-(n : ℤ) : ℤ) : ℝ) := ih
      rw [ih'] at h2
      push_cast at h2 ⊢
      linarith
  have hh_surj : Function.Surjective h := by
    intro v
    let kLo : ℤ := ⌊v - h 0⌋ - 1
    let kHi : ℤ := ⌈v - h 0⌉ + 1
    have hlo : h (kLo : ℝ) ≤ v := by
      have := hadd_int 0 kLo; simp only [zero_add] at this
      rw [this]; dsimp only [kLo]; push_cast
      linarith [Int.floor_le (v - h 0)]
    have hhi : v ≤ h (kHi : ℝ) := by
      have := hadd_int 0 kHi; simp only [zero_add] at this
      rw [this]; dsimp only [kHi]; push_cast
      linarith [Int.le_ceil (v - h 0)]
    have hv_mem : v ∈ Icc (h (kLo : ℝ)) (h (kHi : ℝ)) := ⟨hlo, hhi⟩
    obtain ⟨u, _, hu⟩ := intermediate_value_uIcc hh_c1.continuous.continuousOn (Icc_subset_uIcc hv_mem)
    exact ⟨u, hu⟩
  let e : ℝ ≃ ℝ := Equiv.ofBijective h ⟨hh_mono.injective, hh_surj⟩
  let h_inv : ℝ → ℝ := e.symm
  have hleft : ∀ u, h_inv (h u) = u := fun u => e.symm_apply_apply u
  have hright : ∀ v, h (h_inv v) = v := fun v => e.apply_symm_apply v
  have hinv_mono : StrictMono h_inv := by
    intro v₁ v₂ hv
    by_contra hle; push Not at hle
    have := hh_mono.monotone hle
    rw [hright, hright] at this; linarith
  have hinv_lip : ∀ v₁ v₂, |h_inv v₁ - h_inv v₂| ≤ 2 * |v₁ - v₂| := by
    intro v₁ v₂
    rcases le_total v₁ v₂ with hle | hle
    · have h1 := hh_lb (h_inv v₁) (h_inv v₂) (hinv_mono.monotone hle)
      rw [hright, hright] at h1
      rw [abs_sub_comm, abs_sub_comm v₁ v₂, abs_of_nonneg (sub_nonneg.mpr (hinv_mono.monotone hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
    · have h1 := hh_lb (h_inv v₂) (h_inv v₁) (hinv_mono.monotone hle)
      rw [hright, hright] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr (hinv_mono.monotone hle)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith
  have hinv_cont : Continuous h_inv := by
    refine continuous_iff_continuousAt.mpr fun v => Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨ε / 2, half_pos hε, fun w hw => ?_⟩
    rw [Real.dist_eq] at hw ⊢
    linarith [hinv_lip w v]
  have hinv_per : ∀ v, h_inv (v + 1) = h_inv v + 1 := by
    intro v; apply hh_mono.injective; rw [hright, hh_per, hright]
  exact ⟨h_inv, hleft, hright, hh_mono, hinv_mono, hinv_cont, hinv_per, hinv_lip⟩

/-- `HasDerivAt` for a continuous global inverse `h_inv` of a `C^1` function with nonzero derivative. -/
lemma hasDerivAt_inv_of_deriv_ne_zero {h h_inv : ℝ → ℝ}
    (hh_c1 : ContDiff ℝ 1 h) (hright : ∀ v, h (h_inv v) = v) (hinv_cont : Continuous h_inv)
    (hh_ne : ∀ u, deriv h u ≠ 0) (v : ℝ) :
    HasDerivAt h_inv (deriv h (h_inv v))⁻¹ v := by
  have hd : HasDerivAt h (deriv h (h_inv v)) (h_inv v) :=
    (hh_c1.differentiable one_ne_zero (h_inv v)).hasDerivAt
  exact hd.of_local_left_inverse hinv_cont.continuousAt (hh_ne (h_inv v))
    (Eventually.of_forall hright)

/-- `C^m` regularity passes from `h` to its global inverse `h_inv` (for `1 ≤ m`). -/
lemma contDiff_inv_of_deriv_ne_zero {m : ℕ} (hm : 1 ≤ m) {h h_inv : ℝ → ℝ}
    (hh_cm : ContDiff ℝ m h) (hright : ∀ v, h (h_inv v) = v) (hinv_cont : Continuous h_inv)
    (hh_ne : ∀ u, deriv h u ≠ 0) :
    ContDiff ℝ m h_inv := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hh_c1 : ContDiff ℝ 1 h := hh_cm.of_le (by exact_mod_cast Nat.succ_pos m)
    have hderiv_eq : deriv h_inv = fun v => (deriv h (h_inv v))⁻¹ := by
      ext v; exact (hasDerivAt_inv_of_deriv_ne_zero hh_c1 hright hinv_cont hh_ne v).deriv
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = (m : ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun v => (hasDerivAt_inv_of_deriv_ne_zero hh_c1 hright hinv_cont hh_ne v).differentiableAt,
      by simp, ?_⟩
    rw [hderiv_eq]
    have hh'_cm : ContDiff ℝ m (deriv h) :=
      ((contDiff_succ_iff_deriv (n := (m : ℕ∞))).mp (by simpa using hh_cm)).2.2
    have hinv_cm : ContDiff ℝ m h_inv := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [Nat.cast_zero, contDiff_zero]; exact hinv_cont
      · exact ih hm_pos (hh_cm.of_le (by exact_mod_cast Nat.le_succ m))
    exact (hh'_cm.comp hinv_cm).inv (fun v => hh_ne (h_inv v))

/-- `C^∞` regularity passes from `h` to its global inverse `h_inv`. -/
lemma contDiff_infty_inv_of_deriv_ne_zero {h h_inv : ℝ → ℝ}
    (hh_smooth : ContDiff ℝ ∞ h) (hright : ∀ v, h (h_inv v) = v) (hinv_cont : Continuous h_inv)
    (hh_ne : ∀ u, deriv h u ≠ 0) :
    ContDiff ℝ ∞ h_inv := by
  rw [contDiff_infty]
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, contDiff_zero]; exact hinv_cont
  · exact contDiff_inv_of_deriv_ne_zero hn (hh_smooth.of_le (by simp)) hright hinv_cont hh_ne

/-! #### 4.2 Vandermonde–Taylor derivative interpolation -/

/-- Universal interpolation constant `interpConst n ≥ 1` for Landau-Kolmogorov interpolation
of order `n` via `n`-point Taylor-Vandermonde inversion. -/
noncomputable def interpConst (n : ℕ) : ℝ :=
  max 1 (∑ k : Fin n, (k.val.factorial : ℝ) *
    (∑ i : Fin n, |(Matrix.vandermonde (fun j : Fin n => (j : ℝ)))⁻¹ k i|) *
    (1 + (n : ℝ) ^ n / (n.factorial : ℝ)))

lemma one_le_interpConst (n : ℕ) : 1 ≤ interpConst n := le_max_left _ _

lemma interpConst_pos (n : ℕ) : 0 < interpConst n := lt_of_lt_of_le zero_lt_one (one_le_interpConst n)

/-- Normalized Taylor-Vandermonde interpolation on `ℝ`: if `F : ℝ → ℝ` is `C^n` (`n ≥ 1`),
`|F u| ≤ 1` and `|F^{(n)} u| ≤ H` (`1 ≤ H`) for all `u ∈ ℝ`, then for every `k ≤ n` and `u ∈ ℝ`,
`|F^{(k)} u| ≤ interpConst n * H ^ (k / n)`. -/
theorem iteratedDeriv_interp_norm_one {n : ℕ} (hn : 1 ≤ n) {F : ℝ → ℝ}
    (hF : ContDiff ℝ n F) {H : ℝ} (hH : 1 ≤ H)
    (hF0 : ∀ u, |F u| ≤ 1) (hFn : ∀ u, |iteratedDeriv n F u| ≤ H) :
    ∀ k ≤ n, ∀ u : ℝ, |iteratedDeriv k F u| ≤ interpConst n * H ^ ((k : ℝ) / (n : ℝ)) := by
  intro k hkn u
  have hH_pos : 0 < H := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases eq_or_lt_of_le hkn with hkeq | hlt
  · rw [hkeq, div_self hn_pos.ne', Real.rpow_one]
    calc |iteratedDeriv n F u| ≤ H := hFn u
      _ = 1 * H := (one_mul H).symm
      _ ≤ interpConst n * H := mul_le_mul_of_nonneg_right (one_le_interpConst n) hH_pos.le
  · let V : Matrix (Fin n) (Fin n) ℝ := Matrix.vandermonde (fun j : Fin n => (j : ℝ))
    have hV_det : V.det ≠ 0 := by
      rw [Matrix.det_vandermonde_ne_zero_iff]
      intro i j hij
      exact Fin.ext (Nat.cast_injective hij)
    have hV_mul : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV_det)
    set δ : ℝ := H ^ (-(1 : ℝ) / (n : ℝ)) with hδ_def
    have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hH_pos _
    have hδn_H : δ ^ n * H = 1 := by
      rw [hδ_def, ← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le]
      have hexp : -(1 : ℝ) / (n : ℝ) * (n : ℝ) = -1 := by field_simp [hn_pos.ne']
      rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hH_pos.ne']
    let y : Fin n → ℝ := fun j => iteratedDeriv j.val F u / (j.val.factorial : ℝ) * δ ^ j.val
    let b : Fin n → ℝ := V.mulVec y
    have hb_bd : ∀ i : Fin n, |b i| ≤ 1 + (n : ℝ) ^ n / (n.factorial : ℝ) := by
      intro i
      by_cases hi0 : i.val = 0
      · have hbi : b i = F u := by
          simp only [b, Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, hi0, Nat.cast_zero]
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp [y]
          · intro j _ hj
            have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
            simp [zero_pow hj0]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hbi]
        have hnn : (0 : ℝ) ≤ (n : ℝ) ^ n / (n.factorial : ℝ) := by positivity
        linarith [hF0 u]
      · set x : ℝ := u + (i.val : ℝ) * δ
        have hx_ne : u ≠ x := by
          have hi_pos : (0 : ℝ) < (i.val : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)
          have : 0 < (i.val : ℝ) * δ := mul_pos hi_pos hδ_pos
          linarith
        have hF_on : ContDiffOn ℝ ((n - 1) + 1 : ℕ) F (uIcc u x) := by
          have hnm : (n - 1) + 1 = n := Nat.sub_add_cancel hn
          rw [hnm]; exact hF.contDiffOn
        obtain ⟨ξ, _, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx_ne hF_on
        have hnm : (n - 1) + 1 = n := Nat.sub_add_cancel hn
        rw [hnm] at hrem
        have htaylor_eq : taylorWithinEval F (n - 1) (uIcc u x) u x = b i := by
          rw [taylor_within_apply]
          have hsum_eq : (∑ j ∈ Finset.range ((n - 1) + 1),
              ((j.factorial : ℝ)⁻¹ * (x - u) ^ j) • iteratedDerivWithin j F (uIcc u x) u) =
              ∑ j : Fin n, V i j * y j := by
            rw [hnm, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hiter_eq : iteratedDerivWithin j.val F (uIcc u x) u = iteratedDeriv j.val F u := by
              exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx_ne)
                (hF.of_le (by exact_mod_cast j.isLt.le)).contDiffAt (left_mem_uIcc)
            rw [hiter_eq]
            simp only [V, Matrix.vandermonde_apply, y, smul_eq_mul, x, add_sub_cancel_left,
              mul_pow, div_eq_mul_inv]
            ring
          exact hsum_eq
        rw [htaylor_eq] at hrem
        have hsub : b i = F x - iteratedDeriv n F ξ * (x - u) ^ n / (n.factorial : ℝ) := by
          linarith
        rw [hsub]
        calc |F x - iteratedDeriv n F ξ * (x - u) ^ n / (n.factorial : ℝ)|
            ≤ |F x| + |iteratedDeriv n F ξ * (x - u) ^ n / (n.factorial : ℝ)| := abs_sub _ _
          _ ≤ 1 + |iteratedDeriv n F ξ| * |(x - u) ^ n| / (n.factorial : ℝ) := by
              rw [abs_div, abs_mul, abs_of_pos (a := (n.factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos n))]
              linarith [hF0 x]
          _ ≤ 1 + H * ((n : ℝ) * δ) ^ n / (n.factorial : ℝ) := by
              gcongr
              · exact hFn ξ
              · rw [abs_pow]
                have hxu : |x - u| = (i.val : ℝ) * δ := by
                  simp only [x, add_sub_cancel_left]
                  exact abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ_pos.le)
                rw [hxu]
                have hi_le : (i.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.isLt.le
                exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hi_le hδ_pos.le) n
          _ = 1 + (n : ℝ) ^ n / (n.factorial : ℝ) := by
              rw [mul_pow, show H * ((n : ℝ) ^ n * δ ^ n) = (n : ℝ) ^ n * (δ ^ n * H) by ring,
                hδn_H, mul_one]
    have hy_eq : y = V⁻¹.mulVec b := by
      simp only [b, Matrix.mulVec_mulVec, hV_mul, Matrix.one_mulVec]
    let kFin : Fin n := ⟨k, hlt⟩
    have hyk_bd : |y kFin| ≤ (∑ i : Fin n, |V⁻¹ kFin i|) * (1 + (n : ℝ) ^ n / (n.factorial : ℝ)) := by
      have h1 : y kFin = ∑ i : Fin n, V⁻¹ kFin i * b i := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hy_eq kFin
      rw [h1]
      calc |∑ i : Fin n, V⁻¹ kFin i * b i|
          ≤ ∑ i : Fin n, |V⁻¹ kFin i * b i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin n, |V⁻¹ kFin i| * |b i| := by simp_rw [abs_mul]
        _ ≤ ∑ i : Fin n, |V⁻¹ kFin i| * (1 + (n : ℝ) ^ n / (n.factorial : ℝ)) := by
            gcongr with i; exact hb_bd i
        _ = (∑ i : Fin n, |V⁻¹ kFin i|) * (1 + (n : ℝ) ^ n / (n.factorial : ℝ)) := by
            rw [Finset.sum_mul]
    have hδk : (δ ^ k)⁻¹ = H ^ ((k : ℝ) / (n : ℝ)) := by
      rw [hδ_def, ← Real.rpow_natCast, ← Real.rpow_mul hH_pos.le, ← Real.rpow_neg hH_pos.le]
      congr 1; ring
    have hiter_eq : |iteratedDeriv k F u| = (k.factorial : ℝ) * |y kFin| * H ^ ((k : ℝ) / (n : ℝ)) := by
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hδk_pos : 0 < δ ^ k := pow_pos hδ_pos k
      simp only [y, kFin, abs_mul, abs_div, abs_of_pos hfac_pos, abs_of_pos hδk_pos]
      rw [← hδk]
      field_simp [hfac_pos.ne', hδk_pos.ne']
    rw [hiter_eq]
    have hterm_le : (kFin.val.factorial : ℝ) * (∑ i : Fin n, |V⁻¹ kFin i|) *
        (1 + (n : ℝ) ^ n / (n.factorial : ℝ)) ≤ interpConst n := by
      unfold interpConst
      refine le_trans ?_ (le_max_right _ _)
      exact Finset.single_le_sum (f := fun j : Fin n => (j.val.factorial : ℝ) *
        (∑ i : Fin n, |V⁻¹ j i|) * (1 + (n : ℝ) ^ n / (n.factorial : ℝ)))
        (fun j _ => by positivity) (Finset.mem_univ kFin)
    calc (k.factorial : ℝ) * |y kFin| * H ^ ((k : ℝ) / (n : ℝ))
        ≤ (k.factorial : ℝ) * ((∑ i : Fin n, |V⁻¹ kFin i|) * (1 + (n : ℝ) ^ n / (n.factorial : ℝ))) *
            H ^ ((k : ℝ) / (n : ℝ)) := by gcongr
      _ = ((kFin.val.factorial : ℝ) * (∑ i : Fin n, |V⁻¹ kFin i|) *
            (1 + (n : ℝ) ^ n / (n.factorial : ℝ))) * H ^ ((k : ℝ) / (n : ℝ)) := by
          simp only [kFin]; ring
      _ ≤ interpConst n * H ^ ((k : ℝ) / (n : ℝ)) := by gcongr

/-- Scaled Taylor-Vandermonde interpolation for `deriv f` when `|f'| ≤ 2` and `|f^{(r)}| ≤ H` (`1 ≤ H`). -/
lemma iteratedDeriv_interp_from_deriv {r : ℕ} (hr : 2 ≤ r) {f : ℝ → ℝ}
    (hf : ContDiff ℝ r f) {H : ℝ} (hH : 1 ≤ H)
    (hf1 : ∀ u, |deriv f u| ≤ 2) (hfr : ∀ u, |iteratedDeriv r f u| ≤ H) :
    ∀ j, 1 ≤ j → j ≤ r → ∀ u : ℝ,
      |iteratedDeriv j f u| ≤ (2 * interpConst (r - 1)) * H ^ (((j : ℝ) - 1) / ((r : ℝ) - 1)) := by
  intro j hj1 hjr u
  set n : ℕ := r - 1
  have hn : 1 ≤ n := by omega
  have hr_eq : n + 1 = r := Nat.sub_add_cancel (by omega)
  have hf'_cn : ContDiff ℝ n (deriv f) := by
    have hf' : ContDiff ℝ ((n : ℕ∞) + 1) f := by
      have : ((n : ℕ∞) + 1 : WithTop ℕ∞) = (r : ℕ∞) := by
        norm_cast
      rw [this]; exact hf
    exact ((contDiff_succ_iff_deriv (n := (n : ℕ∞))).mp hf').2.2
  let F : ℝ → ℝ := fun t => (1 / 2 : ℝ) * deriv f t
  have hF_cn : ContDiff ℝ n F := contDiff_const.mul hf'_cn
  have hF0 : ∀ t, |F t| ≤ 1 := fun t => by
    simp only [F, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hf1 t]
  have hF_iter : ∀ m ≤ n, ∀ t, iteratedDeriv m F t = (1 / 2 : ℝ) * iteratedDeriv (m + 1) f t := by
    intro m hm t
    have h1 := iteratedDeriv_const_mul (n := m) (f := deriv f) (c := (1 / 2 : ℝ)) (x := t)
      (hf'_cn.of_le (by exact_mod_cast hm)).contDiffAt
    simp [F, iteratedDeriv_succ']
  have hFn : ∀ t, |iteratedDeriv n F t| ≤ H := fun t => by
    rw [hF_iter n le_rfl t, hr_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hfr t, show (0 : ℝ) ≤ H by linarith]
  have hbd := iteratedDeriv_interp_norm_one hn hF_cn hH hF0 hFn (j - 1) (by omega) u
  rw [hF_iter (j - 1) (by omega) u, Nat.sub_add_cancel hj1, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hbd
  have hcast_j : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj1, Nat.cast_one]
  have hcast_n : (n : ℝ) = (r : ℝ) - 1 := by
    simp only [n]; rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  rw [hcast_j, hcast_n] at hbd
  linarith

/-! #### 4.3 Weighted composition and inverse derivative bounds -/

/-- Recursive constant for weighted derivatives of `F ∘ g`. -/
def compConst : ℕ → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, A, _ => A 0
  | k + 1, A, B =>
    ∑ i : Fin (k + 1),
      (k.choose i.val : ℝ) * compConst i.val (fun l => A (l + 1)) B * B (k - i.val + 1)
termination_by k => k

lemma compConst_nonneg : ∀ (k : ℕ) (A B : ℕ → ℝ),
    (∀ l ≤ k, 0 ≤ A l) → (∀ m, 1 ≤ m → m ≤ k → 0 ≤ B m) → 0 ≤ compConst k A B
  | 0, A, _, hA, _ => by simp only [compConst]; exact hA 0 le_rfl
  | k + 1, A, B, hA, hB => by
    rw [compConst]
    refine Finset.sum_nonneg fun i _ => ?_
    have hik : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
    have h1 : 0 ≤ (k.choose i.val : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ compConst i.val (fun l => A (l + 1)) B :=
      compConst_nonneg i.val _ B (fun l hl => hA (l + 1) (by omega)) (fun m hm1 hmi => hB m hm1 (by omega))
    have h3 : 0 ≤ B (k - i.val + 1) := hB (k - i.val + 1) (by omega) (by omega)
    positivity
termination_by k => k

/-- Weighted composition lemma: if `|F^{(l)}| ≤ A l * H^(l / d)` for `l ≤ k` and
`|g^{(m)}| ≤ B m * H^((m - 1) / d)` for `1 ≤ m ≤ k`, then
`|(F ∘ g)^{(k)}| ≤ compConst k A B * H^(k / d)`. -/
lemma abs_iteratedDeriv_comp_le : ∀ {k : ℕ} {F g : ℝ → ℝ} {A B : ℕ → ℝ} {H d : ℝ},
    0 < H → 0 < d →
    (∀ l ≤ k, 0 ≤ A l) → (∀ m, 1 ≤ m → m ≤ k → 0 ≤ B m) →
    ContDiff ℝ k F → ContDiff ℝ k g →
    (∀ l ≤ k, ∀ u, |iteratedDeriv l F u| ≤ A l * H ^ ((l : ℝ) / d)) →
    (∀ m, 1 ≤ m → m ≤ k → ∀ u, |iteratedDeriv m g u| ≤ B m * H ^ (((m : ℝ) - 1) / d)) →
    ∀ u, |iteratedDeriv k (F ∘ g) u| ≤ compConst k A B * H ^ ((k : ℝ) / d)
  | 0, F, g, A, _, H, d, hH, _, _, _, _, _, hF_bd, _, u => by
    simpa [compConst] using hF_bd 0 le_rfl (g u)
  | k + 1, F, g, A, B, H, d, hH, hd, hA, hB, hF, hg, hF_bd, hg_bd, u => by
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.succ_pos k)
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast Nat.succ_pos k)
    have hF'_ck : ContDiff ℝ k (deriv F) :=
      ((contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp (by simpa using hF)).2.2
    have hg'_ck : ContDiff ℝ k (deriv g) :=
      ((contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp (by simpa using hg)).2.2
    have hg_ck : ContDiff ℝ k g := hg.of_le (by exact_mod_cast Nat.le_succ k)
    have hderiv_comp : deriv (F ∘ g) = fun t => (deriv F ∘ g) t * deriv g t := by
      ext t
      exact ((hF1.differentiable one_ne_zero (g t)).hasDerivAt.comp t
        (hg1.differentiable one_ne_zero t).hasDerivAt).deriv
    rw [iteratedDeriv_succ', hderiv_comp,
      iteratedDeriv_mul_eq (hF'_ck.comp hg_ck) hg'_ck u,
      ← Fin.sum_univ_eq_sum_range]
    rw [compConst, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    have hik : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
    -- Apply inductive hypothesis to scaled F̃ = H^(-1/d) * deriv F at order i.val
    let Ftilde : ℝ → ℝ := fun x => H ^ (-(1 : ℝ) / d) * deriv F x
    have hFtilde_ci : ContDiff ℝ i.val Ftilde :=
      contDiff_const.mul (hF'_ck.of_le (by exact_mod_cast hik))
    have hFtilde_bd : ∀ l ≤ i.val, ∀ x, |iteratedDeriv l Ftilde x| ≤ A (l + 1) * H ^ ((l : ℝ) / d) := by
      intro l hl x
      have hiter_eq : iteratedDeriv l Ftilde x = H ^ (-(1 : ℝ) / d) * iteratedDeriv (l + 1) F x := by
        simp [Ftilde, iteratedDeriv_succ']
      rw [hiter_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hH _)]
      calc H ^ (-(1 : ℝ) / d) * |iteratedDeriv (l + 1) F x|
          ≤ H ^ (-(1 : ℝ) / d) * (A (l + 1) * H ^ (((l + 1 : ℕ) : ℝ) / d)) :=
            mul_le_mul_of_nonneg_left (hF_bd (l + 1) (by omega) x) (Real.rpow_pos_of_pos hH _).le
        _ = A (l + 1) * (H ^ (-(1 : ℝ) / d) * H ^ (((l + 1 : ℕ) : ℝ) / d)) := by ring
        _ = A (l + 1) * H ^ ((l : ℝ) / d) := by
            rw [← Real.rpow_add hH]; congr 2; push_cast; ring
    have hih := abs_iteratedDeriv_comp_le (k := i.val) (F := Ftilde) (g := g)
      (A := fun l => A (l + 1)) (B := B) hH hd
      (fun l hl => hA (l + 1) (by omega)) (fun m hm1 hmi => hB m hm1 (by omega))
      hFtilde_ci (hg.of_le (by exact_mod_cast (by omega : i.val ≤ k + 1)))
      hFtilde_bd (fun m hm1 hmi => hg_bd m hm1 (by omega)) u
    have hcomp_scale : iteratedDeriv i.val (Ftilde ∘ g) u =
        H ^ (-(1 : ℝ) / d) * iteratedDeriv i.val (deriv F ∘ g) u := by
      have hEq : Ftilde ∘ g = fun t => H ^ (-(1 : ℝ) / d) * (deriv F ∘ g) t := rfl
      rw [hEq, iteratedDeriv_const_mul _ (((hF'_ck.comp hg_ck).of_le (by exact_mod_cast hik)).contDiffAt)]
    rw [hcomp_scale, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hH _)] at hih
    have hfac1 : |iteratedDeriv i.val (deriv F ∘ g) u| ≤
        compConst i.val (fun l => A (l + 1)) B * H ^ (((i.val : ℝ) + 1) / d) := by
      have hmul := mul_le_mul_of_nonneg_left hih (Real.rpow_pos_of_pos hH ((1 : ℝ) / d)).le
      have hcancel : H ^ ((1 : ℝ) / d) * H ^ (-(1 : ℝ) / d) = 1 := by
        rw [← Real.rpow_add hH, show (1 : ℝ) / d + -(1 : ℝ) / d = 0 by ring, Real.rpow_zero]
      have hadd : H ^ ((1 : ℝ) / d) * H ^ ((i.val : ℝ) / d) = H ^ (((i.val : ℝ) + 1) / d) := by
        rw [← Real.rpow_add hH]; congr 1; ring
      calc |iteratedDeriv i.val (deriv F ∘ g) u|
          = H ^ ((1 : ℝ) / d) * (H ^ (-(1 : ℝ) / d) * |iteratedDeriv i.val (deriv F ∘ g) u|) := by
            rw [← mul_assoc, hcancel, one_mul]
        _ ≤ H ^ ((1 : ℝ) / d) * (compConst i.val (fun l => A (l + 1)) B * H ^ ((i.val : ℝ) / d)) := hmul
        _ = compConst i.val (fun l => A (l + 1)) B * H ^ (((i.val : ℝ) + 1) / d) := by rw [← hadd]; ring
    have hfac2 : |iteratedDeriv (k - i.val) (deriv g) u| ≤
        B (k - i.val + 1) * H ^ (((k - i.val : ℕ) : ℝ) / d) := by
      rw [← iteratedDeriv_succ']
      have h := hg_bd (k - i.val + 1) (by omega) (by omega) u
      simpa [Nat.cast_add, Nat.cast_one] using h
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (k.choose i.val))]
    have hcomb_pow : H ^ (((i.val : ℝ) + 1) / d) * H ^ (((k - i.val : ℕ) : ℝ) / d) =
        H ^ (((k + 1 : ℕ) : ℝ) / d) := by
      rw [← Real.rpow_add hH]
      congr 1
      rw [Nat.cast_sub hik]
      push_cast; ring
    have hnn1 : 0 ≤ compConst i.val (fun l => A (l + 1)) B * H ^ (((i.val : ℝ) + 1) / d) :=
      mul_nonneg (compConst_nonneg i.val _ B (fun l hl => hA (l + 1) (by omega))
        (fun m hm1 hmi => hB m hm1 (by omega))) (Real.rpow_pos_of_pos hH _).le
    have hnn2 : 0 ≤ B (k - i.val + 1) * H ^ (((k - i.val : ℕ) : ℝ) / d) :=
      mul_nonneg (hB (k - i.val + 1) (by omega) (by omega)) (Real.rpow_pos_of_pos hH _).le
    calc (k.choose i.val : ℝ) * |iteratedDeriv i.val (deriv F ∘ g) u| * |iteratedDeriv (k - i.val) (deriv g) u|
        ≤ (k.choose i.val : ℝ) * (compConst i.val (fun l => A (l + 1)) B * H ^ (((i.val : ℝ) + 1) / d)) *
            (B (k - i.val + 1) * H ^ (((k - i.val : ℕ) : ℝ) / d)) := by gcongr
      _ = (k.choose i.val : ℝ) * compConst i.val (fun l => A (l + 1)) B * B (k - i.val + 1) *
            (H ^ (((i.val : ℝ) + 1) / d) * H ^ (((k - i.val : ℕ) : ℝ) / d)) := by ring
      _ = (k.choose i.val : ℝ) * compConst i.val (fun l => A (l + 1)) B * B (k - i.val + 1) *
            H ^ (((k + 1 : ℕ) : ℝ) / d) := by rw [hcomb_pow]
termination_by k => k

/-- Structurally recursive vector of weighted derivative constants for `h_inv`. -/
def invConstVec (B : ℕ → ℝ) : ℕ → (ℕ → ℝ)
  | 0 => fun _ => 0
  | 1 => fun m => if m = 1 then 2 else 0
  | j + 2 =>
    let prev := invConstVec B (j + 1)
    fun m => if m = j + 2 then
      2 * ∑ i ∈ (Finset.range (j + 2)).erase 0,
        ((j + 1).choose i : ℝ) * compConst i (fun l => B (l + 1)) prev * prev (j + 2 - i)
    else prev m

lemma invConstVec_eq_of_le (B : ℕ → ℝ) : ∀ {n m : ℕ}, m ≤ n →
    invConstVec B n m = invConstVec B m m := by
  intro n
  induction n with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    rw [hm0]
  | succ n ih =>
    intro m hm
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · cases n with
      | zero =>
        have hm0 : m = 0 := by omega
        rw [hm0]; rfl
      | succ k =>
        have hne : m ≠ k + 2 := by omega
        simp only [invConstVec, hne, ↓reduceIte]
        exact ih (by omega)

lemma invConstVec_nonneg (B : ℕ → ℝ) (hB : ∀ m, 1 ≤ m → 0 ≤ B m) :
    ∀ (n m : ℕ), 0 ≤ invConstVec B n m := by
  intro n
  induction n with
  | zero => intro m; simp [invConstVec]
  | succ n ih =>
    cases n with
    | zero => intro m; simp only [invConstVec]; split_ifs <;> norm_num
    | succ k =>
      intro m
      simp only [invConstVec]
      split_ifs with hm
      · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi => ?_)
        have hi_lt : i < k + 2 := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
        have h1 : 0 ≤ ((k + 1).choose i : ℝ) := Nat.cast_nonneg _
        have h2 : 0 ≤ compConst i (fun l => B (l + 1)) (invConstVec B (k + 1)) :=
          compConst_nonneg i _ _ (fun l _ => hB (l + 1) (by omega)) (fun r _ _ => ih r)
        have h3 : 0 ≤ invConstVec B (k + 1) (k + 2 - i) := ih _
        positivity
      · exact ih m

/-- Weighted inverse derivative bound: if `h' ≥ 1/2` and `|h^{(j)}| ≤ B j * H^((j - 1) / d)` for
`1 ≤ j ≤ r`, then `|h_inv^{(m)}| ≤ invConstVec B r m * H^((m - 1) / d)` for `1 ≤ m ≤ r`. -/
lemma abs_iteratedDeriv_inv_le {r : ℕ} (hr : 1 ≤ r) {h h_inv : ℝ → ℝ} {B : ℕ → ℝ} {H d : ℝ}
    (hH : 0 < H) (hd : 0 < d) (hB : ∀ m, 1 ≤ m → 0 ≤ B m)
    (hh_cr : ContDiff ℝ r h) (hinv_cr : ContDiff ℝ r h_inv)
    (hright : ∀ v, h (h_inv v) = v) (hh_deriv : ∀ u, (1 : ℝ) / 2 ≤ deriv h u)
    (hh_bd : ∀ j, 1 ≤ j → j ≤ r → ∀ u, |iteratedDeriv j h u| ≤ B j * H ^ (((j : ℝ) - 1) / d)) :
    ∀ m, 1 ≤ m → m ≤ r → ∀ v,
      |iteratedDeriv m h_inv v| ≤ invConstVec B r m * H ^ (((m : ℝ) - 1) / d) := by
  -- Prove by induction on n ≤ r that ∀ m, 1 ≤ m ≤ n → ... with invConstVec B n m
  have hmain : ∀ n ≤ r, ∀ m, 1 ≤ m → m ≤ n → ∀ v,
      |iteratedDeriv m h_inv v| ≤ invConstVec B n m * H ^ (((m : ℝ) - 1) / d) := by
    intro n
    induction n with
    | zero => intro _ m hm1 hm0; omega
    | succ n ih =>
      intro hnr m hm1 hmn v
      cases n with
      | zero =>
        have hm_eq : m = 1 := by omega
        subst hm_eq
        have hh1 : ContDiff ℝ 1 h := hh_cr.of_le (by exact_mod_cast hr)
        have hhd := hasDerivAt_inv_of_deriv_ne_zero hh1 hright hinv_cr.continuous
          (fun u => by linarith [hh_deriv u]) v
        rw [iteratedDeriv_one, hhd.deriv]
        have hpos : (0 : ℝ) < deriv h (h_inv v) := by linarith [hh_deriv (h_inv v)]
        rw [abs_inv, abs_of_pos hpos]
        simp only [invConstVec, ↓reduceIte, Nat.cast_one, sub_self, zero_div, Real.rpow_zero,
          mul_one]
        rw [inv_le_iff_one_le_mul₀ hpos]
        linarith [hh_deriv (h_inv v)]
      | succ k =>
        by_cases hmeq : m = k + 2
        · subst hmeq
          have hh_c1 : ContDiff ℝ 1 h := hh_cr.of_le (by exact_mod_cast hr)
          have hinv_c1 : ContDiff ℝ 1 h_inv := hinv_cr.of_le (by exact_mod_cast hr)
          have hprod_one : (fun t => deriv h (h_inv t) * deriv h_inv t) = fun _ => 1 := by
            ext t
            have h1 := ((hh_c1.differentiable one_ne_zero (h_inv t)).hasDerivAt.comp t
              (hinv_c1.differentiable one_ne_zero t).hasDerivAt).deriv
            have h2 : deriv (h ∘ h_inv) t = 1 := by
              have : h ∘ h_inv = id := funext hright
              rw [this]; simp
            linarith
          have hh'_ck1 : ContDiff ℝ (k + 1) (deriv h) := by
            have hh_k2 : ContDiff ℝ ((k + 1 : ℕ∞) + 1) h := by
              have : ((k + 1 : ℕ∞) + 1 : WithTop ℕ∞) = ((k + 2 : ℕ) : ℕ∞) := by norm_cast
              rw [this]; exact hh_cr.of_le (by exact_mod_cast hnr)
            exact ((contDiff_succ_iff_deriv (n := ((k + 1 : ℕ) : ℕ∞))).mp hh_k2).2.2
          have hinv'_ck1 : ContDiff ℝ (k + 1) (deriv h_inv) := by
            have hi_k2 : ContDiff ℝ ((k + 1 : ℕ∞) + 1) h_inv := by
              have : ((k + 1 : ℕ∞) + 1 : WithTop ℕ∞) = ((k + 2 : ℕ) : ℕ∞) := by norm_cast
              rw [this]; exact hinv_cr.of_le (by exact_mod_cast hnr)
            exact ((contDiff_succ_iff_deriv (n := ((k + 1 : ℕ) : ℕ∞))).mp hi_k2).2.2
          have hzero : iteratedDeriv (k + 1) (fun t => (deriv h ∘ h_inv) t * deriv h_inv t) v = 0 := by
            change iteratedDeriv (k + 1) (fun t => deriv h (h_inv t) * deriv h_inv t) v = 0
            rw [hprod_one, iteratedDeriv_const, ite_eq_right_iff.mpr (fun h0 => absurd h0 (by omega))]
          rw [iteratedDeriv_mul_eq (hh'_ck1.comp (hinv_cr.of_le (by exact_mod_cast (by omega : k + 1 ≤ r))))
            hinv'_ck1 v] at hzero
          -- Split off the i = 0 term
          have hsplit := Finset.add_sum_erase (Finset.range (k + 2))
            (fun i => ((k + 1).choose i : ℝ) * iteratedDeriv i (deriv h ∘ h_inv) v *
              iteratedDeriv (k + 1 - i) (deriv h_inv) v) (Finset.mem_range.mpr (Nat.succ_pos _))
          rw [← hsplit] at hzero
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
            Function.comp_apply, Nat.sub_zero, ← iteratedDeriv_succ'] at hzero
          have hlead : |deriv h (h_inv v) * iteratedDeriv (k + 2) h_inv v| =
              |∑ i ∈ (Finset.range (k + 2)).erase 0,
                ((k + 1).choose i : ℝ) * iteratedDeriv i (deriv h ∘ h_inv) v *
                  iteratedDeriv (k + 1 - i + 1) h_inv v| := by
            have : deriv h (h_inv v) * iteratedDeriv (k + 2) h_inv v =
                -(∑ i ∈ (Finset.range (k + 2)).erase 0,
                  ((k + 1).choose i : ℝ) * iteratedDeriv i (deriv h ∘ h_inv) v *
                    iteratedDeriv (k + 1 - i + 1) h_inv v) := by linarith
            rw [this, abs_neg]
          have hpos : (1 : ℝ) / 2 ≤ deriv h (h_inv v) := hh_deriv (h_inv v)
          rw [abs_mul, abs_of_pos (by linarith : 0 < deriv h (h_inv v))] at hlead
          have hle_sum : |iteratedDeriv (k + 2) h_inv v| ≤
              2 * ∑ i ∈ (Finset.range (k + 2)).erase 0,
                ((k + 1).choose i : ℝ) * |iteratedDeriv i (deriv h ∘ h_inv) v| *
                  |iteratedDeriv (k + 2 - i) h_inv v| := by
            have h1 : (1 / 2 : ℝ) * |iteratedDeriv (k + 2) h_inv v| ≤
                deriv h (h_inv v) * |iteratedDeriv (k + 2) h_inv v| :=
              mul_le_mul_of_nonneg_right hpos (abs_nonneg _)
            rw [hlead] at h1
            have h2 : |∑ i ∈ (Finset.range (k + 2)).erase 0,
                ((k + 1).choose i : ℝ) * iteratedDeriv i (deriv h ∘ h_inv) v *
                  iteratedDeriv (k + 1 - i + 1) h_inv v| ≤
                ∑ i ∈ (Finset.range (k + 2)).erase 0,
                  ((k + 1).choose i : ℝ) * |iteratedDeriv i (deriv h ∘ h_inv) v| *
                    |iteratedDeriv (k + 2 - i) h_inv v| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              refine Finset.sum_congr rfl fun i hi => ?_
              have hi_lt : i < k + 2 := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
              have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi)
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                show k + 1 - i + 1 = k + 2 - i by omega]
            linarith
          simp only [invConstVec, ↓reduceIte]
          rw [mul_assoc, Finset.sum_mul]
          refine hle_sum.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_lt : i < k + 2 := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
          have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi)
          have hih_prev := ih (by omega)
          have hcomp_i := abs_iteratedDeriv_comp_le (k := i) (F := deriv h) (g := h_inv)
            (A := fun l => B (l + 1)) (B := invConstVec B (k + 1)) hH hd
            (fun l _ => hB (l + 1) (by omega))
            (fun q _ _ => invConstVec_nonneg B hB (k + 1) q)
            (hh'_ck1.of_le (by exact_mod_cast (by omega : i ≤ k + 1)))
            (hinv_cr.of_le (by exact_mod_cast (by omega : i ≤ r)))
            (fun l hl x => by
              rw [← iteratedDeriv_succ']
              simpa [Nat.cast_add, Nat.cast_one] using hh_bd (l + 1) (by omega) (by omega) x)
            (fun q hq1 hqi x => hih_prev q hq1 (by omega) x) v
          have hrem_i := hih_prev (k + 2 - i) (by omega) (by omega) v
          have hpow_comb : H ^ ((i : ℝ) / d) * H ^ ((((k + 2 - i : ℕ) : ℝ) - 1) / d) =
              H ^ ((((k + 2 : ℕ) : ℝ) - 1) / d) := by
            rw [← Real.rpow_add hH]
            congr 1
            rw [Nat.cast_sub hi_lt.le]
            push_cast; ring
          have hnn1 : 0 ≤ compConst i (fun l => B (l + 1)) (invConstVec B (k + 1)) * H ^ ((i : ℝ) / d) :=
            mul_nonneg (compConst_nonneg i _ _ (fun l _ => hB (l + 1) (by omega))
              (fun q _ _ => invConstVec_nonneg B hB (k + 1) q)) (Real.rpow_pos_of_pos hH _).le
          have hnn2 : 0 ≤ invConstVec B (k + 1) (k + 2 - i) * H ^ ((((k + 2 - i : ℕ) : ℝ) - 1) / d) :=
            mul_nonneg (invConstVec_nonneg B hB (k + 1) _) (Real.rpow_pos_of_pos hH _).le
          calc ((k + 1).choose i : ℝ) * |iteratedDeriv i (deriv h ∘ h_inv) v| *
                |iteratedDeriv (k + 2 - i) h_inv v|
              ≤ ((k + 1).choose i : ℝ) *
                  (compConst i (fun l => B (l + 1)) (invConstVec B (k + 1)) * H ^ ((i : ℝ) / d)) *
                  (invConstVec B (k + 1) (k + 2 - i) * H ^ ((((k + 2 - i : ℕ) : ℝ) - 1) / d)) := by
                gcongr
            _ = ((k + 1).choose i : ℝ) * compConst i (fun l => B (l + 1)) (invConstVec B (k + 1)) *
                  invConstVec B (k + 1) (k + 2 - i) *
                  (H ^ ((i : ℝ) / d) * H ^ ((((k + 2 - i : ℕ) : ℝ) - 1) / d)) := by ring
            _ = ((k + 1).choose i : ℝ) * compConst i (fun l => B (l + 1)) (invConstVec B (k + 1)) *
                  invConstVec B (k + 1) (k + 2 - i) * H ^ ((((k + 2 : ℕ) : ℝ) - 1) / d) := by
                rw [hpow_comb]
        · simp only [invConstVec, hmeq, ↓reduceIte]
          exact ih (by omega) m hm1 (by omega) v
  exact hmain r le_rfl

/-- Positive-order weighted composition constant for `1 ≤ j`. -/
def compPosConst (j : ℕ) (A B : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range j,
    ((j - 1).choose i : ℝ) * compConst i (fun l => A (l + 1)) B * B (j - i)

lemma compPosConst_nonneg (j : ℕ) (A B : ℕ → ℝ)
    (hA : ∀ l, 1 ≤ l → 0 ≤ A l) (hB : ∀ m, 1 ≤ m → 0 ≤ B m) :
    0 ≤ compPosConst j A B := by
  unfold compPosConst
  refine Finset.sum_nonneg fun i hi => ?_
  have hij : i < j := Finset.mem_range.mp hi
  have h1 : 0 ≤ ((j - 1).choose i : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ compConst i (fun l => A (l + 1)) B :=
    compConst_nonneg i _ B (fun l _ => hA (l + 1) (by omega)) (fun m hm1 _ => hB m hm1)
  have h3 : 0 ≤ B (j - i) := hB (j - i) (by omega)
  positivity

/-- Positive-order weighted composition lemma: if `|F^{(m)}| ≤ A m * H^((m - 1) / d)` and
`|g^{(m)}| ≤ B m * H^((m - 1) / d)` for `1 ≤ m ≤ j`, then
`|(F ∘ g)^{(j)}| ≤ compPosConst j A B * H^((j - 1) / d)`. -/
lemma abs_iteratedDeriv_comp_pos {j : ℕ} (hj : 1 ≤ j) {F g : ℝ → ℝ} {A B : ℕ → ℝ} {H d : ℝ}
    (hH : 0 < H) (hd : 0 < d) (hA : ∀ l, 1 ≤ l → 0 ≤ A l) (hB : ∀ m, 1 ≤ m → 0 ≤ B m)
    (hF : ContDiff ℝ j F) (hg : ContDiff ℝ j g)
    (hF_bd : ∀ m, 1 ≤ m → m ≤ j → ∀ u, |iteratedDeriv m F u| ≤ A m * H ^ (((m : ℝ) - 1) / d))
    (hg_bd : ∀ m, 1 ≤ m → m ≤ j → ∀ u, |iteratedDeriv m g u| ≤ B m * H ^ (((m : ℝ) - 1) / d)) :
    ∀ u, |iteratedDeriv j (F ∘ g) u| ≤ compPosConst j A B * H ^ (((j : ℝ) - 1) / d) := by
  intro u
  set k : ℕ := j - 1
  have hjk : k + 1 = j := Nat.sub_add_cancel hj
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast hj)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast hj)
  have hF'_ck : ContDiff ℝ k (deriv F) := by
    have hF' : ContDiff ℝ ((k : ℕ∞) + 1) F := by
      have : ((k : ℕ∞) + 1 : WithTop ℕ∞) = (j : ℕ∞) := by norm_cast
      rw [this]; exact hF
    exact ((contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp hF').2.2
  have hg'_ck : ContDiff ℝ k (deriv g) := by
    have hg' : ContDiff ℝ ((k : ℕ∞) + 1) g := by
      have : ((k : ℕ∞) + 1 : WithTop ℕ∞) = (j : ℕ∞) := by norm_cast
      rw [this]; exact hg
    exact ((contDiff_succ_iff_deriv (n := (k : ℕ∞))).mp hg').2.2
  have hg_ck : ContDiff ℝ k g := hg.of_le (by exact_mod_cast (by omega : k ≤ j))
  have hderiv_comp : deriv (F ∘ g) = fun t => (deriv F ∘ g) t * deriv g t := by
    ext t
    exact ((hF1.differentiable one_ne_zero (g t)).hasDerivAt.comp t
      (hg1.differentiable one_ne_zero t).hasDerivAt).deriv
  have hiter_eq : iteratedDeriv j (F ∘ g) u =
      iteratedDeriv k (fun t => (deriv F ∘ g) t * deriv g t) u := by
    rw [← hjk, iteratedDeriv_succ', hderiv_comp]
  rw [hiter_eq, iteratedDeriv_mul_eq (hF'_ck.comp hg_ck) hg'_ck u]
  unfold compPosConst
  rw [show j = k + 1 from hjk.symm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcomp_i := abs_iteratedDeriv_comp_le (k := i) (F := deriv F) (g := g)
    (A := fun l => A (l + 1)) (B := B) hH hd
    (fun l _ => hA (l + 1) (by omega)) (fun m hm1 _ => hB m hm1)
    (hF'_ck.of_le (by exact_mod_cast hik)) (hg.of_le (by exact_mod_cast (by omega : i ≤ j)))
    (fun l hl x => by
      rw [← iteratedDeriv_succ']
      simpa [Nat.cast_add, Nat.cast_one] using hF_bd (l + 1) (by omega) (by omega) x)
    (fun m hm1 hmi x => hg_bd m hm1 (by omega) x) u
  have hfac2 : |iteratedDeriv (k - i) (deriv g) u| ≤
      B (k + 1 - i) * H ^ (((k - i : ℕ) : ℝ) / d) := by
    rw [← iteratedDeriv_succ']
    have hsub : k - i + 1 = k + 1 - i := by omega
    rw [hsub]
    have h := hg_bd (k + 1 - i) (by omega) (by omega) u
    have hcast : (((k + 1 - i : ℕ) : ℝ) - 1) = ((k - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : i ≤ k + 1), Nat.cast_sub hik]; push_cast; ring
    rwa [hcast] at h
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Nat.add_sub_cancel]
  have hpow : H ^ ((i : ℝ) / d) * H ^ (((k - i : ℕ) : ℝ) / d) =
      H ^ ((((k + 1 : ℕ) : ℝ) - 1) / d) := by
    rw [← Real.rpow_add hH]
    congr 1; rw [Nat.cast_sub hik]; push_cast; ring
  have hnn1 : 0 ≤ compConst i (fun l => A (l + 1)) B * H ^ ((i : ℝ) / d) :=
    mul_nonneg (compConst_nonneg i _ B (fun l _ => hA (l + 1) (by omega))
      (fun m hm1 _ => hB m hm1)) (Real.rpow_pos_of_pos hH _).le
  have hnn2 : 0 ≤ B (k + 1 - i) * H ^ (((k - i : ℕ) : ℝ) / d) :=
    mul_nonneg (hB (k + 1 - i) (by omega)) (Real.rpow_pos_of_pos hH _).le
  calc (k.choose i : ℝ) * |iteratedDeriv i (deriv F ∘ g) u| * |iteratedDeriv (k - i) (deriv g) u|
      ≤ (k.choose i : ℝ) * (compConst i (fun l => A (l + 1)) B * H ^ ((i : ℝ) / d)) *
          (B (k + 1 - i) * H ^ (((k - i : ℕ) : ℝ) / d)) := by gcongr
    _ = (k.choose i : ℝ) * compConst i (fun l => A (l + 1)) B * B (k + 1 - i) *
          (H ^ ((i : ℝ) / d) * H ^ (((k - i : ℕ) : ℝ) / d)) := by ring
    _ = (k.choose i : ℝ) * compConst i (fun l => A (l + 1)) B * B (k + 1 - i) *
          H ^ ((((k + 1 : ℕ) : ℝ) - 1) / d) := by rw [hpow]

/-! #### 4.4 High-derivative KAM step constant and Fourier truncation estimates -/

/-- Universal constant `kamHighConst s ≥ 1` for the high-derivative growth bound
`‖g̃‖_{C^s} ≤ kamHighConst s * M^4 * (1 + ‖g‖_{C^s})` (equation `eq:dioph-high`). -/
noncomputable def kamHighConst (s : ℕ) : ℝ :=
  let Bs : ℕ → ℝ := fun _ => 2 * interpConst (s - 1)
  let Ds : ℕ → ℝ := invConstVec Bs s
  let CTh : ℕ → ℝ := fun j => compPosConst j Bs Bs
  let Cconj : ℕ → ℝ := fun j => compPosConst j Ds CTh
  max 1 (1 + ∑ j ∈ Finset.range (s + 1), Cconj j)

lemma one_le_kamHighConst (s : ℕ) : 1 ≤ kamHighConst s := le_max_left _ _

lemma iteratedDeriv_id_ge_two {m : ℕ} (hm : 2 ≤ m) (u : ℝ) :
    iteratedDeriv m (fun t : ℝ => t) u = 0 := by
  have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
  rw [hm1, iteratedDeriv_succ']
  have hderiv : deriv (fun t : ℝ => t) = fun _ => (1 : ℝ) := by ext t; simp
  rw [hderiv, iteratedDeriv_const, ite_eq_right_iff.mpr (fun h0 => absurd h0 (by omega))]

/-- Equation `eq:dioph-high`: for any `s ≥ 2`, the conjugated perturbation `g_next` obeys
`∀ k ≤ s, |g_next^{(k)} u| ≤ kamHighConst s * M^4 * (1 + Gs)`. -/
lemma kam_high_norm_bound {s : ℕ} (hs : 2 ≤ s) {α M Gs : ℝ} (hM : 2 ≤ M) (hGs : 0 ≤ Gs)
    {g v h_inv : ℝ → ℝ}
    (hg_cs : ContDiff ℝ s g) (hv_cs : ContDiff ℝ s v)
    (hg' : ∀ u, |deriv g u| ≤ 1 / 2) (hv' : ∀ u, |deriv v u| ≤ 1 / 2)
    (hg_bd : ∀ k ≤ s, ∀ u, |iteratedDeriv k g u| ≤ Gs)
    (hv_bd : ∀ k ≤ s, ∀ u, |iteratedDeriv k v u| ≤ (1 / 2) * M ^ 4 * Gs)
    (hright : ∀ y, (fun u => u + v u) (h_inv y) = y)
    (hinv_cont : Continuous h_inv)
    (hgnext0 : ∀ u, |h_inv ((u + v u) + α + g (u + v u)) - (u + α)| ≤ 1) :
    let h : ℝ → ℝ := fun u => u + v u
    let T : ℝ → ℝ := fun u => u + α + g u
    let g_next : ℝ → ℝ := fun u => h_inv (T (h u)) - (u + α)
    ContDiff ℝ s g_next ∧
    ∀ k ≤ s, ∀ u, |iteratedDeriv k g_next u| ≤ kamHighConst s * M ^ 4 * (1 + Gs) := by
  intro h T g_next
  set H : ℝ := M ^ 4 * (1 + Gs) with hH_def
  have hM4_ge1 : (1 : ℝ) ≤ M ^ 4 := one_le_pow₀ (by linarith)
  have hH_ge1 : 1 ≤ H := by nlinarith
  have hH_pos : 0 < H := by linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hh_cs : ContDiff ℝ s h := contDiff_id.add hv_cs
  have hT_cs : ContDiff ℝ s T := (contDiff_id.add contDiff_const).add hg_cs
  have hh_deriv_eq : ∀ u, deriv h u = 1 + deriv v u := fun u => by
    have hv1 : ContDiff ℝ 1 v := hv_cs.of_le (by exact_mod_cast (by omega : 1 ≤ s))
    exact ((hasDerivAt_id u).add (hv1.differentiable one_ne_zero u).hasDerivAt).deriv
  have hT_deriv_eq : ∀ u, deriv T u = 1 + deriv g u := fun u => by
    have hg1 : ContDiff ℝ 1 g := hg_cs.of_le (by exact_mod_cast (by omega : 1 ≤ s))
    have h1 := ((hasDerivAt_id u).fun_add (hasDerivAt_const u α)).fun_add
      (hg1.differentiable one_ne_zero u).hasDerivAt
    simpa [T] using h1.deriv
  have hh_deriv_ge : ∀ u, (1 : ℝ) / 2 ≤ deriv h u := fun u => by
    rw [hh_deriv_eq u]; linarith [(abs_le.mp (hv' u)).1]
  have hh_deriv_le : ∀ u, |deriv h u| ≤ 2 := fun u => by
    rw [hh_deriv_eq u]; rw [abs_le]; constructor <;> linarith [(abs_le.mp (hv' u)).1, (abs_le.mp (hv' u)).2]
  have hT_deriv_le : ∀ u, |deriv T u| ≤ 2 := fun u => by
    rw [hT_deriv_eq u]; rw [abs_le]; constructor <;> linarith [(abs_le.mp (hg' u)).1, (abs_le.mp (hg' u)).2]
  have hinv_cs : ContDiff ℝ s h_inv :=
    contDiff_inv_of_deriv_ne_zero (by omega) hh_cs hright hinv_cont
      (fun u => by linarith [hh_deriv_ge u])
  have hgnext_cs : ContDiff ℝ s g_next :=
    (hinv_cs.comp (hT_cs.comp hh_cs)).sub (contDiff_id.add contDiff_const)
  refine ⟨hgnext_cs, ?_⟩
  -- Bound s-th derivative of h and T by H
  have hh_s : ∀ u, |iteratedDeriv s h u| ≤ H := fun u => by
    have heq : iteratedDeriv s h u = iteratedDeriv s v u := by
      have hadd := iteratedDeriv_fun_add ((contDiff_id (n := ∞)).of_le (by simp) |>.contDiffAt)
        hv_cs.contDiffAt (n := s) (x := u)
      have hid0 : iteratedDeriv s (id : ℝ → ℝ) u = 0 := iteratedDeriv_id_ge_two hs u
      simpa [h, hid0] using hadd
    rw [heq]
    have hv_s := hv_bd s le_rfl u
    have hM4_nn : 0 ≤ M ^ 4 := by positivity
    nlinarith
  have hT_s : ∀ u, |iteratedDeriv s T u| ≤ H := fun u => by
    have heq : iteratedDeriv s T u = iteratedDeriv s g u := by
      have h1 : ContDiff ℝ s (fun t : ℝ => t + α) := contDiff_id.add contDiff_const
      have hadd := iteratedDeriv_fun_add h1.contDiffAt hg_cs.contDiffAt (n := s) (x := u)
      have hlin : iteratedDeriv s (fun t : ℝ => t + α) u = 0 := by
        have hadd2 := iteratedDeriv_fun_add ((contDiff_id (n := ∞)).of_le (by simp) |>.contDiffAt)
          ((contDiff_const (n := ∞) (c := α)).of_le (by simp) |>.contDiffAt) (n := s) (x := u)
        have hid0 : iteratedDeriv s (id : ℝ → ℝ) u = 0 := iteratedDeriv_id_ge_two hs u
        simpa [hid0, iteratedDeriv_const,
          ite_eq_right_iff.mpr (fun h0 => absurd h0 (by omega : s ≠ 0))] using hadd2
      simpa [T, hlin] using hadd
    rw [heq]
    have hg_s := hg_bd s le_rfl u
    nlinarith
  -- Interpolate intermediate derivatives 1 ≤ j ≤ s
  let Bs : ℕ → ℝ := fun _ => 2 * interpConst (s - 1)
  have hBs_nn : ∀ m, 1 ≤ m → 0 ≤ Bs m := fun _ _ => by positivity [interpConst_pos (s - 1)]
  have hh_interp := iteratedDeriv_interp_from_deriv hs hh_cs hH_ge1 hh_deriv_le hh_s
  have hT_interp := iteratedDeriv_interp_from_deriv hs hT_cs hH_ge1 hT_deriv_le hT_s
  -- Pass bounds to h_inv, T ∘ h, and h_inv ∘ T ∘ h
  let Ds : ℕ → ℝ := invConstVec Bs s
  have hDs_nn : ∀ m, 1 ≤ m → 0 ≤ Ds m := fun m _ => invConstVec_nonneg Bs hBs_nn s m
  have hinv_bd : ∀ m, 1 ≤ m → m ≤ s → ∀ y,
      |iteratedDeriv m h_inv y| ≤ Ds m * H ^ (((m : ℝ) - 1) / ((s : ℝ) - 1)) :=
    abs_iteratedDeriv_inv_le (by omega) hH_pos hs_pos hBs_nn hh_cs hinv_cs hright hh_deriv_ge hh_interp
  let CTh : ℕ → ℝ := fun j => compPosConst j Bs Bs
  have hCTh_nn : ∀ m, 1 ≤ m → 0 ≤ CTh m := fun m _ => compPosConst_nonneg m Bs Bs hBs_nn hBs_nn
  have hTh_bd : ∀ j, 1 ≤ j → j ≤ s → ∀ u,
      |iteratedDeriv j (T ∘ h) u| ≤ CTh j * H ^ (((j : ℝ) - 1) / ((s : ℝ) - 1)) :=
    fun j hj1 hjs u => abs_iteratedDeriv_comp_pos hj1 hH_pos hs_pos hBs_nn hBs_nn
      (hT_cs.of_le (by exact_mod_cast hjs)) (hh_cs.of_le (by exact_mod_cast hjs))
      (fun m hm1 hmj x => hT_interp m hm1 (by omega) x)
      (fun m hm1 hmj x => hh_interp m hm1 (by omega) x) u
  let Cconj : ℕ → ℝ := fun j => compPosConst j Ds CTh
  have hCconj_nn : ∀ j, 0 ≤ Cconj j := fun j => compPosConst_nonneg j Ds CTh hDs_nn hCTh_nn
  have hconj_bd : ∀ j, 1 ≤ j → j ≤ s → ∀ u,
      |iteratedDeriv j (h_inv ∘ (T ∘ h)) u| ≤ Cconj j * H := by
    intro j hj1 hjs u
    have h1 := abs_iteratedDeriv_comp_pos hj1 hH_pos hs_pos hDs_nn hCTh_nn
      (hinv_cs.of_le (by exact_mod_cast hjs)) ((hT_cs.comp hh_cs).of_le (by exact_mod_cast hjs))
      (fun m hm1 hmj x => hinv_bd m hm1 (by omega) x)
      (fun m hm1 hmj x => hTh_bd m hm1 (by omega) x) u
    have hexp_le : ((j : ℝ) - 1) / ((s : ℝ) - 1) ≤ 1 := by
      rw [div_le_one hs_pos]
      have : (j : ℝ) ≤ (s : ℝ) := by exact_mod_cast hjs
      linarith
    have hpow_le : H ^ (((j : ℝ) - 1) / ((s : ℝ) - 1)) ≤ H := by
      simpa using Real.rpow_le_rpow_of_exponent_le hH_ge1 hexp_le
    exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (hCconj_nn j))
  -- Now conclude for all 0 ≤ k ≤ s
  intro k hks u
  have hCconj_le : ∀ j ≤ s, 1 + Cconj j ≤ kamHighConst s := by
    intro j hjs
    unfold kamHighConst
    refine le_trans ?_ (le_max_right _ _)
    have hsingle : Cconj j ≤ ∑ i ∈ Finset.range (s + 1), Cconj i :=
      Finset.single_le_sum (fun i _ => hCconj_nn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjs))
    linarith
  have hgnext_eq : g_next = fun u => (h_inv ∘ (T ∘ h)) u - (u + α) := rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [iteratedDeriv_zero]
    calc |g_next u| ≤ 1 := hgnext0 u
      _ ≤ 1 * H := by linarith
      _ ≤ kamHighConst s * H := mul_le_mul_of_nonneg_right (one_le_kamHighConst s) hH_pos.le
      _ = kamHighConst s * M ^ 4 * (1 + Gs) := by simp only [hH_def]; ring
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk1) with rfl | hk2
    · rw [iteratedDeriv_one]
      have hd1 : HasDerivAt (h_inv ∘ (T ∘ h)) (deriv (h_inv ∘ (T ∘ h)) u) u :=
        ((hinv_cs.comp (hT_cs.comp hh_cs)).of_le (by exact_mod_cast (by omega : 1 ≤ s))
          |>.differentiable one_ne_zero u).hasDerivAt
      have hd2 : HasDerivAt (fun t : ℝ => t + α) 1 u := by
        simpa using (hasDerivAt_id u).fun_add (hasDerivAt_const u α)
      have hdg : deriv g_next u = deriv (h_inv ∘ (T ∘ h)) u - 1 := (hd1.fun_sub hd2).deriv
      rw [hdg]
      have hc1 := hconj_bd 1 le_rfl (by omega) u
      rw [iteratedDeriv_one] at hc1
      have hle := hCconj_le 1 (by omega)
      calc |deriv (h_inv ∘ (T ∘ h)) u - 1|
          ≤ |deriv (h_inv ∘ (T ∘ h)) u| + 1 := by simpa using abs_sub (deriv (h_inv ∘ (T ∘ h)) u) 1
        _ ≤ Cconj 1 * H + 1 * H := by nlinarith
        _ = (1 + Cconj 1) * H := by ring
        _ ≤ kamHighConst s * H := mul_le_mul_of_nonneg_right hle hH_pos.le
        _ = kamHighConst s * M ^ 4 * (1 + Gs) := by simp only [hH_def]; ring
    · have hk_ge2 : 2 ≤ k := hk2
      have hiter_sub : iteratedDeriv k g_next u = iteratedDeriv k (h_inv ∘ (T ∘ h)) u := by
        have hlin : ContDiff ℝ k (fun t : ℝ => t + α) := contDiff_id.add contDiff_const
        have hsub := iteratedDeriv_fun_sub
          ((hinv_cs.comp (hT_cs.comp hh_cs)).of_le (by exact_mod_cast hks)).contDiffAt
          hlin.contDiffAt (n := k) (x := u)
        have hlin0 : iteratedDeriv k (fun t : ℝ => t + α) u = 0 := by
          have hadd := iteratedDeriv_fun_add ((contDiff_id (n := ∞)).of_le (by simp) |>.contDiffAt)
            ((contDiff_const (n := ∞) (c := α)).of_le (by simp) |>.contDiffAt) (n := k) (x := u)
          have hid0 : iteratedDeriv k (id : ℝ → ℝ) u = 0 := iteratedDeriv_id_ge_two hk_ge2 u
          simpa [hid0, iteratedDeriv_const,
            ite_eq_right_iff.mpr (fun h0 => absurd h0 (by omega : k ≠ 0))] using hadd
        simpa [hgnext_eq, hlin0] using hsub
      rw [hiter_sub]
      have hck := hconj_bd k hk1 hks u
      have hle := hCconj_le k hks
      calc |iteratedDeriv k (h_inv ∘ (T ∘ h)) u|
          ≤ Cconj k * H := hck
        _ ≤ (1 + Cconj k) * H := by nlinarith
        _ ≤ kamHighConst s * H := mul_le_mul_of_nonneg_right hle hH_pos.le
        _ = kamHighConst s * M ^ 4 * (1 + Gs) := by simp only [hH_def]; ring

/-- Elementary Fourier tail sum bound: for `M ≥ 2` and `r ≥ 2`,
`∑'_{|k| > ⌊M⌋} 1 / (2 π |k|)^r ≤ M^(1 - r)`. -/
lemma tsum_inv_int_pow_tail_le {M : ℝ} (hM : 2 ≤ M) {r : ℕ} (hr : 2 ≤ r) :
    ∑' k : ℤ, (if |(k : ℝ)| ≤ (Nat.floor M : ℝ) then (0 : ℝ)
      else 1 / (2 * Real.pi * |(k : ℝ)|) ^ r) ≤ M ^ (1 - (r : ℝ)) := by
  set K : ℕ := Nat.floor M
  have hK_ge2 : 2 ≤ K := Nat.le_floor (by exact_mod_cast hM)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < M := by linarith
  have hM_lt_K1 : M < (K : ℝ) + 1 := Nat.lt_floor_add_one M
  have hK_ge_half : M / 2 ≤ (K : ℝ) := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge2
    linarith
  -- Telescoping sum ∑_{m ≥ 0} (1/(K+m) - 1/(K+m+1)) = 1/K
  have htelesc : HasSum (fun m : ℕ => 1 / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ))
      (1 / (K : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ,
          ∑ m ∈ Finset.range N, (1 / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ)) =
            1 / (K : ℝ) - 1 / ((K + N : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, show K + (N + 1) = K + N + 1 by omega]
          ring
      simp_rw [hpart]
      have htend : Tendsto (fun N : ℕ => 1 / ((K + N : ℕ) : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + (K : ℝ))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine h1.congr fun N => ?_
        simp [one_div, add_comm]
      simpa using tendsto_const_nhds.sub htend
    · intro m
      have h1 : (0 : ℝ) < ((K + m : ℕ) : ℝ) := by positivity
      have h2 : ((K + m : ℕ) : ℝ) ≤ ((K + m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have := one_div_le_one_div_of_le h1 h2
      linarith
  -- Bound the shifted nat tail ∑_{m ≥ 0} 1 / (K + m + 1)^r ≤ M^(2 - r) / K
  have hnat_tail : ∑' n : ℕ, (if n ≤ K then (0 : ℝ) else 1 / (n : ℝ) ^ r) ≤
      M ^ (2 - (r : ℝ)) / (K : ℝ) := by
    have hsum_nat : Summable (fun n : ℕ => if n ≤ K then (0 : ℝ) else 1 / (n : ℝ) ^ r) := by
      have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (r : ℝ))⁻¹) :=
        Real.summable_nat_rpow_inv.mpr (by exact_mod_cast (by omega : 1 < r))
      refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) h1
      split_ifs
      · positivity
      · rw [one_div, Real.rpow_natCast]
    have hshift : (∑' n : ℕ, if n ≤ K then (0 : ℝ) else 1 / (n : ℝ) ^ r) =
        ∑' m : ℕ, (1 / ((K + m + 1 : ℕ) : ℝ) ^ r) := by
      rw [← hsum_nat.sum_add_tsum_nat_add (K + 1)]
      have hfin0 : ∑ i ∈ Finset.range (K + 1), (if i ≤ K then (0 : ℝ) else 1 / (i : ℝ) ^ r) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        simp [this]
      rw [hfin0, zero_add]
      congr 1; ext m
      have hgt : ¬ (m + (K + 1) ≤ K) := by omega
      simp [show m + (K + 1) = K + m + 1 by omega]
    rw [hshift]
    have hterm_le : ∀ m : ℕ, 1 / ((K + m + 1 : ℕ) : ℝ) ^ r ≤
        M ^ (2 - (r : ℝ)) * (1 / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ)) := by
      intro m
      set a : ℝ := ((K + m : ℕ) : ℝ)
      have ha_pos : 0 < a := by positivity
      have ha1_eq : ((K + m + 1 : ℕ) : ℝ) = a + 1 := by simp [a]
      have ha1_ge : M ≤ a + 1 := by
        have hKm : (K : ℝ) ≤ a := by simp only [a, Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) m]
        linarith
      rw [ha1_eq]
      have hpow_ge : a * (a + 1) * M ^ (r - 2) ≤ (a + 1) ^ r := by
        have h1 : (a + 1) ^ r = (a + 1) ^ (r - 2) * ((a + 1) * (a + 1)) := by
          rw [← sq, ← pow_add, Nat.sub_add_cancel hr]
        rw [h1]
        have h2 : M ^ (r - 2) ≤ (a + 1) ^ (r - 2) :=
          pow_le_pow_left₀ hM_pos.le ha1_ge (r - 2)
        have h3 : a * (a + 1) ≤ (a + 1) * (a + 1) := by nlinarith
        have h4 := mul_le_mul h2 h3 (by positivity) (by positivity)
        linarith
      have hdiff : 1 / a - 1 / (a + 1) = 1 / (a * (a + 1)) := by
        field_simp [ha_pos.ne', (show a + 1 ≠ 0 by linarith)]; ring
      rw [hdiff]
      have hM_rpow : M ^ (2 - (r : ℝ)) = (M ^ (r - 2))⁻¹ := by
        rw [← Real.rpow_natCast M (r - 2), ← Real.rpow_neg hM_pos.le, Nat.cast_sub hr]
        congr 1; push_cast; ring
      rw [hM_rpow, inv_mul_eq_div, div_div, one_div_le_one_div (by positivity) (by positivity)]
      exact hpow_ge
    have hsum_lhs : Summable (fun m : ℕ => 1 / ((K + m + 1 : ℕ) : ℝ) ^ r) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hterm_le (htelesc.summable.mul_left _)
    calc ∑' m : ℕ, 1 / ((K + m + 1 : ℕ) : ℝ) ^ r
        ≤ ∑' m : ℕ, M ^ (2 - (r : ℝ)) * (1 / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ)) :=
          hsum_lhs.tsum_le_tsum hterm_le (htelesc.summable.mul_left _)
      _ = M ^ (2 - (r : ℝ)) * ∑' m : ℕ, (1 / ((K + m : ℕ) : ℝ) - 1 / ((K + m + 1 : ℕ) : ℝ)) :=
          tsum_mul_left
      _ = M ^ (2 - (r : ℝ)) * (1 / (K : ℝ)) := by rw [htelesc.tsum_eq]
      _ = M ^ (2 - (r : ℝ)) / (K : ℝ) := by ring
  -- Now relate the ℤ-sum to 2 / (2π)^r times the ℕ-tail sum
  let fZ : ℤ → ℝ := fun k =>
    if |(k : ℝ)| ≤ (K : ℝ) then 0 else 1 / (2 * Real.pi * |(k : ℝ)|) ^ r
  have hfZ_sum : Summable fZ := by
    refine Summable.of_nonneg_of_le (fun k => by simp only [fZ]; split_ifs <;> positivity)
      (fun k => ?_) ((summable_inv_int_pow hr).mul_left (1 / (2 * Real.pi) ^ r))
    simp only [fZ]
    by_cases h1 : |(k : ℝ)| ≤ (K : ℝ)
    · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
    · have hk0 : k ≠ 0 := by intro h0; subst h0; simp at h1
      simp only [h1, hk0, ↓reduceIte]
      rw [mul_pow, one_div, one_div, mul_inv]
  have hfZ0 : fZ 0 = 0 := by simp [fZ]
  have hsum_int : (∑' k : ℤ, fZ k) =
      2 / (2 * Real.pi) ^ r * ∑' n : ℕ, (if n ≤ K then (0 : ℝ) else 1 / (n : ℝ) ^ r) := by
    have hfZ_even : ∀ k : ℤ, fZ (-k) = fZ k := fun k => by simp [fZ]
    let f1 : ℤ → ℝ := fun k => if 0 ≤ k then fZ k else 0
    let f2 : ℤ → ℝ := fun k => if k < 0 then fZ k else 0
    have hf1_sum : Summable f1 :=
      Summable.of_nonneg_of_le (fun k => by simp only [f1, fZ]; split_ifs <;> positivity)
        (fun k => by simp only [f1]; split_ifs; exact le_rfl; simp only [fZ]; split_ifs <;> positivity) hfZ_sum
    have hf2_sum : Summable f2 :=
      Summable.of_nonneg_of_le (fun k => by simp only [f2, fZ]; split_ifs <;> positivity)
        (fun k => by simp only [f2]; split_ifs; exact le_rfl; simp only [fZ]; split_ifs <;> positivity) hfZ_sum
    have hsplit_int : ∑' k : ℤ, fZ k = (∑' k : ℤ, f1 k) + (∑' k : ℤ, f2 k) := by
      rw [← hf1_sum.tsum_add hf2_sum]
      congr 1; ext k
      simp only [f1, f2]
      rcases le_or_gt 0 k with hk | hk
      · have hnot : ¬ k < 0 := not_lt.mpr hk
        simp [hk, hnot]
      · have hnot : ¬ 0 ≤ k := not_le.mpr hk
        simp [hk, hnot]
    have hf1_eq : ∑' k : ℤ, f1 k = ∑' n : ℕ, fZ (Int.ofNat n) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun (n : Function.support (fun n : ℕ => fZ (Int.ofNat n))) =>
          (Int.ofNat n.1 : ℤ)) ?_ ?_ ?_
      · intro a b hab; exact Subtype.ext (Int.ofNat.inj hab)
      · intro z hz
        simp only [Function.mem_support, f1] at hz
        have hnn : 0 ≤ z := by by_contra h; simp [h] at hz
        lift z to ℕ using hnn
        refine ⟨⟨z, ?_⟩, rfl⟩
        simp only [Function.mem_support, Int.ofNat_eq_natCast]
        simpa using hz
      · intro n; simp [f1]
    have hf2_eq : ∑' k : ℤ, f2 k = ∑' n : ℕ, fZ (Int.negSucc n) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun (n : Function.support (fun n : ℕ => fZ (Int.negSucc n))) =>
          (Int.negSucc n.1 : ℤ)) ?_ ?_ ?_
      · intro a b hab; exact Subtype.ext (Int.negSucc.inj hab)
      · intro z hz
        simp only [Function.mem_support, f2] at hz
        have hneg : z < 0 := by by_contra h; simp [h] at hz
        cases z with
        | ofNat m => exact absurd hneg (not_lt.mpr (Int.natCast_nonneg m))
        | negSucc m =>
          refine ⟨⟨m, ?_⟩, rfl⟩
          simp only [Function.mem_support]
          simpa [hneg] using hz
      · intro n; simp [f2, Int.negSucc_lt_zero]
    have h1 : Summable (fun n : ℕ => fZ (Int.ofNat n)) :=
      hfZ_sum.comp_injective Int.ofNat_injective
    have hneg_eq : (∑' n : ℕ, fZ (Int.negSucc n)) = ∑' n : ℕ, fZ (Int.ofNat n) := by
      rw [h1.tsum_eq_zero_add]
      have hz0 : fZ (Int.ofNat 0) = 0 := hfZ0
      rw [hz0, zero_add]
      congr 1; ext n
      have hns : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
      rw [hns, hfZ_even]
    have h_eq_nat : (∑' n : ℕ, fZ (Int.ofNat n)) =
        (1 / (2 * Real.pi) ^ r) * ∑' n : ℕ, (if n ≤ K then (0 : ℝ) else 1 / (n : ℝ) ^ r) := by
      rw [← tsum_mul_left]
      congr 1; ext n
      have hcast : ((Int.ofNat n : ℤ) : ℝ) = (n : ℝ) := by simp
      have habs : |((Int.ofNat n : ℤ) : ℝ)| = (n : ℝ) := by
        rw [hcast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      simp only [fZ, habs, Nat.cast_le]
      split_ifs
      · ring
      · rw [mul_pow]; ring
    rw [hsplit_int, hf1_eq, hf2_eq, hneg_eq, h_eq_nat]
    ring
  change (∑' k : ℤ, fZ k) ≤ _
  rw [hsum_int]
  have hpi_pow : (4 : ℝ) ≤ (2 * Real.pi) ^ r := by
    have h2pi : (6 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc (4 : ℝ) ≤ 6 ^ 2 := by norm_num
      _ ≤ (2 * Real.pi) ^ 2 := by gcongr
      _ ≤ (2 * Real.pi) ^ r := pow_le_pow_right₀ (by linarith) hr
  calc 2 / (2 * Real.pi) ^ r * ∑' n : ℕ, (if n ≤ K then (0 : ℝ) else 1 / (n : ℝ) ^ r)
      ≤ 2 / (2 * Real.pi) ^ r * (M ^ (2 - (r : ℝ)) / (K : ℝ)) := by gcongr
    _ ≤ 2 / (2 * Real.pi) ^ r * (M ^ (2 - (r : ℝ)) / (M / 2)) := by gcongr
    _ = (4 / (2 * Real.pi) ^ r) * (M ^ (2 - (r : ℝ)) / M) := by ring
    _ ≤ 1 * (M ^ (2 - (r : ℝ)) / M) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one (by positivity)]; exact hpi_pow
    _ = M ^ (1 - (r : ℝ)) := by
        rw [one_mul, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hM_pos]
        congr 1; ring

/-- Truncated Fourier solution of the linearized cohomological equation at cutoff `M`. -/
noncomputable def kamV (g : ℝ → ℝ) (α M : ℝ) (u : ℝ) : ℝ :=
  (∑ k ∈ (Finset.Icc (-(Nat.floor M : ℤ)) (Nat.floor M : ℤ)).erase 0,
    (fourierCoeff1D g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1)) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))).re

lemma kamV_periodic (g : ℝ → ℝ) (α M u : ℝ) : kamV g α M (u + 1) = kamV g α M u := by
  unfold kamV
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * ((u + 1 : ℝ) : ℂ) =
    2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) + 2 * Real.pi * Complex.I * (k : ℂ) by
    push_cast; ring, Complex.exp_add, exp_two_pi_I_int, mul_one]

lemma kamV_contDiff (g : ℝ → ℝ) (α M : ℝ) : ContDiff ℝ ∞ (kamV g α M) := by
  refine Complex.reCLM.contDiff.comp ?_
  refine ContDiff.sum fun k _ => ?_
  exact contDiff_const.mul (ContDiff.cexp (contDiff_const.mul Complex.ofRealCLM.contDiff))

lemma iteratedDeriv_kamV (g : ℝ → ℝ) (α M : ℝ) (j : ℕ) (u : ℝ) :
    iteratedDeriv j (kamV g α M) u =
      (∑ k ∈ (Finset.Icc (-(Nat.floor M : ℤ)) (Nat.floor M : ℤ)).erase 0,
        (fourierCoeff1D g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1)) *
          (2 * Real.pi * Complex.I * (k : ℂ)) ^ j *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))).re := by
  let S : Finset ℤ := (Finset.Icc (-(Nat.floor M : ℤ)) (Nat.floor M : ℤ)).erase 0
  let c : ℤ → ℂ := fun k =>
    fourierCoeff1D g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1)
  have hiterC : ∀ m : ℕ, ∀ x : ℝ,
      iteratedDeriv m (fun t : ℝ => ∑ k ∈ S, c k *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) x =
      ∑ k ∈ S, c k * (2 * Real.pi * Complex.I * (k : ℂ)) ^ m *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv m (fun t : ℝ => ∑ k ∈ S, c k *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) =
          fun t : ℝ => ∑ k ∈ S, c k * (2 * Real.pi * Complex.I * (k : ℂ)) ^ m *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := funext ih
      rw [hfun]
      have hd : HasDerivAt (fun t : ℝ => ∑ k ∈ S, c k * (2 * Real.pi * Complex.I * (k : ℂ)) ^ m *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))
          (∑ k ∈ S, c k * (2 * Real.pi * Complex.I * (k : ℂ)) ^ (m + 1) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) x := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have h1 := (hasDerivAt_cexp_linear (2 * Real.pi * Complex.I * (k : ℂ)) x).const_mul
          (c k * (2 * Real.pi * Complex.I * (k : ℂ)) ^ m)
        convert h1 using 1
        rw [pow_succ]; ring
      exact hd.deriv
  have hre : ∀ m : ℕ, ∀ F : ℝ → ℂ, ContDiff ℝ m F → ∀ x : ℝ,
      iteratedDeriv m (fun t => (F t).re) x = (iteratedDeriv m F x).re := by
    intro m
    induction m with
    | zero => intro F _ x; simp
    | succ m ih =>
      intro F hF x
      have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.succ_pos m)
      have hF' : ContDiff ℝ m (deriv F) :=
        ((contDiff_succ_iff_deriv (n := (m : ℕ∞))).mp (by simpa using hF)).2.2
      have hd_re : deriv (fun t => (F t).re) = fun t => (deriv F t).re := by
        ext t
        have hd := (hF1.differentiable one_ne_zero t).hasDerivAt
        change deriv (Complex.reCLM ∘ F) t = (deriv F t).re
        simpa using (Complex.reCLM.hasFDerivAt.comp t hd.hasFDerivAt).hasDerivAt.deriv
      rw [iteratedDeriv_succ', iteratedDeriv_succ', hd_re, ih (deriv F) hF' x]
  have hF_cd : ContDiff ℝ j (fun t : ℝ => ∑ k ∈ S, c k *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) :=
    (ContDiff.sum (n := ∞) fun k _ => contDiff_const.mul
      (ContDiff.cexp (contDiff_const.mul Complex.ofRealCLM.contDiff))).of_le (by simp)
  change iteratedDeriv j (fun t : ℝ => (∑ k ∈ S, c k *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))).re) u = _
  rw [hre j _ hF_cd u, hiterC j u]

lemma dioph_divisor_lb {α M₀ M : ℝ} (hM₀ : 2 ≤ M₀) (hM : M₀ ≤ M) (hdioph : IsDioph1D M₀ α)
    {k : ℤ} (hk : k ≠ 0) :
    4 * M⁻¹ * (|(k : ℝ)|) ^ (-2 : ℝ) ≤
      ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1‖ := by
  have h1 := four_mul_distInt_le_norm_exp_sub_one ((k : ℝ) * α)
  rw [show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (α : ℂ) =
    2 * Real.pi * Complex.I * (((k : ℝ) * α : ℝ) : ℂ) by push_cast; ring]
  have hm1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
  have hm_eq : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hdist_eq : distInt ((k : ℝ) * α) = distInt ((k.natAbs : ℝ) * α) := by
    rcases le_or_gt 0 k with hk0 | hk0
    · have hcast : (k.natAbs : ℝ) = (k : ℝ) := by rw [hm_eq, abs_of_nonneg (by exact_mod_cast hk0)]
      rw [hcast]
    · have hcast : (k.natAbs : ℝ) = -(k : ℝ) := by rw [hm_eq, abs_of_neg (by exact_mod_cast hk0)]
      rw [hcast, neg_mul, distInt_neg]
  have hd := hdioph k.natAbs hm1
  rw [← hdist_eq, hm_eq] at hd
  have hinv_le : M⁻¹ ≤ M₀⁻¹ := inv_anti₀ (by linarith) hM
  have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hpow_nn : 0 ≤ |(k : ℝ)| ^ (-2 : ℝ) := by positivity
  calc 4 * M⁻¹ * |(k : ℝ)| ^ (-2 : ℝ)
      ≤ 4 * M₀⁻¹ * |(k : ℝ)| ^ (-2 : ℝ) := by gcongr
    _ ≤ 4 * distInt ((k : ℝ) * α) := by linarith
    _ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * α : ℝ) : ℂ)) - 1‖ := h1

lemma card_erase_zero_Icc_le (K : ℕ) :
    (((Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0).card : ℝ) ≤ 2 * (K : ℝ) := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Finset.card_erase_of_mem h0, Int.card_Icc]
  have hval : ((K : ℤ) + 1 - -(K : ℤ)).toNat = 2 * K + 1 := by omega
  rw [hval, Nat.add_sub_cancel]
  push_cast; linarith

/-- Direct `C^j` bound for `kamV g α M` in terms of `‖g‖_∞ ≤ G0`:
`|iteratedDeriv j (kamV g α M) u| ≤ (1 / 2) * (2 π)^j * M^(j + 4) * G0`. -/
lemma abs_iteratedDeriv_kamV_direct {g : ℝ → ℝ} {α M₀ M G0 : ℝ}
    (hM₀ : 2 ≤ M₀) (hM : M₀ ≤ M) (hdioph : IsDioph1D M₀ α)
    (hg_cont : Continuous g) (hG0 : 0 ≤ G0) (hg0 : ∀ u, |g u| ≤ G0) (j : ℕ) (u : ℝ) :
    |iteratedDeriv j (kamV g α M) u| ≤ (1 / 2) * (2 * Real.pi) ^ j * M ^ (j + 4) * G0 := by
  rw [iteratedDeriv_kamV]
  set K : ℕ := Nat.floor M
  set S : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
  have hM_pos : 0 < M := by linarith
  have hK_le : (K : ℝ) ≤ M := Nat.floor_le hM_pos.le
  calc |(∑ k ∈ S, (fourierCoeff1D g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1)) *
          (2 * Real.pi * Complex.I * (k : ℂ)) ^ j *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))).re|
      ≤ ‖∑ k ∈ S, (fourierCoeff1D g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1)) *
          (2 * Real.pi * Complex.I * (k : ℂ)) ^ j *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ k ∈ S, ‖(fourierCoeff1D g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1)) *
          (2 * Real.pi * Complex.I * (k : ℂ)) ^ j *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ S, (G0 * (M ^ 3 / 4) * (2 * Real.pi * M) ^ j) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_ne : k ≠ 0 := Finset.ne_of_mem_erase hk
        have hk_mem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)
        have hk_abs : |(k : ℝ)| ≤ M := by
          have : |(k : ℝ)| ≤ (K : ℝ) := by
            rw [abs_le]; constructor
            · exact_mod_cast hk_mem.1
            · exact_mod_cast hk_mem.2
          linarith
        have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk_ne)
        rw [norm_mul, norm_mul, norm_div, norm_pow, norm_two_pi_I_mul_int,
          show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) =
            2 * Real.pi * Complex.I * (((k : ℝ) * u : ℝ) : ℂ) by push_cast; ring,
          norm_exp_two_pi_I_mul, mul_one]
        have hfc : ‖fourierCoeff1D g k‖ ≤ G0 := norm_fourierCoeff1D_le hg_cont (fun x _ => hg0 x) k
        have hlb := dioph_divisor_lb hM₀ hM hdioph hk_ne
        have hlb_pos : 0 < 4 * M⁻¹ * |(k : ℝ)| ^ (-2 : ℝ) := by positivity
        have hdiv : ‖fourierCoeff1D g k‖ /
            ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1‖ ≤ G0 * (M ^ 3 / 4) := by
          calc ‖fourierCoeff1D g k‖ /
                ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1‖
              ≤ G0 / (4 * M⁻¹ * |(k : ℝ)| ^ (-2 : ℝ)) :=
                div_le_div₀ hG0 hfc hlb_pos hlb
            _ = G0 * (M * |(k : ℝ)| ^ 2 / 4) := by
                rw [Real.rpow_neg hk_pos.le, Real.rpow_two]
                field_simp [hM_pos.ne', hk_pos.ne']
            _ ≤ G0 * (M * M ^ 2 / 4) := by gcongr
            _ = G0 * (M ^ 3 / 4) := by ring
        have hpow_le : (2 * Real.pi * |(k : ℝ)|) ^ j ≤ (2 * Real.pi * M) ^ j :=
          pow_le_pow_left₀ (by positivity) (by gcongr) j
        exact mul_le_mul hdiv hpow_le (by positivity) (by positivity)
    _ = (S.card : ℝ) * (G0 * (M ^ 3 / 4) * (2 * Real.pi * M) ^ j) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * M) * (G0 * (M ^ 3 / 4) * (2 * Real.pi * M) ^ j) := by
        have hcard : (S.card : ℝ) ≤ 2 * M := (card_erase_zero_Icc_le K).trans (by linarith)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (1 / 2) * (2 * Real.pi) ^ j * M ^ (j + 4) * G0 := by
        rw [mul_pow, pow_add]; ring

/-- IBP `C^j` bound for `kamV g α M` in terms of `‖g^{(j)}‖_∞ ≤ Gj`:
`|iteratedDeriv j (kamV g α M) u| ≤ (1 / 2) * M^4 * Gj`. -/
lemma abs_iteratedDeriv_kamV_ibp {g : ℝ → ℝ} {α M₀ M Gj : ℝ}
    (hM₀ : 2 ≤ M₀) (hM : M₀ ≤ M) (hdioph : IsDioph1D M₀ α)
    (hg_per : ∀ u, g (u + 1) = g u) {j : ℕ} (hg_cj : ContDiff ℝ j g)
    (hGj : 0 ≤ Gj) (hgj : ∀ u, |iteratedDeriv j g u| ≤ Gj) (u : ℝ) :
    |iteratedDeriv j (kamV g α M) u| ≤ (1 / 2) * M ^ 4 * Gj := by
  rw [iteratedDeriv_kamV]
  set K : ℕ := Nat.floor M
  set S : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
  have hM_pos : 0 < M := by linarith
  have hK_le : (K : ℝ) ≤ M := Nat.floor_le hM_pos.le
  calc |(∑ k ∈ S, (fourierCoeff1D g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1)) *
          (2 * Real.pi * Complex.I * (k : ℂ)) ^ j *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))).re|
      ≤ ‖∑ k ∈ S, (fourierCoeff1D g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1)) *
          (2 * Real.pi * Complex.I * (k : ℂ)) ^ j *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ k ∈ S, ‖(fourierCoeff1D g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1)) *
          (2 * Real.pi * Complex.I * (k : ℂ)) ^ j *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ S, (Gj * (M ^ 3 / 4)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_ne : k ≠ 0 := Finset.ne_of_mem_erase hk
        have hk_mem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)
        have hk_abs : |(k : ℝ)| ≤ M := by
          have : |(k : ℝ)| ≤ (K : ℝ) := by
            rw [abs_le]; constructor
            · exact_mod_cast hk_mem.1
            · exact_mod_cast hk_mem.2
          linarith
        have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk_ne)
        have hibp := fourierCoeff1D_ibp hg_per hg_cj hk_ne
        have h2pik_ne : ((2 : ℂ) * Real.pi * Complex.I * (k : ℂ)) ^ j ≠ 0 := by
          have : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
              (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
              (Int.cast_ne_zero.mpr hk_ne)
          exact pow_ne_zero j this
        have hrew : (fourierCoeff1D g k / (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1)) *
            (2 * Real.pi * Complex.I * (k : ℂ)) ^ j =
            fourierCoeff1D (iteratedDeriv j g) k /
              (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1) := by
          rw [hibp]; field_simp [h2pik_ne]
        rw [hrew, norm_mul, norm_div,
          show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) =
            2 * Real.pi * Complex.I * (((k : ℝ) * u : ℝ) : ℂ) by push_cast; ring,
          norm_exp_two_pi_I_mul, mul_one]
        have hfc : ‖fourierCoeff1D (iteratedDeriv j g) k‖ ≤ Gj :=
          norm_fourierCoeff1D_le (hg_cj.continuous_iteratedDeriv j le_rfl) (fun x _ => hgj x) k
        have hlb := dioph_divisor_lb hM₀ hM hdioph hk_ne
        have hlb_pos : 0 < 4 * M⁻¹ * |(k : ℝ)| ^ (-2 : ℝ) := by positivity
        calc ‖fourierCoeff1D (iteratedDeriv j g) k‖ /
              ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1‖
            ≤ Gj / (4 * M⁻¹ * |(k : ℝ)| ^ (-2 : ℝ)) := div_le_div₀ hGj hfc hlb_pos hlb
          _ = Gj * (M * |(k : ℝ)| ^ 2 / 4) := by
              rw [Real.rpow_neg hk_pos.le, Real.rpow_two]
              field_simp [hM_pos.ne', hk_pos.ne']
          _ ≤ Gj * (M * M ^ 2 / 4) := by gcongr
          _ = Gj * (M ^ 3 / 4) := by ring
    _ = (S.card : ℝ) * (Gj * (M ^ 3 / 4)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * M) * (Gj * (M ^ 3 / 4)) := by
        have hcard : (S.card : ℝ) ≤ 2 * M := (card_erase_zero_Icc_le K).trans (by linarith)
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (1 / 2) * M ^ 4 * Gj := by ring

/-- Tail bound for the linearized cohomological equation with truncation `M`:
`|g u - (fourierCoeff1D g 0).re - (kamV g α M (u + α) - kamV g α M u)| ≤ Gr * M^(1 - r)`. -/
lemma abs_kam_tail_le {g : ℝ → ℝ} {α M₀ M Gr : ℝ}
    (hM₀ : 2 ≤ M₀) (hM : M₀ ≤ M) (hdioph : IsDioph1D M₀ α)
    (hg_per : ∀ u, g (u + 1) = g u) {r : ℕ} (hr : 2 ≤ r) (hg_cr : ContDiff ℝ r g)
    (hGr : 0 ≤ Gr) (hgr : ∀ u, |iteratedDeriv r g u| ≤ Gr) (u : ℝ) :
    |g u - (fourierCoeff1D g 0).re - (kamV g α M (u + α) - kamV g α M u)| ≤
      Gr * M ^ (1 - (r : ℝ)) := by
  set K : ℕ := Nat.floor M
  set S : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
  have hM2 : 2 ≤ M := le_trans hM₀ hM
  have hg_sum : Summable (fourierCoeff1D g) :=
    summable_fourierCoeff1D_of_contDiff hg_per (hg_cr.of_le (by exact_mod_cast hr))
  have hinv := hasSum_fourier1D hg_per hg_cr.continuous hg_sum u
  -- Compute kamV(u + α) - kamV(u) = (∑_{k ∈ S} ĝ(k) exp(2πi k u)).re
  have hdiff_v : kamV g α M (u + α) - kamV g α M u =
      (∑ k ∈ S, fourierCoeff1D g k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))).re := by
    unfold kamV
    rw [← Complex.sub_re, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_ne : k ≠ 0 := Finset.ne_of_mem_erase hk
    have hden : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) - 1 ≠ 0 := by
      have hlb := dioph_divisor_lb hM₀ hM hdioph hk_ne
      have hk_pos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk_ne)
      have hM_pos : 0 < M := by linarith
      have hpos : 0 < 4 * M⁻¹ * |(k : ℝ)| ^ (-2 : ℝ) := by positivity
      exact norm_pos_iff.mp (lt_of_lt_of_le hpos hlb)
    have hexp_add : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((u + α : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp_add]
    field_simp [hden]
  -- Combine 0 and S into Icc (-K) K
  let term : ℤ → ℂ := fun k =>
    fourierCoeff1D g k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hlow_sum : (fourierCoeff1D g 0).re + (kamV g α M (u + α) - kamV g α M u) =
      (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term k).re := by
    rw [hdiff_v, ← Complex.add_re]
    congr 1
    have hsplit := Finset.add_sum_erase (Finset.Icc (-(K : ℤ)) (K : ℤ)) term h0_mem
    rw [← hsplit]
    simp [term, S]
  have htail_hasSum : HasSum (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℂ) else term k)
      ((g u : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term k) := by
    have hfin : HasSum (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then term k else 0)
        (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term k) := by
      have h1 : HasSum (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then term k else 0)
          (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
            if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then term k else 0) :=
        hasSum_sum_of_ne_finset_zero (fun k hk => by simp [hk])
      convert h1 using 1
      refine (Finset.sum_congr rfl fun k hk => by simp [hk]).symm
    exact (hinv.sub hfin).congr_fun fun k => by
      dsimp only [term]; split_ifs <;> simp
  have hdiff_eq : g u - (fourierCoeff1D g 0).re - (kamV g α M (u + α) - kamV g α M u) =
      ((g u : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term k).re := by
    rw [Complex.sub_re, Complex.ofReal_re, ← hlow_sum]; ring
  rw [hdiff_eq, ← htail_hasSum.tsum_eq]
  -- Bound norm of tail tsum by Gr * tsum_inv_int_pow_tail_le
  let bound : ℤ → ℝ := fun k =>
    if |(k : ℝ)| ≤ (K : ℝ) then 0 else Gr * (1 / (2 * Real.pi * |(k : ℝ)|) ^ r)
  have hbound_sum : Summable bound := by
    refine Summable.of_nonneg_of_le (fun k => by simp only [bound]; split_ifs <;> positivity)
      (fun k => ?_) ((summable_inv_int_pow hr).mul_left (Gr / (2 * Real.pi) ^ r))
    simp only [bound]
    by_cases h1 : |(k : ℝ)| ≤ (K : ℝ)
    · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
    · have hk0 : k ≠ 0 := by intro h0; subst h0; simp at h1
      simp only [h1, hk0, ↓reduceIte]
      rw [mul_pow]; ring_nf; rfl
  have hterm_bd : ∀ k : ℤ, ‖if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℂ) else term k‖ ≤ bound k := by
    intro k
    have hiff : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) ↔ |(k : ℝ)| ≤ (K : ℝ) := by
      rw [Finset.mem_Icc, abs_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)
    · simp [hk, bound, hiff.mp hk]
    · have hk' : ¬ |(k : ℝ)| ≤ (K : ℝ) := fun h => hk (hiff.mpr h)
      have hk_ne : k ≠ 0 := fun h0 => hk (h0 ▸ h0_mem)
      simp only [hk, ↓reduceIte, bound, hk']
      simp only [term, norm_mul,
        show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) =
          2 * Real.pi * Complex.I * (((k : ℝ) * u : ℝ) : ℂ) by push_cast; ring,
        norm_exp_two_pi_I_mul, mul_one]
      have hd := norm_fourierCoeff1D_le_of_iteratedDeriv_bound hg_per hg_cr (fun x _ => hgr x) hk_ne
      rwa [div_eq_mul_one_div] at hd
  calc |(∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℂ) else term k).re|
      ≤ ‖∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℂ) else term k‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑' k : ℤ, bound k := norm_tsum_le_tsum_norm (htail_hasSum.summable.norm) |>.trans
        (htail_hasSum.summable.norm.tsum_le_tsum hterm_bd hbound_sum)
    _ = Gr * ∑' k : ℤ, (if |(k : ℝ)| ≤ (K : ℝ) then (0 : ℝ)
          else 1 / (2 * Real.pi * |(k : ℝ)|) ^ r) := by
        rw [← tsum_mul_left]; congr 1; ext k; simp only [bound]; split_ifs <;> ring
    _ ≤ Gr * M ^ (1 - (r : ℝ)) :=
        mul_le_mul_of_nonneg_left (tsum_inv_int_pow_tail_le hM2 hr) hGr

/-- Fourier splitting bound for `deriv g`: if `g` is `1`-periodic `C^r` (`r ≥ 3`),
`|g| ≤ G0`, `|g^{(r)}| ≤ Gr`, and `M ≥ 2`, then
`|deriv g u| ≤ 4 π M^2 G0 + Gr M^(2 - r)`. -/
lemma abs_deriv_g_le_of_fourier {g : ℝ → ℝ} {M G0 Gr : ℝ} (hM : 2 ≤ M)
    (hg_per : ∀ u, g (u + 1) = g u) {r : ℕ} (hr : 3 ≤ r) (hg_cr : ContDiff ℝ r g)
    (hG0 : 0 ≤ G0) (hGr : 0 ≤ Gr)
    (hg0 : ∀ u, |g u| ≤ G0) (hgr : ∀ u, |iteratedDeriv r g u| ≤ Gr) (u : ℝ) :
    |deriv g u| ≤ 4 * Real.pi * M ^ 2 * G0 + Gr * M ^ (2 - (r : ℝ)) := by
  set K : ℕ := Nat.floor M
  have hM_pos : 0 < M := by linarith
  have hK_le : (K : ℝ) ≤ M := Nat.floor_le hM_pos.le
  have hg'_per : ∀ t, deriv g (t + 1) = deriv g t := periodic_deriv hg_per
  have hg'_cr1 : ContDiff ℝ ((r - 1 : ℕ) : WithTop ℕ∞) (deriv g) := by
    have h1 : ContDiff ℝ (((r - 1 : ℕ) : ℕ∞) + 1) g := by
      have : (((r - 1 : ℕ) : ℕ∞) + 1 : WithTop ℕ∞) = (r : ℕ∞) := by
        have : (r - 1) + 1 = r := Nat.sub_add_cancel (by omega)
        norm_cast
      rw [this]; exact hg_cr
    exact ((contDiff_succ_iff_deriv (n := ((r - 1 : ℕ) : ℕ∞))).mp h1).2.2
  have hg'_sum : Summable (fourierCoeff1D (deriv g)) :=
    summable_fourierCoeff1D_of_contDiff hg'_per (hg'_cr1.of_le (by exact_mod_cast (by omega : 2 ≤ r - 1)))
  have hinv := hasSum_fourier1D hg'_per hg'_cr1.continuous hg'_sum u
  let term : ℤ → ℂ := fun k =>
    fourierCoeff1D (deriv g) k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (u : ℂ))
  have h0_val : fourierCoeff1D (deriv g) 0 = 0 := by
    unfold fourierCoeff1D
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      intervalIntegral.integral_ofReal]
    have hg1 : ContDiff ℝ 1 g := hg_cr.of_le (by exact_mod_cast (by omega : 1 ≤ r))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun x _ => (hg1.differentiable one_ne_zero x).hasDerivAt)
      ((hg1.continuous_deriv le_rfl).intervalIntegrable 0 1)
    have hg10 : g 1 = g 0 := by simpa using hg_per 0
    rw [hftc, hg10, sub_self, Complex.ofReal_zero]
  -- Split the series into |k| ≤ K and |k| > K
  have hlow_sum : HasSum (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then term k else 0)
      (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term k) := by
    have h1 : HasSum (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then term k else 0)
        (∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then term k else 0) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => by simp [hk])
    convert h1 using 1
    refine (Finset.sum_congr rfl fun k hk => by simp [hk]).symm
  have hhigh_sum : HasSum (fun k : ℤ => if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℂ) else term k)
      (((deriv g u : ℝ) : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term k) :=
    (hinv.sub hlow_sum).congr_fun fun k => by dsimp only [term]; split_ifs <;> simp
  -- Bound low frequencies (0 < |k| ≤ K)
  have hlow_bd : ‖∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term k‖ ≤ 4 * Real.pi * M ^ 2 * G0 := by
    have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.add_sum_erase _ _ h0_mem]
    have ht0 : term 0 = 0 := by simp [term, h0_val]
    rw [ht0, zero_add]
    set S : Finset ℤ := (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0
    calc ‖∑ k ∈ S, term k‖
        ≤ ∑ k ∈ S, ‖term k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ S, (2 * Real.pi * M * G0) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_ne : k ≠ 0 := Finset.ne_of_mem_erase hk
          have hk_mem := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hk)
          have hk_abs : |(k : ℝ)| ≤ M := by
            have : |(k : ℝ)| ≤ (K : ℝ) := by
              rw [abs_le]; constructor
              · exact_mod_cast hk_mem.1
              · exact_mod_cast hk_mem.2
            linarith
          have hibp := fourierCoeff1D_ibp hg_per (hg_cr.of_le (by exact_mod_cast (by omega : 1 ≤ r))) hk_ne
          rw [iteratedDeriv_one, pow_one] at hibp
          have hfc_eq : fourierCoeff1D (deriv g) k =
              fourierCoeff1D g k * (2 * Real.pi * Complex.I * (k : ℂ)) := by
            have hne : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
                (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
                (Int.cast_ne_zero.mpr hk_ne)
            rw [hibp, div_mul_cancel₀ _ hne]
          simp only [term, hfc_eq]
          rw [norm_mul (fourierCoeff1D g k * _), norm_mul (fourierCoeff1D g k),
            norm_two_pi_I_mul_int,
            show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) =
              2 * Real.pi * Complex.I * (((k : ℝ) * u : ℝ) : ℂ) by push_cast; ring,
            norm_exp_two_pi_I_mul, mul_one]
          have hfc_le : ‖fourierCoeff1D g k‖ ≤ G0 :=
            norm_fourierCoeff1D_le hg_cr.continuous (fun x _ => hg0 x) k
          calc ‖fourierCoeff1D g k‖ * (2 * Real.pi * |(k : ℝ)|)
              ≤ G0 * (2 * Real.pi * M) := mul_le_mul hfc_le (by gcongr) (by positivity) hG0
            _ = 2 * Real.pi * M * G0 := by ring
      _ = (S.card : ℝ) * (2 * Real.pi * M * G0) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * M) * (2 * Real.pi * M * G0) :=
          mul_le_mul_of_nonneg_right ((card_erase_zero_Icc_le K).trans (by linarith)) (by positivity)
      _ = 4 * Real.pi * M ^ 2 * G0 := by ring
  -- Bound high frequencies (|k| > K) using r - 1 ≥ 2
  have hhigh_bd : ‖((deriv g u : ℝ) : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term k‖ ≤
      Gr * M ^ (2 - (r : ℝ)) := by
    rw [← hhigh_sum.tsum_eq]
    let bound : ℤ → ℝ := fun k =>
      if |(k : ℝ)| ≤ (K : ℝ) then 0 else Gr * (1 / (2 * Real.pi * |(k : ℝ)|) ^ (r - 1))
    have hbound_sum : Summable bound := by
      refine Summable.of_nonneg_of_le (fun k => by simp only [bound]; split_ifs <;> positivity)
        (fun k => ?_) ((summable_inv_int_pow (by omega : 2 ≤ r - 1)).mul_left (Gr / (2 * Real.pi) ^ (r - 1)))
      simp only [bound]
      by_cases h1 : |(k : ℝ)| ≤ (K : ℝ)
      · simp only [h1, ↓reduceIte]; split_ifs <;> positivity
      · have hk0 : k ≠ 0 := by intro h0; subst h0; simp at h1
        simp only [h1, hk0, ↓reduceIte]
        rw [mul_pow]; ring_nf; rfl
    have hterm_bd : ∀ k : ℤ, ‖if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℂ) else term k‖ ≤ bound k := by
      intro k
      have hiff : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) ↔ |(k : ℝ)| ≤ (K : ℝ) := by
        rw [Finset.mem_Icc, abs_le]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      by_cases hk : k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ)
      · simp [hk, bound, hiff.mp hk]
      · have hk' : ¬ |(k : ℝ)| ≤ (K : ℝ) := fun h => hk (hiff.mpr h)
        have h0_mem : (0 : ℤ) ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hk_ne : k ≠ 0 := fun h0 => hk (h0 ▸ h0_mem)
        simp only [hk, ↓reduceIte, bound, hk']
        simp only [term, norm_mul,
          show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) * (u : ℂ) =
            2 * Real.pi * Complex.I * (((k : ℝ) * u : ℝ) : ℂ) by push_cast; ring,
          norm_exp_two_pi_I_mul, mul_one]
        have hiter_eq : ∀ x, |iteratedDeriv (r - 1) (deriv g) x| ≤ Gr := fun x => by
          rw [← iteratedDeriv_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
          exact hgr x
        have hd := norm_fourierCoeff1D_le_of_iteratedDeriv_bound hg'_per hg'_cr1
          (fun x _ => hiter_eq x) hk_ne
        rwa [div_eq_mul_one_div] at hd
    have hexp_eq : 1 - ((r - 1 : ℕ) : ℝ) = 2 - (r : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ r)]; push_cast; ring
    calc ‖∑' k : ℤ, if k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ) then (0 : ℂ) else term k‖
        ≤ ∑' k : ℤ, bound k := norm_tsum_le_tsum_norm (hhigh_sum.summable.norm) |>.trans
            (hhigh_sum.summable.norm.tsum_le_tsum hterm_bd hbound_sum)
      _ = Gr * ∑' k : ℤ, (if |(k : ℝ)| ≤ (K : ℝ) then (0 : ℝ)
            else 1 / (2 * Real.pi * |(k : ℝ)|) ^ (r - 1)) := by
          rw [← tsum_mul_left]; congr 1; ext k; simp only [bound]; split_ifs <;> ring
      _ ≤ Gr * M ^ (1 - ((r - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_int_pow_tail_le hM (by omega)) hGr
      _ = Gr * M ^ (2 - (r : ℝ)) := by rw [hexp_eq]
  -- Triangle inequality on deriv g u
  have htri : |deriv g u| = ‖((deriv g u : ℝ) : ℂ)‖ := by simp
  rw [htri]
  calc ‖((deriv g u : ℝ) : ℂ)‖
      = ‖(∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term k) +
          (((deriv g u : ℝ) : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term k)‖ := by ring_nf
    _ ≤ ‖∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term k‖ +
          ‖((deriv g u : ℝ) : ℂ) - ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), term k‖ := norm_add_le _ _
    _ ≤ 4 * Real.pi * M ^ 2 * G0 + Gr * M ^ (2 - (r : ℝ)) := add_le_add hlow_bd hhigh_bd

/-- Single KAM step with general regularity `r ≥ 3` and bounds `G0, Gr`:
constructs `h(u) = u + kamV g α M u`, its inverse `h_inv`, and the conjugated perturbation
`g_next(u) = h_inv (T (h u)) - (u + α)` with explicit `C^0` contraction bound. -/
lemma kam_step_general {α M₀ M G0 Gr : ℝ} (hM₀ : 2 ≤ M₀) (hM : M₀ ≤ M) (hdioph : IsDioph1D M₀ α)
    {r : ℕ} (hr : 3 ≤ r) {g : ℝ → ℝ} (hg_per : ∀ u, g (u + 1) = g u) (hg_cr : ContDiff ℝ r g)
    (hT_mono : ∀ u, 0 < 1 + deriv g u)
    (hT_trans : ∀ (T : CircleLift), (∀ u, T u = u + α + g u) → T.transNum = α)
    (hG0 : 0 ≤ G0) (hGr : 0 ≤ Gr)
    (hg0 : ∀ u, |g u| ≤ G0) (hgr : ∀ u, |iteratedDeriv r g u| ≤ Gr)
    (hv'_small : Real.pi * M ^ 5 * G0 ≤ 1 / 2) :
    let v : ℝ → ℝ := kamV g α M
    let h : ℝ → ℝ := fun u => u + v u
    let T : ℝ → ℝ := fun u => u + α + g u
    ∃ h_inv : ℝ → ℝ,
      (∀ u, h_inv (h u) = u) ∧
      (∀ y, h (h_inv y) = y) ∧
      ContDiff ℝ ∞ h_inv ∧
      (∀ y, h_inv (y + 1) = h_inv y + 1) ∧
      (∀ y₁ y₂, |h_inv y₁ - h_inv y₂| ≤ 2 * |y₁ - y₂|) ∧
      (let g_next : ℝ → ℝ := fun u => h_inv (T (h u)) - (u + α);
        (∀ u, g_next (u + 1) = g_next u) ∧
        ContDiff ℝ r g_next ∧
        (ContDiff ℝ ∞ g → ContDiff ℝ ∞ g_next) ∧
        (∀ u, 0 < 1 + deriv g_next u) ∧
        (∀ (T_next : CircleLift), (∀ u, T_next u = u + α + g_next u) → T_next.transNum = α) ∧
        (∀ u, |g_next u| ≤
          4 * ((4 * Real.pi * M ^ 2 * G0 + Gr * M ^ (2 - (r : ℝ))) * ((1 / 2) * M ^ 4 * G0) +
            Gr * M ^ (1 - (r : ℝ))))) := by
  intro v h T
  have hv_cd : ContDiff ℝ ∞ v := kamV_contDiff g α M
  have hv_per : ∀ u, v (u + 1) = v u := kamV_periodic g α M
  have hv0_bd : ∀ u, |v u| ≤ (1 / 2) * M ^ 4 * G0 := fun u => by
    simpa using abs_iteratedDeriv_kamV_direct hM₀ hM hdioph hg_cr.continuous hG0 hg0 0 u
  have hv1_bd : ∀ u, |deriv v u| ≤ Real.pi * M ^ 5 * G0 := fun u => by
    have h1 := abs_iteratedDeriv_kamV_direct hM₀ hM hdioph hg_cr.continuous hG0 hg0 1 u
    rw [iteratedDeriv_one, pow_one] at h1
    linarith
  have hh_cd : ContDiff ℝ ∞ h := contDiff_id.add hv_cd
  have hh_per : ∀ u, h (u + 1) = h u + 1 := fun u => by simp only [h, hv_per]; ring
  have hh_deriv_ge : ∀ u, (1 : ℝ) / 2 ≤ deriv h u := fun u => by
    have hd : deriv h u = 1 + deriv v u :=
      ((hasDerivAt_id u).add (hv_cd.differentiable (by simp) u).hasDerivAt).deriv
    rw [hd]; linarith [(abs_le.mp (hv1_bd u)).1, hv'_small]
  obtain ⟨h_inv, hleft, hright, hh_mono, hinv_mono, hinv_cont, hinv_per, hinv_lip⟩ :=
    exists_inv_of_degree_one_deriv_ge_half (hh_cd.of_le (by simp)) hh_per hh_deriv_ge
  have hinv_smooth : ContDiff ℝ ∞ h_inv :=
    contDiff_infty_inv_of_deriv_ne_zero hh_cd hright hinv_cont (fun u => by linarith [hh_deriv_ge u])
  let g_next : ℝ → ℝ := fun u => h_inv (T (h u)) - (u + α)
  -- Build CircleLift for T
  have hT_cd : ContDiff ℝ r T := (contDiff_id.add contDiff_const).add hg_cr
  have hT_deriv_pos : ∀ u, 0 < deriv T u := fun u => by
    have hg1 : ContDiff ℝ 1 g := hg_cr.of_le (by exact_mod_cast (by omega : 1 ≤ r))
    have hd : deriv T u = 1 + deriv g u := by
      simpa [T] using (((hasDerivAt_id u).fun_add (hasDerivAt_const u α)).fun_add
        (hg1.differentiable one_ne_zero u).hasDerivAt).deriv
    rw [hd]; exact hT_mono u
  have hT_smono : StrictMono T := strictMono_of_deriv_pos hT_deriv_pos
  have hT_per : ∀ u, T (u + 1) = T u + 1 := fun u => by simp only [T, hg_per]; ring
  let TLift : CircleLift :=
    { toFun := T
      continuous_toFun := hT_cd.continuous
      monotone_toFun := hT_smono.monotone
      periodic_toFun := hT_per }
  have hTLift_trans : TLift.transNum = α := hT_trans TLift (fun _ => rfl)
  -- Properties of g_next
  have hgnext_per : ∀ u, g_next (u + 1) = g_next u := fun u => by
    simp only [g_next, hh_per, hT_per, hinv_per]; ring
  have hgnext_cr : ContDiff ℝ r g_next :=
    ((hinv_smooth.of_le (by simp)).comp (hT_cd.comp (hh_cd.of_le (by simp)))).sub
      (contDiff_id.add contDiff_const)
  have hgnext_smooth : ContDiff ℝ ∞ g → ContDiff ℝ ∞ g_next := fun hgs =>
    (hinv_smooth.comp (((contDiff_id.add contDiff_const).add hgs).comp hh_cd)).sub
      (contDiff_id.add contDiff_const)
  have hgnext_deriv_pos : ∀ u, 0 < 1 + deriv g_next u := by
    intro u
    have hgn1 : ContDiff ℝ 1 g_next := hgnext_cr.of_le (by exact_mod_cast (by omega : 1 ≤ r))
    have hsum_eq : (fun t => t + α + g_next t) = fun t => h_inv (T (h t)) := by
      ext t; simp [g_next]
    have h1 : deriv (fun t => t + α + g_next t) u = 1 + deriv g_next u := by
      simpa using (((hasDerivAt_id u).fun_add (hasDerivAt_const u α)).fun_add
        (hgn1.differentiable one_ne_zero u).hasDerivAt).deriv
    rw [← h1, hsum_eq]
    have hT1 : ContDiff ℝ 1 T := hT_cd.of_le (by exact_mod_cast (by omega : 1 ≤ r))
    have hd_comp : HasDerivAt (fun t => h_inv (T (h t)))
        (deriv h_inv (T (h u)) * (deriv T (h u) * deriv h u)) u := by
      have d1 := (hh_cd.differentiable (by simp) u).hasDerivAt
      have d2 := (hT1.differentiable one_ne_zero (h u)).hasDerivAt
      have d3 := (hinv_smooth.differentiable (by simp) (T (h u))).hasDerivAt
      change HasDerivAt ((h_inv ∘ T) ∘ h) _ u
      simpa [mul_assoc] using (d3.comp (h u) d2).comp u d1
    rw [hd_comp.deriv]
    have hd_inv_pos : 0 < deriv h_inv (T (h u)) := by
      have hd := hasDerivAt_inv_of_deriv_ne_zero (hh_cd.of_le (by simp)) hright hinv_cont
        (fun x => by linarith [hh_deriv_ge x]) (T (h u))
      rw [hd.deriv]
      exact inv_pos.mpr (by linarith [hh_deriv_ge (h_inv (T (h u)))])
    exact mul_pos hd_inv_pos (mul_pos (hT_deriv_pos (h u)) (by linarith [hh_deriv_ge u]))
  have hgnext_trans : ∀ (T_next : CircleLift), (∀ u, T_next u = u + α + g_next u) →
      T_next.transNum = α := by
    intro T_next hTn
    have hconj : ∀ u, T_next u = h_inv (TLift (h u)) := fun u => by
      rw [hTn u]; simp [g_next, TLift]
    exact (CircleLift.transNum_conj TLift T_next h h_inv hh_per hh_cd.continuous hright hconj).trans
      hTLift_trans
  -- Quantitative C^0 bound on g_next
  have hgnext_c0 : ∀ u, |g_next u| ≤
      4 * ((4 * Real.pi * M ^ 2 * G0 + Gr * M ^ (2 - (r : ℝ))) * ((1 / 2) * M ^ 4 * G0) +
        Gr * M ^ (1 - (r : ℝ))) := by
    set Rbd : ℝ := (4 * Real.pi * M ^ 2 * G0 + Gr * M ^ (2 - (r : ℝ))) * ((1 / 2) * M ^ 4 * G0) +
      Gr * M ^ (1 - (r : ℝ))
    let rem : ℝ → ℝ := fun u => (g (u + v u) - g u) +
      (g u - (fourierCoeff1D g 0).re - (v (u + α) - v u))
    have hrem_eq : ∀ u, T (h u) - h (u + α) = (fourierCoeff1D g 0).re + rem u := fun u => by
      simp only [T, h, rem]; ring
    have hrem_bd : ∀ u, |rem u| ≤ Rbd := by
      intro u
      have hM2 : 2 ≤ M := le_trans hM₀ hM
      have hg'_bd : ∀ x, |deriv g x| ≤ 4 * Real.pi * M ^ 2 * G0 + Gr * M ^ (2 - (r : ℝ)) :=
        abs_deriv_g_le_of_fourier hM2 hg_per hr hg_cr hG0 hGr hg0 hgr
      have hg1 : ContDiff ℝ 1 g := hg_cr.of_le (by exact_mod_cast (by omega : 1 ≤ r))
      have hmvt : |g (u + v u) - g u| ≤
          (4 * Real.pi * M ^ 2 * G0 + Gr * M ^ (2 - (r : ℝ))) * |v u| := by
        have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (s := Set.univ)
          (fun x _ => hg1.differentiable one_ne_zero x)
          (fun x _ => by simpa [Real.norm_eq_abs] using hg'_bd x) convex_univ (Set.mem_univ u)
          (Set.mem_univ (u + v u))
        simpa [Real.norm_eq_abs] using h
      have hdiff_le : |g (u + v u) - g u| ≤
          (4 * Real.pi * M ^ 2 * G0 + Gr * M ^ (2 - (r : ℝ))) * ((1 / 2) * M ^ 4 * G0) :=
        hmvt.trans (mul_le_mul_of_nonneg_left (hv0_bd u) (by positivity))
      have htail_le : |g u - (fourierCoeff1D g 0).re - (v (u + α) - v u)| ≤
          Gr * M ^ (1 - (r : ℝ)) :=
        abs_kam_tail_le hM₀ hM hdioph hg_per (by omega) hg_cr hGr hgr u
      exact (abs_add_le _ _).trans (add_le_add hdiff_le htail_le)
    -- Zero crossing of T(h u) - h(u + α) bounds |(fourierCoeff1D g 0).re| ≤ Rbd
    obtain ⟨u₀, hu₀⟩ := CircleLift.exists_zero_conj_defect TLift hTLift_trans h h_inv
      hh_per hh_cd.continuous hh_mono hleft hright hinv_cont
    have hmean_bd : |(fourierCoeff1D g 0).re| ≤ Rbd := by
      have h0 : (fourierCoeff1D g 0).re + rem u₀ = 0 := by
        rw [← hrem_eq u₀]; exact hu₀
      have hneg : (fourierCoeff1D g 0).re = -rem u₀ := by linarith
      rw [hneg, abs_neg]; exact hrem_bd u₀
    intro u
    have hdef_le : |T (h u) - h (u + α)| ≤ 2 * Rbd := by
      rw [hrem_eq u]
      calc |(fourierCoeff1D g 0).re + rem u|
          ≤ |(fourierCoeff1D g 0).re| + |rem u| := abs_add_le _ _
        _ ≤ Rbd + Rbd := add_le_add hmean_bd (hrem_bd u)
        _ = 2 * Rbd := by ring
    have hgnext_lip : |g_next u| ≤ 2 * |T (h u) - h (u + α)| := by
      have := hinv_lip (T (h u)) (h (u + α))
      rwa [hleft (u + α)] at this
    linarith
  exact ⟨h_inv, hleft, hright, hinv_smooth, hinv_per, hinv_lip,
    hgnext_per, hgnext_cr, hgnext_smooth, hgnext_deriv_pos, hgnext_trans, hgnext_c0⟩

/-! #### 4.5 KAM iteration and `circle_linearization_C1` -/

/-- Universal threshold `kamMMin ≥ 100` for the quantitative local circle linearization theorem. -/
noncomputable def kamMMin : ℝ := max 100 (2 * kamHighConst 48)

/-- Universal derivative deviation constant `kamCLin > 0` for `circle_linearization_C1`. -/
noncomputable def kamCLin : ℝ := 4 * Real.pi

lemma kamMMin_ge_100 : (100 : ℝ) ≤ kamMMin := le_max_left _ _

lemma kamMMin_ge_two : (2 : ℝ) ≤ kamMMin := le_trans (by norm_num) kamMMin_ge_100

lemma kamCLin_pos : 0 < kamCLin := by unfold kamCLin; positivity

/-- Cutoff sequence `kamM M₀ i = M₀ ^ ((3 / 2) ^ i)`. -/
noncomputable def kamM (M₀ : ℝ) (i : ℕ) : ℝ := M₀ ^ ((3 / 2 : ℝ) ^ i)

lemma kamM_zero (M₀ : ℝ) : kamM M₀ 0 = M₀ := by simp [kamM]

lemma kamM_succ {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (i : ℕ) :
    kamM M₀ (i + 1) = (kamM M₀ i) ^ (3 / 2 : ℝ) := by
  unfold kamM
  rw [← Real.rpow_mul hM₀, pow_succ]

lemma kamM_ge_base {M₀ : ℝ} (hM₀ : 1 ≤ M₀) (i : ℕ) : M₀ ≤ kamM M₀ i := by
  unfold kamM
  have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  simpa using Real.rpow_le_rpow_of_exponent_le hM₀ h1

lemma kamM_ge_mul_two_pow {M₀ : ℝ} (hM₀ : 4 ≤ M₀) (i : ℕ) :
    M₀ * (2 : ℝ) ^ i ≤ kamM M₀ i := by
  induction i with
  | zero => simp [kamM_zero]
  | succ i ih =>
    have hM_ge4 : 4 ≤ kamM M₀ i := le_trans hM₀ (kamM_ge_base (by linarith) i)
    have hM_pos : 0 < kamM M₀ i := by linarith
    have hsqrt : (2 : ℝ) ≤ (kamM M₀ i) ^ (1 / 2 : ℝ) := by
      have h1 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := h1.symm
        _ ≤ (kamM M₀ i) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 4) hM_ge4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hstep : 2 * kamM M₀ i ≤ kamM M₀ (i + 1) := by
      rw [kamM_succ (by linarith), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hM_pos, Real.rpow_one]
      nlinarith
    calc M₀ * (2 : ℝ) ^ (i + 1) = 2 * (M₀ * (2 : ℝ) ^ i) := by rw [pow_succ]; ring
      _ ≤ 2 * kamM M₀ i := by gcongr
      _ ≤ kamM M₀ (i + 1) := hstep

lemma summable_kamM_rpow_neg {M₀ p : ℝ} (hM₀ : 4 ≤ M₀) (hp : 0 < p) :
    Summable (fun i : ℕ => (kamM M₀ i) ^ (-p)) := by
  have hgeom : Summable (fun i : ℕ => M₀ ^ (-p) * ((2 : ℝ) ^ (-p)) ^ i) := by
    refine (summable_geometric_of_lt_one (by positivity) ?_).mul_left _
    rw [Real.rpow_neg (by norm_num)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hp)
  refine Summable.of_nonneg_of_le (fun i => by
    have : 0 < kamM M₀ i := by linarith [kamM_ge_base (by linarith : 1 ≤ M₀) i]
    positivity) (fun i => ?_) hgeom
  have h1 := kamM_ge_mul_two_pow hM₀ i
  have hpos : 0 < M₀ * (2 : ℝ) ^ i := by positivity
  calc (kamM M₀ i) ^ (-p) ≤ (M₀ * (2 : ℝ) ^ i) ^ (-p) :=
        Real.rpow_le_rpow_of_nonpos hpos h1 (by linarith)
    _ = M₀ ^ (-p) * ((2 : ℝ) ^ i) ^ (-p) := Real.mul_rpow (by linarith) (by positivity)
    _ = M₀ ^ (-p) * ((2 : ℝ) ^ (-p)) ^ i := by
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) i, ← Real.rpow_mul (by norm_num), mul_comm]

lemma tsum_kamM_rpow_neg_le {M₀ p : ℝ} (hM₀ : 4 ≤ M₀) (hp : 1 ≤ p) :
    ∑' i : ℕ, (kamM M₀ i) ^ (-p) ≤ 2 * M₀ ^ (-p) := by
  have hgeom : HasSum (fun i : ℕ => M₀ ^ (-p) * ((2 : ℝ) ^ (-p)) ^ i)
      (M₀ ^ (-p) * (1 - (2 : ℝ) ^ (-p))⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) (by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by linarith)))).mul_left _
  have hle : ∀ i : ℕ, (kamM M₀ i) ^ (-p) ≤ M₀ ^ (-p) * ((2 : ℝ) ^ (-p)) ^ i := fun i => by
    have h1 := kamM_ge_mul_two_pow hM₀ i
    have hpos : 0 < M₀ * (2 : ℝ) ^ i := by positivity
    calc (kamM M₀ i) ^ (-p) ≤ (M₀ * (2 : ℝ) ^ i) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos hpos h1 (by linarith)
      _ = M₀ ^ (-p) * ((2 : ℝ) ^ i) ^ (-p) := Real.mul_rpow (by linarith) (by positivity)
      _ = M₀ ^ (-p) * ((2 : ℝ) ^ (-p)) ^ i := by
          congr 1
          rw [← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) i, ← Real.rpow_mul (by norm_num), mul_comm]
  have h2p : (2 : ℝ) ^ (-p) ≤ 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), one_div]
    exact inv_anti₀ (by norm_num) (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp)
  have hinv_le : (1 - (2 : ℝ) ^ (-p))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc ∑' i : ℕ, (kamM M₀ i) ^ (-p)
      ≤ ∑' i : ℕ, M₀ ^ (-p) * ((2 : ℝ) ^ (-p)) ^ i :=
        (summable_kamM_rpow_neg hM₀ (by linarith)).tsum_le_tsum hle hgeom.summable
    _ = M₀ ^ (-p) * (1 - (2 : ℝ) ^ (-p))⁻¹ := hgeom.tsum_eq
    _ ≤ M₀ ^ (-p) * 2 := mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 2 * M₀ ^ (-p) := by ring

/-- State of the `C^48` KAM iteration at step `i`. -/
structure KAMState (α M₀ : ℝ) (i : ℕ) where
  g : ℝ → ℝ
  g_per : ∀ u, g (u + 1) = g u
  g_c48 : ContDiff ℝ 48 g
  T_mono : ∀ u, 0 < 1 + deriv g u
  T_trans : ∀ (T : CircleLift), (∀ u, T u = u + α + g u) → T.transNum = α
  g_c0 : ∀ u, |g u| ≤ (kamM M₀ i) ^ (-20 : ℝ)
  g_c48_bd : ∀ k ≤ 48, ∀ u, |iteratedDeriv k g u| ≤ (kamM M₀ i) ^ (12 : ℝ)

/-- One inductive step `KAMState α M₀ i → KAMState α M₀ (i + 1)` together with the step
conjugacy `h_i = id + v_i` and its inverse `h_i⁻¹`. -/
noncomputable def kamStepNext {α M₀ : ℝ} (hM₀ : kamMMin ≤ M₀) (hdioph : IsDioph1D M₀ α)
    {i : ℕ} (st : KAMState α M₀ i) :
    { p : KAMState α M₀ (i + 1) × (ℝ → ℝ) //
      let v := kamV st.g α (kamM M₀ i)
      let h := fun u => u + v u
      let h_inv := p.2
      (∀ u, h_inv (h u) = u) ∧
      (∀ y, h (h_inv y) = y) ∧
      ContDiff ℝ ∞ h_inv ∧
      (∀ y, h_inv (y + 1) = h_inv y + 1) ∧
      (∀ y₁ y₂, |h_inv y₁ - h_inv y₂| ≤ 2 * |y₁ - y₂|) ∧
      (∀ u, p.1.g u = h_inv ((h u) + α + st.g (h u)) - (u + α)) ∧
      (ContDiff ℝ ∞ st.g → ContDiff ℝ ∞ p.1.g) } := by
  set M : ℝ := kamM M₀ i
  have hM₀_ge100 : (100 : ℝ) ≤ M₀ := le_trans kamMMin_ge_100 hM₀
  have hM_ge_M₀ : M₀ ≤ M := kamM_ge_base (by linarith) i
  have hM_ge100 : (100 : ℝ) ≤ M := le_trans hM₀_ge100 hM_ge_M₀
  have hM_pos : 0 < M := by linarith
  have hM_ge_high : 2 * kamHighConst 48 ≤ M := le_trans (le_max_right _ _) (le_trans hM₀ hM_ge_M₀)
  have hM15 : (100 : ℝ) ^ (15 : ℝ) ≤ M ^ (15 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hM_ge100 (by norm_num)
  have hv'_small : Real.pi * M ^ 5 * M ^ (-20 : ℝ) ≤ 1 / 2 := by
    have hpow : M ^ 5 * M ^ (-20 : ℝ) = (M ^ (15 : ℝ))⁻¹ := by
      rw [← Real.rpow_natCast M 5, ← Real.rpow_add hM_pos, ← Real.rpow_neg hM_pos.le]
      congr 1; norm_num
    rw [mul_assoc Real.pi, hpow]
    have hinv : (M ^ (15 : ℝ))⁻¹ ≤ ((100 : ℝ) ^ (15 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) hM15
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h100 : (8 : ℝ) ≤ (100 : ℝ) ^ (15 : ℝ) := by norm_num
    have hinv2 : ((100 : ℝ) ^ (15 : ℝ))⁻¹ ≤ 1 / 8 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) h100
    nlinarith [Real.pi_pos]
  have hstep := kam_step_general (by linarith : 2 ≤ M₀) hM_ge_M₀ hdioph (r := 48) (by omega)
    st.g_per st.g_c48 st.T_mono st.T_trans (by positivity) (by positivity) st.g_c0
    (st.g_c48_bd 48 le_rfl) hv'_small
  let h_inv : ℝ → ℝ := Classical.choose hstep
  have hspec := Classical.choose_spec hstep
  rcases hspec with ⟨hleft, hright, hinv_smooth, hinv_per, hinv_lip,
    hgnext_per, hgnext_c48, hgnext_smooth, hgnext_mono, hgnext_trans, hgnext_c0⟩
  let v : ℝ → ℝ := kamV st.g α M
  let h : ℝ → ℝ := fun u => u + v u
  let g_next : ℝ → ℝ := fun u => h_inv (h u + α + st.g (h u)) - (u + α)
  -- Verify C^0 contraction: |g_next u| ≤ (M^(3/2))^(-20) = M^(-30)
  have hgnext_c0' : ∀ u, |g_next u| ≤ (kamM M₀ (i + 1)) ^ (-20 : ℝ) := by
    intro u
    have hMnext : (kamM M₀ (i + 1)) ^ (-20 : ℝ) = M ^ (-30 : ℝ) := by
      rw [kamM_succ (by linarith), ← Real.rpow_mul hM_pos.le]; congr 1; norm_num
    rw [hMnext]
    have h1 := hgnext_c0 u
    have hterm1 : M ^ 2 * M ^ (-20 : ℝ) = M ^ (-18 : ℝ) := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]; congr 1; norm_num
    have hterm2 : M ^ (12 : ℝ) * M ^ (2 - (48 : ℝ)) = M ^ (-34 : ℝ) := by
      rw [← Real.rpow_add hM_pos]; congr 1; norm_num
    have hterm3 : M ^ 4 * M ^ (-20 : ℝ) = M ^ (-16 : ℝ) := by
      rw [← Real.rpow_natCast M 4, ← Real.rpow_add hM_pos]; congr 1; norm_num
    have hterm4 : M ^ (12 : ℝ) * M ^ (1 - (48 : ℝ)) = M ^ (-35 : ℝ) := by
      rw [← Real.rpow_add hM_pos]; congr 1; norm_num
    have hle_m34_1 : M ^ (-34 : ℝ) ≤ M ^ (-18 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hle_m35 : M ^ (-35 : ℝ) ≤ M ^ (-34 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hmul_pow : M ^ (-18 : ℝ) * M ^ (-16 : ℝ) = M ^ (-34 : ℝ) := by
      rw [← Real.rpow_add hM_pos]; congr 1; norm_num
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h36 : 4 * ((4 * Real.pi * M ^ 2 * M ^ (-20 : ℝ) + M ^ (12 : ℝ) * M ^ (2 - (48 : ℝ))) *
        ((1 / 2) * M ^ 4 * M ^ (-20 : ℝ)) + M ^ (12 : ℝ) * M ^ (1 - (48 : ℝ))) ≤
        38 * M ^ (-34 : ℝ) := by
      rw [mul_assoc (4 * Real.pi), hterm1, hterm2, mul_assoc (1 / 2 : ℝ), hterm3, hterm4]
      have ha : 4 * Real.pi * M ^ (-18 : ℝ) + M ^ (-34 : ℝ) ≤ 17 * M ^ (-18 : ℝ) := by
        have : 0 ≤ M ^ (-18 : ℝ) := by positivity
        nlinarith
      have hb : (4 * Real.pi * M ^ (-18 : ℝ) + M ^ (-34 : ℝ)) * ((1 / 2) * M ^ (-16 : ℝ)) ≤
          (17 / 2) * M ^ (-34 : ℝ) := by
        calc (4 * Real.pi * M ^ (-18 : ℝ) + M ^ (-34 : ℝ)) * ((1 / 2) * M ^ (-16 : ℝ))
            ≤ (17 * M ^ (-18 : ℝ)) * ((1 / 2) * M ^ (-16 : ℝ)) := by gcongr
          _ = (17 / 2) * (M ^ (-18 : ℝ) * M ^ (-16 : ℝ)) := by ring
          _ = (17 / 2) * M ^ (-34 : ℝ) := by rw [hmul_pow]
      linarith
    have h38_le : 38 * M ^ (-34 : ℝ) ≤ M ^ (-30 : ℝ) := by
      have hM4 : (38 : ℝ) ≤ M ^ (4 : ℝ) := by
        calc (38 : ℝ) ≤ 100 ^ (4 : ℝ) := by norm_num
          _ ≤ M ^ (4 : ℝ) := Real.rpow_le_rpow (by norm_num) hM_ge100 (by norm_num)
      calc 38 * M ^ (-34 : ℝ) ≤ M ^ (4 : ℝ) * M ^ (-34 : ℝ) := by gcongr
        _ = M ^ (-30 : ℝ) := by rw [← Real.rpow_add hM_pos]; congr 1; norm_num
    exact h1.trans (h36.trans h38_le)
  -- Verify C^48 high-norm bound via kam_high_norm_bound
  have hg'_small : ∀ u, |deriv st.g u| ≤ 1 / 2 := fun u => by
    have h1 := abs_deriv_g_le_of_fourier (r := 48) (by linarith : 2 ≤ M) st.g_per (by omega) st.g_c48
      (by positivity) (by positivity) st.g_c0 (st.g_c48_bd 48 le_rfl) u
    change |deriv st.g u| ≤ 4 * Real.pi * M ^ 2 * M ^ (-20 : ℝ) + M ^ (12 : ℝ) * M ^ (2 - (48 : ℝ)) at h1
    have hterm1 : M ^ 2 * M ^ (-20 : ℝ) = M ^ (-18 : ℝ) := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_add hM_pos]; congr 1; norm_num
    have hterm2 : M ^ (12 : ℝ) * M ^ (2 - (48 : ℝ)) = M ^ (-34 : ℝ) := by
      rw [← Real.rpow_add hM_pos]; congr 1; norm_num
    have hle1 : M ^ (-34 : ℝ) ≤ M ^ (-18 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hle18 : M ^ (-18 : ℝ) ≤ 100 ^ (-18 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hM_ge100 (by norm_num)
    have h100_18 : (100 : ℝ) ^ (-18 : ℝ) ≤ 1 / 100 := by
      calc (100 : ℝ) ^ (-18 : ℝ) ≤ (100 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 / 100 := by norm_num
    have hpi : Real.pi < 4 := Real.pi_lt_four
    rw [mul_assoc (4 * Real.pi), hterm1, hterm2] at h1
    have hnn : 0 ≤ M ^ (-18 : ℝ) := by positivity
    have hle' : M ^ (-18 : ℝ) ≤ 1 / 100 := hle18.trans h100_18
    have h4pi : 4 * Real.pi * M ^ (-18 : ℝ) ≤ 4 * 4 * (1 / 100) := by gcongr
    linarith
  have hv'_bd : ∀ u, |deriv v u| ≤ 1 / 2 := fun u => by
    have h1 := abs_iteratedDeriv_kamV_direct (by linarith : 2 ≤ M₀) hM_ge_M₀ hdioph
      st.g_c48.continuous (by positivity) st.g_c0 1 u
    rw [iteratedDeriv_one, pow_one] at h1
    linarith
  have hv_ibp : ∀ k ≤ 48, ∀ u, |iteratedDeriv k v u| ≤ (1 / 2) * M ^ 4 * M ^ (12 : ℝ) :=
    fun k hk u => abs_iteratedDeriv_kamV_ibp (by linarith : 2 ≤ M₀) hM_ge_M₀ hdioph
      st.g_per (st.g_c48.of_le (by exact_mod_cast hk)) (by positivity) (st.g_c48_bd k hk) u
  have hgnext_le1 : ∀ u, |g_next u| ≤ 1 := fun u =>
    (hgnext_c0' u).trans (Real.rpow_le_one_of_one_le_of_nonpos
      (le_trans (by norm_num) (le_trans hM₀_ge100 (kamM_ge_base (by linarith) (i + 1)))) (by norm_num))
  have hhigh := (kam_high_norm_bound (s := 48) (by omega) (by linarith : 2 ≤ M) (by positivity)
    st.g_c48 ((kamV_contDiff st.g α M).of_le (by simp)) hg'_small hv'_bd st.g_c48_bd hv_ibp
    hright hinv_smooth.continuous hgnext_le1).2
  have hgnext_c48_bd : ∀ k ≤ 48, ∀ u, |iteratedDeriv k g_next u| ≤ (kamM M₀ (i + 1)) ^ (12 : ℝ) := by
    intro k hk u
    have hMnext : (kamM M₀ (i + 1)) ^ (12 : ℝ) = M ^ (18 : ℝ) := by
      rw [kamM_succ (by linarith), ← Real.rpow_mul hM_pos.le]; congr 1; norm_num
    rw [hMnext]
    have hM12_ge1 : (1 : ℝ) ≤ M ^ (12 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    calc |iteratedDeriv k g_next u|
        ≤ kamHighConst 48 * M ^ 4 * (1 + M ^ (12 : ℝ)) := hhigh k hk u
      _ ≤ kamHighConst 48 * M ^ 4 * (2 * M ^ (12 : ℝ)) := by
          have : 0 ≤ kamHighConst 48 * M ^ 4 := by
            have := one_le_kamHighConst 48; positivity
          nlinarith
      _ = (2 * kamHighConst 48) * (M ^ 4 * M ^ (12 : ℝ)) := by ring
      _ ≤ M * (M ^ 4 * M ^ (12 : ℝ)) := by gcongr
      _ = M ^ (17 : ℝ) := by
          rw [← Real.rpow_natCast M 4, ← Real.rpow_add hM_pos, mul_comm, ← Real.rpow_add_one hM_pos.ne']
          congr 1; norm_num
      _ ≤ M ^ (18 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  exact ⟨⟨{ g := g_next
            g_per := hgnext_per
            g_c48 := hgnext_c48
            T_mono := hgnext_mono
            T_trans := hgnext_trans
            g_c0 := hgnext_c0'
            g_c48_bd := hgnext_c48_bd }, h_inv⟩,
    hleft, hright, hinv_smooth, hinv_per, hinv_lip, fun _ => rfl, hgnext_smooth⟩

/-- The full KAM iteration sequence starting from an initial `KAMState α M₀ 0`. -/
noncomputable def kamStateSeq {α M₀ : ℝ} (hM₀ : kamMMin ≤ M₀) (hdioph : IsDioph1D M₀ α)
    (st0 : KAMState α M₀ 0) : (i : ℕ) → KAMState α M₀ i
  | 0 => st0
  | i + 1 => (kamStepNext hM₀ hdioph (kamStateSeq hM₀ hdioph st0 i)).val.1

/-- Step conjugacy `h_i(u) = u + kamV (g_i) α (M_i) u`. -/
noncomputable def kamStepH {α M₀ : ℝ} (hM₀ : kamMMin ≤ M₀) (hdioph : IsDioph1D M₀ α)
    (st0 : KAMState α M₀ 0) (i : ℕ) (u : ℝ) : ℝ :=
  u + kamV (kamStateSeq hM₀ hdioph st0 i).g α (kamM M₀ i) u

/-- Inverse of step conjugacy `h_i⁻¹`. -/
noncomputable def kamStepHInv {α M₀ : ℝ} (hM₀ : kamMMin ≤ M₀) (hdioph : IsDioph1D M₀ α)
    (st0 : KAMState α M₀ 0) (i : ℕ) : ℝ → ℝ :=
  (kamStepNext hM₀ hdioph (kamStateSeq hM₀ hdioph st0 i)).val.2

/-- Tail composition `kamTail h m k = h_m ∘ h_{m+1} ∘ ... ∘ h_{m+k-1}`. -/
def kamTail (h : ℕ → ℝ → ℝ) (m : ℕ) : ℕ → ℝ → ℝ
  | 0 => id
  | k + 1 => kamTail h m k ∘ h (m + k)

lemma kamTail_contDiff {h : ℕ → ℝ → ℝ} (hh : ∀ i, ContDiff ℝ ∞ (h i)) (m k : ℕ) :
    ContDiff ℝ ∞ (kamTail h m k) := by
  induction k with
  | zero => exact contDiff_id
  | succ k ih => exact ih.comp (hh (m + k))

lemma kamTail_periodic {h : ℕ → ℝ → ℝ} (hh : ∀ i u, h i (u + 1) = h i u + 1) (m k : ℕ) (u : ℝ) :
    kamTail h m k (u + 1) = kamTail h m k u + 1 := by
  induction k generalizing u with
  | zero => simp [kamTail]
  | succ k ih => simp only [kamTail, Function.comp_apply, hh, ih]

lemma kamTail_split (h : ℕ → ℝ → ℝ) (m k : ℕ) :
    kamTail h 0 (m + k) = kamTail h 0 m ∘ kamTail h m k := by
  induction k with
  | zero => ext u; simp [kamTail]
  | succ k ih =>
    ext u
    have hadd : m + (k + 1) = (m + k) + 1 := by omega
    rw [hadd]
    simp only [kamTail, Function.comp_apply, zero_add]
    exact congrFun ih (h (m + k) u)

lemma kamTail_deriv_bounds {h : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}
    (hh_cd : ∀ i, ContDiff ℝ 1 (h i))
    (hε_nn : ∀ i, 0 ≤ ε i) (hε_half : ∀ i, ε i ≤ 1 / 2)
    (hderiv : ∀ i u, 1 - ε i ≤ deriv (h i) u ∧ deriv (h i) u ≤ 1 + ε i)
    (m k : ℕ) (u : ℝ) :
    Real.exp (-2 * ∑ j ∈ Finset.range k, ε (m + j)) ≤ deriv (kamTail h m k) u ∧
    deriv (kamTail h m k) u ≤ Real.exp (∑ j ∈ Finset.range k, ε (m + j)) := by
  have _ := hε_nn
  induction k generalizing u with
  | zero => simp [kamTail]
  | succ k ih =>
    have hcd1 : ContDiff ℝ 1 (kamTail h m k) := by
      clear ih
      induction k with
      | zero => exact contDiff_id
      | succ k' ih' => exact ih'.comp (hh_cd (m + k'))
    have hd : deriv (kamTail h m (k + 1)) u =
        deriv (kamTail h m k) (h (m + k) u) * deriv (h (m + k)) u := by
      change deriv (kamTail h m k ∘ h (m + k)) u = _
      exact ((hcd1.differentiable one_ne_zero (h (m + k) u)).hasDerivAt.comp u
        ((hh_cd (m + k)).differentiable one_ne_zero u).hasDerivAt).deriv
    rw [hd, Finset.sum_range_succ]
    obtain ⟨hlo_ih, hhi_ih⟩ := ih (h (m + k) u)
    obtain ⟨hlo_step, hhi_step⟩ := hderiv (m + k) u
    have hexp_lo : Real.exp (-2 * ε (m + k)) ≤ 1 - ε (m + k) := by
      have h1 : 1 + 2 * ε (m + k) ≤ Real.exp (2 * ε (m + k)) := by
        linarith [Real.add_one_le_exp (2 * ε (m + k))]
      have h2 : (1 : ℝ) ≤ (1 - ε (m + k)) * (1 + 2 * ε (m + k)) := by
        nlinarith [hε_nn (m + k), hε_half (m + k)]
      have h3 : (1 : ℝ) ≤ (1 - ε (m + k)) * Real.exp (2 * ε (m + k)) :=
        h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith [hε_half (m + k)]))
      rw [show -2 * ε (m + k) = -(2 * ε (m + k)) by ring, Real.exp_neg]
      rw [inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
      linarith
    have hexp_hi : 1 + ε (m + k) ≤ Real.exp (ε (m + k)) := by
      linarith [Real.add_one_le_exp (ε (m + k))]
    constructor
    · calc Real.exp (-2 * ((∑ j ∈ Finset.range k, ε (m + j)) + ε (m + k)))
          = Real.exp (-2 * ∑ j ∈ Finset.range k, ε (m + j)) * Real.exp (-2 * ε (m + k)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ deriv (kamTail h m k) (h (m + k) u) * deriv (h (m + k)) u :=
            mul_le_mul hlo_ih (hexp_lo.trans hlo_step) (Real.exp_pos _).le
              (le_trans (Real.exp_pos _).le hlo_ih)
    · calc deriv (kamTail h m k) (h (m + k) u) * deriv (h (m + k)) u
          ≤ Real.exp (∑ j ∈ Finset.range k, ε (m + j)) * Real.exp (ε (m + k)) :=
            mul_le_mul hhi_ih (hhi_step.trans hexp_hi)
              (by linarith [hε_half (m + k)]) (Real.exp_pos _).le
        _ = Real.exp ((∑ j ∈ Finset.range k, ε (m + j)) + ε (m + k)) := (Real.exp_add _ _).symm

/-- Elementary exponential deviation bound: for `0 ≤ S ≤ 1/4`,
`exp(-2 S) ≥ 1 - 2 S` and `exp S ≤ 1 + 2 S`. -/
lemma exp_deviation_bounds {S : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ 1 / 4) :
    1 - 2 * S ≤ Real.exp (-2 * S) ∧ Real.exp S ≤ 1 + 2 * S := by
  constructor
  · linarith [Real.add_one_le_exp (-2 * S)]
  · have h1 : 1 - S ≤ Real.exp (-S) := by linarith [Real.add_one_le_exp (-S)]
    have h2 : (1 : ℝ) ≤ (1 - S) * (1 + 2 * S) := by nlinarith
    have h3 : (1 : ℝ) ≤ Real.exp (-S) * (1 + 2 * S) :=
      h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
    rw [Real.exp_neg] at h3
    have := mul_le_mul_of_nonneg_left h3 (Real.exp_pos S).le
    rw [mul_one, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos S).ne', one_mul] at this
    exact this

/-- Uniform Cauchy convergence of a sequence of functions `f : ℕ → ℝ → ℝ` to a continuous limit
when `‖f (n + 1) - f n‖_∞ ≤ a n` with `Summable a`. -/
lemma exists_uniform_limit_of_summable_diff {f : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (hf_cont : ∀ n, Continuous (f n)) (ha_nn : ∀ n, 0 ≤ a n) (ha_sum : Summable a)
    (hdiff : ∀ n u, |f (n + 1) u - f n u| ≤ a n) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      TendstoUniformly f F atTop ∧
      ∀ n u, |F u - f n u| ≤ ∑' k : ℕ, a (n + k) := by
  have hcauchy_step : ∀ n m u, |f (n + m) u - f n u| ≤ ∑ k ∈ Finset.range m, a (n + k) := by
    intro n m u
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, show n + (m + 1) = (n + m) + 1 by omega]
      calc |f (n + m + 1) u - f n u|
          = |(f (n + m + 1) u - f (n + m) u) + (f (n + m) u - f n u)| := by ring_nf
        _ ≤ |f (n + m + 1) u - f (n + m) u| + |f (n + m) u - f n u| := abs_add_le _ _
        _ ≤ a (n + m) + ∑ k ∈ Finset.range m, a (n + k) := add_le_add (hdiff (n + m) u) ih
        _ = (∑ k ∈ Finset.range m, a (n + k)) + a (n + m) := add_comm _ _
  have htail_sum : ∀ n, Summable (fun k : ℕ => a (n + k)) := fun n => by
    simpa [add_comm] using (summable_nat_add_iff n).mpr ha_sum
  have htail_le : ∀ n m u, |f (n + m) u - f n u| ≤ ∑' k : ℕ, a (n + k) := fun n m u =>
    (hcauchy_step n m u).trans ((htail_sum n).sum_le_tsum (Finset.range m) (fun k _ => ha_nn (n + k)))
  have htail_zero : Tendsto (fun n : ℕ => ∑' k : ℕ, a (n + k)) atTop (nhds 0) := by
    simpa [add_comm] using tendsto_sum_nat_add a
  have hpt_cauchy : ∀ u : ℝ, CauchySeq (fun n => f n u) := by
    intro u
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_zero) (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hN_bd : ∑' k : ℕ, a (N + k) < ε / 2 := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => ha_nn (N + k))] at this
      exact this
    have hm_bd : |f m u - f N u| ≤ ∑' k : ℕ, a (N + k) := by
      rw [← Nat.add_sub_of_le hm]; exact htail_le N (m - N) u
    have hn_bd : |f n u - f N u| ≤ ∑' k : ℕ, a (N + k) := by
      rw [← Nat.add_sub_of_le hn]; exact htail_le N (n - N) u
    rw [Real.dist_eq]
    calc |f m u - f n u| = |(f m u - f N u) - (f n u - f N u)| := by ring_nf
      _ ≤ |f m u - f N u| + |f n u - f N u| := abs_sub _ _
      _ ≤ (∑' k : ℕ, a (N + k)) + (∑' k : ℕ, a (N + k)) := add_le_add hm_bd hn_bd
      _ < ε := by linarith
  let F : ℝ → ℝ := fun u => (cauchySeq_tendsto_of_complete (hpt_cauchy u)).choose
  have hpt_lim : ∀ u : ℝ, Tendsto (fun n => f n u) atTop (nhds (F u)) := fun u =>
    (cauchySeq_tendsto_of_complete (hpt_cauchy u)).choose_spec
  have hdist_lim : ∀ n u, |F u - f n u| ≤ ∑' k : ℕ, a (n + k) := by
    intro n u
    have htend : Tendsto (fun m : ℕ => |f (n + m) u - f n u|) atTop (nhds |F u - f n u|) := by
      have hshift : Tendsto (fun m : ℕ => n + m) atTop atTop := by
        simpa [add_comm] using tendsto_add_atTop_nat n
      exact (((hpt_lim u).comp hshift).sub tendsto_const_nhds).abs
    exact le_of_tendsto htend (Eventually.of_forall fun m => htail_le n m u)
  have hunif : TendstoUniformly f F atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_zero) ε hε
    filter_upwards [Filter.eventually_ge_atTop N] with n hn u
    rw [Real.dist_eq]
    have hbd := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => ha_nn (n + k))] at hbd
    exact lt_of_le_of_lt (hdist_lim n u) hbd
  exact ⟨F, hunif.continuous (Eventually.of_forall hf_cont).frequently, hunif, hdist_lim⟩

/-- `C^1` limit via uniform convergence of functions and their derivatives (FTC trick). -/
lemma hasDerivAt_of_tendstoUniformly_deriv {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ}
    (hf_deriv : ∀ n u, HasDerivAt (f n) (g n u) u)
    (hg_cont : ∀ n, Continuous (g n))
    (hF : TendstoUniformly f F atTop)
    (hG : TendstoUniformly g G atTop) :
    Continuous G ∧ ∀ u : ℝ, HasDerivAt F (G u) u := by
  have hG_cont : Continuous G := hG.continuous (Eventually.of_forall hg_cont).frequently
  refine ⟨hG_cont, fun u => ?_⟩
  have hftc_lim : ∀ x : ℝ, F x - F 0 = ∫ t in (0 : ℝ)..x, G t := by
    intro x
    have hftc_n : ∀ n : ℕ, f n x - f n 0 = ∫ t in (0 : ℝ)..x, g n t := fun n =>
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf_deriv n t)
        ((hg_cont n).intervalIntegrable 0 x)).symm
    have hlhs : Tendsto (fun n => f n x - f n 0) atTop (nhds (F x - F 0)) :=
      (hF.tendsto_at x).sub (hF.tendsto_at 0)
    have hrhs : Tendsto (fun n => ∫ t in (0 : ℝ)..x, g n t) atTop (nhds (∫ t in (0 : ℝ)..x, G t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun t => ‖G t‖ + 1) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun n => (hg_cont n).aestronglyMeasurable
      · obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hG 1 zero_lt_one).exists_forall_of_atTop
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn => Eventually.of_forall fun t _ => ?_⟩
        have hd := hN n hn t
        rw [Real.dist_eq] at hd
        have : |g n t| ≤ |G t| + 1 := by
          have := abs_sub_abs_le_abs_sub (g n t) (G t)
          rw [abs_sub_comm] at this
          linarith
        simpa [Real.norm_eq_abs] using this
      · exact (hG_cont.norm.add continuous_const).intervalIntegrable 0 x
      · exact Eventually.of_forall fun t _ => hG.tendsto_at t
    have hEq : (fun n => f n x - f n 0) = fun n => ∫ t in (0 : ℝ)..x, g n t := funext hftc_n
    rw [hEq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hF_eq : F = fun x => F 0 + ∫ t in (0 : ℝ)..x, G t := by
    ext x; linarith [hftc_lim x]
  rw [hF_eq]
  have hd_int := intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 u)
    (hG_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hG_cont.continuousAt
  have hsum := (hasDerivAt_const u (F 0)).fun_add hd_int
  simpa [zero_add] using hsum

/-- **Quantitative Local Circle Linearization (`C^1`)** (Section 4):
For `M₀ ≥ kamMMin`, Diophantine `α`, and a `1`-periodic `C^48` perturbation `g` with
`transNum (u ↦ u + α + g u) = α`, `‖g‖_∞ ≤ M₀^{-20}`, and `‖g‖_{C^48} ≤ M₀^{12}`,
there exists a `C^1` strictly increasing degree-1 circle lift `h` conjugating `T` to `u ↦ u + α`
with `|h'(u) - 1| ≤ kamCLin * M₀^{-15}`. -/
theorem circle_linearization_C1 :
    ∃ (M_min C_lin : ℝ), 2 ≤ M_min ∧ 0 < C_lin ∧
      ∀ {M₀ α : ℝ} {g : ℝ → ℝ},
        M_min ≤ M₀ →
        IsDioph1D M₀ α →
        (∀ u, g (u + 1) = g u) →
        ContDiff ℝ 48 g →
        (∀ u, 0 < 1 + deriv g u) →
        (∀ (T : CircleLift), (∀ u, T u = u + α + g u) → T.transNum = α) →
        (∀ u, |g u| ≤ M₀ ^ (-20 : ℝ)) →
        (∀ k ≤ 48, ∀ u, |iteratedDeriv k g u| ≤ M₀ ^ (12 : ℝ)) →
        ∃ h : ℝ → ℝ,
          ContDiff ℝ 1 h ∧
          StrictMono h ∧
          (∀ u, h (u + 1) = h u + 1) ∧
          (∀ u, h u + α + g (h u) = h (u + α)) ∧
          (∀ u, |deriv h u - 1| ≤ C_lin * M₀ ^ (-15 : ℝ)) := by
  refine ⟨kamMMin, kamCLin, kamMMin_ge_two, kamCLin_pos, ?_⟩
  intro M₀ α g hM₀ hdioph hg_per hg_c48 hT_mono hT_trans hg_c0 hg_c48_bd
  have hM₀_ge100 : (100 : ℝ) ≤ M₀ := le_trans kamMMin_ge_100 hM₀
  have hM₀_pos : 0 < M₀ := by linarith
  let st0 : KAMState α M₀ 0 :=
    { g := g
      g_per := hg_per
      g_c48 := hg_c48
      T_mono := hT_mono
      T_trans := hT_trans
      g_c0 := fun u => by simpa [kamM_zero] using hg_c0 u
      g_c48_bd := fun k hk u => by simpa [kamM_zero] using hg_c48_bd k hk u }
  let hseq : ℕ → ℝ → ℝ := kamStepH hM₀ hdioph st0
  let H : ℕ → ℝ → ℝ := kamTail hseq 0
  let ε : ℕ → ℝ := fun i => Real.pi * (kamM M₀ i) ^ (-15 : ℝ)
  have hseq_cd : ∀ i, ContDiff ℝ ∞ (hseq i) := fun i =>
    contDiff_id.add (kamV_contDiff _ α (kamM M₀ i))
  have hseq_per : ∀ i u, hseq i (u + 1) = hseq i u + 1 := fun i u => by
    simp only [hseq, kamStepH, kamV_periodic]; ring
  have hseq_v0 : ∀ i u, |hseq i u - u| ≤ (1 / 2) * (kamM M₀ i) ^ (-16 : ℝ) := by
    intro i u
    simp only [hseq, kamStepH, add_sub_cancel_left]
    have hM_ge : M₀ ≤ kamM M₀ i := kamM_ge_base (by linarith) i
    have hM_pos : 0 < kamM M₀ i := by linarith
    have h1 := abs_iteratedDeriv_kamV_direct (by linarith : 2 ≤ M₀) hM_ge hdioph
      (kamStateSeq hM₀ hdioph st0 i).g_c48.continuous (by positivity)
      (kamStateSeq hM₀ hdioph st0 i).g_c0 0 u
    simp only [iteratedDeriv_zero, pow_zero, mul_one, zero_add] at h1
    refine h1.trans_eq ?_
    rw [mul_assoc (1 / 2 : ℝ), ← Real.rpow_natCast (kamM M₀ i) 4, ← Real.rpow_add hM_pos]
    congr 2; norm_num
  have hseq_deriv : ∀ i u, 1 - ε i ≤ deriv (hseq i) u ∧ deriv (hseq i) u ≤ 1 + ε i := by
    intro i u
    have hM_ge : M₀ ≤ kamM M₀ i := kamM_ge_base (by linarith) i
    have hM_pos : 0 < kamM M₀ i := by linarith
    have hd : deriv (hseq i) u = 1 + deriv (kamV (kamStateSeq hM₀ hdioph st0 i).g α (kamM M₀ i)) u :=
      ((hasDerivAt_id u).add ((kamV_contDiff _ α _).differentiable (by simp) u).hasDerivAt).deriv
    have h1 := abs_iteratedDeriv_kamV_direct (by linarith : 2 ≤ M₀) hM_ge hdioph
      (kamStateSeq hM₀ hdioph st0 i).g_c48.continuous (by positivity)
      (kamStateSeq hM₀ hdioph st0 i).g_c0 1 u
    simp only [iteratedDeriv_one, pow_one, show (1 : ℕ) + 4 = 5 by norm_num] at h1
    have hpow : (1 / 2 : ℝ) * (2 * Real.pi) * (kamM M₀ i) ^ 5 * (kamM M₀ i) ^ (-20 : ℝ) = ε i := by
      simp only [ε]
      rw [show (1 / 2 : ℝ) * (2 * Real.pi) * (kamM M₀ i) ^ 5 * (kamM M₀ i) ^ (-20 : ℝ) =
        Real.pi * ((kamM M₀ i) ^ 5 * (kamM M₀ i) ^ (-20 : ℝ)) by ring,
        ← Real.rpow_natCast (kamM M₀ i) 5, ← Real.rpow_add hM_pos]
      congr 2; norm_num
    rw [hpow] at h1
    rw [hd]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
  have hε_nn : ∀ i, 0 ≤ ε i := fun i => by
    have : 0 < kamM M₀ i := by linarith [kamM_ge_base (by linarith : 1 ≤ M₀) i]
    simp only [ε]; positivity
  have hε_sum : Summable ε := (summable_kamM_rpow_neg (by linarith) (by norm_num)).mul_left Real.pi
  have hε_tsum_le : ∑' i : ℕ, ε i ≤ 2 * Real.pi * M₀ ^ (-15 : ℝ) := by
    calc ∑' i : ℕ, ε i = Real.pi * ∑' i : ℕ, (kamM M₀ i) ^ (-15 : ℝ) := tsum_mul_left
      _ ≤ Real.pi * (2 * M₀ ^ (-15 : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_kamM_rpow_neg_le (by linarith) (by norm_num)) Real.pi_pos.le
      _ = 2 * Real.pi * M₀ ^ (-15 : ℝ) := by ring
  have hS_quarter : 2 * Real.pi * M₀ ^ (-15 : ℝ) ≤ 1 / 4 := by
    have h15 : M₀ ^ (-15 : ℝ) ≤ 100 ^ (-15 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hM₀_ge100 (by norm_num)
    have h100 : (100 : ℝ) ^ (-15 : ℝ) ≤ 1 / 100 := by
      calc (100 : ℝ) ^ (-15 : ℝ) ≤ (100 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 / 100 := by norm_num
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hle' : M₀ ^ (-15 : ℝ) ≤ 1 / 100 := h15.trans h100
    calc 2 * Real.pi * M₀ ^ (-15 : ℝ) ≤ 2 * 4 * (1 / 100) := by gcongr
      _ ≤ 1 / 4 := by norm_num
  have hε_half : ∀ i, ε i ≤ 1 / 2 := fun i => by
    have hle := hε_sum.le_tsum i (fun j _ => hε_nn j)
    linarith
  -- Uniform derivative bounds for ALL tail compositions kamTail hseq m k
  have htail_deriv_bd : ∀ m k u,
      1 / 2 ≤ deriv (kamTail hseq m k) u ∧ deriv (kamTail hseq m k) u ≤ 2 := by
    intro m k u
    obtain ⟨hlo, hhi⟩ := kamTail_deriv_bounds (fun i => (hseq_cd i).of_le (by simp))
      hε_nn hε_half hseq_deriv m k u
    have hsum_le : ∑ j ∈ Finset.range k, ε (m + j) ≤ 1 / 4 := by
      have hε_m : Summable (fun j : ℕ => ε (m + j)) := by
        simpa [add_comm] using (summable_nat_add_iff m).mpr hε_sum
      have h1 : ∑ j ∈ Finset.range k, ε (m + j) ≤ ∑' j : ℕ, ε (m + j) :=
        hε_m.sum_le_tsum _ (fun j _ => hε_nn (m + j))
      have h2 : ∑' j : ℕ, ε (m + j) ≤ ∑' i : ℕ, ε i := by
        have hsp := hε_sum.sum_add_tsum_nat_add m
        have hcomm : (∑' j : ℕ, ε (m + j)) = ∑' j : ℕ, ε (j + m) := by
          congr 1; ext j; rw [add_comm]
        rw [hcomm]
        linarith [Finset.sum_nonneg (s := Finset.range m) (fun j _ => hε_nn j)]
      linarith
    have hdev := exp_deviation_bounds (Finset.sum_nonneg fun j _ => hε_nn (m + j)) hsum_le
    constructor <;> linarith
  -- Precise derivative deviation bound for H n = kamTail hseq 0 n
  have hH_deriv_dev : ∀ n u, |deriv (H n) u - 1| ≤ kamCLin * M₀ ^ (-15 : ℝ) := by
    intro n u
    obtain ⟨hlo, hhi⟩ := kamTail_deriv_bounds (fun i => (hseq_cd i).of_le (by simp))
      hε_nn hε_half hseq_deriv 0 n u
    have hsum_le : ∑ j ∈ Finset.range n, ε (0 + j) ≤ 2 * Real.pi * M₀ ^ (-15 : ℝ) := by
      simp only [zero_add]
      exact (hε_sum.sum_le_tsum (Finset.range n) (fun j _ => hε_nn j)).trans hε_tsum_le
    have hdev := exp_deviation_bounds (Finset.sum_nonneg fun j _ => hε_nn (0 + j))
      (hsum_le.trans hS_quarter)
    rw [abs_le]
    unfold kamCLin
    constructor <;> linarith
  -- Uniform convergence of kamTail hseq m k as k → ∞ (for EVERY m, in particular m = 0 gives H_∞!)
  have htail_conv : ∀ m : ℕ, ∃ Qm : ℝ → ℝ, Continuous Qm ∧ TendstoUniformly (kamTail hseq m) Qm atTop := by
    intro m
    have hdiff : ∀ k u, |kamTail hseq m (k + 1) u - kamTail hseq m k u| ≤ (kamM M₀ (m + k)) ^ (-16 : ℝ) := by
      intro k u
      change |kamTail hseq m k (hseq (m + k) u) - kamTail hseq m k u| ≤ _
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := kamTail hseq m k) (s := Set.univ) (C := 2)
        (fun x _ => (kamTail_contDiff hseq_cd m k).differentiable (by simp) x)
        (fun x _ => by
          rw [Real.norm_eq_abs, abs_le]
          have := htail_deriv_bd m k x
          constructor <;> linarith)
        convex_univ (Set.mem_univ u) (Set.mem_univ (hseq (m + k) u))
      simp only [Real.norm_eq_abs] at hmvt
      have h1 := hseq_v0 (m + k) u
      linarith
    have ha_sum : Summable (fun k : ℕ => (kamM M₀ (m + k)) ^ (-16 : ℝ)) := by
      simpa [add_comm] using (summable_nat_add_iff m).mpr
        (summable_kamM_rpow_neg (M₀ := M₀) (p := 16) (by linarith) (by norm_num))
    obtain ⟨Qm, hQm_cont, hQm_unif, _⟩ := exists_uniform_limit_of_summable_diff
      (fun k => (kamTail_contDiff hseq_cd m k).continuous)
      (fun k => Real.rpow_nonneg (by linarith [kamM_ge_base (by linarith : 1 ≤ M₀) (m + k)]) (-16))
      ha_sum hdiff
    exact ⟨Qm, hQm_cont, hQm_unif⟩
  obtain ⟨H_inf, hHinf_cont, hHinf_unif⟩ := htail_conv 0
  -- Uniform Cauchy convergence of deriv (H n)
  have hderiv_unif_cauchy : ∀ δ > 0, ∃ N : ℕ, ∀ n₁ ≥ N, ∀ n₂ ≥ N, ∀ u : ℝ,
      |deriv (H n₁) u - deriv (H n₂) u| < δ := by
    intro δ hδ
    have htail_zero : Tendsto (fun m : ℕ => ∑' j : ℕ, ε (m + j)) atTop (nhds 0) := by
      simpa [add_comm] using tendsto_sum_nat_add ε
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htail_zero) (min (1 / 4) (δ / 16))
      (lt_min (by norm_num) (by positivity))
    have hm_bd : ∑' j : ℕ, ε (m + j) < min (1 / 4) (δ / 16) := by
      have := hm m le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun j => hε_nn (m + j))] at this
    -- For all k, |deriv (kamTail hseq m k) u - 1| ≤ 2 * ∑' j, ε (m + j) < δ / 8
    have htail_dev : ∀ k u, |deriv (kamTail hseq m k) u - 1| ≤ δ / 8 := by
      intro k u
      obtain ⟨hlo, hhi⟩ := kamTail_deriv_bounds (fun i => (hseq_cd i).of_le (by simp))
        hε_nn hε_half hseq_deriv m k u
      have hε_m : Summable (fun j : ℕ => ε (m + j)) := by
        simpa [add_comm] using (summable_nat_add_iff m).mpr hε_sum
      have hsum_le : ∑ j ∈ Finset.range k, ε (m + j) ≤ ∑' j : ℕ, ε (m + j) :=
        hε_m.sum_le_tsum _ (fun j _ => hε_nn (m + j))
      have hdev := exp_deviation_bounds (Finset.sum_nonneg fun j _ => hε_nn (m + j))
        (hsum_le.trans (lt_of_lt_of_le hm_bd (min_le_left _ _)).le)
      have hlt : ∑' j : ℕ, ε (m + j) < δ / 16 := lt_of_lt_of_le hm_bd (min_le_right _ _)
      rw [abs_le]; constructor <;> linarith
    -- deriv (H m) is continuous and 1-periodic, hence uniformly continuous on ℝ
    have hHm'_per : ∀ u, deriv (H m) (u + 1) = deriv (H m) u := by
      intro u
      have h1 : (fun t => H m (t + 1)) = fun t => H m t + 1 := funext (kamTail_periodic hseq_per 0 m)
      have hd1 : deriv (fun t => H m (t + 1)) u = deriv (H m) (u + 1) := by
        have hcomp := (((kamTail_contDiff hseq_cd 0 m).differentiable (by simp) (u + 1)).hasDerivAt.comp u
          ((hasDerivAt_id u).fun_add (hasDerivAt_const u (1 : ℝ))))
        change deriv (H m ∘ fun t => t + 1) u = deriv (H m) (u + 1)
        simpa using hcomp.deriv
      have hd2 : deriv (fun t => H m t + 1) u = deriv (H m) u := by
        simp
      rw [← hd1, h1, hd2]
    have hHm'_cont : Continuous (deriv (H m)) :=
      (kamTail_contDiff hseq_cd 0 m).continuous_deriv (by simp)
    have hHm'_uc : UniformContinuous (deriv (H m)) := by
      rw [Metric.uniformContinuous_iff]
      intro η hη
      have huc := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous
        hHm'_cont.continuousOn
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨ρ, hρ_pos, hρ⟩ := huc η hη
      refine ⟨min ρ 1, lt_min hρ_pos zero_lt_one, fun x y hxy => ?_⟩
      let k : ℤ := ⌊x⌋
      set x' : ℝ := x - (k : ℝ)
      set y' : ℝ := y - (k : ℝ)
      have hx'_mem : x' ∈ Icc (-1 : ℝ) 2 :=
        ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
      have hxy' : |x' - y'| < min ρ 1 := by
        simpa [Real.dist_eq, x', y'] using hxy
      have hy'_mem : y' ∈ Icc (-1 : ℝ) 2 := by
        have h1 : |x' - y'| < 1 := lt_of_lt_of_le hxy' (min_le_right _ _)
        rw [abs_lt] at h1
        exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
      have hx_shift : deriv (H m) x = deriv (H m) x' := by
        have := periodic_add_int hHm'_per x' k
        simpa [x', sub_add_cancel] using this
      have hy_shift : deriv (H m) y = deriv (H m) y' := by
        have := periodic_add_int hHm'_per y' k
        simpa [y', sub_add_cancel] using this
      rw [hx_shift, hy_shift]
      exact hρ x' hx'_mem y' hy'_mem (by
        rw [Real.dist_eq]; exact lt_of_lt_of_le hxy' (min_le_left _ _))
    -- Use uniform convergence of kamTail hseq m
    obtain ⟨Qm, _, hQm_unif⟩ := htail_conv m
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuous_iff.mp hHm'_uc (δ / 4) (by positivity)
    obtain ⟨K0, hK0⟩ := (Metric.tendstoUniformly_iff.mp hQm_unif (ρ / 2) (half_pos hρ_pos)).exists_forall_of_atTop
    refine ⟨m + K0, fun n₁ hn₁ n₂ hn₂ u => ?_⟩
    set k₁ : ℕ := n₁ - m
    set k₂ : ℕ := n₂ - m
    have hsplit1 : deriv (H n₁) u = deriv (H m) (kamTail hseq m k₁ u) * deriv (kamTail hseq m k₁) u := by
      have hn1_eq : n₁ = m + k₁ := (Nat.add_sub_of_le (by omega)).symm
      rw [hn1_eq]
      change deriv (kamTail hseq 0 (m + k₁)) u = _
      rw [kamTail_split hseq m k₁]
      exact (((kamTail_contDiff hseq_cd 0 m).differentiable (by simp) _).hasDerivAt.comp u
        ((kamTail_contDiff hseq_cd m k₁).differentiable (by simp) u).hasDerivAt).deriv
    have hsplit2 : deriv (H n₂) u = deriv (H m) (kamTail hseq m k₂ u) * deriv (kamTail hseq m k₂) u := by
      have hn2_eq : n₂ = m + k₂ := (Nat.add_sub_of_le (by omega)).symm
      rw [hn2_eq]
      change deriv (kamTail hseq 0 (m + k₂)) u = _
      rw [kamTail_split hseq m k₂]
      exact (((kamTail_contDiff hseq_cd 0 m).differentiable (by simp) _).hasDerivAt.comp u
        ((kamTail_contDiff hseq_cd m k₂).differentiable (by simp) u).hasDerivAt).deriv
    have hdiff_tail : |kamTail hseq m k₁ u - kamTail hseq m k₂ u| < ρ := by
      have h1 := hK0 k₁ (by omega) u
      have h2 := hK0 k₂ (by omega) u
      rw [Real.dist_eq] at h1 h2
      calc |kamTail hseq m k₁ u - kamTail hseq m k₂ u|
          = |(kamTail hseq m k₁ u - Qm u) - (kamTail hseq m k₂ u - Qm u)| := by ring_nf
        _ ≤ |kamTail hseq m k₁ u - Qm u| + |kamTail hseq m k₂ u - Qm u| := abs_sub _ _
        _ = |Qm u - kamTail hseq m k₁ u| + |Qm u - kamTail hseq m k₂ u| := by
            rw [abs_sub_comm (Qm u), abs_sub_comm (Qm u)]
        _ < ρ / 2 + ρ / 2 := add_lt_add h1 h2
        _ = ρ := add_halves ρ
    have hmid : |deriv (H m) (kamTail hseq m k₁ u) - deriv (H m) (kamTail hseq m k₂ u)| < δ / 4 := by
      simpa [Real.dist_eq] using hρ (by simpa [Real.dist_eq] using hdiff_tail)
    have hHm1 : |deriv (H m) (kamTail hseq m k₁ u)| ≤ 2 := by
      rw [abs_le]; have := htail_deriv_bd 0 m (kamTail hseq m k₁ u); constructor <;> linarith
    have hHm2 : |deriv (H m) (kamTail hseq m k₂ u)| ≤ 2 := by
      rw [abs_le]; have := htail_deriv_bd 0 m (kamTail hseq m k₂ u); constructor <;> linarith
    have he1 : |deriv (H m) (kamTail hseq m k₁ u) * (deriv (kamTail hseq m k₁) u - 1)| ≤ δ / 4 := by
      rw [abs_mul]
      calc |deriv (H m) (kamTail hseq m k₁ u)| * |deriv (kamTail hseq m k₁) u - 1|
          ≤ 2 * (δ / 8) := mul_le_mul hHm1 (htail_dev k₁ u) (abs_nonneg _) (by norm_num)
        _ = δ / 4 := by ring
    have he2 : |deriv (H m) (kamTail hseq m k₂ u) * (deriv (kamTail hseq m k₂) u - 1)| ≤ δ / 4 := by
      rw [abs_mul]
      calc |deriv (H m) (kamTail hseq m k₂ u)| * |deriv (kamTail hseq m k₂) u - 1|
          ≤ 2 * (δ / 8) := mul_le_mul hHm2 (htail_dev k₂ u) (abs_nonneg _) (by norm_num)
        _ = δ / 4 := by ring
    rw [hsplit1, hsplit2]
    have hrew : deriv (H m) (kamTail hseq m k₁ u) * deriv (kamTail hseq m k₁) u -
        deriv (H m) (kamTail hseq m k₂ u) * deriv (kamTail hseq m k₂) u =
        deriv (H m) (kamTail hseq m k₁ u) * (deriv (kamTail hseq m k₁) u - 1) +
        (deriv (H m) (kamTail hseq m k₁ u) - deriv (H m) (kamTail hseq m k₂ u)) -
        deriv (H m) (kamTail hseq m k₂ u) * (deriv (kamTail hseq m k₂) u - 1) := by ring
    rw [hrew]
    have htri1 := abs_sub
      (deriv (H m) (kamTail hseq m k₁ u) * (deriv (kamTail hseq m k₁) u - 1) +
        (deriv (H m) (kamTail hseq m k₁ u) - deriv (H m) (kamTail hseq m k₂ u)))
      (deriv (H m) (kamTail hseq m k₂ u) * (deriv (kamTail hseq m k₂) u - 1))
    have htri2 := abs_add_le
      (deriv (H m) (kamTail hseq m k₁ u) * (deriv (kamTail hseq m k₁) u - 1))
      (deriv (H m) (kamTail hseq m k₁ u) - deriv (H m) (kamTail hseq m k₂ u))
    linarith
  -- Construct uniform limit D_inf of deriv (H n)
  have hD_pt_cauchy : ∀ u : ℝ, CauchySeq (fun n => deriv (H n) u) := fun u => by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := hderiv_unif_cauchy δ hδ
    exact ⟨N, fun n₁ hn₁ n₂ hn₂ => by rw [Real.dist_eq]; exact hN n₁ hn₁ n₂ hn₂ u⟩
  let D_inf : ℝ → ℝ := fun u => (cauchySeq_tendsto_of_complete (hD_pt_cauchy u)).choose
  have hD_pt_lim : ∀ u : ℝ, Tendsto (fun n => deriv (H n) u) atTop (nhds (D_inf u)) := fun u =>
    (cauchySeq_tendsto_of_complete (hD_pt_cauchy u)).choose_spec
  have hD_unif : TendstoUniformly (fun n => deriv (H n)) D_inf atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := hderiv_unif_cauchy (δ / 2) (half_pos hδ)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn u
    rw [Real.dist_eq]
    have htend : Tendsto (fun m => |deriv (H m) u - deriv (H n) u|) atTop (nhds |D_inf u - deriv (H n) u|) :=
      ((hD_pt_lim u).sub tendsto_const_nhds).abs
    have hle : |D_inf u - deriv (H n) u| ≤ δ / 2 :=
      le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun m hm => (hN m hm n hn u).le⟩)
    linarith
  -- FTC gives ContDiff ℝ 1 H_inf and deriv H_inf = D_inf
  obtain ⟨hD_cont, hHinf_hasDeriv⟩ := hasDerivAt_of_tendstoUniformly_deriv
    (fun n u => ((kamTail_contDiff hseq_cd 0 n).differentiable (by simp) u).hasDerivAt)
    (fun n => (kamTail_contDiff hseq_cd 0 n).continuous_deriv (by simp))
    hHinf_unif hD_unif
  have hHinf_deriv_eq : deriv H_inf = D_inf := funext fun u => (hHinf_hasDeriv u).deriv
  have hHinf_c1 : ContDiff ℝ 1 H_inf := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun u => (hHinf_hasDeriv u).differentiableAt, ?_⟩
    rw [hHinf_deriv_eq]; exact hD_cont
  have hHinf_dev : ∀ u, |deriv H_inf u - 1| ≤ kamCLin * M₀ ^ (-15 : ℝ) := by
    intro u
    rw [hHinf_deriv_eq]
    have htend : Tendsto (fun n => |deriv (H n) u - 1|) atTop (nhds |D_inf u - 1|) :=
      ((hD_pt_lim u).sub tendsto_const_nhds).abs
    exact le_of_tendsto htend (Eventually.of_forall fun n => hH_deriv_dev n u)
  have hHinf_smono : StrictMono H_inf := by
    refine strictMono_of_deriv_pos fun u => ?_
    have h1 := (abs_le.mp (hHinf_dev u)).1
    unfold kamCLin at h1
    linarith
  have hHinf_per : ∀ u, H_inf (u + 1) = H_inf u + 1 := by
    intro u
    have hlhs := hHinf_unif.tendsto_at (u + 1)
    have hrhs := (hHinf_unif.tendsto_at u).add (tendsto_const_nhds (x := (1 : ℝ)))
    have hEq : (fun n => H n (u + 1)) = fun n => H n u + 1 :=
      funext fun n => kamTail_periodic hseq_per 0 n u
    rw [hEq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  -- Conjugacy identity: T_0 (H n u) = H n (T_n u) for all n, then pass to n → ∞
  have hconj_n : ∀ n u, H n u + α + g (H n u) =
      H n (u + α + (kamStateSeq hM₀ hdioph st0 n).g u) := by
    intro n
    induction n with
    | zero => intro u; simp [H, kamTail, kamStateSeq, st0]
    | succ n ih =>
      intro u
      have hstep_spec := (kamStepNext hM₀ hdioph (kamStateSeq hM₀ hdioph st0 n)).property
      rcases hstep_spec with ⟨_, hright, _, _, _, hgn_eq, _⟩
      have hstep_conj : hseq n u + α + (kamStateSeq hM₀ hdioph st0 n).g (hseq n u) =
          hseq n (u + α + (kamStateSeq hM₀ hdioph st0 (n + 1)).g u) := by
        have h1 : (kamStateSeq hM₀ hdioph st0 (n + 1)).g u =
            kamStepHInv hM₀ hdioph st0 n (hseq n u + α + (kamStateSeq hM₀ hdioph st0 n).g (hseq n u)) -
              (u + α) := hgn_eq u
        have h2 : u + α + (kamStateSeq hM₀ hdioph st0 (n + 1)).g u =
            kamStepHInv hM₀ hdioph st0 n (hseq n u + α + (kamStateSeq hM₀ hdioph st0 n).g (hseq n u)) := by
          linarith
        rw [h2]
        exact (hright _).symm
      have hH_succ : ∀ t, H (n + 1) t = H n (hseq n t) := fun t => by
        simp [H, kamTail]
      rw [hH_succ u, hH_succ, ih (hseq n u), hstep_conj]
  have hHinf_conj : ∀ u, H_inf u + α + g (H_inf u) = H_inf (u + α) := by
    intro u
    have hT_cont : Continuous (fun x => x + α + g x) :=
      (continuous_id.add continuous_const).add hg_c48.continuous
    have hlhs : Tendsto (fun n => H n u + α + g (H n u)) atTop (nhds (H_inf u + α + g (H_inf u))) :=
      hT_cont.continuousAt.tendsto.comp (hHinf_unif.tendsto_at u)
    have hgn_zero : Tendsto (fun n => (kamStateSeq hM₀ hdioph st0 n).g u) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n => (kamStateSeq hM₀ hdioph st0 n).g_c0 u) ?_
      exact (summable_kamM_rpow_neg (by linarith) (by norm_num : (0 : ℝ) < 20)).tendsto_atTop_zero
    have hrhs : Tendsto (fun n => H n (u + α + (kamStateSeq hM₀ hdioph st0 n).g u)) atTop
        (nhds (H_inf (u + α))) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hH_lip : ∀ x y, |H_inf x - H_inf y| ≤ 2 * |x - y| := by
        intro x y
        have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := H_inf) (s := Set.univ) (C := 2)
          (fun t _ => (hHinf_hasDeriv t).differentiableAt)
          (fun t _ => by
            rw [Real.norm_eq_abs, abs_le]
            have := abs_le.mp (hHinf_dev t)
            unfold kamCLin at this
            constructor <;> linarith)
          convex_univ (Set.mem_univ y) (Set.mem_univ x)
        simpa [Real.norm_eq_abs] using h1
      obtain ⟨N1, hN1⟩ := (Metric.tendstoUniformly_iff.mp hHinf_unif (δ / 2) (half_pos hδ)).exists_forall_of_atTop
      obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hgn_zero) (δ / 4) (by positivity)
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have h1 := hN1 n (le_trans (le_max_left _ _) hn) (u + α + (kamStateSeq hM₀ hdioph st0 n).g u)
      have h2 := hN2 n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq] at h1 h2 ⊢
      simp only [sub_zero] at h2
      have h3 := hH_lip (u + α + (kamStateSeq hM₀ hdioph st0 n).g u) (u + α)
      simp only [add_sub_cancel_left] at h3
      calc |H n (u + α + (kamStateSeq hM₀ hdioph st0 n).g u) - H_inf (u + α)|
          = |(H n (u + α + (kamStateSeq hM₀ hdioph st0 n).g u) -
              H_inf (u + α + (kamStateSeq hM₀ hdioph st0 n).g u)) +
              (H_inf (u + α + (kamStateSeq hM₀ hdioph st0 n).g u) - H_inf (u + α))| := by ring_nf
        _ ≤ |H n (u + α + (kamStateSeq hM₀ hdioph st0 n).g u) -
              H_inf (u + α + (kamStateSeq hM₀ hdioph st0 n).g u)| +
            |H_inf (u + α + (kamStateSeq hM₀ hdioph st0 n).g u) - H_inf (u + α)| := abs_add_le _ _
        _ < δ / 2 + 2 * (δ / 4) := by
            rw [abs_sub_comm] at h1
            linarith
        _ = δ := by ring
    have hEq : (fun n => H n u + α + g (H n u)) =
        fun n => H n (u + α + (kamStateSeq hM₀ hdioph st0 n).g u) := funext fun n => hconj_n n u
    rw [hEq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  exact ⟨H_inf, hHinf_c1, hHinf_smono, hHinf_per, hHinf_conj, hHinf_dev⟩

/-! #### 4.6 Smooth (`C^∞`) upgrade: `circle_linearization_Cinfty` -/

/-- Partial inverse compositions `kamInvComp h_inv n = h_{n-1}⁻¹ ∘ ... ∘ h_0⁻¹`. -/
def kamInvComp (h_inv : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | n + 1 => h_inv n ∘ kamInvComp h_inv n

lemma kamInvComp_contDiff {h_inv : ℕ → ℝ → ℝ} (hh : ∀ i, ContDiff ℝ ∞ (h_inv i)) (n : ℕ) :
    ContDiff ℝ ∞ (kamInvComp h_inv n) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact (hh n).comp ih

lemma kamTail_kamInvComp_id {h h_inv : ℕ → ℝ → ℝ}
    (hleft : ∀ i u, h_inv i (h i u) = u) (hright : ∀ i y, h i (h_inv i y) = y) :
    ∀ n : ℕ, (∀ y, kamTail h 0 n (kamInvComp h_inv n y) = y) ∧
      (∀ u, kamInvComp h_inv n (kamTail h 0 n u) = u) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro y
      simp only [kamTail, kamInvComp, Function.comp_apply, zero_add]
      rw [hright n, ih.1 y]
    · intro u
      simp only [kamTail, kamInvComp, Function.comp_apply, zero_add]
      rw [ih.2 (h n u), hleft n u]

/-- Discrete Gronwall bound: if `0 ≤ a n`, `0 ≤ α n`, `0 ≤ β n`, and
`a (n + 1) ≤ (1 + α n) * a n + β n`, then
`a n ≤ exp (∑_{k < n} α k) * (a 0 + ∑_{k < n} β k)`. -/
lemma discrete_gronwall_le {a α β : ℕ → ℝ}
    (ha0 : 0 ≤ a 0) (hα : ∀ n, 0 ≤ α n) (hβ : ∀ n, 0 ≤ β n)
    (hstep : ∀ n, a (n + 1) ≤ (1 + α n) * a n + β n) :
    ∀ n : ℕ, a n ≤ Real.exp (∑ k ∈ Finset.range n, α k) * (a 0 + ∑ k ∈ Finset.range n, β k) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hexp_step : 1 + α n ≤ Real.exp (α n) := by linarith [Real.add_one_le_exp (α n)]
    have hexp_ge1 : 1 ≤ Real.exp ((∑ k ∈ Finset.range n, α k) + α n) := by
      have : 0 ≤ (∑ k ∈ Finset.range n, α k) + α n :=
        add_nonneg (Finset.sum_nonneg fun k _ => hα k) (hα n)
      exact Real.one_le_exp this
    have hnn_rhs : 0 ≤ Real.exp (∑ k ∈ Finset.range n, α k) * (a 0 + ∑ k ∈ Finset.range n, β k) :=
      mul_nonneg (Real.exp_pos _).le (add_nonneg ha0 (Finset.sum_nonneg fun k _ => hβ k))
    have h1 : (1 + α n) * a n ≤
        Real.exp (α n) * (Real.exp (∑ k ∈ Finset.range n, α k) * (a 0 + ∑ k ∈ Finset.range n, β k)) := by
      calc (1 + α n) * a n
          ≤ (1 + α n) * (Real.exp (∑ k ∈ Finset.range n, α k) * (a 0 + ∑ k ∈ Finset.range n, β k)) :=
            mul_le_mul_of_nonneg_left ih (by linarith [hα n])
        _ ≤ Real.exp (α n) * (Real.exp (∑ k ∈ Finset.range n, α k) * (a 0 + ∑ k ∈ Finset.range n, β k)) :=
            mul_le_mul_of_nonneg_right hexp_step hnn_rhs
    have h2 : β n ≤ Real.exp ((∑ k ∈ Finset.range n, α k) + α n) * β n := by
      simpa using mul_le_mul_of_nonneg_right hexp_ge1 (hβ n)
    have hcomb : Real.exp (α n) * (Real.exp (∑ k ∈ Finset.range n, α k) * (a 0 + ∑ k ∈ Finset.range n, β k)) +
        Real.exp ((∑ k ∈ Finset.range n, α k) + α n) * β n =
        Real.exp ((∑ k ∈ Finset.range n, α k) + α n) * (a 0 + ((∑ k ∈ Finset.range n, β k) + β n)) := by
      rw [Real.exp_add]; ring
    linarith [hstep n]

/-- Product bound `∏_{l < i} (kamM M₀ l)^4 ≤ (kamM M₀ i)^8`. -/
lemma prod_kamM_pow_four_le {M₀ : ℝ} (hM₀ : 1 ≤ M₀) (i : ℕ) :
    ∏ l ∈ Finset.range i, (kamM M₀ l) ^ 4 ≤ (kamM M₀ i) ^ (8 : ℝ) := by
  induction i with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, kamM_zero]
    exact Real.one_le_rpow hM₀ (by norm_num)
  | succ i ih =>
    rw [Finset.prod_range_succ]
    have hMi_ge1 : 1 ≤ kamM M₀ i := kamM_ge_base hM₀ i |> le_trans hM₀
    have hMi_pos : 0 < kamM M₀ i := by linarith
    have hpow : (kamM M₀ i) ^ (8 : ℝ) * (kamM M₀ i) ^ 4 = (kamM M₀ (i + 1)) ^ (8 : ℝ) := by
      rw [kamM_succ (by linarith), ← Real.rpow_mul hMi_pos.le,
        ← Real.rpow_natCast (kamM M₀ i) 4, ← Real.rpow_add hMi_pos]
      congr 1; norm_num
    calc (∏ l ∈ Finset.range i, (kamM M₀ l) ^ 4) * (kamM M₀ i) ^ 4
        ≤ (kamM M₀ i) ^ (8 : ℝ) * (kamM M₀ i) ^ 4 :=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _ = (kamM M₀ (i + 1)) ^ (8 : ℝ) := hpow

/-- Exponential-vs-doubly-exponential domination: for any `C ≥ 1` and `M₀ ≥ 4`,
there exists `B ≥ 1` such that `∀ i, C ^ i ≤ B * kamM M₀ i`. -/
lemma pow_le_const_mul_kamM {M₀ C : ℝ} (hM₀ : 4 ≤ M₀) (hC : 1 ≤ C) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i : ℕ, C ^ i ≤ B * kamM M₀ i := by
  have hM₀_pos : 0 < M₀ := by linarith
  have hC_pos : 0 < C := by linarith
  -- Choose i₀ such that C^2 ≤ M₀ * 2^i₀
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ℕ, C ^ 2 ≤ M₀ * (2 : ℝ) ^ i₀ := by
    have htend : Tendsto (fun n : ℕ => M₀ * (2 : ℝ) ^ n) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hM₀_pos
    exact (Filter.tendsto_atTop.mp htend (C ^ 2)).exists
  -- For i ≥ i₀, C^i / kamM M₀ i ≤ C^i₀ / kamM M₀ i₀
  have hdec : ∀ k : ℕ, C ^ (i₀ + k) / kamM M₀ (i₀ + k) ≤ C ^ i₀ / kamM M₀ i₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hMi_ge : C ^ 2 ≤ kamM M₀ (i₀ + k) := by
        calc C ^ 2 ≤ M₀ * (2 : ℝ) ^ i₀ := hi₀
          _ ≤ M₀ * (2 : ℝ) ^ (i₀ + k) :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_right _ _)) hM₀_pos.le
          _ ≤ kamM M₀ (i₀ + k) := kamM_ge_mul_two_pow hM₀ (i₀ + k)
      have hMi_pos : 0 < kamM M₀ (i₀ + k) := by linarith [kamM_ge_base (by linarith : 1 ≤ M₀) (i₀ + k)]
      have hC_le_sqrt : C ≤ (kamM M₀ (i₀ + k)) ^ (1 / 2 : ℝ) := by
        have h1 : (C ^ 2) ^ (1 / 2 : ℝ) = C := by
          rw [← Real.rpow_natCast C 2, ← Real.rpow_mul hC_pos.le]; norm_num
        calc C = (C ^ 2) ^ (1 / 2 : ℝ) := h1.symm
          _ ≤ (kamM M₀ (i₀ + k)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hMi_ge (by norm_num)
      have hM_step : C * kamM M₀ (i₀ + k) ≤ kamM M₀ (i₀ + (k + 1)) := by
        rw [show i₀ + (k + 1) = (i₀ + k) + 1 by omega, kamM_succ (by linarith),
          show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hMi_pos, Real.rpow_one]
        nlinarith
      have hstep : C ^ (i₀ + (k + 1)) / kamM M₀ (i₀ + (k + 1)) ≤ C ^ (i₀ + k) / kamM M₀ (i₀ + k) := by
        rw [show i₀ + (k + 1) = (i₀ + k) + 1 by omega, pow_succ]
        have hMnext_pos : 0 < kamM M₀ (i₀ + k + 1) := by
          linarith [kamM_ge_base (by linarith : 1 ≤ M₀) (i₀ + k + 1)]
        rw [div_le_div_iff₀ hMnext_pos hMi_pos]
        have hCpow_nn : 0 ≤ C ^ (i₀ + k) := by positivity
        calc C ^ (i₀ + k) * C * kamM M₀ (i₀ + k)
            = C ^ (i₀ + k) * (C * kamM M₀ (i₀ + k)) := by ring
          _ ≤ C ^ (i₀ + k) * kamM M₀ (i₀ + k + 1) := mul_le_mul_of_nonneg_left hM_step hCpow_nn
      exact hstep.trans ih
  set B : ℝ := max 1 (∑ j ∈ Finset.range (i₀ + 1), C ^ j / kamM M₀ j)
  refine ⟨B, le_max_left _ _, fun i => ?_⟩
  have hMi_pos : 0 < kamM M₀ i := by linarith [kamM_ge_base (by linarith : 1 ≤ M₀) i]
  have hdiv_le : C ^ i / kamM M₀ i ≤ B := by
    have hsum_le : ∀ j ≤ i₀, C ^ j / kamM M₀ j ≤ B := fun j hj => by
      refine le_trans ?_ (le_max_right _ _)
      exact Finset.single_le_sum (f := fun m => C ^ m / kamM M₀ m) (fun m _ => by
        have : 0 < kamM M₀ m := by linarith [kamM_ge_base (by linarith : 1 ≤ M₀) m]
        positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    rcases le_or_gt i i₀ with hle | hgt
    · exact hsum_le i hle
    · have hi_eq : i = i₀ + (i - i₀) := (Nat.add_sub_of_le hgt.le).symm
      rw [hi_eq]
      exact (hdec (i - i₀)).trans (hsum_le i₀ le_rfl)
  exact (div_le_iff₀ hMi_pos).mp hdiv_le

/-- If a sequence of functions `DK : ℕ → ℝ → ℝ` satisfies `HasDerivAt (DK j) (DK (j + 1) y) y`
and `Continuous (DK j)` for every `j`, then `DK j` is `ContDiff ℝ ∞` for every `j`. -/
lemma contDiff_infty_of_hasDerivAt_seq {DK : ℕ → ℝ → ℝ}
    (hcont : ∀ j, Continuous (DK j))
    (hderiv : ∀ j y, HasDerivAt (DK j) (DK (j + 1) y) y) :
    ∀ j : ℕ, ContDiff ℝ ∞ (DK j) := by
  have hfin : ∀ n j : ℕ, ContDiff ℝ n (DK j) := by
    intro n
    induction n with
    | zero => intro j; rw [Nat.cast_zero, contDiff_zero]; exact hcont j
    | succ n ih =>
      intro j
      rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv]
      refine ⟨fun y => (hderiv j y).differentiableAt, by simp, ?_⟩
      have heq : deriv (DK j) = DK (j + 1) := funext fun y => (hderiv j y).deriv
      rw [heq]; exact ih (j + 1)
  intro j
  exact contDiff_infty.mpr fun n => hfin n j

set_option maxHeartbeats 800000 in
/-- **Quantitative Local Circle Linearization (`C^∞`)** (Section 4):
Under the same hypotheses as `circle_linearization_C1`, if in addition `ContDiff ℝ ∞ g`, then
the conjugacy `h` and its inverse `h_inv` are both `ContDiff ℝ ∞` (with `∀ u, 0 < deriv h u`). -/
theorem circle_linearization_Cinfty :
    ∃ (M_min C_lin : ℝ), 2 ≤ M_min ∧ 0 < C_lin ∧
      ∀ {M₀ α : ℝ} {g : ℝ → ℝ},
        M_min ≤ M₀ →
        IsDioph1D M₀ α →
        (∀ u, g (u + 1) = g u) →
        ContDiff ℝ ∞ g →
        (∀ u, 0 < 1 + deriv g u) →
        (∀ (T : CircleLift), (∀ u, T u = u + α + g u) → T.transNum = α) →
        (∀ u, |g u| ≤ M₀ ^ (-20 : ℝ)) →
        (∀ k ≤ 48, ∀ u, |iteratedDeriv k g u| ≤ M₀ ^ (12 : ℝ)) →
        ∃ h h_inv : ℝ → ℝ,
          ContDiff ℝ ∞ h ∧
          ContDiff ℝ ∞ h_inv ∧
          StrictMono h ∧
          (∀ u, h_inv (h u) = u) ∧
          (∀ y, h (h_inv y) = y) ∧
          (∀ u, h (u + 1) = h u + 1) ∧
          (∀ u, h u + α + g (h u) = h (u + α)) ∧
          (∀ u, 0 < deriv h u) ∧
          (∀ u, |deriv h u - 1| ≤ C_lin * M₀ ^ (-15 : ℝ)) := by
  refine ⟨kamMMin, kamCLin, kamMMin_ge_two, kamCLin_pos, ?_⟩
  intro M₀ α g hM₀ hdioph hg_per hg_smooth hT_mono hT_trans hg_c0 hg_c48_bd
  have hM₀_ge100 : (100 : ℝ) ≤ M₀ := le_trans kamMMin_ge_100 hM₀
  have hM₀_pos : 0 < M₀ := by linarith
  let st0 : KAMState α M₀ 0 :=
    { g := g
      g_per := hg_per
      g_c48 := hg_smooth.of_le (by simp)
      T_mono := hT_mono
      T_trans := hT_trans
      g_c0 := fun u => by simpa [kamM_zero] using hg_c0 u
      g_c48_bd := fun k hk u => by simpa [kamM_zero] using hg_c48_bd k hk u }
  let gseq : ℕ → ℝ → ℝ := fun i => (kamStateSeq hM₀ hdioph st0 i).g
  let vseq : ℕ → ℝ → ℝ := fun i => kamV (gseq i) α (kamM M₀ i)
  let hseq : ℕ → ℝ → ℝ := kamStepH hM₀ hdioph st0
  let hinv_seq : ℕ → ℝ → ℝ := kamStepHInv hM₀ hdioph st0
  let wseq : ℕ → ℝ → ℝ := fun i y => hinv_seq i y - y
  let H : ℕ → ℝ → ℝ := kamTail hseq 0
  let K : ℕ → ℝ → ℝ := kamInvComp hinv_seq
  -- Basic properties of each step
  have hstep_prop : ∀ i : ℕ,
      (∀ u, hinv_seq i (hseq i u) = u) ∧
      (∀ y, hseq i (hinv_seq i y) = y) ∧
      ContDiff ℝ ∞ (hinv_seq i) ∧
      (∀ y, hinv_seq i (y + 1) = hinv_seq i y + 1) ∧
      (∀ y₁ y₂, |hinv_seq i y₁ - hinv_seq i y₂| ≤ 2 * |y₁ - y₂|) ∧
      (∀ u, gseq (i + 1) u = hinv_seq i (hseq i u + α + gseq i (hseq i u)) - (u + α)) := by
    intro i
    rcases (kamStepNext hM₀ hdioph (kamStateSeq hM₀ hdioph st0 i)).property with
      ⟨h1, h2, h3, h4, h5, h6, _⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  -- Step 1: every gseq i is ContDiff ℝ ∞
  have hgseq_smooth : ∀ i : ℕ, ContDiff ℝ ∞ (gseq i) := by
    intro i
    induction i with
    | zero => exact hg_smooth
    | succ i ih =>
      exact (kamStepNext hM₀ hdioph (kamStateSeq hM₀ hdioph st0 i)).property.2.2.2.2.2.2 ih
  have hvseq_smooth : ∀ i : ℕ, ContDiff ℝ ∞ (vseq i) := fun i => kamV_contDiff _ α _
  have hseq_smooth : ∀ i : ℕ, ContDiff ℝ ∞ (hseq i) := fun i => contDiff_id.add (hvseq_smooth i)
  have hwseq_smooth : ∀ i : ℕ, ContDiff ℝ ∞ (wseq i) := fun i => (hstep_prop i).2.2.1.sub contDiff_id
  have hK_smooth : ∀ n : ℕ, ContDiff ℝ ∞ (K n) := fun n => kamInvComp_contDiff (fun i => (hstep_prop i).2.2.1) n
  -- Small C^1 bounds on gseq i and vseq i for every i
  have hM_ge100 : ∀ i : ℕ, (100 : ℝ) ≤ kamM M₀ i := fun i =>
    le_trans hM₀_ge100 (kamM_ge_base (by linarith) i)
  have hM_pos : ∀ i : ℕ, 0 < kamM M₀ i := fun i => by linarith [hM_ge100 i]
  have hvseq_deriv_half : ∀ i u, |deriv (vseq i) u| ≤ 1 / 2 := by
    intro i u
    have hM_ge : M₀ ≤ kamM M₀ i := kamM_ge_base (by linarith) i
    have h1 := abs_iteratedDeriv_kamV_direct (by linarith : 2 ≤ M₀) hM_ge hdioph
      (kamStateSeq hM₀ hdioph st0 i).g_c48.continuous (Real.rpow_nonneg (hM_pos i).le _)
      (kamStateSeq hM₀ hdioph st0 i).g_c0 1 u
    simp only [iteratedDeriv_one, pow_one, show (1 : ℕ) + 4 = 5 by norm_num] at h1
    set M := kamM M₀ i
    have hpow : (1 / 2 : ℝ) * (2 * Real.pi) * M ^ 5 * M ^ (-20 : ℝ) = Real.pi * M ^ (-15 : ℝ) := by
      rw [show (1 / 2 : ℝ) * (2 * Real.pi) * M ^ 5 * M ^ (-20 : ℝ) =
        Real.pi * (M ^ 5 * M ^ (-20 : ℝ)) by ring,
        ← Real.rpow_natCast M 5, ← Real.rpow_add (hM_pos i)]
      congr 2; norm_num
    rw [hpow] at h1
    have h15 : M ^ (-15 : ℝ) ≤ 1 / 100 := by
      calc M ^ (-15 : ℝ) ≤ (100 : ℝ) ^ (-15 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (hM_ge100 i) (by norm_num)
        _ ≤ (100 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 / 100 := by norm_num
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hM15_nn : 0 ≤ M ^ (-15 : ℝ) := Real.rpow_nonneg (hM_pos i).le _
    have hmul : Real.pi * M ^ (-15 : ℝ) ≤ 4 * (1 / 100) := by gcongr
    linarith
  have hgseq_deriv_half : ∀ i u, |deriv (gseq i) u| ≤ 1 / 2 := by
    intro i u
    set M := kamM M₀ i
    have h1 := abs_deriv_g_le_of_fourier (r := 48) (by linarith [hM_ge100 i] : 2 ≤ M)
      (kamStateSeq hM₀ hdioph st0 i).g_per (by omega) (kamStateSeq hM₀ hdioph st0 i).g_c48
      (Real.rpow_nonneg (hM_pos i).le _) (Real.rpow_nonneg (hM_pos i).le _)
      (kamStateSeq hM₀ hdioph st0 i).g_c0
      ((kamStateSeq hM₀ hdioph st0 i).g_c48_bd 48 le_rfl) u
    change |deriv (gseq i) u| ≤ 4 * Real.pi * M ^ 2 * M ^ (-20 : ℝ) + M ^ (12 : ℝ) * M ^ (2 - (48 : ℝ)) at h1
    have hterm1 : M ^ 2 * M ^ (-20 : ℝ) = M ^ (-18 : ℝ) := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_add (hM_pos i)]; congr 1; norm_num
    have hterm2 : M ^ (12 : ℝ) * M ^ (2 - (48 : ℝ)) = M ^ (-34 : ℝ) := by
      rw [← Real.rpow_add (hM_pos i)]; congr 1; norm_num
    have hle1 : M ^ (-34 : ℝ) ≤ M ^ (-18 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [hM_ge100 i]) (by norm_num)
    have hle18 : M ^ (-18 : ℝ) ≤ 1 / 100 := by
      calc M ^ (-18 : ℝ) ≤ (100 : ℝ) ^ (-18 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (hM_ge100 i) (by norm_num)
        _ ≤ (100 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 / 100 := by norm_num
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hM18_nn : 0 ≤ M ^ (-18 : ℝ) := Real.rpow_nonneg (hM_pos i).le _
    rw [mul_assoc (4 * Real.pi), hterm1, hterm2] at h1
    have h4pi : 4 * Real.pi * M ^ (-18 : ℝ) ≤ 4 * 4 * (1 / 100) := by gcongr
    linarith
  -- Step 2: high-norm growth ‖gseq i‖_{C^s} ≤ A_s * (kamM M₀ i)^9 for every s ≥ 2
  have hhigh_growth : ∀ s : ℕ, 2 ≤ s → ∃ A : ℝ, 1 ≤ A ∧
      ∀ i : ℕ, ∀ k ≤ s, ∀ u : ℝ, |iteratedDeriv k (gseq i) u| ≤ A * (kamM M₀ i) ^ (9 : ℝ) := by
    intro s hs
    -- Uniform C^s bound on initial g = gseq 0 via compactness on [0, 1] and 1-periodicity
    have hg0_bd : ∃ G0 : ℝ, 0 ≤ G0 ∧ ∀ k ≤ s, ∀ u : ℝ, |iteratedDeriv k g u| ≤ G0 := by
      have hk_bd : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ℝ, |iteratedDeriv k g u| ≤ B := by
        intro k
        have hcont : Continuous (iteratedDeriv k g) :=
          (hg_smooth.of_le (by simp)).continuous_iteratedDeriv k le_rfl
        obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
        refine ⟨max B 0, le_max_right _ _, fun u => ?_⟩
        let m : ℤ := ⌊u⌋
        have hu_mem : u - (m : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr (Int.floor_le u), by linarith [Int.lt_floor_add_one u]⟩
        have hshift : iteratedDeriv k g u = iteratedDeriv k g (u - (m : ℝ)) := by
          have := periodic_add_int (periodic_iteratedDeriv hg_per k) (u - (m : ℝ)) m
          simpa [sub_add_cancel] using this
        rw [hshift]
        have hbd_m : |iteratedDeriv k g (u - (m : ℝ))| ≤ B := by
          simpa [Real.norm_eq_abs] using hB (u - (m : ℝ)) hu_mem
        exact hbd_m.trans (le_max_left _ _)
      choose Bk hBk_nn hBk using hk_bd
      refine ⟨∑ k ∈ Finset.range (s + 1), Bk k, Finset.sum_nonneg fun k _ => hBk_nn k, fun k hk u => ?_⟩
      exact (hBk k u).trans (Finset.single_le_sum (fun m _ => hBk_nn m)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    obtain ⟨G0, hG0_nn, hG0⟩ := hg0_bd
    set C : ℝ := 2 * kamHighConst s
    have hC_ge2 : 2 ≤ C := by linarith [one_le_kamHighConst s]
    let G : ℕ → ℝ := fun i => (1 + G0) * C ^ i * ∏ l ∈ Finset.range i, (kamM M₀ l) ^ 4
    have hG_ge1 : ∀ i, 1 ≤ G i := fun i => by
      have h1 : 1 ≤ 1 + G0 := by linarith
      have h3 : 1 ≤ ∏ l ∈ Finset.range i, (kamM M₀ l) ^ 4 := by
        induction i with
        | zero => simp
        | succ i ih_p =>
          rw [Finset.prod_range_succ]
          have h4 : (1 : ℝ) ≤ (kamM M₀ i) ^ 4 := one_le_pow₀ (by linarith [hM_ge100 i])
          exact one_le_mul_of_one_le_of_one_le ih_p h4
      have h2 : 1 ≤ C ^ i := one_le_pow₀ (by linarith)
      have h12 : 1 ≤ (1 + G0) * C ^ i := by nlinarith
      nlinarith
    have hG_bound : ∀ i : ℕ, ∀ k ≤ s, ∀ u : ℝ, |iteratedDeriv k (gseq i) u| ≤ G i := by
      intro i
      induction i with
      | zero =>
        intro k hk u
        simp only [G, pow_zero, mul_one, Finset.range_zero, Finset.prod_empty, gseq, kamStateSeq, st0]
        linarith [hG0 k hk u]
      | succ i ih =>
        have hM_ge : M₀ ≤ kamM M₀ i := kamM_ge_base (by linarith) i
        have hv_ibp : ∀ k ≤ s, ∀ u, |iteratedDeriv k (vseq i) u| ≤ (1 / 2) * (kamM M₀ i) ^ 4 * G i :=
          fun k hk u => abs_iteratedDeriv_kamV_ibp (by linarith : 2 ≤ M₀) hM_ge hdioph
            (kamStateSeq hM₀ hdioph st0 i).g_per ((hgseq_smooth i).of_le (by simp))
            (by linarith [hG_ge1 i]) (ih k hk) u
        have hgn_le1 : ∀ u, |hinv_seq i ((u + vseq i u) + α + gseq i (u + vseq i u)) - (u + α)| ≤ 1 := by
          intro u
          have heq : gseq (i + 1) u = hinv_seq i ((u + vseq i u) + α + gseq i (u + vseq i u)) - (u + α) :=
            (hstep_prop i).2.2.2.2.2 u
          rw [← heq]
          exact ((kamStateSeq hM₀ hdioph st0 (i + 1)).g_c0 u).trans
            (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hM_ge100 (i + 1)]) (by norm_num))
        have hhi := (kam_high_norm_bound hs (by linarith [hM_ge100 i] : 2 ≤ kamM M₀ i)
          (by linarith [hG_ge1 i]) ((hgseq_smooth i).of_le (by simp))
          ((hvseq_smooth i).of_le (by simp)) (hgseq_deriv_half i) (hvseq_deriv_half i)
          ih hv_ibp (hstep_prop i).2.1 (hstep_prop i).2.2.1.continuous hgn_le1).2
        intro k hk u
        have hg_eq : gseq (i + 1) = fun x =>
            hinv_seq i ((x + vseq i x) + α + gseq i (x + vseq i x)) - (x + α) :=
          funext (hstep_prop i).2.2.2.2.2
        rw [hg_eq]
        have h1 := hhi k hk u
        have hG_succ : G (i + 1) = C * (kamM M₀ i) ^ 4 * G i := by
          simp only [G, pow_succ, Finset.prod_range_succ]; ring
        rw [hG_succ]
        have hM4_nn : 0 ≤ (kamM M₀ i) ^ 4 := by positivity
        have hK_pos : 0 ≤ kamHighConst s := by linarith [one_le_kamHighConst s]
        have h1pG : 1 + G i ≤ 2 * G i := by linarith [hG_ge1 i]
        calc |iteratedDeriv k (fun x => hinv_seq i (x + vseq i x + α + gseq i (x + vseq i x)) - (x + α)) u|
            ≤ kamHighConst s * (kamM M₀ i) ^ 4 * (1 + G i) := h1
          _ ≤ kamHighConst s * (kamM M₀ i) ^ 4 * (2 * G i) := by gcongr
          _ = C * (kamM M₀ i) ^ 4 * G i := by simp only [C]; ring
    obtain ⟨B, hB_ge1, hB⟩ := pow_le_const_mul_kamM (M₀ := M₀) (C := C) (by linarith) (by linarith)
    refine ⟨(1 + G0) * B, by nlinarith, fun i k hk u => ?_⟩
    have hprod := prod_kamM_pow_four_le (by linarith : 1 ≤ M₀) i
    have hpow := hB i
    have hcomb : (B * kamM M₀ i) * (kamM M₀ i) ^ (8 : ℝ) = B * (kamM M₀ i) ^ (9 : ℝ) := by
      rw [mul_assoc, mul_comm (kamM M₀ i), ← Real.rpow_add_one (hM_pos i).ne']; congr 2; norm_num
    calc |iteratedDeriv k (gseq i) u|
        ≤ (1 + G0) * C ^ i * ∏ l ∈ Finset.range i, (kamM M₀ l) ^ 4 := hG_bound i k hk u
      _ ≤ (1 + G0) * (B * kamM M₀ i) * (kamM M₀ i) ^ (8 : ℝ) := by
          have hnn1 : 0 ≤ 1 + G0 := by linarith
          have hnn2 : 0 ≤ C ^ i := by positivity
          have hnn3 : 0 ≤ ∏ l ∈ Finset.range i, (kamM M₀ l) ^ 4 :=
            Finset.prod_nonneg fun l _ => pow_nonneg (hM_pos l).le 4
          have h12 : (1 + G0) * C ^ i ≤ (1 + G0) * (B * kamM M₀ i) :=
            mul_le_mul_of_nonneg_left hpow hnn1
          exact mul_le_mul h12 hprod hnn3 (mul_nonneg hnn1 (mul_nonneg (by linarith) (hM_pos i).le))
      _ = (1 + G0) * ((B * kamM M₀ i) * (kamM M₀ i) ^ (8 : ℝ)) := by ring
      _ = (1 + G0) * B * (kamM M₀ i) ^ (9 : ℝ) := by rw [hcomb]; ring
  -- Step 3: super-polynomial C^0 decay of gseq i
  let pSeq : ℕ → ℝ := fun n => 12 + 8 * (4 / 3 : ℝ) ^ n
  have hpSeq_ge20 : ∀ n : ℕ, 20 ≤ pSeq n := fun n => by
    simp only [pSeq]
    have : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hpSeq_succ : ∀ n : ℕ, pSeq (n + 1) = (2 * pSeq n - 6) * (2 / 3) := fun n => by
    simp only [pSeq, pow_succ]; ring
  have hc0_boot : ∀ n : ℕ, ∃ B : ℝ, 1 ≤ B ∧
      ∀ i u, |gseq i u| ≤ B * (kamM M₀ i) ^ (-pSeq n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, le_rfl, fun i u => ?_⟩
      simp only [pSeq, pow_zero, mul_one, one_mul, show (12 : ℝ) + 8 = 20 by norm_num]
      exact (kamStateSeq hM₀ hdioph st0 i).g_c0 u
    | succ n ih =>
      obtain ⟨B, hB_ge1, hB⟩ := ih
      set p : ℝ := pSeq n
      have hp20 : 20 ≤ p := hpSeq_ge20 n
      set r : ℕ := Nat.ceil (2 * p + 12)
      have hr_ge : 2 * p + 12 ≤ (r : ℝ) := Nat.le_ceil _
      have hr3 : 3 ≤ r := by
        have : (52 : ℝ) ≤ (r : ℝ) := by linarith
        have : 52 ≤ r := by exact_mod_cast this
        omega
      obtain ⟨A, hA_ge1, hA⟩ := hhigh_growth r (by omega)
      -- For sufficiently large i ≥ i₁, Real.pi * (M i)^5 * (B * (M i)^(-p)) ≤ 1/2
      have htend_small : Tendsto (fun i : ℕ => Real.pi * B * (kamM M₀ i) ^ (-15 : ℝ)) atTop (nhds 0) := by
        simpa using (summable_kamM_rpow_neg (M₀ := M₀) (p := 15) (by linarith) (by norm_num)).tendsto_atTop_zero.const_mul (Real.pi * B)
      obtain ⟨i₁, hi₁⟩ := (Metric.tendsto_atTop.mp htend_small) (1 / 2) (by norm_num)
      set C2 : ℝ := 4 * ((4 * Real.pi * B + A) * (B / 2) + A)
      have hC2_nn : 0 ≤ C2 := by positivity
      have hstep_tail : ∀ i ≥ i₁, ∀ u : ℝ, |gseq (i + 1) u| ≤ C2 * (kamM M₀ (i + 1)) ^ (-pSeq (n + 1)) := by
        intro i hi u
        set M := kamM M₀ i
        have hM_ge : M₀ ≤ M := kamM_ge_base (by linarith) i
        have hM_ge1 : 1 ≤ M := by linarith [hM_ge100 i]
        have hMp_le : M ^ (5 - p) ≤ M ^ (-15 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
        have hv'_small : Real.pi * M ^ 5 * (B * M ^ (-p)) ≤ 1 / 2 := by
          have h1 := hi₁ i hi
          have hnn_rhs : 0 ≤ Real.pi * B * M ^ (-15 : ℝ) :=
            mul_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (Real.rpow_nonneg (hM_pos i).le _)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_rhs] at h1
          have hrew : Real.pi * M ^ 5 * (B * M ^ (-p)) = Real.pi * B * M ^ (5 - p) := by
            rw [show Real.pi * M ^ 5 * (B * M ^ (-p)) = Real.pi * B * (M ^ 5 * M ^ (-p)) by ring,
              ← Real.rpow_natCast M 5, ← Real.rpow_add (hM_pos i), sub_eq_add_neg]
            simp [M]
          rw [hrew]
          have h2 : Real.pi * B * M ^ (5 - p) ≤ Real.pi * B * M ^ (-15 : ℝ) :=
            mul_le_mul_of_nonneg_left hMp_le (mul_nonneg Real.pi_pos.le (by linarith))
          linarith
        have hstep := kam_step_general (by linarith : 2 ≤ M₀) hM_ge hdioph hr3
          (kamStateSeq hM₀ hdioph st0 i).g_per ((hgseq_smooth i).of_le (by simp))
          (kamStateSeq hM₀ hdioph st0 i).T_mono (kamStateSeq hM₀ hdioph st0 i).T_trans
          (mul_nonneg (by linarith) (Real.rpow_nonneg (hM_pos i).le _))
          (mul_nonneg (by linarith) (Real.rpow_nonneg (hM_pos i).le _))
          (hB i) (hA i r le_rfl) hv'_small
        obtain ⟨h_inv', _, hright', _, _, _, _, _, _, _, _, hc0'⟩ := hstep
        -- h_inv' = hinv_seq i since hseq i is injective (StrictMono)
        have hinv_eq : ∀ y, h_inv' y = hinv_seq i y := by
          intro y
          have hr' : hseq i (h_inv' y) = y := hright' y
          have h1 : hseq i (h_inv' y) = hseq i (hinv_seq i y) := by
            rw [hr', (hstep_prop i).2.1 y]
          have h2 := (hstep_prop i).1 (h_inv' y)
          have h3 := (hstep_prop i).1 (hinv_seq i y)
          rw [h1] at h2
          linarith
        have hgn_eq : gseq (i + 1) u = h_inv' (hseq i u + α + gseq i (hseq i u)) - (u + α) := by
          rw [hinv_eq]; exact (hstep_prop i).2.2.2.2.2 u
        rw [hgn_eq]
        have hraw := hc0' u
        -- Simplify exponents in hraw
        have hM_rpow_eq : (kamM M₀ (i + 1)) ^ (-pSeq (n + 1)) = M ^ (6 - 2 * p) := by
          rw [kamM_succ (by linarith), ← Real.rpow_mul (hM_pos i).le, hpSeq_succ]
          congr 1; ring
        rw [hM_rpow_eq]
        have he1 : M ^ 2 * (B * M ^ (-p)) = B * M ^ (2 - p) := by
          rw [show M ^ 2 * (B * M ^ (-p)) = B * (M ^ 2 * M ^ (-p)) by ring,
            ← Real.rpow_natCast M 2, ← Real.rpow_add (hM_pos i), sub_eq_add_neg]
          simp [M]
        have he2 : A * M ^ (9 : ℝ) * M ^ (2 - (r : ℝ)) ≤ A * M ^ (2 - p) := by
          rw [mul_assoc, ← Real.rpow_add (hM_pos i)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)) (by linarith)
        have he3 : (1 / 2) * M ^ 4 * (B * M ^ (-p)) = (B / 2) * M ^ (4 - p) := by
          rw [show (1 / 2) * M ^ 4 * (B * M ^ (-p)) = (B / 2) * (M ^ 4 * M ^ (-p)) by ring,
            ← Real.rpow_natCast M 4, ← Real.rpow_add (hM_pos i), sub_eq_add_neg]
          simp [M]
        have he4 : A * M ^ (9 : ℝ) * M ^ (1 - (r : ℝ)) ≤ A * M ^ (6 - 2 * p) := by
          rw [mul_assoc, ← Real.rpow_add (hM_pos i)]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)) (by linarith)
        have hmul_p : M ^ (2 - p) * M ^ (4 - p) = M ^ (6 - 2 * p) := by
          rw [← Real.rpow_add (hM_pos i)]; congr 1; ring
        refine hraw.trans ?_
        rw [mul_assoc (4 * Real.pi), he1, he3]
        have hfac1 : 4 * Real.pi * (B * M ^ (2 - p)) + A * M ^ (9 : ℝ) * M ^ (2 - (r : ℝ)) ≤
            (4 * Real.pi * B + A) * M ^ (2 - p) := by linarith
        have hprod1 : (4 * Real.pi * (B * M ^ (2 - p)) + A * M ^ (9 : ℝ) * M ^ (2 - (r : ℝ))) *
            ((B / 2) * M ^ (4 - p)) ≤ (4 * Real.pi * B + A) * (B / 2) * M ^ (6 - 2 * p) := by
          have hnn_b : 0 ≤ (B / 2) * M ^ (4 - p) :=
            mul_nonneg (by linarith) (Real.rpow_nonneg (hM_pos i).le _)
          calc _ ≤ ((4 * Real.pi * B + A) * M ^ (2 - p)) * ((B / 2) * M ^ (4 - p)) :=
                mul_le_mul_of_nonneg_right hfac1 hnn_b
            _ = (4 * Real.pi * B + A) * (B / 2) * (M ^ (2 - p) * M ^ (4 - p)) := by ring
            _ = (4 * Real.pi * B + A) * (B / 2) * M ^ (6 - 2 * p) := by rw [hmul_p]
        simp only [C2]; linarith
      -- Combine i ≤ i₁ and i > i₁ into a single constant B'
      set B' : ℝ := max (max 1 C2) (∑ j ∈ Finset.range (i₁ + 1), (kamM M₀ j) ^ (pSeq (n + 1) - 20))
      refine ⟨B', le_trans (le_max_left _ _) (le_max_left _ _), fun i u => ?_⟩
      rcases le_or_gt i i₁ with hle | hgt
      · have h1 := (kamStateSeq hM₀ hdioph st0 i).g_c0 u
        have hfac : (kamM M₀ i) ^ (pSeq (n + 1) - 20) ≤ B' := by
          refine le_trans ?_ (le_max_right _ _)
          exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hM_pos j).le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        have hpow_eq : (kamM M₀ i) ^ (-20 : ℝ) =
            (kamM M₀ i) ^ (pSeq (n + 1) - 20) * (kamM M₀ i) ^ (-pSeq (n + 1)) := by
          rw [← Real.rpow_add (hM_pos i)]; congr 1; ring
        rw [hpow_eq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg (hM_pos i).le _))
      · have hi_eq : i = (i - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ i)).symm
        rw [hi_eq]
        exact (hstep_tail (i - 1) (by omega) u).trans
          (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _))
            (Real.rpow_nonneg (hM_pos _).le _))
  -- General exponent super-polynomial decay of gseq i
  have hgseq_decay : ∀ P : ℝ, ∃ B : ℝ, 1 ≤ B ∧
      ∀ i u, |gseq i u| ≤ B * (kamM M₀ i) ^ (-P) := by
    intro P
    have htend_p : Tendsto pSeq atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => 8 * (4 / 3 : ℝ) ^ n) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4 / 3)).const_mul_atTop (by norm_num)
      exact tendsto_atTop_add_const_left atTop 12 h1
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp htend_p P).exists
    obtain ⟨B, hB_ge1, hB⟩ := hc0_boot n
    refine ⟨B, hB_ge1, fun i u => ?_⟩
    exact (hB i u).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [hM_ge100 i]) (by linarith)) (by linarith))
  -- Step 4a: O(M_i^{-2}) decay of iteratedDeriv j (vseq i) for EVERY j
  have hvseq_decay : ∀ j : ℕ, ∃ Cv : ℝ, 0 ≤ Cv ∧
      ∀ i u, |iteratedDeriv j (vseq i) u| ≤ Cv * (kamM M₀ i) ^ (-2 : ℝ) := by
    intro j
    obtain ⟨B, hB_ge1, hB⟩ := hgseq_decay ((j : ℝ) + 6)
    refine ⟨(1 / 2) * (2 * Real.pi) ^ j * B, by positivity, fun i u => ?_⟩
    have h1 := abs_iteratedDeriv_kamV_direct (by linarith : 2 ≤ M₀)
      (kamM_ge_base (by linarith) i) hdioph (hgseq_smooth i).continuous
      (by positivity [hM_pos i]) (hB i) j u
    refine h1.trans_eq ?_
    set M := kamM M₀ i
    have hpow : M ^ (j + 4) * M ^ (-((j : ℝ) + 6)) = M ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast M (j + 4), ← Real.rpow_add (hM_pos i)]
      congr 1; push_cast; ring
    calc (1 / 2) * (2 * Real.pi) ^ j * M ^ (j + 4) * (B * M ^ (-((j : ℝ) + 6)))
        = (1 / 2) * (2 * Real.pi) ^ j * B * (M ^ (j + 4) * M ^ (-((j : ℝ) + 6))) := by ring
      _ = (1 / 2) * (2 * Real.pi) ^ j * B * M ^ (-2 : ℝ) := by rw [hpow]
  choose Cv hCv_nn hCv using hvseq_decay
  -- Step 4b: O(M_i^{-2}) decay of iteratedDeriv j (wseq i) for EVERY j (by strong induction on j)
  have hwseq_decay : ∀ n : ℕ, ∀ j ≤ n, ∃ Cw : ℝ, 0 ≤ Cw ∧
      ∀ i y, |iteratedDeriv j (wseq i) y| ≤ Cw * (kamM M₀ i) ^ (-2 : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨Cv 0, hCv_nn 0, fun i y => ?_⟩
      simp only [iteratedDeriv_zero, wseq]
      have h1 : hinv_seq i y - y = -vseq i (hinv_seq i y) := by
        have hr := (hstep_prop i).2.1 y
        change hinv_seq i y + vseq i (hinv_seq i y) = y at hr
        linarith
      rw [h1, abs_neg]
      simpa using hCv 0 i (hinv_seq i y)
    | succ n ih =>
      intro j hj
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact ih j (Nat.lt_succ_iff.mp hlt)
      · cases n with
        | zero =>
          -- j = 1: w_i'(y) = -v_i'(h_inv_i y) / (1 + v_i'(h_inv_i y))
          refine ⟨2 * Cv 1, by linarith [hCv_nn 1], fun i y => ?_⟩
          rw [iteratedDeriv_one]
          have hhd_h : ∀ u, deriv (hseq i) u = 1 + deriv (vseq i) u := fun u =>
            ((hasDerivAt_id u).fun_add ((hvseq_smooth i).differentiable (by simp) u).hasDerivAt).deriv
          have hh_ge : ∀ u, (1 : ℝ) / 2 ≤ deriv (hseq i) u := fun u => by
            rw [hhd_h u]; linarith [(abs_le.mp (hvseq_deriv_half i u)).1]
          have hhd_inv := hasDerivAt_inv_of_deriv_ne_zero ((hseq_smooth i).of_le (by simp))
            (hstep_prop i).2.1 (hstep_prop i).2.2.1.continuous
            (fun u => by linarith [hh_ge u]) y
          have hdw : deriv (wseq i) y = (deriv (hseq i) (hinv_seq i y))⁻¹ - 1 :=
            (hhd_inv.fun_sub (hasDerivAt_id y)).deriv
          rw [hdw, hhd_h (hinv_seq i y)]
          have hpos : (1 : ℝ) / 2 ≤ 1 + deriv (vseq i) (hinv_seq i y) := by
            linarith [(abs_le.mp (hvseq_deriv_half i (hinv_seq i y))).1]
          have hrew : (1 + deriv (vseq i) (hinv_seq i y))⁻¹ - 1 =
              -deriv (vseq i) (hinv_seq i y) / (1 + deriv (vseq i) (hinv_seq i y)) := by
            field_simp [(show 1 + deriv (vseq i) (hinv_seq i y) ≠ 0 by linarith)]; ring
          rw [hrew, abs_div, abs_neg,
            abs_of_pos (a := 1 + deriv (vseq i) (hinv_seq i y)) (by linarith)]
          have hcv1 : |deriv (vseq i) (hinv_seq i y)| ≤ Cv 1 * (kamM M₀ i) ^ (-2 : ℝ) := by
            simpa [iteratedDeriv_one] using hCv 1 i (hinv_seq i y)
          rw [div_le_iff₀ (by linarith)]
          have hnn_c : 0 ≤ 2 * Cv 1 * (kamM M₀ i) ^ (-2 : ℝ) :=
            mul_nonneg (mul_nonneg (by norm_num) (hCv_nn 1)) (Real.rpow_nonneg (hM_pos i).le _)
          calc |deriv (vseq i) (hinv_seq i y)|
              ≤ Cv 1 * (kamM M₀ i) ^ (-2 : ℝ) := hcv1
            _ = 2 * Cv 1 * (kamM M₀ i) ^ (-2 : ℝ) * (1 / 2) := by ring
            _ ≤ 2 * Cv 1 * (kamM M₀ i) ^ (-2 : ℝ) * (1 + deriv (vseq i) (hinv_seq i y)) :=
                mul_le_mul_of_nonneg_left hpos hnn_c
        | succ k =>
          -- j = k + 2 ≥ 2: differentiate (h_i' ∘ h_inv_i) * h_inv_i' = 1 to order k + 1
          have hprev : ∀ m ≤ k + 1, ∃ C : ℝ, 0 ≤ C ∧
              ∀ i y, |iteratedDeriv m (wseq i) y| ≤ C * (kamM M₀ i) ^ (-2 : ℝ) := fun m hm => ih m hm
          choose Cw_p hCw_p_nn hCw_p using hprev
          let Bh : ℕ → ℝ := fun m => if hm : m ≤ k + 1 then 1 + Cw_p m hm else 1
          have hBh_nn : ∀ m, 0 ≤ Bh m := fun m => by
            simp only [Bh]; split_ifs with hm
            · linarith [hCw_p_nn m hm]
            · norm_num
          have hinv_unif : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ i y,
              |iteratedDeriv m (hinv_seq i) y| ≤ Bh m := by
            intro m hm1 hmk i y
            simp only [Bh, hmk, ↓reduceDIte]
            have hinv_eq : hinv_seq i = fun t => t + wseq i t := by ext t; simp [wseq]
            have hle1 : (kamM M₀ i) ^ (-2 : ℝ) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hM_ge100 i]) (by norm_num)
            have hw_le : |iteratedDeriv m (wseq i) y| ≤ Cw_p m hmk :=
              (hCw_p m hmk i y).trans (by
                simpa using mul_le_mul_of_nonneg_left hle1 (hCw_p_nn m hmk))
            rcases eq_or_lt_of_le hm1 with rfl | hm2
            · rw [iteratedDeriv_one]
              have hd : deriv (hinv_seq i) y = 1 + deriv (wseq i) y := by
                rw [hinv_eq]
                exact ((hasDerivAt_id y).fun_add ((hwseq_smooth i).differentiable (by simp) y).hasDerivAt).deriv
              rw [hd]
              rw [iteratedDeriv_one] at hw_le
              calc |1 + deriv (wseq i) y| ≤ 1 + |deriv (wseq i) y| := by simpa using abs_add_le 1 (deriv (wseq i) y)
                _ ≤ 1 + Cw_p 1 hmk := by linarith
            · have hadd := iteratedDeriv_fun_add ((contDiff_id (n := ∞)).of_le (by simp) |>.contDiffAt)
                ((hwseq_smooth i).of_le (by simp) |>.contDiffAt) (n := m) (x := y)
              have hid0 : iteratedDeriv m (id : ℝ → ℝ) y = 0 := iteratedDeriv_id_ge_two hm2 y
              have heq : iteratedDeriv m (hinv_seq i) y = iteratedDeriv m (wseq i) y := by
                rw [hinv_eq]; simpa [hid0] using hadd
              rw [heq]; linarith
          set Cw_new : ℝ := 2 * ∑ q ∈ (Finset.range (k + 2)).erase 0,
            ((k + 1).choose q : ℝ) * compConst q (fun l => Cv (l + 1)) Bh * Bh (k + 2 - q)
          refine ⟨Cw_new, ?_, fun i y => ?_⟩
          · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ => ?_)
            have h1 : 0 ≤ ((k + 1).choose q : ℝ) := Nat.cast_nonneg _
            have h2 : 0 ≤ compConst q (fun l => Cv (l + 1)) Bh :=
              compConst_nonneg q _ _ (fun l _ => hCv_nn (l + 1)) (fun m _ _ => hBh_nn m)
            have h3 : 0 ≤ Bh (k + 2 - q) := hBh_nn _
            positivity
          · have hinv_eq : hinv_seq i = fun t => t + wseq i t := by ext t; simp [wseq]
            have hw_eq_inv : iteratedDeriv (k + 2) (wseq i) y = iteratedDeriv (k + 2) (hinv_seq i) y := by
              have hadd := iteratedDeriv_fun_add ((contDiff_id (n := ∞)).of_le (by simp) |>.contDiffAt)
                ((hwseq_smooth i).of_le (by simp) |>.contDiffAt) (n := k + 2) (x := y)
              have hid0 : iteratedDeriv (k + 2) (id : ℝ → ℝ) y = 0 := iteratedDeriv_id_ge_two (by omega) y
              rw [hinv_eq]; simpa [hid0] using hadd.symm
            rw [hw_eq_inv]
            -- Differentiate (deriv h_i ∘ h_inv_i) * deriv h_inv_i = 1 to order k + 1
            have hprod_one : (fun t => (deriv (hseq i) ∘ hinv_seq i) t * deriv (hinv_seq i) t) =
                fun _ => 1 := by
              ext t
              have h1 := (((hseq_smooth i).differentiable (by simp) (hinv_seq i t)).hasDerivAt.comp t
                ((hstep_prop i).2.2.1.differentiable (by simp) t).hasDerivAt).deriv
              have h2 : deriv (hseq i ∘ hinv_seq i) t = 1 := by
                have : hseq i ∘ hinv_seq i = id := funext (hstep_prop i).2.1
                rw [this]; simp
              simp only [Function.comp_apply]; linarith
            have hh'_cd : ContDiff ℝ (k + 1) (deriv (hseq i)) :=
              ((contDiff_succ_iff_deriv (n := ((k + 1 : ℕ) : ℕ∞))).mp
                ((hseq_smooth i).of_le (by simp))).2.2
            have hinv'_cd : ContDiff ℝ (k + 1) (deriv (hinv_seq i)) :=
              ((contDiff_succ_iff_deriv (n := ((k + 1 : ℕ) : ℕ∞))).mp
                ((hstep_prop i).2.2.1.of_le (by simp))).2.2
            have hzero : iteratedDeriv (k + 1)
                (fun t => (deriv (hseq i) ∘ hinv_seq i) t * deriv (hinv_seq i) t) y = 0 := by
              rw [hprod_one, iteratedDeriv_const, ite_eq_right_iff.mpr (fun h0 => absurd h0 (by omega))]
            rw [iteratedDeriv_mul_eq (hh'_cd.comp ((hstep_prop i).2.2.1.of_le (by simp)))
              hinv'_cd y] at hzero
            have hsplit := Finset.add_sum_erase (Finset.range (k + 2))
              (fun q => ((k + 1).choose q : ℝ) * iteratedDeriv q (deriv (hseq i) ∘ hinv_seq i) y *
                iteratedDeriv (k + 1 - q) (deriv (hinv_seq i)) y) (Finset.mem_range.mpr (Nat.succ_pos _))
            rw [← hsplit] at hzero
            simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
              Function.comp_apply, Nat.sub_zero, ← iteratedDeriv_succ'] at hzero
            have hhd_h : ∀ u, deriv (hseq i) u = 1 + deriv (vseq i) u := fun u =>
              ((hasDerivAt_id u).fun_add ((hvseq_smooth i).differentiable (by simp) u).hasDerivAt).deriv
            have hh_ge : (1 : ℝ) / 2 ≤ deriv (hseq i) (hinv_seq i y) := by
              rw [hhd_h]; linarith [(abs_le.mp (hvseq_deriv_half i (hinv_seq i y))).1]
            have hlead : deriv (hseq i) (hinv_seq i y) * |iteratedDeriv (k + 2) (hinv_seq i) y| =
                |∑ q ∈ (Finset.range (k + 2)).erase 0,
                  ((k + 1).choose q : ℝ) * iteratedDeriv q (deriv (hseq i) ∘ hinv_seq i) y *
                    iteratedDeriv (k + 1 - q + 1) (hinv_seq i) y| := by
              have hneg : deriv (hseq i) (hinv_seq i y) * iteratedDeriv (k + 2) (hinv_seq i) y =
                  -(∑ q ∈ (Finset.range (k + 2)).erase 0,
                    ((k + 1).choose q : ℝ) * iteratedDeriv q (deriv (hseq i) ∘ hinv_seq i) y *
                      iteratedDeriv (k + 1 - q + 1) (hinv_seq i) y) := by linarith
              rw [← abs_of_pos (by linarith : 0 < deriv (hseq i) (hinv_seq i y)), ← abs_mul, hneg, abs_neg]
            -- For each q ≥ 1, deriv (hseq i) ∘ hinv_seq i = 1 + deriv (vseq i) ∘ hinv_seq i
            have hq_bd : ∀ q ∈ (Finset.range (k + 2)).erase 0,
                |iteratedDeriv q (deriv (hseq i) ∘ hinv_seq i) y| ≤
                  compConst q (fun l => Cv (l + 1)) Bh * (kamM M₀ i) ^ (-2 : ℝ) := by
              intro q hq
              have hq_lt : q < k + 2 := Finset.mem_range.mp (Finset.mem_of_mem_erase hq)
              have hq_ne : q ≠ 0 := Finset.ne_of_mem_erase hq
              have hcomp_eq : deriv (hseq i) ∘ hinv_seq i = fun t => 1 + (deriv (vseq i) ∘ hinv_seq i) t := by
                ext t; simp [Function.comp_apply, hhd_h]
              have hv'_cd : ContDiff ℝ q (deriv (vseq i)) :=
                ((contDiff_succ_iff_deriv (n := (q : ℕ∞))).mp ((hvseq_smooth i).of_le (by simp))).2.2
              have hiter_eq : iteratedDeriv q (deriv (hseq i) ∘ hinv_seq i) y =
                  iteratedDeriv q (deriv (vseq i) ∘ hinv_seq i) y := by
                rw [hcomp_eq]
                have hadd := iteratedDeriv_fun_add ((contDiff_const (n := ∞) (c := (1 : ℝ))).of_le (by simp) |>.contDiffAt)
                  ((hv'_cd.comp ((hstep_prop i).2.2.1.of_le (by simp))).contDiffAt) (n := q) (x := y)
                simpa [iteratedDeriv_const, ite_eq_right_iff.mpr (fun h0 => absurd h0 hq_ne)] using hadd
              rw [hiter_eq]
              -- Apply abs_iteratedDeriv_comp_le to scaled F̃ = M_i^2 * deriv (vseq i) with H = 1, d = 1
              set M := kamM M₀ i
              let Ftilde : ℝ → ℝ := fun x => M ^ (2 : ℝ) * deriv (vseq i) x
              have hF_bd : ∀ l ≤ q, ∀ x, |iteratedDeriv l Ftilde x| ≤ Cv (l + 1) * (1 : ℝ) ^ ((l : ℝ) / 1) := by
                intro l hl x
                have hit : iteratedDeriv l Ftilde x = M ^ (2 : ℝ) * iteratedDeriv (l + 1) (vseq i) x := by
                  simp [Ftilde, iteratedDeriv_succ']
                rw [hit, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hM_pos i) 2), Real.one_rpow, mul_one]
                calc M ^ (2 : ℝ) * |iteratedDeriv (l + 1) (vseq i) x|
                    ≤ M ^ (2 : ℝ) * (Cv (l + 1) * M ^ (-2 : ℝ)) :=
                      mul_le_mul_of_nonneg_left (hCv (l + 1) i x) (Real.rpow_pos_of_pos (hM_pos i) 2).le
                  _ = Cv (l + 1) * (M ^ (2 : ℝ) * M ^ (-2 : ℝ)) := by ring
                  _ = Cv (l + 1) := by rw [← Real.rpow_add (hM_pos i)]; norm_num
              have hcomp_bd := abs_iteratedDeriv_comp_le (k := q) (F := Ftilde) (g := hinv_seq i)
                (A := fun l => Cv (l + 1)) (B := Bh) (H := 1) (d := 1) zero_lt_one zero_lt_one
                (fun l _ => hCv_nn (l + 1)) (fun m _ _ => hBh_nn m)
                (contDiff_const.mul hv'_cd) ((hstep_prop i).2.2.1.of_le (by simp))
                hF_bd (fun m hm1 hmq x => by
                  simpa using hinv_unif m hm1 (by omega) i x) y
              have hscale : iteratedDeriv q (Ftilde ∘ hinv_seq i) y =
                  M ^ (2 : ℝ) * iteratedDeriv q (deriv (vseq i) ∘ hinv_seq i) y := by
                have hEq : Ftilde ∘ hinv_seq i = fun t => M ^ (2 : ℝ) * (deriv (vseq i) ∘ hinv_seq i) t := rfl
                rw [hEq, iteratedDeriv_const_mul _ (hv'_cd.comp ((hstep_prop i).2.2.1.of_le (by simp))).contDiffAt]
              rw [hscale, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hM_pos i) 2), Real.one_rpow, mul_one] at hcomp_bd
              have hcancel : M ^ (-2 : ℝ) * M ^ (2 : ℝ) = 1 := by
                rw [← Real.rpow_add (hM_pos i)]; norm_num
              calc |iteratedDeriv q (deriv (vseq i) ∘ hinv_seq i) y|
                  = M ^ (-2 : ℝ) * (M ^ (2 : ℝ) * |iteratedDeriv q (deriv (vseq i) ∘ hinv_seq i) y|) := by
                    rw [← mul_assoc, hcancel, one_mul]
                _ ≤ M ^ (-2 : ℝ) * compConst q (fun l => Cv (l + 1)) Bh :=
                    mul_le_mul_of_nonneg_left hcomp_bd (Real.rpow_pos_of_pos (hM_pos i) _).le
                _ = compConst q (fun l => Cv (l + 1)) Bh * M ^ (-2 : ℝ) := mul_comm _ _
            have hsum_bd : |∑ q ∈ (Finset.range (k + 2)).erase 0,
                ((k + 1).choose q : ℝ) * iteratedDeriv q (deriv (hseq i) ∘ hinv_seq i) y *
                  iteratedDeriv (k + 1 - q + 1) (hinv_seq i) y| ≤
                (∑ q ∈ (Finset.range (k + 2)).erase 0,
                  ((k + 1).choose q : ℝ) * compConst q (fun l => Cv (l + 1)) Bh * Bh (k + 2 - q)) *
                (kamM M₀ i) ^ (-2 : ℝ) := by
              rw [Finset.sum_mul]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
              have hq_lt : q < k + 2 := Finset.mem_range.mp (Finset.mem_of_mem_erase hq)
              have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hq)
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
                show k + 1 - q + 1 = k + 2 - q by omega]
              have h1 := hq_bd q hq
              have h2 := hinv_unif (k + 2 - q) (by omega) (by omega) i y
              have hnn1 : 0 ≤ compConst q (fun l => Cv (l + 1)) Bh * (kamM M₀ i) ^ (-2 : ℝ) :=
                mul_nonneg (compConst_nonneg q _ _ (fun l _ => hCv_nn (l + 1)) (fun m _ _ => hBh_nn m))
                  (Real.rpow_nonneg (hM_pos i).le _)
              calc ((k + 1).choose q : ℝ) * |iteratedDeriv q (deriv (hseq i) ∘ hinv_seq i) y| *
                    |iteratedDeriv (k + 2 - q) (hinv_seq i) y|
                  ≤ ((k + 1).choose q : ℝ) *
                      (compConst q (fun l => Cv (l + 1)) Bh * (kamM M₀ i) ^ (-2 : ℝ)) *
                      Bh (k + 2 - q) := by gcongr
                _ = ((k + 1).choose q : ℝ) * compConst q (fun l => Cv (l + 1)) Bh * Bh (k + 2 - q) *
                      (kamM M₀ i) ^ (-2 : ℝ) := by ring
            have hhalf : (1 / 2 : ℝ) * |iteratedDeriv (k + 2) (hinv_seq i) y| ≤
                deriv (hseq i) (hinv_seq i y) * |iteratedDeriv (k + 2) (hinv_seq i) y| :=
              mul_le_mul_of_nonneg_right hh_ge (abs_nonneg _)
            rw [hlead] at hhalf
            simp only [Cw_new]; linarith
  have hw_dec : ∀ j : ℕ, ∃ Cw : ℝ, 0 ≤ Cw ∧
      ∀ i y, |iteratedDeriv j (wseq i) y| ≤ Cw * (kamM M₀ i) ^ (-2 : ℝ) :=
    fun j => hwseq_decay j j le_rfl
  choose Cw hCw_nn hCw using hw_dec
  -- Step 5: Uniform bounds and summable differences for iteratedDeriv j (K n) for all j ≥ 1
  have hK_deriv_conv : ∀ m : ℕ, ∀ j, 1 ≤ j → j ≤ m →
      ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧
        (∀ n y, |iteratedDeriv j (K n) y| ≤ B) ∧
        (∀ n y, |iteratedDeriv j (K (n + 1)) y - iteratedDeriv j (K n) y| ≤ D * (kamM M₀ n) ^ (-2 : ℝ)) := by
    intro m
    induction m with
    | zero => intro j hj1 hj0; omega
    | succ m ih =>
      intro j hj1 hjm
      rcases lt_or_eq_of_le hjm with hlt | rfl
      · exact ih j hj1 (Nat.lt_succ_iff.mp hlt)
      · -- j = m + 1 ≥ 1
        have hprev : ∀ q, 1 ≤ q → q ≤ m → ∃ B : ℝ, 0 ≤ B ∧ ∀ n y, |iteratedDeriv q (K n) y| ≤ B := by
          intro q hq1 hqm
          obtain ⟨B, _, hB_nn, _, hB, _⟩ := ih q hq1 hqm
          exact ⟨B, hB_nn, hB⟩
        let BK : ℕ → ℝ := fun q => if hq : 1 ≤ q ∧ q ≤ m then (hprev q hq.1 hq.2).choose else 0
        have hBK_nn : ∀ q, 0 ≤ BK q := fun q => by
          simp only [BK]; split_ifs with hq
          · exact (hprev q hq.1 hq.2).choose_spec.1
          · exact le_rfl
        have hBK_bd : ∀ q, 1 ≤ q → q ≤ m → ∀ n y, |iteratedDeriv q (K n) y| ≤ BK q := fun q hq1 hqm n y => by
          simp only [BK, hq1, hqm, and_self, ↓reduceDIte]
          exact (hprev q hq1 hqm).choose_spec.2 n y
        -- Remainder constant for ∑_{1 ≤ i ≤ m} choose(m, i) * (w_n' ∘ K n)^(i) * (K n)^(m + 1 - i)
        set Drem : ℝ := ∑ i ∈ (Finset.range (m + 1)).erase 0,
          (m.choose i : ℝ) * compConst i (fun l => Cw (l + 1)) BK * BK (m + 1 - i)
        have hDrem_nn : 0 ≤ Drem := Finset.sum_nonneg fun i _ => by
          have h1 : 0 ≤ (m.choose i : ℝ) := Nat.cast_nonneg _
          have h2 : 0 ≤ compConst i (fun l => Cw (l + 1)) BK :=
            compConst_nonneg i _ _ (fun l _ => hCw_nn (l + 1)) (fun q _ _ => hBK_nn q)
          have h3 : 0 ≤ BK (m + 1 - i) := hBK_nn _
          positivity
        -- Pointwise recurrence: |K_{n+1}^{(m+1)} y - K_n^{(m+1)} y| ≤ Cw 1 M_n^{-2} |K_n^{(m+1)} y| + Drem M_n^{-2}
        have hstep_diff : ∀ n y,
            |iteratedDeriv (m + 1) (K (n + 1)) y - iteratedDeriv (m + 1) (K n) y| ≤
              (Cw 1 * (kamM M₀ n) ^ (-2 : ℝ)) * |iteratedDeriv (m + 1) (K n) y| +
              Drem * (kamM M₀ n) ^ (-2 : ℝ) := by
          intro n y
          have hK_eq : K (n + 1) = fun t => K n t + (wseq n ∘ K n) t := by
            ext t; simp [K, kamInvComp, wseq]
          have hdiff_eq : iteratedDeriv (m + 1) (K (n + 1)) y - iteratedDeriv (m + 1) (K n) y =
              iteratedDeriv (m + 1) (wseq n ∘ K n) y := by
            rw [hK_eq]
            have hadd := iteratedDeriv_fun_add ((hK_smooth n).of_le (by simp) |>.contDiffAt)
              (((hwseq_smooth n).comp (hK_smooth n)).of_le (by simp) |>.contDiffAt) (n := m + 1) (x := y)
            linarith
          rw [hdiff_eq]
          have hderiv_comp : deriv (wseq n ∘ K n) = fun t => (deriv (wseq n) ∘ K n) t * deriv (K n) t := by
            ext t
            exact (((hwseq_smooth n).differentiable (by simp) (K n t)).hasDerivAt.comp t
              ((hK_smooth n).differentiable (by simp) t).hasDerivAt).deriv
          have hw'_cm : ContDiff ℝ m (deriv (wseq n)) :=
            ((contDiff_succ_iff_deriv (n := (m : ℕ∞))).mp ((hwseq_smooth n).of_le (by simp))).2.2
          have hK'_cm : ContDiff ℝ m (deriv (K n)) :=
            ((contDiff_succ_iff_deriv (n := (m : ℕ∞))).mp ((hK_smooth n).of_le (by simp))).2.2
          rw [iteratedDeriv_succ', hderiv_comp,
            iteratedDeriv_mul_eq (hw'_cm.comp ((hK_smooth n).of_le (by simp))) hK'_cm y]
          have hsplit := Finset.add_sum_erase (Finset.range (m + 1))
            (fun i => (m.choose i : ℝ) * iteratedDeriv i (deriv (wseq n) ∘ K n) y *
              iteratedDeriv (m - i) (deriv (K n)) y) (Finset.mem_range.mpr (Nat.succ_pos m))
          rw [← hsplit]
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
            Function.comp_apply, Nat.sub_zero, ← iteratedDeriv_succ']
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            have hdw : |deriv (wseq n) (K n y)| ≤ Cw 1 * (kamM M₀ n) ^ (-2 : ℝ) := by
              simpa [iteratedDeriv_one] using hCw 1 n (K n y)
            exact mul_le_mul_of_nonneg_right hdw (abs_nonneg _)
          · simp only [Drem, Finset.sum_mul]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
            have hi_lt : i < m + 1 := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
            have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hi)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
              show m - i + 1 = m + 1 - i by omega]
            -- Bound |iteratedDeriv i (deriv (wseq n) ∘ K n) y| via abs_iteratedDeriv_comp_le on M_n^2 * deriv (wseq n)
            set M := kamM M₀ n
            let Ftilde : ℝ → ℝ := fun x => M ^ (2 : ℝ) * deriv (wseq n) x
            have hF_bd : ∀ l ≤ i, ∀ x, |iteratedDeriv l Ftilde x| ≤ Cw (l + 1) * (1 : ℝ) ^ ((l : ℝ) / 1) := by
              intro l hl x
              have hit : iteratedDeriv l Ftilde x = M ^ (2 : ℝ) * iteratedDeriv (l + 1) (wseq n) x := by
                simp [Ftilde, iteratedDeriv_succ']
              rw [hit, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hM_pos n) 2), Real.one_rpow, mul_one]
              calc M ^ (2 : ℝ) * |iteratedDeriv (l + 1) (wseq n) x|
                  ≤ M ^ (2 : ℝ) * (Cw (l + 1) * M ^ (-2 : ℝ)) :=
                    mul_le_mul_of_nonneg_left (hCw (l + 1) n x) (Real.rpow_pos_of_pos (hM_pos n) 2).le
                _ = Cw (l + 1) * (M ^ (2 : ℝ) * M ^ (-2 : ℝ)) := by ring
                _ = Cw (l + 1) := by rw [← Real.rpow_add (hM_pos n)]; norm_num
            have hcomp_bd := abs_iteratedDeriv_comp_le (k := i) (F := Ftilde) (g := K n)
              (A := fun l => Cw (l + 1)) (B := BK) (H := 1) (d := 1) zero_lt_one zero_lt_one
              (fun l _ => hCw_nn (l + 1)) (fun q _ _ => hBK_nn q)
              (contDiff_const.mul (hw'_cm.of_le (by exact_mod_cast (by omega : i ≤ m))))
              ((hK_smooth n).of_le (by simp))
              hF_bd (fun q hq1 hqi x => by simpa using hBK_bd q hq1 (by omega) n x) y
            have hscale : iteratedDeriv i (Ftilde ∘ K n) y =
                M ^ (2 : ℝ) * iteratedDeriv i (deriv (wseq n) ∘ K n) y := by
              have hEq : Ftilde ∘ K n = fun t => M ^ (2 : ℝ) * (deriv (wseq n) ∘ K n) t := rfl
              rw [hEq, iteratedDeriv_const_mul _
                ((hw'_cm.of_le (by exact_mod_cast (by omega : i ≤ m))).comp ((hK_smooth n).of_le (by simp))).contDiffAt]
            rw [hscale, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hM_pos n) 2), Real.one_rpow, mul_one] at hcomp_bd
            have hcancel : M ^ (-2 : ℝ) * M ^ (2 : ℝ) = 1 := by
              rw [← Real.rpow_add (hM_pos n)]; norm_num
            have hfac1 : |iteratedDeriv i (deriv (wseq n) ∘ K n) y| ≤
                compConst i (fun l => Cw (l + 1)) BK * M ^ (-2 : ℝ) := by
              calc |iteratedDeriv i (deriv (wseq n) ∘ K n) y|
                  = M ^ (-2 : ℝ) * (M ^ (2 : ℝ) * |iteratedDeriv i (deriv (wseq n) ∘ K n) y|) := by
                    rw [← mul_assoc, hcancel, one_mul]
                _ ≤ M ^ (-2 : ℝ) * compConst i (fun l => Cw (l + 1)) BK :=
                    mul_le_mul_of_nonneg_left hcomp_bd (Real.rpow_pos_of_pos (hM_pos n) _).le
                _ = compConst i (fun l => Cw (l + 1)) BK * M ^ (-2 : ℝ) := mul_comm _ _
            have hfac2 : |iteratedDeriv (m + 1 - i) (K n) y| ≤ BK (m + 1 - i) :=
              hBK_bd (m + 1 - i) (by omega) (by omega) n y
            have hnn1 : 0 ≤ compConst i (fun l => Cw (l + 1)) BK * M ^ (-2 : ℝ) :=
              mul_nonneg (compConst_nonneg i _ _ (fun l _ => hCw_nn (l + 1)) (fun q _ _ => hBK_nn q))
                (Real.rpow_nonneg (hM_pos n).le _)
            calc (m.choose i : ℝ) * |iteratedDeriv i (deriv (wseq n) ∘ K n) y| *
                  |iteratedDeriv (m + 1 - i) (K n) y|
                ≤ (m.choose i : ℝ) * (compConst i (fun l => Cw (l + 1)) BK * M ^ (-2 : ℝ)) *
                    BK (m + 1 - i) := by gcongr
              _ = (m.choose i : ℝ) * compConst i (fun l => Cw (l + 1)) BK * BK (m + 1 - i) *
                    M ^ (-2 : ℝ) := by ring
        -- Discrete Gronwall gives uniform bound B on |iteratedDeriv (m + 1) (K n) y|
        have hM2_sum : Summable (fun n : ℕ => (kamM M₀ n) ^ (-2 : ℝ)) :=
          summable_kamM_rpow_neg (by linarith) (by norm_num)
        let αG : ℕ → ℝ := fun n => Cw 1 * (kamM M₀ n) ^ (-2 : ℝ)
        let βG : ℕ → ℝ := fun n => Drem * (kamM M₀ n) ^ (-2 : ℝ)
        have hαG_nn : ∀ n, 0 ≤ αG n := fun n => mul_nonneg (hCw_nn 1) (Real.rpow_nonneg (hM_pos n).le _)
        have hβG_nn : ∀ n, 0 ≤ βG n := fun n => mul_nonneg hDrem_nn (Real.rpow_nonneg (hM_pos n).le _)
        have hgron : ∀ n y, |iteratedDeriv (m + 1) (K n) y| ≤
            Real.exp (∑ k ∈ Finset.range n, αG k) * (1 + ∑ k ∈ Finset.range n, βG k) := by
          intro n y
          have h0 : |iteratedDeriv (m + 1) (K 0) y| ≤ 1 := by
            rcases Nat.eq_zero_or_pos m with rfl | hm_pos
            · simp [K, kamInvComp]
            · have hid0 : iteratedDeriv (m + 1) (id : ℝ → ℝ) y = 0 := iteratedDeriv_id_ge_two (by omega) y
              simp [K, kamInvComp, hid0]
          have hrec : ∀ k, |iteratedDeriv (m + 1) (K (k + 1)) y| ≤
              (1 + αG k) * |iteratedDeriv (m + 1) (K k) y| + βG k := fun k => by
            have hd := hstep_diff k y
            have htri : |iteratedDeriv (m + 1) (K (k + 1)) y| ≤
                |iteratedDeriv (m + 1) (K (k + 1)) y - iteratedDeriv (m + 1) (K k) y| +
                |iteratedDeriv (m + 1) (K k) y| := by
              have := abs_add_le (iteratedDeriv (m + 1) (K (k + 1)) y - iteratedDeriv (m + 1) (K k) y)
                (iteratedDeriv (m + 1) (K k) y)
              simpa [sub_add_cancel] using this
            dsimp only [αG, βG]
            linarith
          have hgr := discrete_gronwall_le (a := fun k => |iteratedDeriv (m + 1) (K k) y|)
            (abs_nonneg _) hαG_nn hβG_nn hrec n
          refine hgr.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le)
        set B : ℝ := Real.exp (∑' k : ℕ, αG k) * (1 + ∑' k : ℕ, βG k)
        have hB_nn : 0 ≤ B := mul_nonneg (Real.exp_pos _).le
          (add_nonneg zero_le_one (tsum_nonneg hβG_nn))
        have hB_bd : ∀ n y, |iteratedDeriv (m + 1) (K n) y| ≤ B := fun n y => by
          have h1 : ∑ k ∈ Finset.range n, αG k ≤ ∑' k : ℕ, αG k :=
            (hM2_sum.mul_left (Cw 1)).sum_le_tsum _ (fun k _ => hαG_nn k)
          have h2 : ∑ k ∈ Finset.range n, βG k ≤ ∑' k : ℕ, βG k :=
            (hM2_sum.mul_left Drem).sum_le_tsum _ (fun k _ => hβG_nn k)
          exact (hgron n y).trans (mul_le_mul (Real.exp_le_exp.mpr h1) (by linarith)
            (add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => hβG_nn k)) (Real.exp_pos _).le)
        refine ⟨B, Cw 1 * B + Drem, hB_nn, by positivity [hCw_nn 1], hB_bd, fun n y => ?_⟩
        calc |iteratedDeriv (m + 1) (K (n + 1)) y - iteratedDeriv (m + 1) (K n) y|
            ≤ (Cw 1 * (kamM M₀ n) ^ (-2 : ℝ)) * |iteratedDeriv (m + 1) (K n) y| +
                Drem * (kamM M₀ n) ^ (-2 : ℝ) := hstep_diff n y
          _ ≤ (Cw 1 * (kamM M₀ n) ^ (-2 : ℝ)) * B + Drem * (kamM M₀ n) ^ (-2 : ℝ) :=
              add_le_add (mul_le_mul_of_nonneg_left (hB_bd n y)
                (mul_nonneg (hCw_nn 1) (Real.rpow_nonneg (hM_pos n).le _))) le_rfl
          _ = (Cw 1 * B + Drem) * (kamM M₀ n) ^ (-2 : ℝ) := by ring
  -- Uniform convergence of iteratedDeriv j (K n) for EVERY j : ℕ
  have hK_all_unif : ∀ j : ℕ, ∃ DKj : ℝ → ℝ, Continuous DKj ∧
      TendstoUniformly (fun n => iteratedDeriv j (K n)) DKj atTop := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have hdiff0 : ∀ n y, |iteratedDeriv 0 (K (n + 1)) y - iteratedDeriv 0 (K n) y| ≤
          Cw 0 * (kamM M₀ n) ^ (-2 : ℝ) := by
        intro n y
        simp only [iteratedDeriv_zero, K, kamInvComp, Function.comp_apply]
        have h1 : hinv_seq n (kamInvComp hinv_seq n y) - kamInvComp hinv_seq n y =
            wseq n (kamInvComp hinv_seq n y) := rfl
        rw [h1]
        simpa [iteratedDeriv_zero] using hCw 0 n (kamInvComp hinv_seq n y)
      obtain ⟨K0, hK0_cont, hK0_unif, _⟩ := exists_uniform_limit_of_summable_diff
        (fun n => by simpa using (hK_smooth n).continuous)
        (fun n => mul_nonneg (hCw_nn 0) (Real.rpow_nonneg (hM_pos n).le _))
        ((summable_kamM_rpow_neg (M₀ := M₀) (p := 2) (by linarith) (by norm_num)).mul_left (Cw 0)) hdiff0
      exact ⟨K0, hK0_cont, hK0_unif⟩
    · obtain ⟨_, D, _, hD_nn, _, hdiff⟩ := hK_deriv_conv j j hj1 le_rfl
      obtain ⟨DKj, hDKj_cont, hDKj_unif, _⟩ := exists_uniform_limit_of_summable_diff
        (fun n => ((hK_smooth n).of_le (by simp)).continuous_iteratedDeriv j le_rfl)
        (fun n => mul_nonneg hD_nn (Real.rpow_nonneg (hM_pos n).le _))
        ((summable_kamM_rpow_neg (M₀ := M₀) (p := 2) (by linarith) (by norm_num)).mul_left D) hdiff
      exact ⟨DKj, hDKj_cont, hDKj_unif⟩
  choose DK hDK_cont hDK_unif using hK_all_unif
  have hDK_hasDeriv : ∀ j y, HasDerivAt (DK j) (DK (j + 1) y) y := by
    intro j
    refine (hasDerivAt_of_tendstoUniformly_deriv
      (f := fun n => iteratedDeriv j (K n)) (g := fun n => iteratedDeriv (j + 1) (K n))
      (fun n y => by
        rw [iteratedDeriv_succ]
        have hcd : ContDiff ℝ ((j + 1 : ℕ) : WithTop ℕ∞) (K n) := (hK_smooth n).of_le (by simp)
        exact (hcd.differentiable_iteratedDeriv j (by exact_mod_cast Nat.lt_succ_self j) y).hasDerivAt)
      (fun n => ((hK_smooth n).of_le (by simp)).continuous_iteratedDeriv (j + 1) le_rfl)
      (hDK_unif j) (hDK_unif (j + 1))).2
  have hKinf_smooth : ContDiff ℝ ∞ (DK 0) := contDiff_infty_of_hasDerivAt_seq hDK_cont hDK_hasDeriv 0
  have hKinf_unif : TendstoUniformly K (DK 0) atTop := by
    simpa [iteratedDeriv_zero] using hDK_unif 0
  -- Construct H_inf directly as uniform limit of H n so H_inf and DK 0 are mutual inverses!
  let ε : ℕ → ℝ := fun i => Real.pi * (kamM M₀ i) ^ (-15 : ℝ)
  have hseq_per : ∀ i u, hseq i (u + 1) = hseq i u + 1 := fun i u => by
    simp only [hseq, kamStepH, kamV_periodic]; ring
  have hseq_v0 : ∀ i u, |hseq i u - u| ≤ (1 / 2) * (kamM M₀ i) ^ (-16 : ℝ) := by
    intro i u
    simp only [hseq, kamStepH, add_sub_cancel_left]
    have h1 := abs_iteratedDeriv_kamV_direct (by linarith : 2 ≤ M₀)
      (kamM_ge_base (by linarith) i) hdioph (hgseq_smooth i).continuous
      (Real.rpow_nonneg (hM_pos i).le _) (kamStateSeq hM₀ hdioph st0 i).g_c0 0 u
    simp only [iteratedDeriv_zero, pow_zero, mul_one, zero_add] at h1
    refine h1.trans_eq ?_
    rw [mul_assoc (1 / 2 : ℝ), ← Real.rpow_natCast (kamM M₀ i) 4, ← Real.rpow_add (hM_pos i)]
    congr 2; norm_num
  have hseq_deriv : ∀ i u, 1 - ε i ≤ deriv (hseq i) u ∧ deriv (hseq i) u ≤ 1 + ε i := by
    intro i u
    have hd : deriv (hseq i) u = 1 + deriv (vseq i) u :=
      ((hasDerivAt_id u).fun_add ((hvseq_smooth i).differentiable (by simp) u).hasDerivAt).deriv
    have h1 := abs_iteratedDeriv_kamV_direct (by linarith : 2 ≤ M₀)
      (kamM_ge_base (by linarith) i) hdioph (hgseq_smooth i).continuous
      (Real.rpow_nonneg (hM_pos i).le _) (kamStateSeq hM₀ hdioph st0 i).g_c0 1 u
    simp only [iteratedDeriv_one, pow_one, show (1 : ℕ) + 4 = 5 by norm_num] at h1
    have hpow : (1 / 2 : ℝ) * (2 * Real.pi) * (kamM M₀ i) ^ 5 * (kamM M₀ i) ^ (-20 : ℝ) = ε i := by
      simp only [ε]
      rw [show (1 / 2 : ℝ) * (2 * Real.pi) * (kamM M₀ i) ^ 5 * (kamM M₀ i) ^ (-20 : ℝ) =
        Real.pi * ((kamM M₀ i) ^ 5 * (kamM M₀ i) ^ (-20 : ℝ)) by ring,
        ← Real.rpow_natCast (kamM M₀ i) 5, ← Real.rpow_add (hM_pos i)]
      congr 2; norm_num
    rw [hpow] at h1
    rw [hd]; constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
  have hε_nn : ∀ i, 0 ≤ ε i := fun i => mul_nonneg Real.pi_pos.le (Real.rpow_nonneg (hM_pos i).le _)
  have hε_sum : Summable ε := (summable_kamM_rpow_neg (by linarith) (by norm_num)).mul_left Real.pi
  have hε_tsum_le : ∑' i : ℕ, ε i ≤ 2 * Real.pi * M₀ ^ (-15 : ℝ) := by
    calc ∑' i : ℕ, ε i = Real.pi * ∑' i : ℕ, (kamM M₀ i) ^ (-15 : ℝ) := tsum_mul_left
      _ ≤ Real.pi * (2 * M₀ ^ (-15 : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_kamM_rpow_neg_le (by linarith) (by norm_num)) Real.pi_pos.le
      _ = 2 * Real.pi * M₀ ^ (-15 : ℝ) := by ring
  have hS_quarter : 2 * Real.pi * M₀ ^ (-15 : ℝ) ≤ 1 / 4 := by
    have h15 : M₀ ^ (-15 : ℝ) ≤ 1 / 100 := by
      calc M₀ ^ (-15 : ℝ) ≤ (100 : ℝ) ^ (-15 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hM₀_ge100 (by norm_num)
        _ ≤ (100 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 1 / 100 := by norm_num
    have hpi : Real.pi < 4 := Real.pi_lt_four
    calc 2 * Real.pi * M₀ ^ (-15 : ℝ) ≤ 2 * 4 * (1 / 100) := by gcongr
      _ ≤ 1 / 4 := by norm_num
  have hε_half : ∀ i, ε i ≤ 1 / 2 := fun i => by linarith [hε_sum.le_tsum i (fun j _ => hε_nn j)]
  have hH_deriv_dev : ∀ n u, |deriv (H n) u - 1| ≤ kamCLin * M₀ ^ (-15 : ℝ) := by
    intro n u
    obtain ⟨hlo, hhi⟩ := kamTail_deriv_bounds (fun i => (hseq_smooth i).of_le (by simp))
      hε_nn hε_half hseq_deriv 0 n u
    have hsum_le : ∑ j ∈ Finset.range n, ε (0 + j) ≤ 2 * Real.pi * M₀ ^ (-15 : ℝ) := by
      simp only [zero_add]
      exact (hε_sum.sum_le_tsum (Finset.range n) (fun j _ => hε_nn j)).trans hε_tsum_le
    have hdev := exp_deviation_bounds (Finset.sum_nonneg fun j _ => hε_nn (0 + j))
      (hsum_le.trans hS_quarter)
    rw [abs_le]; unfold kamCLin; constructor <;> linarith
  have hH_diff : ∀ n u, |H (n + 1) u - H n u| ≤ (kamM M₀ n) ^ (-16 : ℝ) := by
    intro n u
    have hH_succ : H (n + 1) u = H n (hseq n u) := by simp [H, kamTail]
    rw [hH_succ]
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := H n) (s := Set.univ) (C := 2)
      (fun x _ => (kamTail_contDiff hseq_smooth 0 n).differentiable (by simp) x)
      (fun x _ => by
        rw [Real.norm_eq_abs, abs_le]
        have := abs_le.mp (hH_deriv_dev n x)
        unfold kamCLin at this
        constructor <;> linarith)
      convex_univ (Set.mem_univ u) (Set.mem_univ (hseq n u))
    simp only [Real.norm_eq_abs] at hmvt
    linarith [hseq_v0 n u]
  obtain ⟨H_inf, hHinf_cont, hHinf_unif, _⟩ := exists_uniform_limit_of_summable_diff
    (fun n => (kamTail_contDiff hseq_smooth 0 n).continuous)
    (fun n => Real.rpow_nonneg (hM_pos n).le _)
    (summable_kamM_rpow_neg (by linarith) (by norm_num)) hH_diff
  -- H_inf and DK 0 are mutual global inverses
  have hinv_left : ∀ u, DK 0 (H_inf u) = u := by
    intro u
    have htend : Tendsto (fun n => K n (H n u)) atTop (nhds (DK 0 (H_inf u))) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp (hDK_cont 0).continuousAt (δ / 2) (half_pos hδ)
      obtain ⟨N1, hN1⟩ := (Metric.tendstoUniformly_iff.mp hKinf_unif (δ / 2) (half_pos hδ)).exists_forall_of_atTop
      obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp (hHinf_unif.tendsto_at u)) ρ hρ_pos
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have h1 := hN1 n (le_trans (le_max_left _ _) hn) (H n u)
      have h2 := hρ (hN2 n (le_trans (le_max_right _ _) hn))
      rw [Real.dist_eq] at h1 h2 ⊢
      rw [abs_sub_comm] at h1
      calc |K n (H n u) - DK 0 (H_inf u)|
          = |(K n (H n u) - DK 0 (H n u)) + (DK 0 (H n u) - DK 0 (H_inf u))| := by ring_nf
        _ ≤ |K n (H n u) - DK 0 (H n u)| + |DK 0 (H n u) - DK 0 (H_inf u)| := abs_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ
    have hconst : (fun n => K n (H n u)) = fun _ => u := funext fun n =>
      (kamTail_kamInvComp_id (fun i => (hstep_prop i).1) (fun i => (hstep_prop i).2.1) n).2 u
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  have hinv_right : ∀ y, H_inf (DK 0 y) = y := by
    intro y
    have htend : Tendsto (fun n => H n (K n y)) atTop (nhds (H_inf (DK 0 y))) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hHinf_cont.continuousAt (δ / 2) (half_pos hδ)
      obtain ⟨N1, hN1⟩ := (Metric.tendstoUniformly_iff.mp hHinf_unif (δ / 2) (half_pos hδ)).exists_forall_of_atTop
      obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp (hKinf_unif.tendsto_at y)) ρ hρ_pos
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have h1 := hN1 n (le_trans (le_max_left _ _) hn) (K n y)
      have h2 := hρ (hN2 n (le_trans (le_max_right _ _) hn))
      rw [Real.dist_eq] at h1 h2 ⊢
      rw [abs_sub_comm] at h1
      calc |H n (K n y) - H_inf (DK 0 y)|
          = |(H n (K n y) - H_inf (K n y)) + (H_inf (K n y) - H_inf (DK 0 y))| := by ring_nf
        _ ≤ |H n (K n y) - H_inf (K n y)| + |H_inf (K n y) - H_inf (DK 0 y)| := abs_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ
    have hconst : (fun n => H n (K n y)) = fun _ => y := funext fun n =>
      (kamTail_kamInvComp_id (fun i => (hstep_prop i).1) (fun i => (hstep_prop i).2.1) n).1 y
    rw [hconst] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  -- Derivative of DK 0 is bounded away from 0, since deriv (K n) y = (deriv (H n) (K n y))⁻¹ ∈ [1/2, 2]
  have hK_deriv_dev : ∀ n y, (1 + kamCLin * M₀ ^ (-15 : ℝ))⁻¹ ≤ deriv (K n) y ∧
      deriv (K n) y ≤ (1 - kamCLin * M₀ ^ (-15 : ℝ))⁻¹ := by
    intro n y
    have hinv_eq : ∀ u, H n (K n u) = u :=
      (kamTail_kamInvComp_id (fun i => (hstep_prop i).1) (fun i => (hstep_prop i).2.1) n).1
    have hH_pos : ∀ u, 0 < deriv (H n) u := fun u => by
      have := (abs_le.mp (hH_deriv_dev n u)).1; unfold kamCLin at this; linarith
    have hd := hasDerivAt_inv_of_deriv_ne_zero ((kamTail_contDiff hseq_smooth 0 n).of_le (by simp))
      hinv_eq (hK_smooth n).continuous (fun u => (hH_pos u).ne') y
    rw [hd.deriv]
    have hbd := abs_le.mp (hH_deriv_dev n (K n y))
    have hlo_pos : 0 < 1 - kamCLin * M₀ ^ (-15 : ℝ) := by unfold kamCLin; linarith
    constructor
    · exact inv_anti₀ (hH_pos _) (by linarith)
    · exact inv_anti₀ hlo_pos (by linarith)
  have hDK0_deriv_bd : ∀ y, (1 + kamCLin * M₀ ^ (-15 : ℝ))⁻¹ ≤ deriv (DK 0) y ∧
      deriv (DK 0) y ≤ (1 - kamCLin * M₀ ^ (-15 : ℝ))⁻¹ := by
    intro y
    have heq : deriv (DK 0) y = DK 1 y := (hDK_hasDeriv 0 y).deriv
    rw [heq]
    have htend : Tendsto (fun n => deriv (K n) y) atTop (nhds (DK 1 y)) := by
      simpa [iteratedDeriv_one] using (hDK_unif 1).tendsto_at y
    exact ⟨ge_of_tendsto htend (Eventually.of_forall fun n => (hK_deriv_dev n y).1),
      le_of_tendsto htend (Eventually.of_forall fun n => (hK_deriv_dev n y).2)⟩
  have hpos_eps : 0 ≤ kamCLin * M₀ ^ (-15 : ℝ) := by
    unfold kamCLin; exact mul_nonneg (by positivity) (Real.rpow_nonneg hM₀_pos.le _)
  have hDK0_deriv_pos : ∀ y, 0 < deriv (DK 0) y := fun y =>
    lt_of_lt_of_le (inv_pos.mpr (by linarith)) (hDK0_deriv_bd y).1
  -- Therefore H_inf is ContDiff ℝ ∞!
  have hHinf_smooth : ContDiff ℝ ∞ H_inf :=
    contDiff_infty_inv_of_deriv_ne_zero hKinf_smooth hinv_left hHinf_cont
      (fun y => (hDK0_deriv_pos y).ne')
  have hHinf_deriv_eq : ∀ u, deriv H_inf u = (deriv (DK 0) (H_inf u))⁻¹ := fun u =>
    (hasDerivAt_inv_of_deriv_ne_zero (hKinf_smooth.of_le (by simp)) hinv_left hHinf_cont
      (fun y => (hDK0_deriv_pos y).ne') u).deriv
  have hHinf_dev : ∀ u, |deriv H_inf u - 1| ≤ kamCLin * M₀ ^ (-15 : ℝ) := by
    intro u
    rw [hHinf_deriv_eq u]
    obtain ⟨hlo, hhi⟩ := hDK0_deriv_bd (H_inf u)
    have hlo_pos : 0 < 1 - kamCLin * M₀ ^ (-15 : ℝ) := by unfold kamCLin; linarith
    have hhi_pos : 0 < 1 + kamCLin * M₀ ^ (-15 : ℝ) := by linarith
    have h1 : 1 - kamCLin * M₀ ^ (-15 : ℝ) ≤ (deriv (DK 0) (H_inf u))⁻¹ := by
      simpa using inv_anti₀ (hDK0_deriv_pos (H_inf u)) hhi
    have h2 : (deriv (DK 0) (H_inf u))⁻¹ ≤ 1 + kamCLin * M₀ ^ (-15 : ℝ) := by
      simpa using inv_anti₀ (inv_pos.mpr hhi_pos) hlo
    rw [abs_le]; constructor <;> linarith
  have hHinf_deriv_pos : ∀ u, 0 < deriv H_inf u := fun u => by
    have := (abs_le.mp (hHinf_dev u)).1; unfold kamCLin at this; linarith
  have hHinf_smono : StrictMono H_inf := strictMono_of_deriv_pos hHinf_deriv_pos
  have hHinf_per : ∀ u, H_inf (u + 1) = H_inf u + 1 := by
    intro u
    have hlhs := hHinf_unif.tendsto_at (u + 1)
    have hrhs := (hHinf_unif.tendsto_at u).add (tendsto_const_nhds (x := (1 : ℝ)))
    have hEq : (fun n => H n (u + 1)) = fun n => H n u + 1 :=
      funext fun n => kamTail_periodic hseq_per 0 n u
    rw [hEq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  have hconj_n : ∀ n u, H n u + α + g (H n u) = H n (u + α + gseq n u) := by
    intro n
    induction n with
    | zero => intro u; simp [H, kamTail, gseq, kamStateSeq, st0]
    | succ n ih =>
      intro u
      have hstep_conj : hseq n u + α + gseq n (hseq n u) = hseq n (u + α + gseq (n + 1) u) := by
        have h1 := (hstep_prop n).2.2.2.2.2 u
        have h2 : u + α + gseq (n + 1) u = hinv_seq n (hseq n u + α + gseq n (hseq n u)) := by
          linarith
        rw [h2]
        exact ((hstep_prop n).2.1 _).symm
      have hH_succ : ∀ t, H (n + 1) t = H n (hseq n t) := fun t => by simp [H, kamTail]
      rw [hH_succ u, hH_succ, ih (hseq n u), hstep_conj]
  have hHinf_conj : ∀ u, H_inf u + α + g (H_inf u) = H_inf (u + α) := by
    intro u
    have hT_cont : Continuous (fun x => x + α + g x) :=
      (continuous_id.add continuous_const).add hg_smooth.continuous
    have hlhs : Tendsto (fun n => H n u + α + g (H n u)) atTop (nhds (H_inf u + α + g (H_inf u))) :=
      hT_cont.continuousAt.tendsto.comp (hHinf_unif.tendsto_at u)
    have hgn_zero : Tendsto (fun n => gseq n u) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun n => (kamStateSeq hM₀ hdioph st0 n).g_c0 u) ?_
      exact (summable_kamM_rpow_neg (by linarith) (by norm_num : (0 : ℝ) < 20)).tendsto_atTop_zero
    have hrhs : Tendsto (fun n => H n (u + α + gseq n u)) atTop (nhds (H_inf (u + α))) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      have hH_lip : ∀ x y, |H_inf x - H_inf y| ≤ 2 * |x - y| := by
        intro x y
        have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := H_inf) (s := Set.univ) (C := 2)
          (fun t _ => hHinf_smooth.differentiable (by simp) t)
          (fun t _ => by
            rw [Real.norm_eq_abs, abs_le]
            have := abs_le.mp (hHinf_dev t)
            unfold kamCLin at this
            constructor <;> linarith)
          convex_univ (Set.mem_univ y) (Set.mem_univ x)
        simpa [Real.norm_eq_abs] using h1
      obtain ⟨N1, hN1⟩ := (Metric.tendstoUniformly_iff.mp hHinf_unif (δ / 2) (half_pos hδ)).exists_forall_of_atTop
      obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hgn_zero) (δ / 4) (by positivity)
      refine ⟨max N1 N2, fun n hn => ?_⟩
      have h1 := hN1 n (le_trans (le_max_left _ _) hn) (u + α + gseq n u)
      have h2 := hN2 n (le_trans (le_max_right _ _) hn)
      rw [Real.dist_eq] at h1 h2 ⊢
      simp only [sub_zero] at h2
      have h3 := hH_lip (u + α + gseq n u) (u + α)
      simp only [add_sub_cancel_left] at h3
      rw [abs_sub_comm] at h1
      calc |H n (u + α + gseq n u) - H_inf (u + α)|
          = |(H n (u + α + gseq n u) - H_inf (u + α + gseq n u)) +
              (H_inf (u + α + gseq n u) - H_inf (u + α))| := by ring_nf
        _ ≤ |H n (u + α + gseq n u) - H_inf (u + α + gseq n u)| +
            |H_inf (u + α + gseq n u) - H_inf (u + α)| := abs_add_le _ _
        _ < δ / 2 + 2 * (δ / 4) := by linarith
        _ = δ := by ring
    have hEq : (fun n => H n u + α + g (H n u)) = fun n => H n (u + α + gseq n u) :=
      funext fun n => hconj_n n u
    rw [hEq] at hlhs
    exact tendsto_nhds_unique hlhs hrhs
  exact ⟨H_inf, DK 0, hHinf_smooth, hKinf_smooth, hHinf_smono, hinv_left, hinv_right,
    hHinf_per, hHinf_conj, hHinf_deriv_pos, hHinf_dev⟩

end AttractingTori.Proofs.CircleKAM2

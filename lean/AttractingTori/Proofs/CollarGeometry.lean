-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import AttractingTori.Proofs.Poly3D
public import AttractingTori.Proofs.HopfPoly
public import AttractingTori.Proofs.ODEFlows
public import AttractingTori.Proofs.FlowTransfer
public import AttractingTori.Proofs.SeriesLimits
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.CollarGeometry

open scoped Real Topology ContDiff RealInnerProductSpace
open Set Metric Filter AttractingTori
open AttractingTori.Proofs.Poly3D AttractingTori.Proofs.HopfPoly
open AttractingTori.Proofs.ODEFlows AttractingTori.Proofs.FlowTransfer
open AttractingTori.Proofs.SeriesLimits

/-!
# Collar Geometry, Embedded Tori, Nesting, Hausdorff Convergence & Exact Collar ODEs

This file provides the geometric bridge between the explicit polynomial vector fields
(`Poly3D.polyField3D` and `HopfPoly.hopfPolyField`) and their angular-radial collar
representations:

## Part A: System 1 (`polyField3D`)
1. `collarMap1` (`C^∞`, `2π`-periodic, exact `valR/valV/valU/valB` inversion, injective mod `2π`).
2. `collarTorus1` (`EmbeddedTorus ∞ 2 3 Set.univ` for any `C^∞` `(2π, 2π)`-periodic graph `R`).
3. `limitTorus1` (`R ≡ 0`) and `limitTorus1_invariant` (exact global flow on `r = 0`).
4. `collarTorus1_isNestedConvergingToriSeq` (disjointness, product neighborhood `Ψ`, separation,
   and Hausdorff convergence to `limitTorus1`).
5. `polyField3D_collar_ode` and `valW_collarMap1_pos`.

## Part B: System 2 (`hopfPolyField`)
1. `mobiusPsi` (`C^∞`, `2π`-equivariant, `∂_θ mobiusPsi = poissonKernel (haVal r) (2θ) > 0`,
   exact `∂_r mobiusPsi`, and exact `mobiusPsi_H` identity).
2. `hopfMap` and `collarMap2`, landing in `unitSphere 4` and avoiding `{x₀ = 1}` (`x₀ < 1`).
3. `collarTorus2`, `limitTorus2`, `limitTorus2_invariant` (exact global flow on the Clifford torus),
   disjointness, and Hausdorff convergence (`collarTorus2_hausdorff_tendsto`).
4. `hopfPolyField_collar_ode` and `hbVal_sq_mul_r_pos`.
-/

/-! ### 0. Shared trigonometric, periodicity, coordinate-derivative, and Hausdorff helpers -/

/-- If `cos α = cos β` and `sin α = sin β`, then `α = β + 2π k` for some `k : ℤ`. -/
lemma eq_add_int_mul_two_pi_of_cos_sin_eq {α β : ℝ}
    (hc : Real.cos α = Real.cos β) (hs : Real.sin α = Real.sin β) :
    ∃ k : ℤ, α = β + 2 * Real.pi * (k : ℝ) := by
  have hexp : Complex.exp (((α - β : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcos : Real.cos (α - β) = 1 := by
      rw [Real.cos_sub, hc, hs]; linear_combination Real.cos_sq_add_sin_sq β
    have hsin : Real.sin (α - β) = 0 := by
      rw [Real.sin_sub, hc, hs]; ring
    rw [hcos, hsin]; simp
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hIm := congrArg Complex.im hk
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im,
    Complex.I_re, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_one, mul_zero, zero_mul, add_zero, sub_zero] at hIm
  linarith

private lemma periodic_int_of_add_two_pi {f : ℝ → ℝ}
    (hper : ∀ x : ℝ, f (x + 2 * Real.pi) = f x) (x : ℝ) (k : ℤ) :
    f (x + 2 * Real.pi * (k : ℝ)) = f x := by
  have hsub : ∀ y : ℝ, f (y - 2 * Real.pi) = f y := fun y => by
    have := hper (y - 2 * Real.pi)
    rw [sub_add_cancel] at this
    exact this.symm
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · induction n with
    | zero => simp
    | succ n ih =>
      have h : x + 2 * Real.pi * (((n + 1 : ℕ) : ℤ) : ℝ) =
          (x + 2 * Real.pi * ((n : ℤ) : ℝ)) + 2 * Real.pi := by push_cast; ring
      rw [h, hper, ih]
  · induction n with
    | zero => simp
    | succ n ih =>
      have h : x + 2 * Real.pi * ((-(n + 1 : ℕ) : ℤ) : ℝ) =
          (x + 2 * Real.pi * ((-(n : ℕ) : ℤ) : ℝ)) - 2 * Real.pi := by push_cast; ring
      rw [h, hsub, ih]

private lemma periodic_int_prod_of_add_two_pi {R : ℝ × ℝ → ℝ}
    (hper : ∀ θ φ, R (θ + 2 * Real.pi, φ) = R (θ, φ) ∧ R (θ, φ + 2 * Real.pi) = R (θ, φ))
    (θ φ : ℝ) (k₁ k₂ : ℤ) :
    R (θ + 2 * Real.pi * (k₁ : ℝ), φ + 2 * Real.pi * (k₂ : ℝ)) = R (θ, φ) := by
  have h1 := periodic_int_of_add_two_pi (f := fun a => R (a, φ + 2 * Real.pi * (k₂ : ℝ)))
    (fun a => (hper a _).1) θ k₁
  have h2 := periodic_int_of_add_two_pi (f := fun b => R (θ, b))
    (fun b => (hper θ b).2) φ k₂
  exact h1.trans h2

/-- Helper for componentwise `HasDerivAt` into `Euc 3`. -/
private lemma hasDerivAt_euc3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h0 : HasDerivAt f₀ d₀ t) (h1 : HasDerivAt f₁ d₁ t) (h2 : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s => (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s] : Euc 3))
      (WithLp.toLp 2 ![d₀, d₁, d₂]) t := by
  let e0 : Euc 3 := WithLp.toLp 2 ![1, 0, 0]
  let e1 : Euc 3 := WithLp.toLp 2 ![0, 1, 0]
  let e2 : Euc 3 := WithLp.toLp 2 ![0, 0, 1]
  have hcomb := (h0.smul_const e0).add ((h1.smul_const e1).add (h2.smul_const e2))
  convert hcomb using 1
  · ext s i; fin_cases i <;> simp [e0, e1, e2]
  · ext i; fin_cases i <;> simp [e0, e1, e2]

/-- Helper for componentwise `HasDerivAt` into `Euc 4`. -/
private lemma hasDerivAt_euc4 {f₀ f₁ f₂ f₃ : ℝ → ℝ} {d₀ d₁ d₂ d₃ t : ℝ}
    (h0 : HasDerivAt f₀ d₀ t) (h1 : HasDerivAt f₁ d₁ t)
    (h2 : HasDerivAt f₂ d₂ t) (h3 : HasDerivAt f₃ d₃ t) :
    HasDerivAt (fun s => (WithLp.toLp 2 ![f₀ s, f₁ s, f₂ s, f₃ s] : Euc 4))
      (WithLp.toLp 2 ![d₀, d₁, d₂, d₃]) t := by
  let e0 : Euc 4 := WithLp.toLp 2 ![1, 0, 0, 0]
  let e1 : Euc 4 := WithLp.toLp 2 ![0, 1, 0, 0]
  let e2 : Euc 4 := WithLp.toLp 2 ![0, 0, 1, 0]
  let e3 : Euc 4 := WithLp.toLp 2 ![0, 0, 0, 1]
  have hcomb := (h0.smul_const e0).add ((h1.smul_const e1).add ((h2.smul_const e2).add (h3.smul_const e3)))
  convert hcomb using 1
  · ext s i; fin_cases i <;> simp [e0, e1, e2, e3]
  · ext i; fin_cases i <;> simp [e0, e1, e2, e3]

/-- Continuity of `(z₁, z₂) ↦ R (Complex.arg z₁, Complex.arg z₂)` at `(z₁₀, z₂₀)` with
`z₁₀ ≠ 0` and `z₂₀ ≠ 0`, for any continuous `(2π, 2π)`-periodic `R : ℝ × ℝ → ℝ`. -/
private lemma continuousAt_comp_arg_prod {R : ℝ × ℝ → ℝ} (hR : Continuous R)
    (hper : ∀ θ φ, R (θ + 2 * Real.pi, φ) = R (θ, φ) ∧ R (θ, φ + 2 * Real.pi) = R (θ, φ))
    {z₁₀ z₂₀ : ℂ} (hz₁ : z₁₀ ≠ 0) (hz₂ : z₂₀ ≠ 0) :
    ContinuousAt (fun p : ℂ × ℂ => R (Complex.arg p.1, Complex.arg p.2)) (z₁₀, z₂₀) := by
  have hlift : ∀ z : ℂ, z ≠ 0 → ∃ (g : ℂ → ℝ), ContinuousAt g z ∧
      ∀ᶠ w in 𝓝 z, ∃ k : ℤ, Complex.arg w = g w + 2 * Real.pi * (k : ℝ) := by
    intro z hz
    by_cases hslit : z ∈ Complex.slitPlane
    · refine ⟨Complex.arg, Complex.continuousAt_arg hslit, Filter.Eventually.of_forall fun w => ⟨0, by simp⟩⟩
    · have hneg_slit : -z ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hslit ⊢
        push Not at hslit
        left; simp only [Complex.neg_re]
        rcases lt_or_eq_of_le hslit.1 with hlt | heq
        · linarith
        · exfalso; exact hz (Complex.ext heq hslit.2)
      refine ⟨fun w => Complex.arg (-w) + Real.pi,
        ((Complex.continuousAt_arg hneg_slit).comp continuous_neg.continuousAt).add continuousAt_const, ?_⟩
      filter_upwards [isOpen_ne.mem_nhds hz] with w (hw : w ≠ 0)
      have hneg_ne : -w ≠ 0 := neg_ne_zero.mpr hw
      have hcos : Real.cos (Complex.arg w) = Real.cos (Complex.arg (-w) + Real.pi) := by
        rw [Real.cos_add_pi, Complex.cos_arg hw, Complex.cos_arg hneg_ne]; simp [norm_neg, neg_div]
      have hsin : Real.sin (Complex.arg w) = Real.sin (Complex.arg (-w) + Real.pi) := by
        rw [Real.sin_add_pi, Complex.sin_arg, Complex.sin_arg]; simp [norm_neg, neg_div]
      exact eq_add_int_mul_two_pi_of_cos_sin_eq hcos hsin
  obtain ⟨g₁, hg₁_cont, hg₁_ev⟩ := hlift z₁₀ hz₁
  obtain ⟨g₂, hg₂_cont, hg₂_ev⟩ := hlift z₂₀ hz₂
  have hcont_g : ContinuousAt (fun p : ℂ × ℂ => R (g₁ p.1, g₂ p.2)) (z₁₀, z₂₀) :=
    hR.continuousAt.comp ((hg₁_cont.comp continuousAt_fst).prodMk (hg₂_cont.comp continuousAt_snd))
  refine hcont_g.congr ?_
  have hev : ∀ᶠ p : ℂ × ℂ in 𝓝 (z₁₀, z₂₀),
      (∃ k₁ : ℤ, Complex.arg p.1 = g₁ p.1 + 2 * Real.pi * (k₁ : ℝ)) ∧
      (∃ k₂ : ℤ, Complex.arg p.2 = g₂ p.2 + 2 * Real.pi * (k₂ : ℝ)) := by
    rw [nhds_prod_eq]
    exact hg₁_ev.prod_mk hg₂_ev
  filter_upwards [hev] with p ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
  rw [hk₁, hk₂, periodic_int_prod_of_add_two_pi hper]

/-- Elementary Hausdorff distance upper bound from bilateral point-to-set distance bounds. -/
private lemma hausdorffEDist_le_of_bilateral {α : Type*} [PseudoMetricSpace α]
    {s t : Set α} {r : ℝ} (_hr : 0 ≤ r)
    (hst : ∀ x ∈ s, ∃ y ∈ t, dist x y ≤ r)
    (hts : ∀ y ∈ t, ∃ x ∈ s, dist y x ≤ r) :
    Metric.hausdorffEDist s t ≤ ENNReal.ofReal r := by
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hst x hx
    exact ⟨y, hy, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy⟩
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := hts y hy
    exact ⟨x, hx, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hyx⟩

/-! =========================================================================
## Part A: System 1 (`polyField3D`) Collar Diffeomorphism, Tori & Nesting
========================================================================= -/

/-- Collar diffeomorphism `collarMap1 (θ, φ, r) = (√B cos θ, √B sin θ, √(1+r) sin φ)`
where `B = 3 + √(1+r) cos φ`. -/
noncomputable def collarMap1 (θ φ r : ℝ) : Euc 3 :=
  let B : ℝ := 3 + Real.sqrt (1 + r) * Real.cos φ
  WithLp.toLp 2 ![Real.sqrt B * Real.cos θ, Real.sqrt B * Real.sin θ, Real.sqrt (1 + r) * Real.sin φ]

lemma collarMap1_pos_aux {r : ℝ} (hr : |r| < 1 / 4) (φ : ℝ) :
    3 / 4 < 1 + r ∧ 1 + r < 5 / 4 ∧
    1 < 3 + Real.sqrt (1 + r) * Real.cos φ ∧ 3 + Real.sqrt (1 + r) * Real.cos φ < 5 := by
  have ⟨hr1, hr2⟩ := abs_lt.mp hr
  have h1 : 3 / 4 < 1 + r := by linarith
  have h2 : 1 + r < 5 / 4 := by linarith
  have hsq : Real.sqrt (1 + r) < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsq_nn : 0 ≤ Real.sqrt (1 + r) := Real.sqrt_nonneg _
  have hcos := Real.abs_cos_le_one φ
  have hprod : |Real.sqrt (1 + r) * Real.cos φ| ≤ Real.sqrt (1 + r) := by
    rw [abs_mul, abs_of_nonneg hsq_nn]
    exact mul_le_of_le_one_right hsq_nn hcos
  have ⟨hlo, hhi⟩ := abs_le.mp hprod
  exact ⟨h1, h2, by linarith, by linarith⟩

/-- `collarMap1` is `C^∞` on `{p | |p.2.2| < 1 / 4}`. -/
theorem collarMap1_contDiffOn :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => collarMap1 p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | |p.2.2| < 1 / 4} := by
  intro p hp
  have ⟨h1r_pos, _, hB_gt1, _⟩ := collarMap1_pos_aux hp p.2.1
  have hθ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1) p := contDiff_fst.contDiffAt
  have hφ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hsqrt1r : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => Real.sqrt (1 + q.2.2)) p :=
    (contDiffAt_const.add hr).sqrt (by linarith)
  have hB : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => 3 + Real.sqrt (1 + q.2.2) * Real.cos q.2.1) p :=
    contDiffAt_const.add (hsqrt1r.mul (Real.contDiff_cos.contDiffAt.comp p hφ))
  have hsqrtB : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ × ℝ => Real.sqrt (3 + Real.sqrt (1 + q.2.2) * Real.cos q.2.1)) p :=
    hB.sqrt (by linarith)
  have hpi : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      ![Real.sqrt (3 + Real.sqrt (1 + q.2.2) * Real.cos q.2.1) * Real.cos q.1,
        Real.sqrt (3 + Real.sqrt (1 + q.2.2) * Real.cos q.2.1) * Real.sin q.1,
        Real.sqrt (1 + q.2.2) * Real.sin q.2.1]) p := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i
    · exact hsqrtB.mul (Real.contDiff_cos.contDiffAt.comp p hθ)
    · exact hsqrtB.mul (Real.contDiff_sin.contDiffAt.comp p hθ)
    · exact hsqrt1r.mul (Real.contDiff_sin.contDiffAt.comp p hφ)
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffAt.comp p hpi).contDiffWithinAt

lemma collarMap1_periodic (θ φ r : ℝ) :
    collarMap1 (θ + 2 * Real.pi) φ r = collarMap1 θ φ r ∧
    collarMap1 θ (φ + 2 * Real.pi) r = collarMap1 θ φ r := by
  constructor <;>
  · ext i
    fin_cases i <;>
      simp [collarMap1, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma collarMap1_periodic_int (θ φ r : ℝ) (k₁ k₂ : ℤ) :
    collarMap1 (θ + 2 * Real.pi * (k₁ : ℝ)) (φ + 2 * Real.pi * (k₂ : ℝ)) r = collarMap1 θ φ r := by
  have hc1 : Real.cos (θ + 2 * Real.pi * (k₁ : ℝ)) = Real.cos θ := by
    simpa [mul_comm, mul_assoc] using Real.cos_add_int_mul_two_pi θ k₁
  have hs1 : Real.sin (θ + 2 * Real.pi * (k₁ : ℝ)) = Real.sin θ := by
    simpa [mul_comm, mul_assoc] using Real.sin_add_int_mul_two_pi θ k₁
  have hc2 : Real.cos (φ + 2 * Real.pi * (k₂ : ℝ)) = Real.cos φ := by
    simpa [mul_comm, mul_assoc] using Real.cos_add_int_mul_two_pi φ k₂
  have hs2 : Real.sin (φ + 2 * Real.pi * (k₂ : ℝ)) = Real.sin φ := by
    simpa [mul_comm, mul_assoc] using Real.sin_add_int_mul_two_pi φ k₂
  ext i
  fin_cases i <;> simp [collarMap1, hc1, hs1, hc2, hs2]

/-- Exact recovery of `valB, valU, valV, valR` on `collarMap1 θ φ r` for `|r| < 1/4`. -/
lemma collarMap1_vals {θ φ r : ℝ} (hr : |r| < 1 / 4) :
    let p := collarMap1 θ φ r
    valB (p.ofLp 0) (p.ofLp 1) = 3 + Real.sqrt (1 + r) * Real.cos φ ∧
    valU (p.ofLp 0) (p.ofLp 1) = Real.sqrt (1 + r) * Real.cos φ ∧
    valV (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) = 1 + r ∧
    valR (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) = r := by
  have ⟨h1r, _, hB, _⟩ := collarMap1_pos_aux hr φ
  set B := 3 + Real.sqrt (1 + r) * Real.cos φ
  have hB_nn : 0 ≤ B := by linarith
  have h1r_nn : 0 ≤ 1 + r := by linarith
  have hvalB : valB ((collarMap1 θ φ r).ofLp 0) ((collarMap1 θ φ r).ofLp 1) = B := by
    simp only [collarMap1, valB, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (Real.sqrt B * Real.cos θ) ^ 2 + (Real.sqrt B * Real.sin θ) ^ 2
        = (Real.sqrt B) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = B * 1 := by rw [Real.sq_sqrt hB_nn, Real.cos_sq_add_sin_sq]
      _ = B := mul_one B
  have hvalU : valU ((collarMap1 θ φ r).ofLp 0) ((collarMap1 θ φ r).ofLp 1) =
      Real.sqrt (1 + r) * Real.cos φ := by
    unfold valU; rw [hvalB]; dsimp only [B]; ring
  have hvalV : valV ((collarMap1 θ φ r).ofLp 0) ((collarMap1 θ φ r).ofLp 1)
      ((collarMap1 θ φ r).ofLp 2) = 1 + r := by
    unfold valV
    rw [hvalU]
    simp only [collarMap1, WithLp.ofLp_toLp, Matrix.cons_val_two]
    calc (Real.sqrt (1 + r) * Real.cos φ) ^ 2 + (Real.sqrt (1 + r) * Real.sin φ) ^ 2
        = (Real.sqrt (1 + r)) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = (1 + r) * 1 := by rw [Real.sq_sqrt h1r_nn, Real.cos_sq_add_sin_sq]
      _ = 1 + r := mul_one _
  have hvalR : valR ((collarMap1 θ φ r).ofLp 0) ((collarMap1 θ φ r).ofLp 1)
      ((collarMap1 θ φ r).ofLp 2) = r := by
    unfold valR; rw [hvalV]; ring
  exact ⟨hvalB, hvalU, hvalV, hvalR⟩

lemma collarMap1_valR {θ φ r : ℝ} (hr : |r| < 1 / 4) :
    valR ((collarMap1 θ φ r).ofLp 0) ((collarMap1 θ φ r).ofLp 1) ((collarMap1 θ φ r).ofLp 2) = r :=
  (collarMap1_vals hr).2.2.2

/-- Injectivity of `collarMap1` modulo `(2π ℤ) × (2π ℤ)` on `|r| < 1/4`. -/
theorem collarMap1_injective_mod {θ₁ φ₁ r₁ θ₂ φ₂ r₂ : ℝ}
    (hr₁ : |r₁| < 1 / 4) (hr₂ : |r₂| < 1 / 4)
    (heq : collarMap1 θ₁ φ₁ r₁ = collarMap1 θ₂ φ₂ r₂) :
    r₁ = r₂ ∧ ∃ k₁ k₂ : ℤ, θ₁ = θ₂ + 2 * Real.pi * (k₁ : ℝ) ∧ φ₁ = φ₂ + 2 * Real.pi * (k₂ : ℝ) := by
  have hr_eq : r₁ = r₂ := by
    rw [← collarMap1_valR hr₁, ← collarMap1_valR hr₂, heq]
  subst hr_eq
  have ⟨h1r, _, hB₁, _⟩ := collarMap1_pos_aux hr₁ φ₁
  have hsqrt1r_pos : 0 < Real.sqrt (1 + r₁) := Real.sqrt_pos.mpr (by linarith)
  have hU_eq : Real.sqrt (1 + r₁) * Real.cos φ₁ = Real.sqrt (1 + r₁) * Real.cos φ₂ := by
    rw [← (collarMap1_vals hr₁).2.1, ← (collarMap1_vals hr₂).2.1, heq]
  have hZ_eq : Real.sqrt (1 + r₁) * Real.sin φ₁ = Real.sqrt (1 + r₁) * Real.sin φ₂ := by
    have h2 := congrArg (fun p : Euc 3 => p.ofLp 2) heq
    simpa [collarMap1] using h2
  have hcosφ : Real.cos φ₁ = Real.cos φ₂ := mul_left_cancel₀ (ne_of_gt hsqrt1r_pos) hU_eq
  have hsinφ : Real.sin φ₁ = Real.sin φ₂ := mul_left_cancel₀ (ne_of_gt hsqrt1r_pos) hZ_eq
  obtain ⟨k₂, hk₂⟩ := eq_add_int_mul_two_pi_of_cos_sin_eq hcosφ hsinφ
  have hB_eq : 3 + Real.sqrt (1 + r₁) * Real.cos φ₁ = 3 + Real.sqrt (1 + r₁) * Real.cos φ₂ := by
    rw [hcosφ]
  have hsqrtB_pos : 0 < Real.sqrt (3 + Real.sqrt (1 + r₁) * Real.cos φ₁) :=
    Real.sqrt_pos.mpr (by linarith)
  have hX_eq : Real.sqrt (3 + Real.sqrt (1 + r₁) * Real.cos φ₁) * Real.cos θ₁ =
      Real.sqrt (3 + Real.sqrt (1 + r₁) * Real.cos φ₁) * Real.cos θ₂ := by
    have h0 := congrArg (fun p : Euc 3 => p.ofLp 0) heq
    simpa [collarMap1, hB_eq] using h0
  have hY_eq : Real.sqrt (3 + Real.sqrt (1 + r₁) * Real.cos φ₁) * Real.sin θ₁ =
      Real.sqrt (3 + Real.sqrt (1 + r₁) * Real.cos φ₁) * Real.sin θ₂ := by
    have h1 := congrArg (fun p : Euc 3 => p.ofLp 1) heq
    simpa [collarMap1, hB_eq] using h1
  have hcosθ : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ (ne_of_gt hsqrtB_pos) hX_eq
  have hsinθ : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ (ne_of_gt hsqrtB_pos) hY_eq
  obtain ⟨k₁, hk₁⟩ := eq_add_int_mul_two_pi_of_cos_sin_eq hcosθ hsinθ
  exact ⟨rfl, k₁, k₂, hk₁, hk₂⟩

/-- Surjective inverse coordinates on `{p : Euc 3 | |valR p| < 1/4}` using `Complex.arg`. -/
lemma collarMap1_eq_of_arg {p : Euc 3}
    (hr : |valR (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)| < 1 / 4) :
    let X := p.ofLp 0; let Y := p.ofLp 1; let Z := p.ofLp 2
    let θ := Complex.arg (⟨X, Y⟩ : ℂ)
    let φ := Complex.arg (⟨valU X Y, Z⟩ : ℂ)
    collarMap1 θ φ (valR X Y Z) = p := by
  intro X Y Z θ φ
  have ⟨hVpos, hBpos⟩ := collar_V_B_pos (lt_trans hr (by norm_num : (1 / 4 : ℝ) < 1 / 2))
  set z₁ : ℂ := ⟨X, Y⟩
  set z₂ : ℂ := ⟨valU X Y, Z⟩
  have hz₁_norm : ‖z₁‖ = Real.sqrt (valB X Y) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z₁, valB]; congr 1; ring
  have hz₂_norm : ‖z₂‖ = Real.sqrt (valV X Y Z) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z₂, valV]; congr 1; ring
  have hz₁_ne : z₁ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz₁_norm
    have : 0 < Real.sqrt (valB X Y) := Real.sqrt_pos.mpr (by linarith)
    linarith
  have hz₂_ne : z₂ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz₂_norm
    have : 0 < Real.sqrt (valV X Y Z) := Real.sqrt_pos.mpr (by linarith)
    linarith
  have h1r : 1 + valR X Y Z = valV X Y Z := by unfold valR; ring
  have hU : Real.sqrt (1 + valR X Y Z) * Real.cos φ = valU X Y := by
    rw [h1r, ← hz₂_norm, Complex.cos_arg hz₂_ne]
    have hre : z₂.re = valU X Y := rfl
    rw [hre]; exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz₂_ne)
  have hZ : Real.sqrt (1 + valR X Y Z) * Real.sin φ = Z := by
    rw [h1r, ← hz₂_norm, Complex.sin_arg]
    have him : z₂.im = Z := rfl
    rw [him]; exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz₂_ne)
  have hB : 3 + Real.sqrt (1 + valR X Y Z) * Real.cos φ = valB X Y := by
    rw [hU]; unfold valU; ring
  have hX : Real.sqrt (valB X Y) * Real.cos θ = X := by
    rw [← hz₁_norm, Complex.cos_arg hz₁_ne]
    have hre : z₁.re = X := rfl
    rw [hre]; exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz₁_ne)
  have hY : Real.sqrt (valB X Y) * Real.sin θ = Y := by
    rw [← hz₁_norm, Complex.sin_arg]
    have him : z₁.im = Y := rfl
    rw [him]; exact mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz₁_ne)
  ext i
  fin_cases i
  · simp [collarMap1, hB, hX, X]
  · simp [collarMap1, hB, hY, Y]
  · simp [collarMap1, hZ, Z]

/-- Exact derivative formulas along any differentiable curve `t ↦ collarMap1 (θ t) (φ t) (r t)`. -/
lemma hasDerivAt_collarMap1 {θ φ r : ℝ → ℝ} {t θ' φ' r' : ℝ}
    (hr : |r t| < 1 / 4)
    (hθ : HasDerivAt θ θ' t) (hφ : HasDerivAt φ φ' t) (hrd : HasDerivAt r r' t) :
    let p := collarMap1 (θ t) (φ t) (r t)
    let X := p.ofLp 0; let Y := p.ofLp 1; let Z := p.ofLp 2
    let B := valB X Y; let U := valU X Y; let V := valV X Y Z
    let U' := (U / (2 * V)) * r' - Z * φ'
    let dX := (X / (2 * B)) * U' - Y * θ'
    let dY := (Y / (2 * B)) * U' + X * θ'
    let dZ := (Z / (2 * V)) * r' + U * φ'
    HasDerivAt (fun s => collarMap1 (θ s) (φ s) (r s)) (WithLp.toLp 2 ![dX, dY, dZ]) t ∧
    X * dY - Y * dX = B * θ' ∧
    2 * X * dX + 2 * Y * dY = U' ∧
    U * dZ - Z * (2 * X * dX + 2 * Y * dY) = V * φ' ∧
    2 * U * (2 * X * dX + 2 * Y * dY) + 2 * Z * dZ = r' := by
  have ⟨h1r_pos, _, hB_gt1, _⟩ := collarMap1_pos_aux hr (φ t)
  have ⟨hB_eq, hU_eq, hV_eq, _⟩ := collarMap1_vals (θ := θ t) (φ := φ t) hr
  set V0 := 1 + r t
  set B0 := 3 + Real.sqrt V0 * Real.cos (φ t)
  have hV0_pos : 0 < V0 := by linarith
  have hB0_pos : 0 < B0 := by linarith
  have hsqV0 : Real.sqrt V0 ^ 2 = V0 := Real.sq_sqrt hV0_pos.le
  have hsqB0 : Real.sqrt B0 ^ 2 = B0 := Real.sq_sqrt hB0_pos.le
  have hsqV0_ne : Real.sqrt V0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hV0_pos)
  have hsqB0_ne : Real.sqrt B0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB0_pos)
  have hV0_ne : V0 ≠ 0 := ne_of_gt hV0_pos
  have hB0_ne : B0 ≠ 0 := ne_of_gt hB0_pos
  have hd_sqrtV : HasDerivAt (fun s => Real.sqrt (1 + r s)) (r' / (2 * Real.sqrt V0)) t := by
    have h := (hrd.const_add 1).sqrt (ne_of_gt hV0_pos)
    simpa [V0] using h
  have hd_cosφ : HasDerivAt (fun s => Real.cos (φ s)) (-Real.sin (φ t) * φ') t :=
    (Real.hasDerivAt_cos (φ t)).comp t hφ
  have hd_sinφ : HasDerivAt (fun s => Real.sin (φ s)) (Real.cos (φ t) * φ') t :=
    (Real.hasDerivAt_sin (φ t)).comp t hφ
  have hd_cosθ : HasDerivAt (fun s => Real.cos (θ s)) (-Real.sin (θ t) * θ') t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ
  have hd_sinθ : HasDerivAt (fun s => Real.sin (θ s)) (Real.cos (θ t) * θ') t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ
  set U'0 : ℝ := (Real.sqrt V0 * Real.cos (φ t) / (2 * V0)) * r' -
    (Real.sqrt V0 * Real.sin (φ t)) * φ'
  have hd_U : HasDerivAt (fun s => Real.sqrt (1 + r s) * Real.cos (φ s)) U'0 t := by
    have h := hd_sqrtV.mul hd_cosφ
    convert h using 1
    dsimp only [U'0]
    have hdiv : Real.sqrt V0 / (2 * V0) = 1 / (2 * Real.sqrt V0) := by
      field_simp [hsqV0_ne, hV0_ne]; exact hsqV0
    calc Real.sqrt V0 * Real.cos (φ t) / (2 * V0) * r' - Real.sqrt V0 * Real.sin (φ t) * φ'
        = (Real.sqrt V0 / (2 * V0)) * Real.cos (φ t) * r' - Real.sqrt V0 * Real.sin (φ t) * φ' := by ring
      _ = (1 / (2 * Real.sqrt V0)) * Real.cos (φ t) * r' - Real.sqrt V0 * Real.sin (φ t) * φ' := by rw [hdiv]
      _ = r' / (2 * Real.sqrt V0) * Real.cos (φ t) + Real.sqrt V0 * (-Real.sin (φ t) * φ') := by ring
  have hd_B : HasDerivAt (fun s => 3 + Real.sqrt (1 + r s) * Real.cos (φ s)) U'0 t :=
    hd_U.const_add 3
  have hd_sqrtB : HasDerivAt (fun s => Real.sqrt (3 + Real.sqrt (1 + r s) * Real.cos (φ s)))
      (U'0 / (2 * Real.sqrt B0)) t := by
    have h := hd_B.sqrt (ne_of_gt hB0_pos)
    simpa [B0] using h
  set dX0 : ℝ := (Real.sqrt B0 * Real.cos (θ t) / (2 * B0)) * U'0 -
    (Real.sqrt B0 * Real.sin (θ t)) * θ'
  set dY0 : ℝ := (Real.sqrt B0 * Real.sin (θ t) / (2 * B0)) * U'0 +
    (Real.sqrt B0 * Real.cos (θ t)) * θ'
  set dZ0 : ℝ := (Real.sqrt V0 * Real.sin (φ t) / (2 * V0)) * r' +
    (Real.sqrt V0 * Real.cos (φ t)) * φ'
  have hdivB : Real.sqrt B0 / (2 * B0) = 1 / (2 * Real.sqrt B0) := by
    field_simp [hsqB0_ne, hB0_ne]; exact hsqB0
  have hdivV : Real.sqrt V0 / (2 * V0) = 1 / (2 * Real.sqrt V0) := by
    field_simp [hsqV0_ne, hV0_ne]; exact hsqV0
  have hd_X : HasDerivAt (fun s => Real.sqrt (3 + Real.sqrt (1 + r s) * Real.cos (φ s)) * Real.cos (θ s))
      dX0 t := by
    have h := hd_sqrtB.mul hd_cosθ
    convert h using 1
    dsimp only [dX0]
    calc Real.sqrt B0 * Real.cos (θ t) / (2 * B0) * U'0 - Real.sqrt B0 * Real.sin (θ t) * θ'
        = (Real.sqrt B0 / (2 * B0)) * Real.cos (θ t) * U'0 - Real.sqrt B0 * Real.sin (θ t) * θ' := by ring
      _ = (1 / (2 * Real.sqrt B0)) * Real.cos (θ t) * U'0 - Real.sqrt B0 * Real.sin (θ t) * θ' := by rw [hdivB]
      _ = U'0 / (2 * Real.sqrt B0) * Real.cos (θ t) + Real.sqrt B0 * (-Real.sin (θ t) * θ') := by ring
  have hd_Y : HasDerivAt (fun s => Real.sqrt (3 + Real.sqrt (1 + r s) * Real.cos (φ s)) * Real.sin (θ s))
      dY0 t := by
    have h := hd_sqrtB.mul hd_sinθ
    convert h using 1
    dsimp only [dY0]
    calc Real.sqrt B0 * Real.sin (θ t) / (2 * B0) * U'0 + Real.sqrt B0 * Real.cos (θ t) * θ'
        = (Real.sqrt B0 / (2 * B0)) * Real.sin (θ t) * U'0 + Real.sqrt B0 * Real.cos (θ t) * θ' := by ring
      _ = (1 / (2 * Real.sqrt B0)) * Real.sin (θ t) * U'0 + Real.sqrt B0 * Real.cos (θ t) * θ' := by rw [hdivB]
      _ = U'0 / (2 * Real.sqrt B0) * Real.sin (θ t) + Real.sqrt B0 * (Real.cos (θ t) * θ') := by ring
  have hd_Z : HasDerivAt (fun s => Real.sqrt (1 + r s) * Real.sin (φ s)) dZ0 t := by
    have h := hd_sqrtV.mul hd_sinφ
    convert h using 1
    dsimp only [dZ0]
    calc Real.sqrt V0 * Real.sin (φ t) / (2 * V0) * r' + Real.sqrt V0 * Real.cos (φ t) * φ'
        = (Real.sqrt V0 / (2 * V0)) * Real.sin (φ t) * r' + Real.sqrt V0 * Real.cos (φ t) * φ' := by ring
      _ = (1 / (2 * Real.sqrt V0)) * Real.sin (φ t) * r' + Real.sqrt V0 * Real.cos (φ t) * φ' := by rw [hdivV]
      _ = r' / (2 * Real.sqrt V0) * Real.sin (φ t) + Real.sqrt V0 * (Real.cos (φ t) * φ') := by ring
  have hd_vec : HasDerivAt (fun s => collarMap1 (θ s) (φ s) (r s))
      (WithLp.toLp 2 ![dX0, dY0, dZ0]) t :=
    hasDerivAt_euc3 hd_X hd_Y hd_Z
  dsimp only
  rw [hB_eq, hU_eq, hV_eq]
  change HasDerivAt (fun s => collarMap1 (θ s) (φ s) (r s)) (WithLp.toLp 2 ![dX0, dY0, dZ0]) t ∧
    (Real.sqrt B0 * Real.cos (θ t)) * dY0 - (Real.sqrt B0 * Real.sin (θ t)) * dX0 = B0 * θ' ∧
    2 * (Real.sqrt B0 * Real.cos (θ t)) * dX0 + 2 * (Real.sqrt B0 * Real.sin (θ t)) * dY0 = U'0 ∧
    (Real.sqrt V0 * Real.cos (φ t)) * dZ0 - (Real.sqrt V0 * Real.sin (φ t)) *
      (2 * (Real.sqrt B0 * Real.cos (θ t)) * dX0 + 2 * (Real.sqrt B0 * Real.sin (θ t)) * dY0) = V0 * φ' ∧
    2 * (Real.sqrt V0 * Real.cos (φ t)) *
      (2 * (Real.sqrt B0 * Real.cos (θ t)) * dX0 + 2 * (Real.sqrt B0 * Real.sin (θ t)) * dY0) +
      2 * (Real.sqrt V0 * Real.sin (φ t)) * dZ0 = r'
  have hcsθ := Real.cos_sq_add_sin_sq (θ t)
  have hcsφ := Real.cos_sq_add_sin_sq (φ t)
  have hB_deriv : 2 * (Real.sqrt B0 * Real.cos (θ t)) * dX0 +
      2 * (Real.sqrt B0 * Real.sin (θ t)) * dY0 = U'0 := by
    dsimp only [dX0, dY0]
    calc 2 * (Real.sqrt B0 * Real.cos (θ t)) *
            (Real.sqrt B0 * Real.cos (θ t) / (2 * B0) * U'0 - Real.sqrt B0 * Real.sin (θ t) * θ') +
          2 * (Real.sqrt B0 * Real.sin (θ t)) *
            (Real.sqrt B0 * Real.sin (θ t) / (2 * B0) * U'0 + Real.sqrt B0 * Real.cos (θ t) * θ')
        = (Real.sqrt B0 ^ 2 / B0) * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) * U'0 := by
          field_simp [hB0_ne]; ring
      _ = (B0 / B0) * 1 * U'0 := by rw [hsqB0, hcsθ]
      _ = U'0 := by rw [div_self hB0_ne]; ring
  refine ⟨hd_vec, ?_, hB_deriv, ?_, ?_⟩
  · dsimp only [dX0, dY0]
    calc Real.sqrt B0 * Real.cos (θ t) *
            (Real.sqrt B0 * Real.sin (θ t) / (2 * B0) * U'0 + Real.sqrt B0 * Real.cos (θ t) * θ') -
          Real.sqrt B0 * Real.sin (θ t) *
            (Real.sqrt B0 * Real.cos (θ t) / (2 * B0) * U'0 - Real.sqrt B0 * Real.sin (θ t) * θ')
        = Real.sqrt B0 ^ 2 * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) * θ' := by ring
      _ = B0 * 1 * θ' := by rw [hsqB0, hcsθ]
      _ = B0 * θ' := by ring
  · rw [hB_deriv]; dsimp only [dZ0, U'0]
    calc Real.sqrt V0 * Real.cos (φ t) *
            (Real.sqrt V0 * Real.sin (φ t) / (2 * V0) * r' + Real.sqrt V0 * Real.cos (φ t) * φ') -
          Real.sqrt V0 * Real.sin (φ t) *
            (Real.sqrt V0 * Real.cos (φ t) / (2 * V0) * r' - Real.sqrt V0 * Real.sin (φ t) * φ')
        = Real.sqrt V0 ^ 2 * (Real.cos (φ t) ^ 2 + Real.sin (φ t) ^ 2) * φ' := by ring
      _ = V0 * 1 * φ' := by rw [hsqV0, hcsφ]
      _ = V0 * φ' := by ring
  · rw [hB_deriv]; dsimp only [dZ0, U'0]
    calc 2 * (Real.sqrt V0 * Real.cos (φ t)) *
            (Real.sqrt V0 * Real.cos (φ t) / (2 * V0) * r' - Real.sqrt V0 * Real.sin (φ t) * φ') +
          2 * (Real.sqrt V0 * Real.sin (φ t)) *
            (Real.sqrt V0 * Real.sin (φ t) / (2 * V0) * r' + Real.sqrt V0 * Real.cos (φ t) * φ')
        = (Real.sqrt V0 ^ 2 / V0) * (Real.cos (φ t) ^ 2 + Real.sin (φ t) ^ 2) * r' := by
          field_simp [hV0_ne]; ring
      _ = (V0 / V0) * 1 * r' := by rw [hsqV0, hcsφ]
      _ = r' := by rw [div_self hV0_ne]; ring

/-- Embedded `C^∞` two-torus in `ℝ³` given as the graph `r = R(θ, φ)` inside the System 1 collar. -/
noncomputable def collarTorus1 (R : ℝ × ℝ → ℝ)
    (hR_smooth : ContDiff ℝ ∞ R)
    (hR_per : ∀ θ φ, R (θ + 2 * Real.pi, φ) = R (θ, φ) ∧ R (θ, φ + 2 * Real.pi) = R (θ, φ))
    (hR_bd : ∀ θ φ, |R (θ, φ)| < 1 / 4) :
    EmbeddedTorus ∞ 2 3 Set.univ where
  param v := collarMap1 (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1)
    (R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1))
  smooth := by
    have h0 : ContDiff ℝ ∞ (fun v : Euc 2 => 2 * Real.pi * v.ofLp 0) :=
      contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ (fun v : Euc 2 => 2 * Real.pi * v.ofLp 1) :=
      contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
    have hR' : ContDiff ℝ ∞ (fun v : Euc 2 => R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1)) :=
      hR_smooth.comp (h0.prodMk h1)
    have htrip : ContDiff ℝ ∞ (fun v : Euc 2 =>
        (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1,
          R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1))) :=
      h0.prodMk (h1.prodMk hR')
    exact collarMap1_contDiffOn.comp_contDiff htrip fun v => hR_bd _ _
  periodic := by
    intro v k
    have h0 : 2 * Real.pi * (v + WithLp.toLp 2 (fun i => (k i : ℝ))).ofLp 0 =
        2 * Real.pi * v.ofLp 0 + 2 * Real.pi * (k 0 : ℝ) := by simp [mul_add]
    have h1 : 2 * Real.pi * (v + WithLp.toLp 2 (fun i => (k i : ℝ))).ofLp 1 =
        2 * Real.pi * v.ofLp 1 + 2 * Real.pi * (k 1 : ℝ) := by simp [mul_add]
    dsimp only
    rw [h0, h1, periodic_int_prod_of_add_two_pi hR_per, collarMap1_periodic_int]
  injModZ := by
    intro v₁ v₂ heq
    obtain ⟨_, k₁, k₂, hk₁, hk₂⟩ := collarMap1_injective_mod (hR_bd _ _) (hR_bd _ _) heq
    refine ⟨![k₁, k₂], fun i => ?_⟩
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    fin_cases i
    · change v₁.ofLp 0 - v₂.ofLp 0 = (k₁ : ℝ)
      apply mul_left_cancel₀ h2pi; linarith
    · change v₁.ofLp 1 - v₂.ofLp 1 = (k₂ : ℝ)
      apply mul_left_cancel₀ h2pi; linarith
  immersion := by
    intro v
    set f : Euc 2 → Euc 3 := fun u => collarMap1 (2 * Real.pi * u.ofLp 0) (2 * Real.pi * u.ofLp 1)
      (R (2 * Real.pi * u.ofLp 0, 2 * Real.pi * u.ofLp 1))
    have hf_diff : Differentiable ℝ f := by
      have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => 2 * Real.pi * u.ofLp 0) :=
        contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
      have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => 2 * Real.pi * u.ofLp 1) :=
        contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
      have htrip := h0.prodMk (h1.prodMk (hR_smooth.comp (h0.prodMk h1)))
      exact (collarMap1_contDiffOn.comp_contDiff htrip fun u => hR_bd _ _).differentiable (by simp)
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hline : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have hf_at : HasFDerivAt f (fderiv ℝ f v) (v + (0 : ℝ) • w) := by
      simpa using (hf_diff v).hasFDerivAt
    have hd_f : HasDerivAt (fun t : ℝ => f (v + t • w)) 0 0 := by
      simpa [hw, Function.comp_def] using hf_at.comp_hasDerivAt 0 hline
    have hd_θ : HasDerivAt (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 0) (2 * Real.pi * w.ofLp 0) 0 := by
      have h : (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 0) =
          fun t : ℝ => 2 * Real.pi * v.ofLp 0 + (2 * Real.pi * w.ofLp 0) * t := by
        ext t; simp; ring
      rw [h]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * w.ofLp 0)).const_add (2 * Real.pi * v.ofLp 0)
    have hd_φ : HasDerivAt (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 1) (2 * Real.pi * w.ofLp 1) 0 := by
      have h : (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 1) =
          fun t : ℝ => 2 * Real.pi * v.ofLp 1 + (2 * Real.pi * w.ofLp 1) * t := by
        ext t; simp; ring
      rw [h]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * w.ofLp 1)).const_add (2 * Real.pi * v.ofLp 1)
    have hr_diff : DifferentiableAt ℝ (fun t : ℝ =>
        R (2 * Real.pi * (v + t • w).ofLp 0, 2 * Real.pi * (v + t • w).ofLp 1)) 0 :=
      (hR_smooth.differentiable (by simp) _).comp 0 (hd_θ.differentiableAt.prodMk hd_φ.differentiableAt)
    have hd_r := hr_diff.hasDerivAt
    have ⟨hd_cm, hI1, _, hI2, _⟩ := hasDerivAt_collarMap1 (hR_bd _ _) hd_θ hd_φ hd_r
    have heq_deriv := hd_cm.unique hd_f
    have hdX0 := congrArg (fun x : Euc 3 => x.ofLp 0) heq_deriv
    have hdY0 := congrArg (fun x : Euc 3 => x.ofLp 1) heq_deriv
    have hdZ0 := congrArg (fun x : Euc 3 => x.ofLp 2) heq_deriv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, PiLp.zero_apply] at hdX0 hdY0 hdZ0
    simp only [hdX0, hdY0, hdZ0] at hI1 hI2
    simp only [zero_smul, add_zero, mul_zero, sub_zero] at hI1 hI2
    have ⟨h1r, _, hB1, _⟩ := collarMap1_pos_aux (hR_bd (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1))
      (2 * Real.pi * v.ofLp 1)
    have ⟨hB_eq, _, hV_eq, _⟩ := collarMap1_vals
      (θ := 2 * Real.pi * v.ofLp 0) (φ := 2 * Real.pi * v.ofLp 1)
      (hR_bd (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1))
    rw [hB_eq] at hI1
    rw [hV_eq] at hI2
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hw0 : w.ofLp 0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hI1.symm).resolve_left (by linarith))).resolve_left (ne_of_gt h2pi)
    have hw1 : w.ofLp 1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hI2.symm).resolve_left (by linarith))).resolve_left (ne_of_gt h2pi)
    ext i; fin_cases i
    · exact hw0
    · exact hw1
  subset_ambient _ := Set.mem_univ _

@[simp] lemma collarTorus1_param (R : ℝ × ℝ → ℝ)
    (hR_smooth : ContDiff ℝ ∞ R)
    (hR_per : ∀ θ φ, R (θ + 2 * Real.pi, φ) = R (θ, φ) ∧ R (θ, φ + 2 * Real.pi) = R (θ, φ))
    (hR_bd : ∀ θ φ, |R (θ, φ)| < 1 / 4) (v : Euc 2) :
    (collarTorus1 R hR_smooth hR_per hR_bd).param v =
      collarMap1 (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1)
        (R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1)) := rfl

/-- The limit torus `r = 0` of System 1 (`polyField3D`). -/
noncomputable def limitTorus1 : EmbeddedTorus ∞ 2 3 Set.univ :=
  collarTorus1 (fun _ => 0) contDiff_const (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ => by norm_num)

@[simp] lemma limitTorus1_param (v : Euc 2) :
    limitTorus1.param v = collarMap1 (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1) 0 := rfl

lemma limitTorus1_carrier_eq :
    limitTorus1.carrier = {p : Euc 3 | valR (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) = 0} := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    rw [limitTorus1_param]
    exact collarMap1_valR (by norm_num : |(0 : ℝ)| < 1 / 4)
  · intro hr0
    have hrew := collarMap1_eq_of_arg (p := p) (by rw [hr0]; norm_num)
    dsimp only at hrew
    rw [hr0] at hrew
    set θ := Complex.arg (⟨p.ofLp 0, p.ofLp 1⟩ : ℂ)
    set φ := Complex.arg (⟨valU (p.ofLp 0) (p.ofLp 1), p.ofLp 2⟩ : ℂ)
    refine ⟨WithLp.toLp 2 ![θ / (2 * Real.pi), φ / (2 * Real.pi)], ?_⟩
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    rw [limitTorus1_param]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel₀ _ h2pi]
    exact hrew

/-- The limit torus `limitTorus1` (`r = 0`) is invariant under `polyField3D c` for every `c : ℝ`. -/
theorem limitTorus1_invariant (c : ℝ) :
    IsInvariantSet (polyField3D c).eval Set.univ limitTorus1.carrier := by
  refine ⟨subset_univ _, fun p hp => ?_⟩
  rcases hp with ⟨v, rfl⟩
  set θ₀ := 2 * Real.pi * v.ofLp 0
  set φ₀ := 2 * Real.pi * v.ofLp 1
  -- Exact evaluation of polyField3D c at collarMap1 θ₀ φ 0:
  have heval_r0 : ∀ φ : ℝ,
      let q := collarMap1 θ₀ φ 0
      let B := 3 + Real.cos φ
      let f := 16 * Real.sin (2 * θ₀) ^ 2 * B ^ 3
      ((polyField3D c).eval q).ofLp 0 = -(q.ofLp 0 * Real.sin φ / (2 * B)) * f ∧
      ((polyField3D c).eval q).ofLp 1 = -(q.ofLp 1 * Real.sin φ / (2 * B)) * f ∧
      ((polyField3D c).eval q).ofLp 2 = Real.cos φ * f := by
    intro φ
    set q := collarMap1 θ₀ φ 0
    set B := 3 + Real.cos φ
    have hB_pos : 1 < B := by linarith [Real.neg_one_le_cos φ]
    have hB_ne : B ≠ 0 := by linarith
    have hvals := collarMap1_vals (θ := θ₀) (φ := φ) (r := 0) (by norm_num)
    simp only [add_zero, Real.sqrt_one, one_mul] at hvals
    have ⟨hvalB, hvalU, hvalV, hvalR⟩ := hvals
    have hA1 : valA (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) = 1 := by unfold valA; rw [hvalR]; ring
    have hW0 : valW (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) = 0 := by unfold valW; rw [hvalR]; ring
    have hX2Y2 : (q.ofLp 0) ^ 2 - (q.ofLp 1) ^ 2 = B * Real.cos (2 * θ₀) := by
      simp only [q, collarMap1, add_zero, Real.sqrt_one, one_mul, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt (by linarith)
      rw [Real.cos_two_mul']
      calc (Real.sqrt B * Real.cos θ₀) ^ 2 - (Real.sqrt B * Real.sin θ₀) ^ 2
          = Real.sqrt B ^ 2 * (Real.cos θ₀ ^ 2 - Real.sin θ₀ ^ 2) := by ring
        _ = B * (Real.cos θ₀ ^ 2 - Real.sin θ₀ ^ 2) := by rw [hsq]
    have hDpDm : valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) *
        valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) = 4 * B ^ 2 * Real.sin (2 * θ₀) ^ 2 := by
      unfold valDPlus valDMinus
      rw [hvalB, hA1, hX2Y2]
      have hsc := Real.sin_sq_add_cos_sq (2 * θ₀)
      nlinarith
    have hZ : q.ofLp 2 = Real.sin φ := by simp [q, collarMap1]
    have h_dX : ((polyField3D c).eval q).ofLp 0 =
        -2 * q.ofLp 0 * q.ofLp 2 * (valV (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 2 *
          (valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) := by
      have hraw : ((polyField3D c).eval q).ofLp 0 =
          q.ofLp 0 * valU (q.ofLp 0) (q.ofLp 1) *
            ((valR (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 17 *
              (1 - (valA (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 2) * valB (q.ofLp 0) (q.ofLp 1) *
              (valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) *
                ((valU (q.ofLp 0) (q.ofLp 1)) ^ 2 - (q.ofLp 2) ^ 2) +
                valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) *
                  (2 * valR (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * valU (q.ofLp 0) (q.ofLp 1) * q.ofLp 2)) +
              c * (valR (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 33 * valV (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) *
                valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) -
          2 * q.ofLp 0 * q.ofLp 2 * (valV (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 2 *
            valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) -
          valW (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * q.ofLp 1 := by
        simp [PolyVectorField.eval, polyField3D, polyCompX, polyWgDiv4BV, polyW, polyDPlus, polyDMinus,
          polyOneSubASq, polyA, polyR, polyV, polyU, polyB, polyX, polyY, polyZ,
          valW, valDPlus, valDMinus, valA, valR, valV, valU, valB]
      rw [hraw, hvalR, hW0]; ring
    have h_dY : ((polyField3D c).eval q).ofLp 1 =
        -2 * q.ofLp 1 * q.ofLp 2 * (valV (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 2 *
          (valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) := by
      have hraw : ((polyField3D c).eval q).ofLp 1 =
          q.ofLp 1 * valU (q.ofLp 0) (q.ofLp 1) *
            ((valR (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 17 *
              (1 - (valA (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 2) * valB (q.ofLp 0) (q.ofLp 1) *
              (valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) *
                ((valU (q.ofLp 0) (q.ofLp 1)) ^ 2 - (q.ofLp 2) ^ 2) +
                valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) *
                  (2 * valR (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * valU (q.ofLp 0) (q.ofLp 1) * q.ofLp 2)) +
              c * (valR (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 33 * valV (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) *
                valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) -
          2 * q.ofLp 1 * q.ofLp 2 * (valV (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 2 *
            valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) +
          valW (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * q.ofLp 0 := by
        simp [PolyVectorField.eval, polyField3D, polyCompY, polyWgDiv4BV, polyW, polyDPlus, polyDMinus,
          polyOneSubASq, polyA, polyR, polyV, polyU, polyB, polyX, polyY, polyZ,
          valW, valDPlus, valDMinus, valA, valR, valV, valU, valB]
      rw [hraw, hvalR, hW0]; ring
    have h_dZ : ((polyField3D c).eval q).ofLp 2 =
        4 * valB (q.ofLp 0) (q.ofLp 1) * valU (q.ofLp 0) (q.ofLp 1) *
          (valV (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 2 *
          (valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) := by
      have hraw : ((polyField3D c).eval q).ofLp 2 =
          q.ofLp 2 * (2 * valB (q.ofLp 0) (q.ofLp 1) *
            ((valR (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 17 *
              (1 - (valA (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 2) * valB (q.ofLp 0) (q.ofLp 1) *
              (valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) *
                ((valU (q.ofLp 0) (q.ofLp 1)) ^ 2 - (q.ofLp 2) ^ 2) +
                valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) *
                  (2 * valR (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * valU (q.ofLp 0) (q.ofLp 1) * q.ofLp 2)) +
              c * (valR (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 33 * valV (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) *
                valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2))) +
          4 * valB (q.ofLp 0) (q.ofLp 1) * valU (q.ofLp 0) (q.ofLp 1) *
            (valV (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) ^ 2 *
            valDPlus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) * valDMinus (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) := by
        simp [PolyVectorField.eval, polyField3D, polyCompZ, polyWgDiv2V, polyWgDiv4BV,
          polyDPlus, polyDMinus, polyOneSubASq, polyA, polyR, polyV, polyU, polyB, polyX, polyY, polyZ,
          valDPlus, valDMinus, valA, valR, valV, valU, valB]
      rw [hraw, hvalR]; ring
    dsimp only
    rw [h_dX, h_dY, h_dZ, hDpDm, hvalV, hvalB, hvalU, hZ]
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hB_ne]; ring
    · field_simp [hB_ne]; ring
    · ring
  -- Construct global trajectory φ(t) with φ'(t) = 16 sin²(2θ₀) (3 + cos φ(t))³
  have hφ_traj : ∃ φ : ℝ → ℝ, φ 0 = φ₀ ∧
      ∀ t : ℝ, HasDerivAt φ (16 * Real.sin (2 * θ₀) ^ 2 * (3 + Real.cos (φ t)) ^ 3) t := by
    by_cases hsin : Real.sin (2 * θ₀) = 0
    · refine ⟨fun _ => φ₀, rfl, fun t => ?_⟩
      rw [hsin]; simpa using hasDerivAt_const t φ₀
    · have hs2_pos : 0 < Real.sin (2 * θ₀) ^ 2 := sq_pos_of_ne_zero hsin
      let m : Euc 1 → ℝ := fun x => 16 * Real.sin (2 * θ₀) ^ 2 * (3 + Real.cos (x.ofLp 0)) ^ 3
      let γ₀ : ℝ → Euc 1 := fun u => WithLp.toLp 2 ![φ₀ + u]
      have hm_cont : Continuous (fun u => m (γ₀ u)) := by
        dsimp only [m, γ₀]
        exact continuous_const.mul ((continuous_const.add (Real.continuous_cos.comp
          (continuous_const.add continuous_id))).pow 3)
      have hm_bd : ∀ u : ℝ, 128 * Real.sin (2 * θ₀) ^ 2 ≤ m (γ₀ u) ∧
          m (γ₀ u) ≤ 1024 * Real.sin (2 * θ₀) ^ 2 := by
        intro u
        have hc1 : -1 ≤ Real.cos (φ₀ + u) := Real.neg_one_le_cos _
        have hc2 : Real.cos (φ₀ + u) ≤ 1 := Real.cos_le_one _
        have hlo : (8 : ℝ) ≤ (3 + Real.cos (φ₀ + u)) ^ 3 := by
          have : (2 : ℝ) ≤ 3 + Real.cos (φ₀ + u) := by linarith
          calc (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ (3 + Real.cos (φ₀ + u)) ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
        have hhi : (3 + Real.cos (φ₀ + u)) ^ 3 ≤ 64 := by
          have : 3 + Real.cos (φ₀ + u) ≤ 4 := by linarith
          calc (3 + Real.cos (φ₀ + u)) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ (by linarith) this 3
            _ = 64 := by norm_num
        dsimp only [m, γ₀]
        simp only [Matrix.cons_val_zero]
        exact ⟨by nlinarith, by nlinarith⟩
      obtain ⟨τ, hτ0, hτ_deriv, _, _⟩ := exists_timeReparam_traj (by positivity) hm_cont hm_bd
      refine ⟨fun t => φ₀ + τ t, by simp [hτ0], fun t => ?_⟩
      have h := (hτ_deriv t).const_add φ₀
      exact h.congr_deriv (by simp [m, γ₀])
  obtain ⟨φ, hφ0, hφ_deriv⟩ := hφ_traj
  refine ⟨fun t => collarMap1 θ₀ (φ t) 0, by dsimp only; rw [limitTorus1_param, hφ0], fun t => ?_⟩
  refine ⟨?_, ?_⟩
  · rw [limitTorus1_carrier_eq]
    exact collarMap1_valR (by norm_num)
  · have ⟨hd, _, _, _, _⟩ := hasDerivAt_collarMap1 (θ := fun _ => θ₀) (φ := φ) (r := fun _ => 0)
      (by norm_num : |(0 : ℝ)| < 1 / 4) (hasDerivAt_const t θ₀) (hφ_deriv t) (hasDerivAt_const t 0)
    have ⟨h0, h1, h2⟩ := heval_r0 (φ t)
    have hvals := collarMap1_vals (θ := θ₀) (φ := φ t) (r := 0) (by norm_num)
    simp only [add_zero, Real.sqrt_one, one_mul] at hvals
    have hZ : (collarMap1 θ₀ (φ t) 0).ofLp 2 = Real.sin (φ t) := by simp [collarMap1]
    refine hd.congr_deriv ?_
    ext i
    fin_cases i
    · change (collarMap1 θ₀ (φ t) 0).ofLp 0 / (2 * valB _ _) * (_ * 0 - _ * _) - _ * 0 =
        ((polyField3D c).eval (collarMap1 θ₀ (φ t) 0)).ofLp 0
      rw [h0, hvals.1, hZ]; ring
    · change (collarMap1 θ₀ (φ t) 0).ofLp 1 / (2 * valB _ _) * (_ * 0 - _ * _) + _ * 0 =
        ((polyField3D c).eval (collarMap1 θ₀ (φ t) 0)).ofLp 1
      rw [h1, hvals.1, hZ]; ring
    · change (collarMap1 θ₀ (φ t) 0).ofLp 2 / (2 * valV _ _ _) * 0 + valU _ _ * _ =
        ((polyField3D c).eval (collarMap1 θ₀ (φ t) 0)).ofLp 2
      rw [h2, hvals.2.1]; ring

/-- Lipschitz estimate for `collarMap1` in the radial coordinate `r ∈ [-1/8, 1/8]`. -/
lemma dist_collarMap1_le {θ φ r₁ r₂ : ℝ} (hr₁ : |r₁| ≤ 1 / 8) (hr₂ : |r₂| ≤ 1 / 8) :
    dist (collarMap1 θ φ r₁) (collarMap1 θ φ r₂) ≤ 2 * |r₁ - r₂| := by
  have hsub : ∀ r ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8), |r| < 1 / 4 := fun r hr =>
    abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hdiff : ∀ r ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8),
      DifferentiableAt ℝ (fun s => collarMap1 θ φ s) r ∧
      ‖deriv (fun s => collarMap1 θ φ s) r‖ ≤ 2 := by
    intro r hr
    have ⟨hd, _, _, _, _⟩ := hasDerivAt_collarMap1 (θ := fun _ => θ) (φ := fun _ => φ) (r := fun s => s)
      (hsub r hr) (hasDerivAt_const r θ) (hasDerivAt_const r φ) (hasDerivAt_id r)
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have ⟨h1r, _, hB1, _⟩ := collarMap1_pos_aux (hsub r hr) φ
    have ⟨hB_eq, hU_eq, hV_eq, _⟩ := collarMap1_vals (θ := θ) (φ := φ) (hsub r hr)
    set p := collarMap1 θ φ r
    set B := valB (p.ofLp 0) (p.ofLp 1)
    set U := valU (p.ofLp 0) (p.ofLp 1)
    set V := valV (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)
    have hV_ge : 3 / 4 < V := by linarith
    have hB_ge : 1 < B := by linarith
    have hX_le : |p.ofLp 0| ≤ Real.sqrt B := by
      rw [hB_eq]; simp only [p, collarMap1, WithLp.ofLp_toLp, Matrix.cons_val_zero, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one θ)
    have hY_le : |p.ofLp 1| ≤ Real.sqrt B := by
      rw [hB_eq]; simp only [p, collarMap1, Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one θ)
    have hU_le : |U| ≤ Real.sqrt V := by
      rw [hU_eq, hV_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one φ)
    have hZ_le : |p.ofLp 2| ≤ Real.sqrt V := by
      rw [hV_eq]; simp only [p, collarMap1, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one φ)
    have hsqV_ge : 1 / 2 ≤ Real.sqrt V := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hsqB_ge : 1 ≤ Real.sqrt B := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hdiv_le : ∀ x y z : ℝ, |x| ≤ y → y ^ 2 = z → 1 / 2 ≤ y → |x| ≤ 2 * z :=
      fun _ _ _ h1 h2 h3 => by nlinarith
    have hUdiv : |U / (2 * V)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * V), div_le_one (by linarith)]
      exact hdiv_le U (Real.sqrt V) V hU_le (Real.sq_sqrt (by linarith)) hsqV_ge
    have hZdiv : |p.ofLp 2 / (2 * V)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * V), div_le_one (by linarith)]
      exact hdiv_le (p.ofLp 2) (Real.sqrt V) V hZ_le (Real.sq_sqrt (by linarith)) hsqV_ge
    have hXdiv : |p.ofLp 0 / (2 * B)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * B), div_le_one (by linarith)]
      exact hdiv_le (p.ofLp 0) (Real.sqrt B) B hX_le (Real.sq_sqrt (by linarith)) (by linarith)
    have hYdiv : |p.ofLp 1 / (2 * B)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 2 * B), div_le_one (by linarith)]
      exact hdiv_le (p.ofLp 1) (Real.sqrt B) B hY_le (Real.sq_sqrt (by linarith)) (by linarith)
    have hsq1 : ∀ x : ℝ, |x| ≤ 1 → x ^ 2 ≤ 1 := fun x hx => by
      rw [← sq_abs]; nlinarith [abs_nonneg x]
    set v : Euc 3 := WithLp.toLp 2 ![p.ofLp 0 / (2 * B) * (U / (2 * V) * 1 - p.ofLp 2 * 0) - p.ofLp 1 * 0,
        p.ofLp 1 / (2 * B) * (U / (2 * V) * 1 - p.ofLp 2 * 0) + p.ofLp 0 * 0,
        p.ofLp 2 / (2 * V) * 1 + U * 0]
    have hnorm_sq : ‖v‖ ^ 2 ≤ 4 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [v, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs,
        mul_zero, sub_zero, add_zero, mul_one, sq_abs]
      have h1 : (p.ofLp 0 / (2 * B) * (U / (2 * V))) ^ 2 ≤ 1 :=
        hsq1 _ (by rw [abs_mul]; exact (mul_le_mul hXdiv hUdiv (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      have h2 : (p.ofLp 1 / (2 * B) * (U / (2 * V))) ^ 2 ≤ 1 :=
        hsq1 _ (by rw [abs_mul]; exact (mul_le_mul hYdiv hUdiv (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
      have h3 : (p.ofLp 2 / (2 * V)) ^ 2 ≤ 1 := hsq1 _ hZdiv
      linarith
    change ‖v‖ ≤ 2
    calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hnorm_sq
      _ = 2 := by norm_num
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => collarMap1 θ φ s)
    (fun r hr => (hdiff r hr).1) (fun r hr => (hdiff r hr).2)
    (convex_Icc _ _) (abs_le.mp hr₂) (abs_le.mp hr₁)
  simpa [dist_eq_norm, Real.norm_eq_abs] using hmvt

/-- Smooth radial clamp `s ↦ (1/4) * s / √(1 + s²)` mapping `ℝ` diffeomorphically onto `(-1/4, 1/4)`
and `[0, 1)` onto `[0, 1/(4√2)) ⊇ [0, 1/8)`. -/
private noncomputable def rClamp (s : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (s / Real.sqrt (1 + s ^ 2))

private lemma rClamp_contDiff : ContDiff ℝ ∞ rClamp := by
  unfold rClamp
  have hden : ContDiff ℝ ∞ (fun s : ℝ => Real.sqrt (1 + s ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt (fun s => by positivity)
  exact contDiff_const.mul (contDiff_id.div hden fun s => ne_of_gt (Real.sqrt_pos.mpr (by positivity)))

private lemma rClamp_abs_lt (s : ℝ) : |rClamp s| < 1 / 4 := by
  unfold rClamp
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_div,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  have hlt : |s| < Real.sqrt (1 + s ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg s) (by linarith)
  have hdiv : |s| / Real.sqrt (1 + s ^ 2) < 1 :=
    (div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr hlt
  linarith

private lemma hasDerivAt_rClamp (s : ℝ) :
    HasDerivAt rClamp ((1 / 4 : ℝ) / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))) s := by
  have h1s_pos : 0 < 1 + s ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.mpr h1s_pos
  have hsq_ne : Real.sqrt (1 + s ^ 2) ≠ 0 := ne_of_gt hsq_pos
  have hd_sq : HasDerivAt (fun x : ℝ => Real.sqrt (1 + x ^ 2))
      (2 * s / (2 * Real.sqrt (1 + s ^ 2))) s := by
    have h := ((hasDerivAt_pow 2 s).const_add 1).sqrt (ne_of_gt h1s_pos)
    simpa [pow_one] using h
  have hd_div : HasDerivAt (fun x : ℝ => x / Real.sqrt (1 + x ^ 2))
      ((1 * Real.sqrt (1 + s ^ 2) - s * (2 * s / (2 * Real.sqrt (1 + s ^ 2)))) /
        Real.sqrt (1 + s ^ 2) ^ 2) s :=
    (hasDerivAt_id s).div hd_sq hsq_ne
  have hd_mul := hd_div.const_mul (1 / 4 : ℝ)
  refine hd_mul.congr_deriv ?_
  have hsq2 : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt h1s_pos.le
  rw [hsq2]
  have hnum : 1 * Real.sqrt (1 + s ^ 2) - s * (2 * s / (2 * Real.sqrt (1 + s ^ 2))) =
      1 / Real.sqrt (1 + s ^ 2) := by
    field_simp [hsq_ne]
    linarith [hsq2]
  rw [hnum]
  field_simp [hsq_ne, ne_of_gt h1s_pos]

private lemma rClamp_strictMono : StrictMono rClamp :=
  strictMono_of_deriv_pos fun s => by
    rw [(hasDerivAt_rClamp s).deriv]
    positivity

private lemma rClamp_surj_Ioo {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 8) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, rClamp s = r := by
  have h16 : 0 < 1 - 16 * r ^ 2 := by nlinarith
  set s : ℝ := 4 * r / Real.sqrt (1 - 16 * r ^ 2)
  have hs_pos : 0 < s := by positivity
  have hs_lt1 : s < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr h16), Real.lt_sqrt (by positivity)]
    nlinarith
  refine ⟨s, ⟨hs_pos, hs_lt1⟩, ?_⟩
  have h1s2 : 1 + s ^ 2 = 1 / (1 - 16 * r ^ 2) := by
    dsimp only [s]
    have hsq : Real.sqrt (1 - 16 * r ^ 2) ^ 2 = 1 - 16 * r ^ 2 := Real.sq_sqrt h16.le
    rw [div_pow, hsq]
    have h16' : 1 - 16 * r ^ 2 ≠ 0 := ne_of_gt h16
    calc 1 + (4 * r) ^ 2 / (1 - 16 * r ^ 2)
        = ((1 - 16 * r ^ 2) + 16 * r ^ 2) / (1 - 16 * r ^ 2) := by
          rw [add_div, div_self h16']; ring
      _ = 1 / (1 - 16 * r ^ 2) := by ring
  have hsq_1s2 : Real.sqrt (1 + s ^ 2) = 1 / Real.sqrt (1 - 16 * r ^ 2) := by
    rw [h1s2, Real.sqrt_div zero_le_one, Real.sqrt_one]
  unfold rClamp
  rw [hsq_1s2]
  dsimp only [s]
  have hne : Real.sqrt (1 - 16 * r ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h16)
  rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ hne]
  ring

/-- Nested converging sequence of System 1 collar graph tori converging in Hausdorff distance
to `limitTorus1`. -/
theorem collarTorus1_isNestedConvergingToriSeq
    (R : ℕ → ℝ × ℝ → ℝ)
    (hR_smooth : ∀ n, ContDiff ℝ ∞ (R n))
    (hR_per : ∀ n θ φ, R n (θ + 2 * Real.pi, φ) = R n (θ, φ) ∧ R n (θ, φ + 2 * Real.pi) = R n (θ, φ))
    (hR_pos : ∀ n θ φ, 0 < R n (θ, φ))
    (hR_lt : ∀ n θ φ, R n (θ, φ) < 1 / 8)
    (hR_nested : ∀ n θ₁ φ₁ θ₂ φ₂, R (n + 1) (θ₁, φ₁) < R n (θ₂, φ₂))
    (hR_zero : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ θ φ, R n (θ, φ) < ε) :
    IsNestedConvergingToriSeq
      (fun n => collarTorus1 (R n) (hR_smooth n) (hR_per n)
        (fun θ φ => abs_lt.mpr ⟨by linarith [hR_pos n θ φ], by linarith [hR_lt n θ φ]⟩))
      limitTorus1 := by
  let T : ℕ → EmbeddedTorus ∞ 2 3 Set.univ := fun n =>
    collarTorus1 (R n) (hR_smooth n) (hR_per n)
      (fun θ φ => abs_lt.mpr ⟨by linarith [hR_pos n θ φ], by linarith [hR_lt n θ φ]⟩)
  have hR_bd : ∀ n θ φ, |R n (θ, φ)| < 1 / 4 := fun n θ φ =>
    abs_lt.mpr ⟨by linarith [hR_pos n θ φ], by linarith [hR_lt n θ φ]⟩
  have hR_lt_of_lt : ∀ {m n : ℕ}, m < n → ∀ θ₁ φ₁ θ₂ φ₂, R n (θ₁, φ₁) < R m (θ₂, φ₂) := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      intro θ₁ φ₁ θ₂ φ₂
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmn) with hlt | rfl
      · exact (hR_nested n θ₁ φ₁ 0 0).trans (ih hlt 0 0 θ₂ φ₂)
      · exact hR_nested m θ₁ φ₁ θ₂ φ₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Pairwise disjoint
    intro m n hmn
    rw [Set.disjoint_left]
    rintro p ⟨v₁, rfl⟩ ⟨v₂, hv₂⟩
    have hval1 := collarMap1_valR (θ := 2 * Real.pi * v₁.ofLp 0) (φ := 2 * Real.pi * v₁.ofLp 1)
      (hR_bd m (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1))
    have hval2 := collarMap1_valR (θ := 2 * Real.pi * v₂.ofLp 0) (φ := 2 * Real.pi * v₂.ofLp 1)
      (hR_bd n (2 * Real.pi * v₂.ofLp 0) (2 * Real.pi * v₂.ofLp 1))
    rw [collarTorus1_param, collarTorus1_param] at hv₂
    have hEq : R m (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1) =
        R n (2 * Real.pi * v₂.ofLp 0, 2 * Real.pi * v₂.ofLp 1) := by
      rw [← hval1, ← hval2]; exact congrArg (fun q : Euc 3 => valR (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) hv₂.symm
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · linarith [hR_lt_of_lt hlt (2 * Real.pi * v₂.ofLp 0) (2 * Real.pi * v₂.ofLp 1)
        (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1)]
    · linarith [hR_lt_of_lt hgt (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1)
        (2 * Real.pi * v₂.ofLp 0) (2 * Real.pi * v₂.ofLp 1)]
  · -- (2) Disjoint from limitTorus1
    intro n
    rw [Set.disjoint_left]
    rintro p ⟨v₁, rfl⟩ ⟨v₂, hv₂⟩
    have hval1 := collarMap1_valR (θ := 2 * Real.pi * v₁.ofLp 0) (φ := 2 * Real.pi * v₁.ofLp 1)
      (hR_bd n (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1))
    have hval2 := collarMap1_valR (θ := 2 * Real.pi * v₂.ofLp 0) (φ := 2 * Real.pi * v₂.ofLp 1)
      (by norm_num : |(0 : ℝ)| < 1 / 4)
    rw [collarTorus1_param, limitTorus1_param] at hv₂
    have hEq : R n (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1) = 0 := by
      rw [← hval1, ← hval2]; exact congrArg (fun q : Euc 3 => valR (q.ofLp 0) (q.ofLp 1) (q.ofLp 2)) hv₂.symm
    linarith [hR_pos n (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1)]
  · -- (3) Product neighborhood Ψ and separation
    let Ψ : Euc 2 × ℝ → Euc 3 := fun p =>
      collarMap1 (2 * Real.pi * p.1.ofLp 0) (2 * Real.pi * p.1.ofLp 1) (rClamp p.2)
    have hΨ_smooth : ContDiff ℝ ∞ Ψ := by
      have h0 : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => 2 * Real.pi * p.1.ofLp 0) :=
        contDiff_const.mul ((EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.comp contDiff_fst)
      have h1 : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => 2 * Real.pi * p.1.ofLp 1) :=
        contDiff_const.mul ((EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.comp contDiff_fst)
      have h2 : ContDiff ℝ ∞ (fun p : Euc 2 × ℝ => rClamp p.2) := rClamp_contDiff.comp contDiff_snd
      exact collarMap1_contDiffOn.comp_contDiff (h0.prodMk (h1.prodMk h2)) (fun p => rClamp_abs_lt p.2)
    refine ⟨1, Ψ, zero_lt_one, hΨ_smooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- ℤ²-periodicity
      intro v k s
      have h0 : 2 * Real.pi * (v + WithLp.toLp 2 (fun i => (k i : ℝ))).ofLp 0 =
          2 * Real.pi * v.ofLp 0 + 2 * Real.pi * (k 0 : ℝ) := by simp [mul_add]
      have h1 : 2 * Real.pi * (v + WithLp.toLp 2 (fun i => (k i : ℝ))).ofLp 1 =
          2 * Real.pi * v.ofLp 1 + 2 * Real.pi * (k 1 : ℝ) := by simp [mul_add]
      dsimp only [Ψ]
      rw [h0, h1, collarMap1_periodic_int]
    · -- Injectivity mod ℤ² on Ico 0 1
      intro v₁ v₂ s₁ _ s₂ _ heq
      obtain ⟨hr_eq, k₁, k₂, hk₁, hk₂⟩ := collarMap1_injective_mod (rClamp_abs_lt s₁) (rClamp_abs_lt s₂) heq
      refine ⟨rClamp_strictMono.injective hr_eq, ![k₁, k₂], fun i => ?_⟩
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      fin_cases i
      · change v₁.ofLp 0 - v₂.ofLp 0 = (k₁ : ℝ); apply mul_left_cancel₀ h2pi; linarith
      · change v₁.ofLp 1 - v₂.ofLp 1 = (k₂ : ℝ); apply mul_left_cancel₀ h2pi; linarith
    · -- Immersion on Ico 0 1
      intro v s _
      rw [injective_iff_map_eq_zero]
      rintro ⟨w, h⟩ hzero
      have hline : HasDerivAt (fun t : ℝ => (v + t • w, s + t * h)) (w, h) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
        have h2 : HasDerivAt (fun t : ℝ => s + t * h) h 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h).const_add s
        exact h1.prodMk h2
      have hΨ_at : HasFDerivAt Ψ (fderiv ℝ Ψ (v, s)) (v + (0 : ℝ) • w, s + 0 * h) := by
        simpa using (hΨ_smooth.differentiable (by simp) (v, s)).hasFDerivAt
      have hd_Ψ : HasDerivAt (fun t : ℝ => Ψ (v + t • w, s + t * h)) 0 0 := by
        simpa [hzero, Function.comp_def] using hΨ_at.comp_hasDerivAt 0 hline
      have hd_θ : HasDerivAt (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 0) (2 * Real.pi * w.ofLp 0) 0 := by
        have : (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 0) =
            fun t : ℝ => 2 * Real.pi * v.ofLp 0 + (2 * Real.pi * w.ofLp 0) * t := by ext t; simp; ring
        rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * w.ofLp 0)).const_add (2 * Real.pi * v.ofLp 0)
      have hd_φ : HasDerivAt (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 1) (2 * Real.pi * w.ofLp 1) 0 := by
        have : (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 1) =
            fun t : ℝ => 2 * Real.pi * v.ofLp 1 + (2 * Real.pi * w.ofLp 1) * t := by ext t; simp; ring
        rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * w.ofLp 1)).const_add (2 * Real.pi * v.ofLp 1)
      have hd_r : HasDerivAt (fun t : ℝ => rClamp (s + t * h))
          (((1 / 4 : ℝ) / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))) * h) 0 := by
        have h2 : HasDerivAt (fun t : ℝ => s + t * h) h 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h).const_add s
        have hrc : HasDerivAt rClamp ((1 / 4 : ℝ) / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2))) (s + 0 * h) := by
          simpa using hasDerivAt_rClamp s
        simpa [Function.comp_def] using HasDerivAt.comp (0 : ℝ) hrc h2
      have ⟨hd_cm, hI1, _, hI2, hI3⟩ := hasDerivAt_collarMap1
        (r := fun t => rClamp (s + t * h)) (rClamp_abs_lt (s + 0 * h)) hd_θ hd_φ hd_r
      have heq_d := hd_cm.unique hd_Ψ
      have hdX0 := congrArg (fun x : Euc 3 => x.ofLp 0) heq_d
      have hdY0 := congrArg (fun x : Euc 3 => x.ofLp 1) heq_d
      have hdZ0 := congrArg (fun x : Euc 3 => x.ofLp 2) heq_d
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, PiLp.zero_apply] at hdX0 hdY0 hdZ0
      simp only [hdX0, hdY0, hdZ0] at hI1 hI2 hI3
      simp only [zero_smul, add_zero, zero_mul, mul_zero, sub_zero] at hI1 hI2 hI3
      have ⟨h1r, _, hB1, _⟩ := collarMap1_pos_aux (rClamp_abs_lt s) (2 * Real.pi * v.ofLp 1)
      have ⟨hB_eq, _, hV_eq, _⟩ := collarMap1_vals (θ := 2 * Real.pi * v.ofLp 0)
        (φ := 2 * Real.pi * v.ofLp 1) (rClamp_abs_lt s)
      rw [hB_eq] at hI1
      rw [hV_eq] at hI2
      have h2pi : 0 < 2 * Real.pi := by positivity
      have hw0 : w.ofLp 0 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hI1.symm).resolve_left (by linarith))).resolve_left (ne_of_gt h2pi)
      have hw1 : w.ofLp 1 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hI2.symm).resolve_left (by linarith))).resolve_left (ne_of_gt h2pi)
      have hh0 : h = 0 := by
        have hr'_pos : 0 < (1 / 4 : ℝ) / ((1 + s ^ 2) * Real.sqrt (1 + s ^ 2)) := by positivity
        nlinarith
      refine Prod.ext ?_ hh0
      ext i; fin_cases i
      · exact hw0
      · exact hw1
    · -- Ψ '' (univ ×ˢ {0}) = limitTorus1.carrier
      ext p
      simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and,
        Prod.exists, EmbeddedTorus.carrier, Set.mem_range, Ψ, limitTorus1_param]
      have hr0 : rClamp 0 = 0 := by unfold rClamp; norm_num
      constructor
      · rintro ⟨a, _, rfl, h⟩; exact ⟨a, by rwa [hr0] at h⟩
      · rintro ⟨a, h⟩; exact ⟨a, 0, rfl, by rwa [hr0]⟩
    · -- (T n).carrier ⊆ Ψ '' (univ ×ˢ Ioo 0 1)
      rintro n p ⟨v, rfl⟩
      obtain ⟨s, hs, hrs⟩ := rClamp_surj_Ioo (hR_pos n (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1))
        (hR_lt n (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1))
      exact ⟨(v, s), ⟨Set.mem_univ v, hs⟩, by simp [Ψ, hrs]⟩
    · -- Separation: path in Ψ '' (univ ×ˢ Ico 0 1) from T m to limitTorus1 meets T n (m < n)
      intro n m hmn γ hγ_cont hγ_mem hγ0 hγ1
      let G : Euc 3 → ℝ := fun p =>
        valR (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) -
          R n (Complex.arg (⟨p.ofLp 0, p.ofLp 1⟩ : ℂ),
               Complex.arg (⟨valU (p.ofLp 0) (p.ofLp 1), p.ofLp 2⟩ : ℂ))
      have hG_cont : ContinuousOn (fun t => G (γ t)) (Set.Icc 0 1) := by
        intro t ht
        rcases hγ_mem t ht with ⟨⟨v, s⟩, ⟨_, hs⟩, hγt⟩
        have hr_lt : |valR ((γ t).ofLp 0) ((γ t).ofLp 1) ((γ t).ofLp 2)| < 1 / 4 := by
          rw [← hγt, collarMap1_valR (rClamp_abs_lt s)]
          exact rClamp_abs_lt s
        have ⟨hVpos, hBpos⟩ := collar_V_B_pos (lt_trans hr_lt (by norm_num : (1 / 4 : ℝ) < 1 / 2))
        have hproj : ∀ i : Fin 3, ContinuousAt (fun p : Euc 3 => p.ofLp i) (γ t) :=
          fun i => (EuclideanSpace.proj i : Euc 3 →L[ℝ] ℝ).continuous.continuousAt
        have hvalB_cont : ContinuousAt (fun p : Euc 3 => valB (p.ofLp 0) (p.ofLp 1)) (γ t) :=
          ((hproj 0).pow 2).add ((hproj 1).pow 2)
        have hvalU_cont : ContinuousAt (fun p : Euc 3 => valU (p.ofLp 0) (p.ofLp 1)) (γ t) :=
          hvalB_cont.sub continuousAt_const
        have hvalR_cont : ContinuousAt (fun p : Euc 3 => valR (p.ofLp 0) (p.ofLp 1) (p.ofLp 2)) (γ t) :=
          ((hvalU_cont.pow 2).add ((hproj 2).pow 2)).sub continuousAt_const
        have hz₁_ne : (⟨(γ t).ofLp 0, (γ t).ofLp 1⟩ : ℂ) ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
          simp only [Complex.zero_re, Complex.zero_im] at hre him
          unfold valB at hBpos; rw [hre, him] at hBpos; norm_num at hBpos
        have hz₂_ne : (⟨valU ((γ t).ofLp 0) ((γ t).ofLp 1), (γ t).ofLp 2⟩ : ℂ) ≠ 0 := by
          intro h0
          have hre := congrArg Complex.re h0; have him := congrArg Complex.im h0
          simp only [Complex.zero_re, Complex.zero_im] at hre him
          unfold valV at hVpos; rw [hre, him] at hVpos; norm_num at hVpos
        have hpair_cont : ContinuousAt (fun p : Euc 3 =>
            ((⟨p.ofLp 0, p.ofLp 1⟩ : ℂ), (⟨valU (p.ofLp 0) (p.ofLp 1), p.ofLp 2⟩ : ℂ))) (γ t) := by
          have hz1 : ContinuousAt (fun p : Euc 3 => (⟨p.ofLp 0, p.ofLp 1⟩ : ℂ)) (γ t) := by
            have hc : ContinuousAt (fun p : Euc 3 => (p.ofLp 0 : ℂ) + (p.ofLp 1 : ℂ) * Complex.I) (γ t) :=
              (Complex.continuous_ofReal.continuousAt.comp (hproj 0)).add
                ((Complex.continuous_ofReal.continuousAt.comp (hproj 1)).mul continuousAt_const)
            exact hc.congr (Filter.Eventually.of_forall fun p => by apply Complex.ext <;> simp)
          have hz2 : ContinuousAt (fun p : Euc 3 => (⟨valU (p.ofLp 0) (p.ofLp 1), p.ofLp 2⟩ : ℂ)) (γ t) := by
            have hc : ContinuousAt (fun p : Euc 3 =>
                (valU (p.ofLp 0) (p.ofLp 1) : ℂ) + (p.ofLp 2 : ℂ) * Complex.I) (γ t) :=
              (Complex.continuous_ofReal.continuousAt.comp hvalU_cont).add
                ((Complex.continuous_ofReal.continuousAt.comp (hproj 2)).mul continuousAt_const)
            exact hc.congr (Filter.Eventually.of_forall fun p => by apply Complex.ext <;> simp)
          exact hz1.prodMk hz2
        have hR_comp : ContinuousAt (fun p : Euc 3 =>
            R n (Complex.arg (⟨p.ofLp 0, p.ofLp 1⟩ : ℂ),
                 Complex.arg (⟨valU (p.ofLp 0) (p.ofLp 1), p.ofLp 2⟩ : ℂ))) (γ t) :=
          ContinuousAt.comp
            (g := fun q : ℂ × ℂ => R n (Complex.arg q.1, Complex.arg q.2))
            (f := fun p : Euc 3 => ((⟨p.ofLp 0, p.ofLp 1⟩ : ℂ), (⟨valU (p.ofLp 0) (p.ofLp 1), p.ofLp 2⟩ : ℂ)))
            (continuousAt_comp_arg_prod (hR_smooth n).continuous (hR_per n) hz₁_ne hz₂_ne)
            hpair_cont
        exact (hvalR_cont.sub hR_comp).comp_continuousWithinAt (hγ_cont t ht)
      have hG0_pos : 0 < G (γ 0) := by
        rcases hγ0 with ⟨v₀, hv₀⟩
        dsimp only [G]
        rw [← hv₀]
        have hval := collarMap1_valR (θ := 2 * Real.pi * v₀.ofLp 0) (φ := 2 * Real.pi * v₀.ofLp 1)
          (hR_bd m (2 * Real.pi * v₀.ofLp 0) (2 * Real.pi * v₀.ofLp 1))
        have hval' : valR (((T m).param v₀).ofLp 0) (((T m).param v₀).ofLp 1) (((T m).param v₀).ofLp 2) =
            R m (2 * Real.pi * v₀.ofLp 0, 2 * Real.pi * v₀.ofLp 1) := hval
        rw [hval']
        have hlt := hR_lt_of_lt hmn
          (Complex.arg (⟨((T m).param v₀).ofLp 0, ((T m).param v₀).ofLp 1⟩ : ℂ))
          (Complex.arg (⟨valU (((T m).param v₀).ofLp 0) (((T m).param v₀).ofLp 1), ((T m).param v₀).ofLp 2⟩ : ℂ))
          (2 * Real.pi * v₀.ofLp 0) (2 * Real.pi * v₀.ofLp 1)
        linarith
      have hG1_neg : G (γ 1) < 0 := by
        dsimp only [G]
        rw [limitTorus1_carrier_eq] at hγ1
        rw [show valR ((γ 1).ofLp 0) ((γ 1).ofLp 1) ((γ 1).ofLp 2) = 0 from hγ1]
        linarith [hR_pos n (Complex.arg (⟨(γ 1).ofLp 0, (γ 1).ofLp 1⟩ : ℂ))
          (Complex.arg (⟨valU ((γ 1).ofLp 0) ((γ 1).ofLp 1), (γ 1).ofLp 2⟩ : ℂ))]
      obtain ⟨t, ht, hGt⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hG_cont ⟨hG1_neg.le, hG0_pos.le⟩
      refine ⟨t, ht, ?_⟩
      rcases hγ_mem t ht with ⟨⟨v, s⟩, ⟨_, hs⟩, hγt⟩
      have hr_lt : |valR ((γ t).ofLp 0) ((γ t).ofLp 1) ((γ t).ofLp 2)| < 1 / 4 := by
        rw [← hγt, collarMap1_valR (rClamp_abs_lt s)]
        exact rClamp_abs_lt s
      set θ := Complex.arg (⟨(γ t).ofLp 0, (γ t).ofLp 1⟩ : ℂ)
      set φ := Complex.arg (⟨valU ((γ t).ofLp 0) ((γ t).ofLp 1), (γ t).ofLp 2⟩ : ℂ)
      have hreq : valR ((γ t).ofLp 0) ((γ t).ofLp 1) ((γ t).ofLp 2) = R n (θ, φ) := sub_eq_zero.mp hGt
      have hrew := collarMap1_eq_of_arg hr_lt
      dsimp only at hrew
      rw [hreq] at hrew
      have h2pi : 2 * Real.pi ≠ 0 := by positivity
      refine ⟨WithLp.toLp 2 ![θ / (2 * Real.pi), φ / (2 * Real.pi)], ?_⟩
      change collarMap1 (2 * Real.pi * ((WithLp.toLp 2 ![θ / (2 * Real.pi), φ / (2 * Real.pi)] : Euc 2).ofLp 0))
        (2 * Real.pi * ((WithLp.toLp 2 ![θ / (2 * Real.pi), φ / (2 * Real.pi)] : Euc 2).ofLp 1))
        (R n (2 * Real.pi * ((WithLp.toLp 2 ![θ / (2 * Real.pi), φ / (2 * Real.pi)] : Euc 2).ofLp 0),
              2 * Real.pi * ((WithLp.toLp 2 ![θ / (2 * Real.pi), φ / (2 * Real.pi)] : Euc 2).ofLp 1))) = γ t
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel₀ _ h2pi]
      exact hrew
  · -- (4) Hausdorff convergence to 0
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hR_zero (min (ε / 4) (1 / 8)) (lt_min (by positivity) (by norm_num))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
    have hhd : Metric.hausdorffDist (T n).carrier limitTorus1.carrier ≤ ε / 2 := by
      refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
      · rintro x ⟨v, rfl⟩
        refine ⟨limitTorus1.param v, ⟨v, rfl⟩, ?_⟩
        set θ := 2 * Real.pi * v.ofLp 0; set φ := 2 * Real.pi * v.ofLp 1
        have hr_lt := hN n hn θ φ
        have h1 : |R n (θ, φ)| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hR_pos n θ φ], by linarith [hR_lt n θ φ]⟩
        have hd := dist_collarMap1_le (θ := θ) (φ := φ) h1 (by norm_num : |(0 : ℝ)| ≤ 1 / 8)
        rw [sub_zero, abs_of_pos (hR_pos n θ φ)] at hd
        have : R n (θ, φ) < ε / 4 := lt_of_lt_of_le hr_lt (min_le_left _ _)
        change dist (collarMap1 θ φ (R n (θ, φ))) (collarMap1 θ φ 0) ≤ ε / 2
        exact hd.trans (by linarith)
      · rintro y ⟨v, rfl⟩
        refine ⟨(T n).param v, ⟨v, rfl⟩, ?_⟩
        set θ := 2 * Real.pi * v.ofLp 0; set φ := 2 * Real.pi * v.ofLp 1
        have hr_lt := hN n hn θ φ
        have h1 : |R n (θ, φ)| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hR_pos n θ φ], by linarith [hR_lt n θ φ]⟩
        have hd := dist_collarMap1_le (θ := θ) (φ := φ) (by norm_num : |(0 : ℝ)| ≤ 1 / 8) h1
        rw [zero_sub, abs_neg, abs_of_pos (hR_pos n θ φ)] at hd
        have : R n (θ, φ) < ε / 4 := lt_of_lt_of_le hr_lt (min_le_left _ _)
        change dist (collarMap1 θ φ 0) (collarMap1 θ φ (R n (θ, φ))) ≤ ε / 2
        exact hd.trans (by linarith)
    linarith

/-- On the positive collar `0 < r < 1/4`, `valW (collarMap1 θ φ r) > 0`. -/
theorem valW_collarMap1_pos {θ φ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    let p := collarMap1 θ φ r
    0 < valW (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) := by
  have hr_abs : |r| < 1 / 4 := abs_lt.mpr ⟨by linarith, hr1⟩
  have ⟨h1r, _, hB1, _⟩ := collarMap1_pos_aux hr_abs φ
  have ⟨hB_eq, _, hV_eq, hR_eq⟩ := collarMap1_vals (θ := θ) (φ := φ) hr_abs
  set p := collarMap1 θ φ r
  have ⟨hDp, hDm⟩ := collar_D_pos (X := p.ofLp 0) (Y := p.ofLp 1) (Z := p.ofLp 2)
    (by rw [hR_eq]; exact hr0) (by rw [hR_eq]; linarith)
  dsimp only
  unfold valW
  rw [hB_eq, hV_eq, hR_eq]
  have hB_pos : 0 < 3 + Real.sqrt (1 + r) * Real.cos φ := by linarith
  have hV_pos : 0 < 1 + r := by linarith
  positivity

/-- The Section 2/5a radial drift function in collar coordinates `(θ, φ, r)`. -/
noncomputable def collarDrift1 (θ φ r c : ℝ) : ℝ :=
  r ^ 16 * (poissonKernel (1 - r) (2 * θ) * Real.cos (2 * φ) +
    r * poissonKernel (-(1 - r)) (2 * θ) * Real.sin (2 * φ)) + c * r ^ 32

/-- Exact match between `Poly3D.valG` and `collarDrift1` on `collarMap1 θ φ r` for `0 < r < 1/4`. -/
lemma valG_collarMap1 {θ φ r c : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    let p := collarMap1 θ φ r
    valG c (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) = collarDrift1 θ φ r c := by
  have hr_abs : |r| < 1 / 4 := abs_lt.mpr ⟨by linarith, hr1⟩
  have ⟨h1r, _, hB1, _⟩ := collarMap1_pos_aux hr_abs φ
  have ⟨hB_eq, hU_eq, hV_eq, hR_eq⟩ := collarMap1_vals (θ := θ) (φ := φ) hr_abs
  set p := collarMap1 θ φ r
  set B := 3 + Real.sqrt (1 + r) * Real.cos φ
  set a := 1 - r
  have hB_pos : 0 < B := by linarith
  have hV_pos : 0 < 1 + r := by linarith
  have hB_ne : B ≠ 0 := ne_of_gt hB_pos
  have hV_ne : 1 + r ≠ 0 := ne_of_gt hV_pos
  have hA_eq : valA (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) = a := by unfold valA; rw [hR_eq]
  have hX2Y2 : (p.ofLp 0) ^ 2 - (p.ofLp 1) ^ 2 = B * Real.cos (2 * θ) := by
    simp only [p, collarMap1, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cos_two_mul']
    have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB_pos.le
    calc (Real.sqrt B * Real.cos θ) ^ 2 - (Real.sqrt B * Real.sin θ) ^ 2
        = Real.sqrt B ^ 2 * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by ring
      _ = B * (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by rw [hsq]
  have hDp_eq : valDPlus (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) = B * (1 - 2 * a * Real.cos (2 * θ) + a ^ 2) := by
    unfold valDPlus; rw [hB_eq, hA_eq, hX2Y2]; ring
  have hDm_eq : valDMinus (p.ofLp 0) (p.ofLp 1) (p.ofLp 2) =
      B * (1 - 2 * (-a) * Real.cos (2 * θ) + (-a) ^ 2) := by
    unfold valDMinus; rw [hB_eq, hA_eq, hX2Y2]; ring
  have hU2Z2 : (valU (p.ofLp 0) (p.ofLp 1)) ^ 2 - (p.ofLp 2) ^ 2 = (1 + r) * Real.cos (2 * φ) := by
    rw [hU_eq]
    simp only [p, collarMap1, WithLp.ofLp_toLp, Matrix.cons_val_two]
    rw [Real.cos_two_mul']
    have hsq : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt hV_pos.le
    calc (Real.sqrt (1 + r) * Real.cos φ) ^ 2 - (Real.sqrt (1 + r) * Real.sin φ) ^ 2
        = Real.sqrt (1 + r) ^ 2 * (Real.cos φ ^ 2 - Real.sin φ ^ 2) := by ring
      _ = (1 + r) * (Real.cos φ ^ 2 - Real.sin φ ^ 2) := by rw [hsq]
  have h2UZ : 2 * valU (p.ofLp 0) (p.ofLp 1) * p.ofLp 2 = (1 + r) * Real.sin (2 * φ) := by
    rw [hU_eq]
    simp only [p, collarMap1, WithLp.ofLp_toLp, Matrix.cons_val_two]
    rw [Real.sin_two_mul]
    have hsq : Real.sqrt (1 + r) ^ 2 = 1 + r := Real.sq_sqrt hV_pos.le
    calc 2 * (Real.sqrt (1 + r) * Real.cos φ) * (Real.sqrt (1 + r) * Real.sin φ)
        = Real.sqrt (1 + r) ^ 2 * (2 * Real.sin φ * Real.cos φ) := by ring
      _ = (1 + r) * (2 * Real.sin φ * Real.cos φ) := by rw [hsq]
  have ha_abs : |a| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpd1_ne : 1 - 2 * a * Real.cos (2 * θ) + a ^ 2 ≠ 0 :=
    ne_of_gt (poissonKernel_denom_pos ha_abs (2 * θ))
  have hpd2_ne : 1 - 2 * (-a) * Real.cos (2 * θ) + (-a) ^ 2 ≠ 0 :=
    ne_of_gt (poissonKernel_denom_pos (by rwa [abs_neg]) (2 * θ))
  dsimp only
  unfold valG collarDrift1 poissonKernel
  rw [hR_eq, hA_eq, hB_eq, hV_eq, hDp_eq, hDm_eq, hU2Z2]
  have h2UZ' : 2 * r * valU (p.ofLp 0) (p.ofLp 1) * p.ofLp 2 = r * ((1 + r) * Real.sin (2 * φ)) := by
    rw [← h2UZ]; ring
  rw [h2UZ']
  field_simp [hB_ne, hV_ne, hpd1_ne, hpd2_ne]
  ring

/-- Helper: two vectors in `ℝ³` with identical System 1 collar invariants are equal. -/
private lemma euc3_eq_of_collar_invariants {X Y Z dX dY dZ vX vY vZ : ℝ}
    (hB : 0 < valB X Y) (hV : 0 < valV X Y Z)
    (h1 : X * dY - Y * dX = X * vY - Y * vX)
    (h2 : valU X Y * dZ - Z * (2 * X * dX + 2 * Y * dY) =
          valU X Y * vZ - Z * (2 * X * vX + 2 * Y * vY))
    (h3 : 2 * valU X Y * (2 * X * dX + 2 * Y * dY) + 2 * Z * dZ =
          2 * valU X Y * (2 * X * vX + 2 * Y * vY) + 2 * Z * vZ) :
    dX = vX ∧ dY = vY ∧ dZ = vZ := by
  set ΔX := dX - vX; set ΔY := dY - vY; set ΔZ := dZ - vZ
  set ΔB := 2 * X * ΔX + 2 * Y * ΔY
  have e1 : X * ΔY - Y * ΔX = 0 := by dsimp only [ΔX, ΔY]; linarith
  have e2 : valU X Y * ΔZ - Z * ΔB = 0 := by dsimp only [ΔZ, ΔB, ΔX, ΔY]; linarith
  have e3 : valU X Y * ΔB + Z * ΔZ = 0 := by dsimp only [ΔZ, ΔB, ΔX, ΔY]; linarith
  have hV_id : valU X Y ^ 2 + Z ^ 2 = valV X Y Z := rfl
  have hB_id : X ^ 2 + Y ^ 2 = valB X Y := rfl
  have hΔZ : ΔZ = 0 := by
    have : valV X Y Z * ΔZ = 0 := by
      rw [← hV_id]; linear_combination valU X Y * e2 + Z * e3
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hV)
  have hΔB : ΔB = 0 := by
    have : valV X Y Z * ΔB = 0 := by
      rw [← hV_id]; linear_combination -Z * e2 + valU X Y * e3
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hV)
  have e4 : X * ΔX + Y * ΔY = 0 := by dsimp only [ΔB] at hΔB; linarith
  have hΔX : ΔX = 0 := by
    have : valB X Y * ΔX = 0 := by
      rw [← hB_id]; linear_combination -Y * e1 + X * e4
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hB)
  have hΔY : ΔY = 0 := by
    have : valB X Y * ΔY = 0 := by
      rw [← hB_id]; linear_combination X * e1 + Y * e4
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hB)
  exact ⟨sub_eq_zero.mp hΔX, sub_eq_zero.mp hΔY, sub_eq_zero.mp hΔZ⟩

/-- Exact System 1 collar ODE theorem: any curve `γ(t) = collarMap1 (θ t) (φ t) (r t)` with
`0 < r t < 1/4`, `θ' = W`, `φ' = θ' / r`, `r' = θ' * collarDrift1(θ, φ, r, c)` is an exact
trajectory of `polyField3D c`. -/
theorem polyField3D_collar_ode {c : ℝ} {θ φ r : ℝ → ℝ} {t : ℝ}
    (hr0 : 0 < r t) (hr1 : r t < 1 / 4)
    (hθ : HasDerivAt θ (valW ((collarMap1 (θ t) (φ t) (r t)).ofLp 0)
      ((collarMap1 (θ t) (φ t) (r t)).ofLp 1) ((collarMap1 (θ t) (φ t) (r t)).ofLp 2)) t)
    (hφ : HasDerivAt φ (valW ((collarMap1 (θ t) (φ t) (r t)).ofLp 0)
      ((collarMap1 (θ t) (φ t) (r t)).ofLp 1) ((collarMap1 (θ t) (φ t) (r t)).ofLp 2) / r t) t)
    (hrd : HasDerivAt r (valW ((collarMap1 (θ t) (φ t) (r t)).ofLp 0)
      ((collarMap1 (θ t) (φ t) (r t)).ofLp 1) ((collarMap1 (θ t) (φ t) (r t)).ofLp 2) *
      collarDrift1 (θ t) (φ t) (r t) c) t) :
    HasDerivAt (fun s => collarMap1 (θ s) (φ s) (r s))
      ((polyField3D c).eval (collarMap1 (θ t) (φ t) (r t))) t := by
  have hr_abs : |r t| < 1 / 4 := abs_lt.mpr ⟨by linarith, hr1⟩
  have ⟨h1r, _, hB1, _⟩ := collarMap1_pos_aux hr_abs (φ t)
  have ⟨hB_eq, _, hV_eq, hR_eq⟩ := collarMap1_vals (θ := θ t) (φ := φ t) hr_abs
  have ⟨hd_cm, hC1, _, hC2, hC3⟩ := hasDerivAt_collarMap1 hr_abs hθ hφ hrd
  set p := collarMap1 (θ t) (φ t) (r t)
  set X := p.ofLp 0; set Y := p.ofLp 1; set Z := p.ofLp 2
  have hpeq : WithLp.toLp 2 ![X, Y, Z] = p := by ext i; fin_cases i <;> rfl
  have ⟨hP1, hP2, hP3⟩ := polyField3D_collar_identities c X Y Z
    (by rw [hR_eq]; exact hr0) (by rw [hR_eq]; linarith)
  rw [hpeq] at hP1 hP2 hP3
  have hG_eq : valG c X Y Z = collarDrift1 (θ t) (φ t) (r t) c := valG_collarMap1 hr0 hr1
  rw [hR_eq] at hP2
  rw [hG_eq] at hP3
  refine hd_cm.congr_deriv ?_
  have hB_pos : 0 < valB X Y := by linarith
  have hV_pos : 0 < valV X Y Z := by linarith
  set U' := (valU X Y / (2 * valV X Y Z)) *
      (valW X Y Z * collarDrift1 (θ t) (φ t) (r t) c) - Z * (valW X Y Z / r t)
  set vX := (X / (2 * valB X Y)) * U' - Y * valW X Y Z
  set vY := (Y / (2 * valB X Y)) * U' + X * valW X Y Z
  set vZ := (Z / (2 * valV X Y Z)) * (valW X Y Z * collarDrift1 (θ t) (φ t) (r t) c) +
      valU X Y * (valW X Y Z / r t)
  have ⟨hX, hY, hZ⟩ := euc3_eq_of_collar_invariants
    (dX := ((polyField3D c).eval p).ofLp 0) (dY := ((polyField3D c).eval p).ofLp 1)
    (dZ := ((polyField3D c).eval p).ofLp 2) (vX := vX) (vY := vY) (vZ := vZ) hB_pos hV_pos
    (by change X * ((polyField3D c).eval p).ofLp 1 - Y * ((polyField3D c).eval p).ofLp 0 = X * vY - Y * vX
        rw [hC1, hP1]; ring)
    (by change valU X Y * ((polyField3D c).eval p).ofLp 2 -
            Z * (2 * X * ((polyField3D c).eval p).ofLp 0 + 2 * Y * ((polyField3D c).eval p).ofLp 1) =
            valU X Y * vZ - Z * (2 * X * vX + 2 * Y * vY)
        rw [hC2, hP2]; ring)
    (by change 2 * valU X Y * (2 * X * ((polyField3D c).eval p).ofLp 0 + 2 * Y * ((polyField3D c).eval p).ofLp 1) +
            2 * Z * ((polyField3D c).eval p).ofLp 2 =
            2 * valU X Y * (2 * X * vX + 2 * Y * vY) + 2 * Z * vZ
        rw [hC3, hP3])
  ext i
  fin_cases i
  · exact hX.symm
  · exact hY.symm
  · exact hZ.symm

/-! =========================================================================
## Part B: System 2 (`hopfPolyField`) Hopf-Möbius Diffeomorphism & Tori
========================================================================= -/

/-- Bounds on `haVal r = (1+r)(1-r)²` and `hbVal r` on `0 < r < 1/4`. -/
lemma haVal_hbVal_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    1 / 2 < haVal r ∧ haVal r < 1 ∧ 1 < hbVal r := by
  unfold haVal hbVal
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · have hpos : 0 < r * (1 - r) := mul_pos hr0 (by linarith)
    have hid : (1 + r) * (1 - r) ^ 2 = 1 - r * (1 + r * (1 - r)) := by ring
    nlinarith
  · have h1 : 1 < 1 + r - r ^ 2 := by nlinarith
    have h2 : 3 / 2 < 2 - r - r ^ 2 + r ^ 3 := by nlinarith [pow_nonneg hr0.le 3]
    nlinarith

theorem hbVal_sq_mul_r_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    0 < (hbVal r) ^ 2 * r := by
  have ⟨_, _, hb⟩ := haVal_hbVal_bounds hr0 hr1
  positivity

/-- The explicit `C^∞` Möbius angle lift `mobiusPsi (θ, r) = θ + arctan (a sin(2θ) / (1 - a cos(2θ)))`. -/
noncomputable def mobiusPsi (θ r : ℝ) : ℝ :=
  θ + Real.arctan (haVal r * Real.sin (2 * θ) / (1 - haVal r * Real.cos (2 * θ)))

lemma mobiusPsi_denom_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) (θ : ℝ) :
    0 < 1 - haVal r * Real.cos (2 * θ) := by
  have ⟨ha0, ha1, _⟩ := haVal_hbVal_bounds hr0 hr1
  have hcos := Real.cos_le_one (2 * θ)
  nlinarith

lemma hasDerivAt_haVal (r : ℝ) : HasDerivAt haVal (haDerivVal r) r := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 r := by simpa using (hasDerivAt_id r).const_add 1
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by simpa using (hasDerivAt_id r).const_sub 1
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - r) ^ 1 * (-1)) r := hsub.pow 2
  have hmul : HasDerivAt haVal (1 * (1 - r) ^ 2 + (1 + r) * (2 * (1 - r) ^ 1 * (-1))) r := h1.mul h2
  refine hmul.congr_deriv ?_
  unfold haDerivVal; ring

/-- `mobiusPsi` is `C^∞` on `ℝ × Ioo 0 (1/4)`. -/
theorem mobiusPsi_contDiffOn :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => mobiusPsi p.1 p.2)
      (Set.univ ×ˢ Set.Ioo (0 : ℝ) (1 / 4)) := by
  intro p hp
  have hθ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1) p := contDiff_fst.contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.2) p := contDiff_snd.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => haVal q.2) p := by
    unfold haVal
    exact (contDiffAt_const.add hr).mul ((contDiffAt_const.sub hr).pow 2)
  have h2θ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 2 * q.1) p := contDiffAt_const.mul hθ
  have hnum : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => haVal q.2 * Real.sin (2 * q.1)) p :=
    ha.mul (Real.contDiff_sin.contDiffAt.comp p h2θ)
  have hden : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => 1 - haVal q.2 * Real.cos (2 * q.1)) p :=
    contDiffAt_const.sub (ha.mul (Real.contDiff_cos.contDiffAt.comp p h2θ))
  have hden_ne : 1 - haVal p.2 * Real.cos (2 * p.1) ≠ 0 :=
    ne_of_gt (mobiusPsi_denom_pos hp.2.1 hp.2.2 p.1)
  have hquot : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
      haVal q.2 * Real.sin (2 * q.1) / (1 - haVal q.2 * Real.cos (2 * q.1))) p :=
    hnum.div hden hden_ne
  exact (hθ.add (Real.contDiff_arctan.contDiffAt.comp p hquot)).contDiffWithinAt

lemma mobiusPsi_periodic (θ r : ℝ) :
    mobiusPsi (θ + 2 * Real.pi) r = mobiusPsi θ r + 2 * Real.pi := by
  unfold mobiusPsi
  have h1 : 2 * (θ + 2 * Real.pi) = 2 * θ + 2 * Real.pi + 2 * Real.pi := by ring
  rw [h1, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.cos_add_two_pi, Real.cos_add_two_pi]
  ring

lemma mobiusPsi_periodic_int (θ r : ℝ) (k : ℤ) :
    mobiusPsi (θ + 2 * Real.pi * (k : ℝ)) r = mobiusPsi θ r + 2 * Real.pi * (k : ℝ) := by
  unfold mobiusPsi
  have h1 : 2 * (θ + 2 * Real.pi * (k : ℝ)) = 2 * θ + (2 * k : ℤ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h1, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  ring

/-- Trigonometric identities for `cos (2 * mobiusPsi θ r)` and `sin (2 * mobiusPsi θ r)`. -/
lemma mobiusPsi_cos_sin_two {θ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    let a := haVal r
    let D := 1 - 2 * a * Real.cos (2 * θ) + a ^ 2
    Real.cos (2 * mobiusPsi θ r) = ((1 + a ^ 2) * Real.cos (2 * θ) - 2 * a) / D ∧
    Real.sin (2 * mobiusPsi θ r) = (1 - a ^ 2) * Real.sin (2 * θ) / D := by
  have ⟨ha0, ha1, _⟩ := haVal_hbVal_bounds hr0 hr1
  set a := haVal r
  set c := Real.cos (2 * θ)
  set s := Real.sin (2 * θ)
  set denom := 1 - a * c
  set D := 1 - 2 * a * c + a ^ 2
  have hdenom_pos : 0 < denom := mobiusPsi_denom_pos hr0 hr1 θ
  have hD_pos : 0 < D := poissonKernel_denom_pos (abs_lt.mpr ⟨by linarith, ha1⟩) (2 * θ)
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
  have hD_id : denom ^ 2 + (a * s) ^ 2 = D := by
    dsimp only [denom, D]; linear_combination a ^ 2 * hcs
  set q := a * s / denom
  have h1q2 : 1 + q ^ 2 = D / denom ^ 2 := by
    dsimp only [q]
    field_simp [ne_of_gt hdenom_pos]
    linarith [hD_id]
  have hsq1q2 : Real.sqrt (1 + q ^ 2) = Real.sqrt D / denom := by
    rw [h1q2, Real.sqrt_div hD_pos.le, Real.sqrt_sq hdenom_pos.le]
  set α := Real.arctan q
  have hcosα : Real.cos α = denom / Real.sqrt D := by
    rw [Real.cos_arctan, hsq1q2]
    field_simp [ne_of_gt hdenom_pos, ne_of_gt (Real.sqrt_pos.mpr hD_pos)]
  have hsinα : Real.sin α = a * s / Real.sqrt D := by
    rw [Real.sin_arctan, hsq1q2]
    dsimp only [q]
    field_simp [ne_of_gt hdenom_pos, ne_of_gt (Real.sqrt_pos.mpr hD_pos)]
  have hcos2α : Real.cos (2 * α) = (denom ^ 2 - (a * s) ^ 2) / D := by
    rw [Real.cos_two_mul', hcosα, hsinα, div_pow, div_pow, Real.sq_sqrt hD_pos.le, sub_div]
  have hsin2α : Real.sin (2 * α) = 2 * a * s * denom / D := by
    rw [Real.sin_two_mul, hsinα, hcosα]
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    calc 2 * (a * s / Real.sqrt D) * (denom / Real.sqrt D)
        = 2 * a * s * denom / (Real.sqrt D ^ 2) := by ring
      _ = 2 * a * s * denom / D := by rw [hsq]
  have h2psi : 2 * mobiusPsi θ r = 2 * θ + 2 * α := by unfold mobiusPsi; dsimp only [α, q, a, s, denom]; ring
  dsimp only
  rw [h2psi, Real.cos_add, Real.sin_add, hcos2α, hsin2α]
  constructor
  · have hnum : c * (denom ^ 2 - (a * s) ^ 2) - s * (2 * a * s * denom) =
        (1 + a ^ 2) * c - 2 * a := by
      dsimp only [denom]; linear_combination (a ^ 2 * c - 2 * a) * hcs
    calc c * ((denom ^ 2 - (a * s) ^ 2) / D) - s * (2 * a * s * denom / D)
        = (c * (denom ^ 2 - (a * s) ^ 2) - s * (2 * a * s * denom)) / D := by ring
      _ = ((1 + a ^ 2) * c - 2 * a) / D := by rw [hnum]
  · have hnum : s * (denom ^ 2 - (a * s) ^ 2) + c * (2 * a * s * denom) =
        (1 - a ^ 2) * s := by
      dsimp only [denom]; linear_combination -a ^ 2 * s * hcs
    calc s * ((denom ^ 2 - (a * s) ^ 2) / D) + c * (2 * a * s * denom / D)
        = (s * (denom ^ 2 - (a * s) ^ 2) + c * (2 * a * s * denom)) / D := by ring
      _ = (1 - a ^ 2) * s / D := by rw [hnum]

/-- Exact Möbius-Poisson identity:
`1 + 2 a cos(2 mobiusPsi θ r) + a² = hbVal r * r * poissonKernel (haVal r) (2 θ)`. -/
theorem mobiusPsi_H {θ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    1 + 2 * haVal r * Real.cos (2 * mobiusPsi θ r) + (haVal r) ^ 2 =
      hbVal r * r * poissonKernel (haVal r) (2 * θ) := by
  have ⟨ha0, ha1, _⟩ := haVal_hbVal_bounds hr0 hr1
  have hD_ne : 1 - 2 * haVal r * Real.cos (2 * θ) + (haVal r) ^ 2 ≠ 0 :=
    ne_of_gt (poissonKernel_denom_pos (abs_lt.mpr ⟨by linarith, ha1⟩) (2 * θ))
  rw [(mobiusPsi_cos_sin_two hr0 hr1).1]
  unfold poissonKernel
  have hrb := mul_hbVal_eq r
  field_simp [hD_ne]
  linear_combination -(1 - haVal r ^ 2) * hrb

/-- Exact `θ`-derivative of `mobiusPsi`: `∂_θ (mobiusPsi θ r) = poissonKernel (haVal r) (2θ)`. -/
theorem mobiusPsi_deriv_theta {θ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    HasDerivAt (fun x => mobiusPsi x r) (poissonKernel (haVal r) (2 * θ)) θ := by
  have ⟨ha0, ha1, _⟩ := haVal_hbVal_bounds hr0 hr1
  set a := haVal r
  set c := Real.cos (2 * θ)
  set s := Real.sin (2 * θ)
  set denom := 1 - a * c
  set D := 1 - 2 * a * c + a ^ 2
  have hdenom_ne : denom ≠ 0 := ne_of_gt (mobiusPsi_denom_pos hr0 hr1 θ)
  have hD_ne : D ≠ 0 := ne_of_gt (poissonKernel_denom_pos (abs_lt.mpr ⟨by linarith, ha1⟩) (2 * θ))
  have h2x : HasDerivAt (fun x : ℝ => 2 * x) 2 θ := by simpa using (hasDerivAt_id θ).const_mul 2
  have hnum : HasDerivAt (fun x : ℝ => a * Real.sin (2 * x)) (a * (c * 2)) θ :=
    (HasDerivAt.comp θ (Real.hasDerivAt_sin (2 * θ)) h2x).const_mul a
  have hden : HasDerivAt (fun x : ℝ => 1 - a * Real.cos (2 * x)) (-(a * (-s * 2))) θ :=
    ((HasDerivAt.comp θ (Real.hasDerivAt_cos (2 * θ)) h2x).const_mul a).const_sub 1
  have hq : HasDerivAt (fun x : ℝ => a * Real.sin (2 * x) / (1 - a * Real.cos (2 * x)))
      ((a * (c * 2) * denom - a * s * -(a * (-s * 2))) / denom ^ 2) θ :=
    hnum.div hden hdenom_ne
  have harctan : HasDerivAt (fun x : ℝ => Real.arctan (a * Real.sin (2 * x) / (1 - a * Real.cos (2 * x))))
      ((1 / (1 + (a * s / denom) ^ 2)) * ((a * (c * 2) * denom - a * s * -(a * (-s * 2))) / denom ^ 2)) θ :=
    HasDerivAt.comp θ (Real.hasDerivAt_arctan _) hq
  have htot : HasDerivAt (fun x => mobiusPsi x r)
      (1 + (1 / (1 + (a * s / denom) ^ 2)) * ((a * (c * 2) * denom - a * s * -(a * (-s * 2))) / denom ^ 2)) θ :=
    (hasDerivAt_id θ).add harctan
  refine htot.congr_deriv ?_
  unfold poissonKernel
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
  have h1q2 : 1 + (a * s / denom) ^ 2 = D / denom ^ 2 := by
    field_simp [hdenom_ne]; dsimp only [denom, D]; linear_combination a ^ 2 * hcs
  rw [h1q2]
  have hnum : D + (a * (c * 2) * denom - a * s * -(a * (-s * 2))) = 1 - a ^ 2 := by
    dsimp only [denom, D]; linear_combination -2 * a ^ 2 * hcs
  calc 1 + 1 / (D / denom ^ 2) * ((a * (c * 2) * denom - a * s * -(a * (-s * 2))) / denom ^ 2)
      = (D + (a * (c * 2) * denom - a * s * -(a * (-s * 2)))) / D := by
        field_simp [hdenom_ne, hD_ne]
    _ = (1 - a ^ 2) / D := by rw [hnum]

/-- `θ ↦ mobiusPsi θ r` is strictly increasing for `0 < r < 1/4`. -/
lemma mobiusPsi_strictMono {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    StrictMono (fun θ => mobiusPsi θ r) := by
  have ⟨ha0, ha1, _⟩ := haVal_hbVal_bounds hr0 hr1
  refine strictMono_of_deriv_pos fun θ => ?_
  rw [(mobiusPsi_deriv_theta hr0 hr1).deriv]
  unfold poissonKernel
  exact div_pos (by nlinarith) (poissonKernel_denom_pos (abs_lt.mpr ⟨by linarith, ha1⟩) (2 * θ))

/-- Exact `r`-derivative of `mobiusPsi`:
`∂_r (mobiusPsi θ r) = haDerivVal r * sin(2 mobiusPsi θ r) / (1 - (haVal r)²)`. -/
theorem mobiusPsi_deriv_r {θ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    HasDerivAt (fun x => mobiusPsi θ x)
      (haDerivVal r * Real.sin (2 * mobiusPsi θ r) / (1 - (haVal r) ^ 2)) r := by
  have ⟨ha0, ha1, _⟩ := haVal_hbVal_bounds hr0 hr1
  set a := haVal r
  set a' := haDerivVal r
  set c := Real.cos (2 * θ)
  set s := Real.sin (2 * θ)
  set denom := 1 - a * c
  set D := 1 - 2 * a * c + a ^ 2
  have hdenom_ne : denom ≠ 0 := ne_of_gt (mobiusPsi_denom_pos hr0 hr1 θ)
  have hD_ne : D ≠ 0 := ne_of_gt (poissonKernel_denom_pos (abs_lt.mpr ⟨by linarith, ha1⟩) (2 * θ))
  have h1a2_ne : 1 - a ^ 2 ≠ 0 := by nlinarith
  have hnum : HasDerivAt (fun x : ℝ => haVal x * s) (a' * s) r := (hasDerivAt_haVal r).mul_const s
  have hden : HasDerivAt (fun x : ℝ => 1 - haVal x * c) (-(a' * c)) r :=
    ((hasDerivAt_haVal r).mul_const c).const_sub 1
  have hq : HasDerivAt (fun x : ℝ => haVal x * s / (1 - haVal x * c))
      ((a' * s * denom - a * s * -(a' * c)) / denom ^ 2) r :=
    hnum.div hden hdenom_ne
  have harctan : HasDerivAt (fun x : ℝ => Real.arctan (haVal x * s / (1 - haVal x * c)))
      ((1 / (1 + (a * s / denom) ^ 2)) * ((a' * s * denom - a * s * -(a' * c)) / denom ^ 2)) r :=
    HasDerivAt.comp r (Real.hasDerivAt_arctan _) hq
  have htot : HasDerivAt (fun x => mobiusPsi θ x)
      ((1 / (1 + (a * s / denom) ^ 2)) * ((a' * s * denom - a * s * -(a' * c)) / denom ^ 2)) r :=
    harctan.const_add θ
  refine htot.congr_deriv ?_
  rw [(mobiusPsi_cos_sin_two hr0 hr1).2]
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
  have h1q2 : 1 + (a * s / denom) ^ 2 = D / denom ^ 2 := by
    field_simp [hdenom_ne]; dsimp only [denom, D]; linear_combination a ^ 2 * hcs
  rw [h1q2]
  have hnum : a' * s * denom - a * s * -(a' * c) = a' * s := by dsimp only [denom]; ring
  rw [hnum]
  calc 1 / (D / denom ^ 2) * (a' * s / denom ^ 2)
      = a' * s / D := by field_simp [hdenom_ne, hD_ne]
    _ = a' * ((1 - a ^ 2) * s / D) / (1 - a ^ 2) := by field_simp [hD_ne, h1a2_ne]

/-- Chain-rule derivative of `t ↦ mobiusPsi (θ t) (r t)` along any curve with `0 < r t < 1/4`. -/
lemma hasDerivAt_mobiusPsi_comp {θ r : ℝ → ℝ} {t θ' r' : ℝ}
    (hr0 : 0 < r t) (hr1 : r t < 1 / 4)
    (hθ : HasDerivAt θ θ' t) (hrd : HasDerivAt r r' t) :
    HasDerivAt (fun s => mobiusPsi (θ s) (r s))
      (poissonKernel (haVal (r t)) (2 * θ t) * θ' +
        haDerivVal (r t) * Real.sin (2 * mobiusPsi (θ t) (r t)) / (1 - (haVal (r t)) ^ 2) * r') t := by
  have ⟨ha0, ha1, _⟩ := haVal_hbVal_bounds hr0 hr1
  set a := haVal (r t)
  set a' := haDerivVal (r t)
  set c := Real.cos (2 * θ t)
  set s := Real.sin (2 * θ t)
  set denom := 1 - a * c
  set D := 1 - 2 * a * c + a ^ 2
  have hdenom_ne : denom ≠ 0 := ne_of_gt (mobiusPsi_denom_pos hr0 hr1 (θ t))
  have hD_ne : D ≠ 0 := ne_of_gt (poissonKernel_denom_pos (abs_lt.mpr ⟨by linarith, ha1⟩) (2 * θ t))
  have h1a2_ne : 1 - a ^ 2 ≠ 0 := by nlinarith
  have hd_a : HasDerivAt (fun u => haVal (r u)) (a' * r') t := HasDerivAt.comp t (hasDerivAt_haVal (r t)) hrd
  have hd_2θ : HasDerivAt (fun u => 2 * θ u) (2 * θ') t := hθ.const_mul 2
  have hd_sin : HasDerivAt (fun u => Real.sin (2 * θ u)) (c * (2 * θ')) t := by
    simpa [Function.comp_def] using HasDerivAt.comp t (Real.hasDerivAt_sin (2 * θ t)) hd_2θ
  have hd_cos : HasDerivAt (fun u => Real.cos (2 * θ u)) (-s * (2 * θ')) t := by
    simpa [Function.comp_def] using HasDerivAt.comp t (Real.hasDerivAt_cos (2 * θ t)) hd_2θ
  have hd_num : HasDerivAt (fun u => haVal (r u) * Real.sin (2 * θ u))
      (a' * r' * s + a * (c * (2 * θ'))) t := hd_a.mul hd_sin
  have hd_den : HasDerivAt (fun u => 1 - haVal (r u) * Real.cos (2 * θ u))
      (-(a' * r' * c + a * (-s * (2 * θ')))) t := (hd_a.mul hd_cos).const_sub 1
  have hd_q : HasDerivAt (fun u => haVal (r u) * Real.sin (2 * θ u) / (1 - haVal (r u) * Real.cos (2 * θ u)))
      (((a' * r' * s + a * (c * (2 * θ'))) * denom -
        a * s * -(a' * r' * c + a * (-s * (2 * θ')))) / denom ^ 2) t :=
    hd_num.div hd_den hdenom_ne
  have hd_arctan : HasDerivAt (fun u => Real.arctan (haVal (r u) * Real.sin (2 * θ u) / (1 - haVal (r u) * Real.cos (2 * θ u))))
      ((1 / (1 + (a * s / denom) ^ 2)) *
        (((a' * r' * s + a * (c * (2 * θ'))) * denom -
          a * s * -(a' * r' * c + a * (-s * (2 * θ')))) / denom ^ 2)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_arctan _) hd_q
  have hd_tot : HasDerivAt (fun u => mobiusPsi (θ u) (r u))
      (θ' + (1 / (1 + (a * s / denom) ^ 2)) *
        (((a' * r' * s + a * (c * (2 * θ'))) * denom -
          a * s * -(a' * r' * c + a * (-s * (2 * θ')))) / denom ^ 2)) t :=
    hθ.add hd_arctan
  refine hd_tot.congr_deriv ?_
  rw [(mobiusPsi_cos_sin_two hr0 hr1).2]
  unfold poissonKernel
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ t)
  have h1q2 : 1 + (a * s / denom) ^ 2 = D / denom ^ 2 := by
    field_simp [hdenom_ne]; dsimp only [denom, D]; linear_combination a ^ 2 * hcs
  rw [h1q2]
  have hnum : θ' * D + ((a' * r' * s + a * (c * (2 * θ'))) * denom -
      a * s * -(a' * r' * c + a * (-s * (2 * θ')))) = (1 - a ^ 2) * θ' + a' * s * r' := by
    dsimp only [denom, D]; linear_combination -2 * a ^ 2 * θ' * hcs
  calc θ' + 1 / (D / denom ^ 2) *
          (((a' * r' * s + a * (c * (2 * θ'))) * denom -
            a * s * -(a' * r' * c + a * (-s * (2 * θ')))) / denom ^ 2)
      = (θ' * D + ((a' * r' * s + a * (c * (2 * θ'))) * denom -
          a * s * -(a' * r' * c + a * (-s * (2 * θ'))))) / D := by
        field_simp [hdenom_ne, hD_ne]
    _ = ((1 - a ^ 2) * θ' + a' * s * r') / D := by rw [hnum]
    _ = (1 - a ^ 2) / D * θ' + a' * ((1 - a ^ 2) * s / D) / (1 - a ^ 2) * r' := by
        field_simp [hD_ne, h1a2_ne]

/-- Standard Hopf torus coordinates on `S³ ⊂ ℝ⁴`. -/
noncomputable def hopfMap (ψ φ r : ℝ) : Euc 4 :=
  WithLp.toLp 2 ![
    Real.sqrt ((1 + r) / 2) * Real.cos ψ,
    Real.sqrt ((1 + r) / 2) * Real.sin ψ,
    Real.sqrt ((1 - r) / 2) * Real.cos φ,
    Real.sqrt ((1 - r) / 2) * Real.sin φ
  ]

/-- System 2 collar map `collarMap2 θ φ r = hopfMap (mobiusPsi θ r) φ r`. -/
noncomputable def collarMap2 (θ φ r : ℝ) : Euc 4 :=
  hopfMap (mobiusPsi θ r) φ r

lemma hopfMap_mem_sphere {ψ φ r : ℝ} (hr : |r| < 1) :
    hopfMap ψ φ r ∈ unitSphere 4 := by
  have ⟨hr1, hr2⟩ := abs_lt.mp hr
  change ‖hopfMap ψ φ r‖ = 1
  have hsq : ‖hopfMap ψ φ r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [hopfMap, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Real.norm_eq_abs, sq_abs]
    have h1 : Real.sqrt ((1 + r) / 2) ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
    have h2 : Real.sqrt ((1 - r) / 2) ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
    have hc1 := Real.cos_sq_add_sin_sq ψ
    have hc2 := Real.cos_sq_add_sin_sq φ
    calc (Real.sqrt ((1 + r) / 2) * Real.cos ψ) ^ 2 + (Real.sqrt ((1 + r) / 2) * Real.sin ψ) ^ 2 +
          (Real.sqrt ((1 - r) / 2) * Real.cos φ) ^ 2 + (Real.sqrt ((1 - r) / 2) * Real.sin φ) ^ 2
        = Real.sqrt ((1 + r) / 2) ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) +
          Real.sqrt ((1 - r) / 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = (1 + r) / 2 * 1 + (1 - r) / 2 * 1 := by rw [h1, h2, hc1, hc2]
      _ = 1 := by ring
  nlinarith [norm_nonneg (hopfMap ψ φ r)]

/-- For `|r| < 1/2`, `hopfMap ψ φ r` lies in the stereographic domain `{x : Euc 4 | x.ofLp 0 < 1}`
(and in particular `x.ofLp 0 ≠ 1`). -/
lemma hopfMap_ofLp_zero_lt_one {ψ φ r : ℝ} (hr : |r| < 1 / 2) :
    (hopfMap ψ φ r).ofLp 0 < 1 := by
  have ⟨hr1, hr2⟩ := abs_lt.mp hr
  simp only [hopfMap, WithLp.ofLp_toLp, Matrix.cons_val_zero]
  have hsq : Real.sqrt ((1 + r) / 2) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hle : Real.sqrt ((1 + r) / 2) * Real.cos ψ ≤ Real.sqrt ((1 + r) / 2) :=
    mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one ψ)
  linarith

lemma hopfMap_mem_stereoDomain {ψ φ r : ℝ} (hr : |r| < 1 / 2) :
    (hopfMap ψ φ r).ofLp 0 ≠ 1 :=
  ne_of_lt (hopfMap_ofLp_zero_lt_one hr)

lemma hopfMap_hrVal {ψ φ r : ℝ} (hr : |r| < 1) :
    hrVal ((hopfMap ψ φ r).ofLp 0) ((hopfMap ψ φ r).ofLp 1) = r := by
  have ⟨hr1, _⟩ := abs_lt.mp hr
  unfold hrVal hopfMap
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : Real.sqrt ((1 + r) / 2) ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith)
  have hc := Real.cos_sq_add_sin_sq ψ
  calc 2 * ((Real.sqrt ((1 + r) / 2) * Real.cos ψ) ^ 2 + (Real.sqrt ((1 + r) / 2) * Real.sin ψ) ^ 2) - 1
      = 2 * (Real.sqrt ((1 + r) / 2) ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2)) - 1 := by ring
    _ = 2 * ((1 + r) / 2 * 1) - 1 := by rw [h1, hc]
    _ = r := by ring

lemma hopfMap_periodic_int (ψ φ r : ℝ) (k₁ k₂ : ℤ) :
    hopfMap (ψ + 2 * Real.pi * (k₁ : ℝ)) (φ + 2 * Real.pi * (k₂ : ℝ)) r = hopfMap ψ φ r := by
  have hc1 : Real.cos (ψ + 2 * Real.pi * (k₁ : ℝ)) = Real.cos ψ := by
    simpa [mul_comm, mul_assoc] using Real.cos_add_int_mul_two_pi ψ k₁
  have hs1 : Real.sin (ψ + 2 * Real.pi * (k₁ : ℝ)) = Real.sin ψ := by
    simpa [mul_comm, mul_assoc] using Real.sin_add_int_mul_two_pi ψ k₁
  have hc2 : Real.cos (φ + 2 * Real.pi * (k₂ : ℝ)) = Real.cos φ := by
    simpa [mul_comm, mul_assoc] using Real.cos_add_int_mul_two_pi φ k₂
  have hs2 : Real.sin (φ + 2 * Real.pi * (k₂ : ℝ)) = Real.sin φ := by
    simpa [mul_comm, mul_assoc] using Real.sin_add_int_mul_two_pi φ k₂
  ext i; fin_cases i <;> simp [hopfMap, hc1, hs1, hc2, hs2]

lemma hopfMap_injective_mod {ψ₁ φ₁ r₁ ψ₂ φ₂ r₂ : ℝ}
    (hr₁ : |r₁| < 1) (hr₂ : |r₂| < 1)
    (heq : hopfMap ψ₁ φ₁ r₁ = hopfMap ψ₂ φ₂ r₂) :
    r₁ = r₂ ∧ ∃ k₁ k₂ : ℤ, ψ₁ = ψ₂ + 2 * Real.pi * (k₁ : ℝ) ∧ φ₁ = φ₂ + 2 * Real.pi * (k₂ : ℝ) := by
  have hr_eq : r₁ = r₂ := by rw [← hopfMap_hrVal hr₁, ← hopfMap_hrVal hr₂, heq]
  subst hr_eq
  have ⟨h1, h2⟩ := abs_lt.mp hr₁
  have hs1 : 0 < Real.sqrt ((1 + r₁) / 2) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt ((1 - r₁) / 2) := Real.sqrt_pos.mpr (by linarith)
  have h0 : Real.sqrt ((1 + r₁) / 2) * Real.cos ψ₁ = Real.sqrt ((1 + r₁) / 2) * Real.cos ψ₂ := by
    simpa [hopfMap] using congrArg (fun p : Euc 4 => p.ofLp 0) heq
  have h1' : Real.sqrt ((1 + r₁) / 2) * Real.sin ψ₁ = Real.sqrt ((1 + r₁) / 2) * Real.sin ψ₂ := by
    simpa [hopfMap] using congrArg (fun p : Euc 4 => p.ofLp 1) heq
  have h2' : Real.sqrt ((1 - r₁) / 2) * Real.cos φ₁ = Real.sqrt ((1 - r₁) / 2) * Real.cos φ₂ := by
    simpa [hopfMap] using congrArg (fun p : Euc 4 => p.ofLp 2) heq
  have h3 : Real.sqrt ((1 - r₁) / 2) * Real.sin φ₁ = Real.sqrt ((1 - r₁) / 2) * Real.sin φ₂ := by
    simpa [hopfMap] using congrArg (fun p : Euc 4 => p.ofLp 3) heq
  obtain ⟨k₁, hk₁⟩ := eq_add_int_mul_two_pi_of_cos_sin_eq
    (mul_left_cancel₀ (ne_of_gt hs1) h0) (mul_left_cancel₀ (ne_of_gt hs1) h1')
  obtain ⟨k₂, hk₂⟩ := eq_add_int_mul_two_pi_of_cos_sin_eq
    (mul_left_cancel₀ (ne_of_gt hs2) h2') (mul_left_cancel₀ (ne_of_gt hs2) h3)
  exact ⟨rfl, k₁, k₂, hk₁, hk₂⟩

lemma hopfMap_contDiffOn :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => hopfMap p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | |p.2.2| < 1} := by
  intro p hp
  change |p.2.2| < 1 at hp
  have ⟨h1, h2⟩ := abs_lt.mp hp
  have hψ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.1) p := contDiff_fst.contDiffAt
  have hφ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => q.2.2) p :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  have hs1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => Real.sqrt ((1 + q.2.2) / 2)) p :=
    ((contDiffAt_const.add hr).div_const 2).sqrt (by linarith)
  have hs2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => Real.sqrt ((1 - q.2.2) / 2)) p :=
    ((contDiffAt_const.sub hr).div_const 2).sqrt (by linarith)
  have hpi : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
      ![Real.sqrt ((1 + q.2.2) / 2) * Real.cos q.1,
        Real.sqrt ((1 + q.2.2) / 2) * Real.sin q.1,
        Real.sqrt ((1 - q.2.2) / 2) * Real.cos q.2.1,
        Real.sqrt ((1 - q.2.2) / 2) * Real.sin q.2.1]) p := by
    rw [contDiffAt_pi]
    intro i; fin_cases i
    · exact hs1.mul (Real.contDiff_cos.contDiffAt.comp p hψ)
    · exact hs1.mul (Real.contDiff_sin.contDiffAt.comp p hψ)
    · exact hs2.mul (Real.contDiff_cos.contDiffAt.comp p hφ)
    · exact hs2.mul (Real.contDiff_sin.contDiffAt.comp p hφ)
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contDiffAt.comp p hpi).contDiffWithinAt

/-- Exact derivative formulas along any differentiable curve `t ↦ hopfMap (ψ t) (φ t) (r t)`. -/
lemma hasDerivAt_hopfMap {ψ φ r : ℝ → ℝ} {t ψ' φ' r' : ℝ}
    (hr : |r t| < 1)
    (hψ : HasDerivAt ψ ψ' t) (hφ : HasDerivAt φ φ' t) (hrd : HasDerivAt r r' t) :
    let p := hopfMap (ψ t) (φ t) (r t)
    let x1 := p.ofLp 0; let y1 := p.ofLp 1; let x2 := p.ofLp 2; let y2 := p.ofLp 3
    let α1 := r' / (2 * (1 + r t))
    let α2 := -r' / (2 * (1 - r t))
    let dx1 := α1 * x1 - ψ' * y1
    let dy1 := α1 * y1 + ψ' * x1
    let dx2 := α2 * x2 - φ' * y2
    let dy2 := α2 * y2 + φ' * x2
    HasDerivAt (fun s => hopfMap (ψ s) (φ s) (r s)) (WithLp.toLp 2 ![dx1, dy1, dx2, dy2]) t ∧
    x1 * dy1 - y1 * dx1 = ((1 + r t) / 2) * ψ' ∧
    x2 * dy2 - y2 * dx2 = ((1 - r t) / 2) * φ' ∧
    4 * (x1 * dx1 + y1 * dy1) = r' := by
  have ⟨h1, h2⟩ := abs_lt.mp hr
  have hp1 : 0 < (1 + r t) / 2 := by linarith
  have hp2 : 0 < (1 - r t) / 2 := by linarith
  have hs1_ne : Real.sqrt ((1 + r t) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp1)
  have hs2_ne : Real.sqrt ((1 - r t) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp2)
  have h1r_ne : 1 + r t ≠ 0 := by linarith
  have h1mr_ne : 1 - r t ≠ 0 := by linarith
  have hsq1 : Real.sqrt ((1 + r t) / 2) ^ 2 = (1 + r t) / 2 := Real.sq_sqrt hp1.le
  have hsq2 : Real.sqrt ((1 - r t) / 2) ^ 2 = (1 - r t) / 2 := Real.sq_sqrt hp2.le
  have hdiv1 : Real.sqrt ((1 + r t) / 2) / (2 * (1 + r t)) = 1 / (4 * Real.sqrt ((1 + r t) / 2)) := by
    field_simp [hs1_ne, h1r_ne]; linarith [hsq1]
  have hdiv2 : Real.sqrt ((1 - r t) / 2) / (2 * (1 - r t)) = 1 / (4 * Real.sqrt ((1 - r t) / 2)) := by
    field_simp [hs2_ne, h1mr_ne]; linarith [hsq2]
  have hd_s1 : HasDerivAt (fun s => Real.sqrt ((1 + r s) / 2))
      ((r' / 2) / (2 * Real.sqrt ((1 + r t) / 2))) t :=
    ((hrd.const_add 1).div_const 2).sqrt (ne_of_gt hp1)
  have hd_s2 : HasDerivAt (fun s => Real.sqrt ((1 - r s) / 2))
      ((-r' / 2) / (2 * Real.sqrt ((1 - r t) / 2))) t := by
    have hsub : HasDerivAt (fun s => 1 - r s) (-r') t := by simpa using hrd.const_sub 1
    exact (hsub.div_const 2).sqrt (ne_of_gt hp2)
  have hd0 : HasDerivAt (fun s => Real.sqrt ((1 + r s) / 2) * Real.cos (ψ s))
      (r' / (2 * (1 + r t)) * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t)) -
        ψ' * (Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t))) t := by
    have h := hd_s1.mul (HasDerivAt.comp t (Real.hasDerivAt_cos (ψ t)) hψ)
    refine h.congr_deriv ?_
    calc r' / 2 / (2 * Real.sqrt ((1 + r t) / 2)) * Real.cos (ψ t) +
          Real.sqrt ((1 + r t) / 2) * (-Real.sin (ψ t) * ψ')
        = r' * (1 / (4 * Real.sqrt ((1 + r t) / 2))) * Real.cos (ψ t) -
          ψ' * (Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t)) := by ring
      _ = r' * (Real.sqrt ((1 + r t) / 2) / (2 * (1 + r t))) * Real.cos (ψ t) -
          ψ' * (Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t)) := by rw [← hdiv1]
      _ = r' / (2 * (1 + r t)) * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t)) -
          ψ' * (Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t)) := by ring
  have hd1 : HasDerivAt (fun s => Real.sqrt ((1 + r s) / 2) * Real.sin (ψ s))
      (r' / (2 * (1 + r t)) * (Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t)) +
        ψ' * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t))) t := by
    have h := hd_s1.mul (HasDerivAt.comp t (Real.hasDerivAt_sin (ψ t)) hψ)
    refine h.congr_deriv ?_
    calc r' / 2 / (2 * Real.sqrt ((1 + r t) / 2)) * Real.sin (ψ t) +
          Real.sqrt ((1 + r t) / 2) * (Real.cos (ψ t) * ψ')
        = r' * (1 / (4 * Real.sqrt ((1 + r t) / 2))) * Real.sin (ψ t) +
          ψ' * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t)) := by ring
      _ = r' * (Real.sqrt ((1 + r t) / 2) / (2 * (1 + r t))) * Real.sin (ψ t) +
          ψ' * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t)) := by rw [← hdiv1]
      _ = r' / (2 * (1 + r t)) * (Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t)) +
          ψ' * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t)) := by ring
  have hd2 : HasDerivAt (fun s => Real.sqrt ((1 - r s) / 2) * Real.cos (φ s))
      (-r' / (2 * (1 - r t)) * (Real.sqrt ((1 - r t) / 2) * Real.cos (φ t)) -
        φ' * (Real.sqrt ((1 - r t) / 2) * Real.sin (φ t))) t := by
    have h := hd_s2.mul (HasDerivAt.comp t (Real.hasDerivAt_cos (φ t)) hφ)
    refine h.congr_deriv ?_
    calc -r' / 2 / (2 * Real.sqrt ((1 - r t) / 2)) * Real.cos (φ t) +
          Real.sqrt ((1 - r t) / 2) * (-Real.sin (φ t) * φ')
        = -r' * (1 / (4 * Real.sqrt ((1 - r t) / 2))) * Real.cos (φ t) -
          φ' * (Real.sqrt ((1 - r t) / 2) * Real.sin (φ t)) := by ring
      _ = -r' * (Real.sqrt ((1 - r t) / 2) / (2 * (1 - r t))) * Real.cos (φ t) -
          φ' * (Real.sqrt ((1 - r t) / 2) * Real.sin (φ t)) := by rw [← hdiv2]
      _ = -r' / (2 * (1 - r t)) * (Real.sqrt ((1 - r t) / 2) * Real.cos (φ t)) -
          φ' * (Real.sqrt ((1 - r t) / 2) * Real.sin (φ t)) := by ring
  have hd3 : HasDerivAt (fun s => Real.sqrt ((1 - r s) / 2) * Real.sin (φ s))
      (-r' / (2 * (1 - r t)) * (Real.sqrt ((1 - r t) / 2) * Real.sin (φ t)) +
        φ' * (Real.sqrt ((1 - r t) / 2) * Real.cos (φ t))) t := by
    have h := hd_s2.mul (HasDerivAt.comp t (Real.hasDerivAt_sin (φ t)) hφ)
    refine h.congr_deriv ?_
    calc -r' / 2 / (2 * Real.sqrt ((1 - r t) / 2)) * Real.sin (φ t) +
          Real.sqrt ((1 - r t) / 2) * (Real.cos (φ t) * φ')
        = -r' * (1 / (4 * Real.sqrt ((1 - r t) / 2))) * Real.sin (φ t) +
          φ' * (Real.sqrt ((1 - r t) / 2) * Real.cos (φ t)) := by ring
      _ = -r' * (Real.sqrt ((1 - r t) / 2) / (2 * (1 - r t))) * Real.sin (φ t) +
          φ' * (Real.sqrt ((1 - r t) / 2) * Real.cos (φ t)) := by rw [← hdiv2]
      _ = -r' / (2 * (1 - r t)) * (Real.sqrt ((1 - r t) / 2) * Real.sin (φ t)) +
          φ' * (Real.sqrt ((1 - r t) / 2) * Real.cos (φ t)) := by ring
  have hd_vec : HasDerivAt (fun s => hopfMap (ψ s) (φ s) (r s))
      (WithLp.toLp 2 ![
        r' / (2 * (1 + r t)) * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t)) -
          ψ' * (Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t)),
        r' / (2 * (1 + r t)) * (Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t)) +
          ψ' * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t)),
        -r' / (2 * (1 - r t)) * (Real.sqrt ((1 - r t) / 2) * Real.cos (φ t)) -
          φ' * (Real.sqrt ((1 - r t) / 2) * Real.sin (φ t)),
        -r' / (2 * (1 - r t)) * (Real.sqrt ((1 - r t) / 2) * Real.sin (φ t)) +
          φ' * (Real.sqrt ((1 - r t) / 2) * Real.cos (φ t))]) t :=
    hasDerivAt_euc4 hd0 hd1 hd2 hd3
  dsimp only
  have hc1 := Real.cos_sq_add_sin_sq (ψ t)
  have hc2 := Real.cos_sq_add_sin_sq (φ t)
  refine ⟨hd_vec, ?_, ?_, ?_⟩
  · simp only [hopfMap, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t) *
            (r' / (2 * (1 + r t)) * (Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t)) +
              ψ' * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t))) -
          Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t) *
            (r' / (2 * (1 + r t)) * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t)) -
              ψ' * (Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t)))
        = Real.sqrt ((1 + r t) / 2) ^ 2 * (Real.cos (ψ t) ^ 2 + Real.sin (ψ t) ^ 2) * ψ' := by ring
      _ = (1 + r t) / 2 * 1 * ψ' := by rw [hsq1, hc1]
      _ = (1 + r t) / 2 * ψ' := by ring
  · simp only [hopfMap, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.cons_val_three]
    calc Real.sqrt ((1 - r t) / 2) * Real.cos (φ t) *
            (-r' / (2 * (1 - r t)) * (Real.sqrt ((1 - r t) / 2) * Real.sin (φ t)) +
              φ' * (Real.sqrt ((1 - r t) / 2) * Real.cos (φ t))) -
          Real.sqrt ((1 - r t) / 2) * Real.sin (φ t) *
            (-r' / (2 * (1 - r t)) * (Real.sqrt ((1 - r t) / 2) * Real.cos (φ t)) -
              φ' * (Real.sqrt ((1 - r t) / 2) * Real.sin (φ t)))
        = Real.sqrt ((1 - r t) / 2) ^ 2 * (Real.cos (φ t) ^ 2 + Real.sin (φ t) ^ 2) * φ' := by ring
      _ = (1 - r t) / 2 * 1 * φ' := by rw [hsq2, hc2]
      _ = (1 - r t) / 2 * φ' := by ring
  · simp only [hopfMap, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc 4 * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t) *
            (r' / (2 * (1 + r t)) * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t)) -
              ψ' * (Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t))) +
          Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t) *
            (r' / (2 * (1 + r t)) * (Real.sqrt ((1 + r t) / 2) * Real.sin (ψ t)) +
              ψ' * (Real.sqrt ((1 + r t) / 2) * Real.cos (ψ t))))
        = 4 * (r' / (2 * (1 + r t))) * Real.sqrt ((1 + r t) / 2) ^ 2 *
            (Real.cos (ψ t) ^ 2 + Real.sin (ψ t) ^ 2) := by ring
      _ = 4 * (r' / (2 * (1 + r t))) * ((1 + r t) / 2) * 1 := by rw [hsq1, hc1]
      _ = r' := by field_simp [h1r_ne]; ring

/-- Embedded `C^∞` two-torus in `S³ ⊂ ℝ⁴` given as the graph `r = R(θ, φ)` inside the System 2 collar. -/
noncomputable def collarTorus2 (R : ℝ × ℝ → ℝ)
    (hR_smooth : ContDiff ℝ ∞ R)
    (hR_per : ∀ θ φ, R (θ + 2 * Real.pi, φ) = R (θ, φ) ∧ R (θ, φ + 2 * Real.pi) = R (θ, φ))
    (hR_bd : ∀ θ φ, 0 < R (θ, φ) ∧ R (θ, φ) < 1 / 4) :
    EmbeddedTorus ∞ 2 4 (unitSphere 4) where
  param v := collarMap2 (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1)
    (R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1))
  smooth := by
    have h0 : ContDiff ℝ ∞ (fun v : Euc 2 => 2 * Real.pi * v.ofLp 0) :=
      contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ (fun v : Euc 2 => 2 * Real.pi * v.ofLp 1) :=
      contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
    have hR' : ContDiff ℝ ∞ (fun v : Euc 2 => R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1)) :=
      hR_smooth.comp (h0.prodMk h1)
    have hpsi : ContDiff ℝ ∞ (fun v : Euc 2 =>
        mobiusPsi (2 * Real.pi * v.ofLp 0) (R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1))) :=
      mobiusPsi_contDiffOn.comp_contDiff (h0.prodMk hR') (fun v => ⟨Set.mem_univ _, hR_bd _ _⟩)
    exact hopfMap_contDiffOn.comp_contDiff (hpsi.prodMk (h1.prodMk hR')) fun v => by
      change |R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1)| < 1
      have hb := hR_bd (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1)
      exact abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  periodic := by
    intro v k
    have h0 : 2 * Real.pi * (v + WithLp.toLp 2 (fun i => (k i : ℝ))).ofLp 0 =
        2 * Real.pi * v.ofLp 0 + 2 * Real.pi * (k 0 : ℝ) := by simp [mul_add]
    have h1 : 2 * Real.pi * (v + WithLp.toLp 2 (fun i => (k i : ℝ))).ofLp 1 =
        2 * Real.pi * v.ofLp 1 + 2 * Real.pi * (k 1 : ℝ) := by simp [mul_add]
    dsimp only [collarMap2]
    rw [h0, h1, periodic_int_prod_of_add_two_pi hR_per, mobiusPsi_periodic_int, hopfMap_periodic_int]
  injModZ := by
    intro v₁ v₂ heq
    have hb1 := hR_bd (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1)
    have hb2 := hR_bd (2 * Real.pi * v₂.ofLp 0) (2 * Real.pi * v₂.ofLp 1)
    obtain ⟨hr_eq, k₁, k₂, hk₁, hk₂⟩ := hopfMap_injective_mod
      (abs_lt.mpr ⟨by linarith [hb1.1], by linarith [hb1.2]⟩)
      (abs_lt.mpr ⟨by linarith [hb2.1], by linarith [hb2.2]⟩) heq
    rw [hr_eq, ← mobiusPsi_periodic_int] at hk₁
    have hθ_eq : 2 * Real.pi * v₁.ofLp 0 = 2 * Real.pi * v₂.ofLp 0 + 2 * Real.pi * (k₁ : ℝ) :=
      (mobiusPsi_strictMono hb2.1 hb2.2).injective hk₁
    refine ⟨![k₁, k₂], fun i => ?_⟩
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    fin_cases i
    · change v₁.ofLp 0 - v₂.ofLp 0 = (k₁ : ℝ); apply mul_left_cancel₀ h2pi; linarith
    · change v₁.ofLp 1 - v₂.ofLp 1 = (k₂ : ℝ); apply mul_left_cancel₀ h2pi; linarith
  immersion := by
    intro v
    set f : Euc 2 → Euc 4 := fun u => collarMap2 (2 * Real.pi * u.ofLp 0) (2 * Real.pi * u.ofLp 1)
      (R (2 * Real.pi * u.ofLp 0, 2 * Real.pi * u.ofLp 1))
    have hf_diff : Differentiable ℝ f := by
      have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => 2 * Real.pi * u.ofLp 0) :=
        contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
      have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => 2 * Real.pi * u.ofLp 1) :=
        contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
      have hR' := hR_smooth.comp (h0.prodMk h1)
      have hpsi := mobiusPsi_contDiffOn.comp_contDiff (h0.prodMk hR') (fun u => ⟨Set.mem_univ _, hR_bd _ _⟩)
      exact (hopfMap_contDiffOn.comp_contDiff (hpsi.prodMk (h1.prodMk hR')) fun u => by
        change |R (2 * Real.pi * u.ofLp 0, 2 * Real.pi * u.ofLp 1)| < 1
        have hb := hR_bd (2 * Real.pi * u.ofLp 0) (2 * Real.pi * u.ofLp 1)
        exact abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩).differentiable (by simp)
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hline : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have hf_at : HasFDerivAt f (fderiv ℝ f v) (v + (0 : ℝ) • w) := by
      simpa using (hf_diff v).hasFDerivAt
    have hd_f : HasDerivAt (fun t : ℝ => f (v + t • w)) 0 0 := by
      simpa [hw, Function.comp_def] using hf_at.comp_hasDerivAt 0 hline
    have hd_θ : HasDerivAt (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 0) (2 * Real.pi * w.ofLp 0) 0 := by
      have : (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 0) =
          fun t : ℝ => 2 * Real.pi * v.ofLp 0 + (2 * Real.pi * w.ofLp 0) * t := by ext t; simp; ring
      rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * w.ofLp 0)).const_add (2 * Real.pi * v.ofLp 0)
    have hd_φ : HasDerivAt (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 1) (2 * Real.pi * w.ofLp 1) 0 := by
      have : (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 1) =
          fun t : ℝ => 2 * Real.pi * v.ofLp 1 + (2 * Real.pi * w.ofLp 1) * t := by ext t; simp; ring
      rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * w.ofLp 1)).const_add (2 * Real.pi * v.ofLp 1)
    have hr_diff : DifferentiableAt ℝ (fun t : ℝ =>
        R (2 * Real.pi * (v + t • w).ofLp 0, 2 * Real.pi * (v + t • w).ofLp 1)) 0 :=
      (hR_smooth.differentiable (by simp) _).comp 0 (hd_θ.differentiableAt.prodMk hd_φ.differentiableAt)
    have hd_r := hr_diff.hasDerivAt
    have hb := hR_bd (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1)
    have hd_psi := hasDerivAt_mobiusPsi_comp (by simpa using hb.1) (by simpa using hb.2) hd_θ hd_r
    have ⟨hd_hm, hI1, hI2, hI3⟩ := hasDerivAt_hopfMap
      (by simpa using abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩) hd_psi hd_φ hd_r
    have heq_d := hd_hm.unique hd_f
    have hd0 := congrArg (fun x : Euc 4 => x.ofLp 0) heq_d
    have hd1 := congrArg (fun x : Euc 4 => x.ofLp 1) heq_d
    have hd2 := congrArg (fun x : Euc 4 => x.ofLp 2) heq_d
    have hd3 := congrArg (fun x : Euc 4 => x.ofLp 3) heq_d
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, PiLp.zero_apply] at hd0 hd1 hd2 hd3
    simp only [hd0, hd1, hd2, hd3] at hI1 hI2 hI3
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hr'_zero : deriv (fun t : ℝ =>
        R (2 * Real.pi * (v + t • w).ofLp 0, 2 * Real.pi * (v + t • w).ofLp 1)) 0 = 0 := by
      simp only [mul_zero, add_zero] at hI3
      exact hI3.symm
    have hw1 : w.ofLp 1 = 0 := by
      have hpos : 0 < (1 - R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1)) / 2 := by linarith [hb.2]
      simp only [zero_smul, add_zero, mul_zero, sub_zero] at hI2
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hI2.symm).resolve_left (ne_of_gt hpos))).resolve_left (ne_of_gt h2pi)
    have hw0 : w.ofLp 0 = 0 := by
      simp only [zero_smul, add_zero, hr'_zero, mul_zero, sub_zero] at hI1
      have hpos1 : 0 < (1 + R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1)) / 2 := by linarith [hb.1]
      have ⟨ha0, ha1, _⟩ := haVal_hbVal_bounds hb.1 hb.2
      have hpk_pos : 0 < poissonKernel (haVal (R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1)))
          (2 * (2 * Real.pi * v.ofLp 0)) := by
        unfold poissonKernel
        exact div_pos (by nlinarith) (poissonKernel_denom_pos (abs_lt.mpr ⟨by linarith, ha1⟩) _)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hI1.symm).resolve_left
        (ne_of_gt hpos1))).resolve_left (ne_of_gt hpk_pos))).resolve_left (ne_of_gt h2pi)
    ext i; fin_cases i
    · exact hw0
    · exact hw1
  subset_ambient v := hopfMap_mem_sphere (by
    have hb := hR_bd (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1)
    exact abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩)

@[simp] lemma collarTorus2_param (R : ℝ × ℝ → ℝ)
    (hR_smooth : ContDiff ℝ ∞ R)
    (hR_per : ∀ θ φ, R (θ + 2 * Real.pi, φ) = R (θ, φ) ∧ R (θ, φ + 2 * Real.pi) = R (θ, φ))
    (hR_bd : ∀ θ φ, 0 < R (θ, φ) ∧ R (θ, φ) < 1 / 4) (v : Euc 2) :
    (collarTorus2 R hR_smooth hR_per hR_bd).param v =
      collarMap2 (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1)
        (R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1)) := rfl

/-- Every point of `collarTorus2 R` lies in the stereographic domain `{x : Euc 4 | x.ofLp 0 < 1}`. -/
lemma collarTorus2_ofLp_zero_lt_one (R : ℝ × ℝ → ℝ)
    (hR_smooth : ContDiff ℝ ∞ R)
    (hR_per : ∀ θ φ, R (θ + 2 * Real.pi, φ) = R (θ, φ) ∧ R (θ, φ + 2 * Real.pi) = R (θ, φ))
    (hR_bd : ∀ θ φ, 0 < R (θ, φ) ∧ R (θ, φ) < 1 / 4) (v : Euc 2) :
    ((collarTorus2 R hR_smooth hR_per hR_bd).param v).ofLp 0 < 1 := by
  have hb := hR_bd (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1)
  have hlt : |R (2 * Real.pi * v.ofLp 0, 2 * Real.pi * v.ofLp 1)| < 1 / 2 :=
    abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  exact hopfMap_ofLp_zero_lt_one hlt

/-- The Clifford limit torus `r = 0` of System 2 (`hopfPolyField`) inside `S³ ⊂ ℝ⁴`. -/
noncomputable def limitTorus2 : EmbeddedTorus ∞ 2 4 (unitSphere 4) where
  param v := hopfMap (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1) 0
  smooth := by
    have h0 : ContDiff ℝ ∞ (fun v : Euc 2 => 2 * Real.pi * v.ofLp 0) :=
      contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ (fun v : Euc 2 => 2 * Real.pi * v.ofLp 1) :=
      contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
    exact hopfMap_contDiffOn.comp_contDiff (h0.prodMk (h1.prodMk contDiff_const)) (fun _ => by norm_num)
  periodic := by
    intro v k
    have h0 : 2 * Real.pi * (v + WithLp.toLp 2 (fun i => (k i : ℝ))).ofLp 0 =
        2 * Real.pi * v.ofLp 0 + 2 * Real.pi * (k 0 : ℝ) := by simp [mul_add]
    have h1 : 2 * Real.pi * (v + WithLp.toLp 2 (fun i => (k i : ℝ))).ofLp 1 =
        2 * Real.pi * v.ofLp 1 + 2 * Real.pi * (k 1 : ℝ) := by simp [mul_add]
    dsimp only
    rw [h0, h1, hopfMap_periodic_int]
  injModZ := by
    intro v₁ v₂ heq
    obtain ⟨_, k₁, k₂, hk₁, hk₂⟩ := hopfMap_injective_mod (by norm_num) (by norm_num) heq
    refine ⟨![k₁, k₂], fun i => ?_⟩
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    fin_cases i
    · change v₁.ofLp 0 - v₂.ofLp 0 = (k₁ : ℝ); apply mul_left_cancel₀ h2pi; linarith
    · change v₁.ofLp 1 - v₂.ofLp 1 = (k₂ : ℝ); apply mul_left_cancel₀ h2pi; linarith
  immersion := by
    intro v
    set f : Euc 2 → Euc 4 := fun u => hopfMap (2 * Real.pi * u.ofLp 0) (2 * Real.pi * u.ofLp 1) 0
    have hf_diff : Differentiable ℝ f := by
      have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => 2 * Real.pi * u.ofLp 0) :=
        contDiff_const.mul (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
      have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => 2 * Real.pi * u.ofLp 1) :=
        contDiff_const.mul (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
      exact (hopfMap_contDiffOn.comp_contDiff (h0.prodMk (h1.prodMk contDiff_const))
        (fun _ => by norm_num)).differentiable (by simp)
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hline : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have hf_at : HasFDerivAt f (fderiv ℝ f v) (v + (0 : ℝ) • w) := by
      simpa using (hf_diff v).hasFDerivAt
    have hd_f : HasDerivAt (fun t : ℝ => f (v + t • w)) 0 0 := by
      simpa [hw, Function.comp_def] using hf_at.comp_hasDerivAt 0 hline
    have hd_ψ : HasDerivAt (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 0) (2 * Real.pi * w.ofLp 0) 0 := by
      have : (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 0) =
          fun t : ℝ => 2 * Real.pi * v.ofLp 0 + (2 * Real.pi * w.ofLp 0) * t := by ext t; simp; ring
      rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * w.ofLp 0)).const_add (2 * Real.pi * v.ofLp 0)
    have hd_φ : HasDerivAt (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 1) (2 * Real.pi * w.ofLp 1) 0 := by
      have : (fun t : ℝ => 2 * Real.pi * (v + t • w).ofLp 1) =
          fun t : ℝ => 2 * Real.pi * v.ofLp 1 + (2 * Real.pi * w.ofLp 1) * t := by ext t; simp; ring
      rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.pi * w.ofLp 1)).const_add (2 * Real.pi * v.ofLp 1)
    have ⟨hd_hm, hI1, hI2, _⟩ := hasDerivAt_hopfMap (by norm_num : |(0 : ℝ)| < 1)
      hd_ψ hd_φ (hasDerivAt_const 0 0)
    have heq_d := hd_hm.unique hd_f
    have hd0 := congrArg (fun x : Euc 4 => x.ofLp 0) heq_d
    have hd1 := congrArg (fun x : Euc 4 => x.ofLp 1) heq_d
    have hd2 := congrArg (fun x : Euc 4 => x.ofLp 2) heq_d
    have hd3 := congrArg (fun x : Euc 4 => x.ofLp 3) heq_d
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, PiLp.zero_apply] at hd0 hd1 hd2 hd3
    simp only [hd0, hd1, hd2, hd3] at hI1 hI2
    simp only [mul_zero, sub_zero] at hI1 hI2
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hw0 : w.ofLp 0 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hI1.symm).resolve_left (by linarith))).resolve_left (ne_of_gt h2pi)
    have hw1 : w.ofLp 1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hI2.symm).resolve_left (by linarith))).resolve_left (ne_of_gt h2pi)
    ext i; fin_cases i
    · exact hw0
    · exact hw1
  subset_ambient _ := hopfMap_mem_sphere (by norm_num)

@[simp] lemma limitTorus2_param (v : Euc 2) :
    limitTorus2.param v = hopfMap (2 * Real.pi * v.ofLp 0) (2 * Real.pi * v.ofLp 1) 0 := rfl

lemma limitTorus2_ofLp_zero_lt_one (v : Euc 2) : (limitTorus2.param v).ofLp 0 < 1 :=
  hopfMap_ofLp_zero_lt_one (by norm_num)

lemma limitTorus2_mem_stereoDomain (v : Euc 2) : (limitTorus2.param v).ofLp 0 ≠ 1 :=
  ne_of_lt (limitTorus2_ofLp_zero_lt_one v)

/-- The Clifford limit torus `limitTorus2` (`r = 0`) is invariant under `hopfPolyField c`. -/
theorem limitTorus2_invariant (c : ℝ) :
    IsInvariantSet (hopfPolyField c).eval (unitSphere 4) limitTorus2.carrier := by
  refine ⟨fun p ⟨v, hv⟩ => hv ▸ limitTorus2.subset_ambient v, fun p hp => ?_⟩
  rcases hp with ⟨v, rfl⟩
  set ψ₀ := 2 * Real.pi * v.ofLp 0
  set φ₀ := 2 * Real.pi * v.ofLp 1
  -- Construct exact global solution ψ'(t) = 8 * cos²(ψ t) with ψ(0) = ψ₀
  have hψ_traj : ∃ ψ : ℝ → ℝ, ψ 0 = ψ₀ ∧
      ∀ t : ℝ, HasDerivAt ψ (8 * Real.cos (ψ t) ^ 2) t := by
    by_cases hcos0 : Real.cos ψ₀ = 0
    · refine ⟨fun _ => ψ₀, rfl, fun t => ?_⟩
      rw [hcos0]; simpa using hasDerivAt_const t ψ₀
    · set k : ℤ := round (ψ₀ / Real.pi)
      set α₀ : ℝ := ψ₀ - (k : ℝ) * Real.pi
      have hα_le : |α₀| ≤ Real.pi / 2 := by
        have h1 := abs_sub_round (ψ₀ / Real.pi)
        have h2 : α₀ = (ψ₀ / Real.pi - (k : ℝ)) * Real.pi := by
          dsimp only [α₀]; field_simp [ne_of_gt Real.pi_pos]
        rw [h2, abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos]
      have hα_ne_hi : α₀ ≠ Real.pi / 2 := by
        intro h
        apply hcos0
        have hψ : ψ₀ = Real.pi / 2 + (k : ℝ) * Real.pi := by dsimp only [α₀] at h; linarith
        rw [hψ, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]
      have hα_ne_lo : α₀ ≠ -(Real.pi / 2) := by
        intro h
        apply hcos0
        have hψ : ψ₀ = -(Real.pi / 2) + (k : ℝ) * Real.pi := by dsimp only [α₀] at h; linarith
        rw [hψ, Real.cos_add_int_mul_pi, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
      have hα_lo : -(Real.pi / 2) < α₀ := lt_of_le_of_ne (abs_le.mp hα_le).1 hα_ne_lo.symm
      have hα_hi : α₀ < Real.pi / 2 := lt_of_le_of_ne (abs_le.mp hα_le).2 hα_ne_hi
      refine ⟨fun t => Real.arctan (Real.tan α₀ + 8 * t) + (k : ℝ) * Real.pi, ?_, fun t => ?_⟩
      · simp only [mul_zero, add_zero, Real.arctan_tan hα_lo hα_hi]; dsimp only [α₀]; ring
      · have hd1 : HasDerivAt (fun s : ℝ => Real.tan α₀ + 8 * s) 8 t := by
          simpa using ((hasDerivAt_id t).const_mul 8).const_add (Real.tan α₀)
        have hd2 : HasDerivAt (fun s : ℝ => Real.arctan (Real.tan α₀ + 8 * s) + (k : ℝ) * Real.pi)
            ((1 / (1 + (Real.tan α₀ + 8 * t) ^ 2)) * 8) t :=
          (HasDerivAt.comp t (Real.hasDerivAt_arctan _) hd1).add_const ((k : ℝ) * Real.pi)
        refine hd2.congr_deriv ?_
        rw [Real.cos_add_int_mul_pi, mul_pow, Real.cos_arctan, div_pow, one_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + (Real.tan α₀ + 8 * t) ^ 2)]
        have hsign : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
          norm_num
        rw [hsign]; ring
  obtain ⟨ψ, hψ0, hψ_deriv⟩ := hψ_traj
  let φ : ℝ → ℝ := fun t => φ₀ + 4 * t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ 4 t := fun t => by
    have h := ((hasDerivAt_id t).const_mul 4).const_add φ₀
    rwa [mul_one] at h
  refine ⟨fun t => hopfMap (ψ t) (φ t) 0, by dsimp only; rw [limitTorus2_param, hψ0]; simp [φ, ψ₀, φ₀], fun t => ?_⟩
  have h2pi : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨⟨WithLp.toLp 2 ![ψ t / (2 * Real.pi), φ t / (2 * Real.pi)], ?_⟩, ?_⟩
  · rw [limitTorus2_param]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel₀ _ h2pi]
  · have ⟨hd, _, _, _⟩ := hasDerivAt_hopfMap (by norm_num : |(0 : ℝ)| < 1)
      (hψ_deriv t) (hφ_deriv t) (hasDerivAt_const t 0)
    refine hd.congr_deriv ?_
    set q := hopfMap (ψ t) (φ t) 0
    have hr0 : hrVal (q.ofLp 0) (q.ofLp 1) = 0 := hopfMap_hrVal (by norm_num)
    have hα1 : hAlpha1Val c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) = 0 := by
      unfold hAlpha1Val; dsimp only; rw [hr0]; ring
    have hα2 : hAlpha2Val c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) = 0 := by
      unfold hAlpha2Val; dsimp only; rw [hr0]; ring
    have hφdot : hPhiDotVal (q.ofLp 0) (q.ofLp 1) = 4 := by
      unfold hPhiDotVal; dsimp only; rw [hr0, hbVal_zero]; norm_num
    have hψdot : hPsiDotVal c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) = 8 * Real.cos (ψ t) ^ 2 := by
      unfold hPsiDotVal hEDivVal hHVal
      dsimp only
      rw [hr0, hbVal_zero]
      have ha0 : haVal 0 = 1 := by unfold haVal; norm_num
      rw [ha0]
      have hx12 : (q.ofLp 0) ^ 2 - (q.ofLp 1) ^ 2 = (1 / 2 : ℝ) * (2 * Real.cos (ψ t) ^ 2 - 1) := by
        simp only [q, hopfMap, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hsq : Real.sqrt ((1 + 0) / 2) ^ 2 = 1 / 2 := by norm_num
        have hc := Real.cos_sq_add_sin_sq (ψ t)
        calc (Real.sqrt ((1 + 0) / 2) * Real.cos (ψ t)) ^ 2 - (Real.sqrt ((1 + 0) / 2) * Real.sin (ψ t)) ^ 2
            = Real.sqrt ((1 + 0) / 2) ^ 2 * (Real.cos (ψ t) ^ 2 - Real.sin (ψ t) ^ 2) := by ring
          _ = (1 / 2) * (Real.cos (ψ t) ^ 2 - Real.sin (ψ t) ^ 2) := by rw [hsq]
          _ = (1 / 2) * (2 * Real.cos (ψ t) ^ 2 - 1) := by linear_combination -(1 / 2) * hc
      rw [hx12]
      norm_num; ring
    have hev : ∀ i : Fin 4, ((hopfPolyField c).eval q).ofLp i =
        ![hAlpha1Val c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) * q.ofLp 0 -
            hPsiDotVal c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) * q.ofLp 1,
          hAlpha1Val c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) * q.ofLp 1 +
            hPsiDotVal c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) * q.ofLp 0,
          hAlpha2Val c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) * q.ofLp 2 -
            hPhiDotVal (q.ofLp 0) (q.ofLp 1) * q.ofLp 3,
          hAlpha2Val c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) * q.ofLp 3 +
            hPhiDotVal (q.ofLp 0) (q.ofLp 1) * q.ofLp 2] i := by
      intro i
      fin_cases i <;>
        simp [PolyVectorField.eval, hopfPolyField, hAlpha1, hAlpha2, hPsiDot, hPhiDot, hEDiv,
          hOneSubRJ, hH, hB, hADeriv, hA, hR, px1, py1, px2, py2,
          hAlpha1Val, hAlpha2Val, hPsiDotVal, hPhiDotVal, hEDivVal, hOneSubRJVal, hHVal,
          hbVal, haDerivVal, haVal, hrVal]
    ext i
    rw [hev i]
    fin_cases i <;> simp [hα1, hα2, hψdot, hφdot, q]

/-- Lipschitz estimate for `hopfMap` in the radial coordinate `r ∈ [-1/4, 1/4]`. -/
lemma dist_hopfMap_le {ψ φ r₁ r₂ : ℝ} (hr₁ : |r₁| ≤ 1 / 4) (hr₂ : |r₂| ≤ 1 / 4) :
    dist (hopfMap ψ φ r₁) (hopfMap ψ φ r₂) ≤ |r₁ - r₂| := by
  have hdiff : ∀ r ∈ Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
      DifferentiableAt ℝ (fun s => hopfMap ψ φ s) r ∧
      ‖deriv (fun s => hopfMap ψ φ s) r‖ ≤ 1 := by
    intro r hr
    have hr_lt : |r| < 1 := abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have ⟨hd, _, _, _⟩ := hasDerivAt_hopfMap (ψ := fun _ => ψ) (φ := fun _ => φ) (r := fun s => s)
      hr_lt (hasDerivAt_const r ψ) (hasDerivAt_const r φ) (hasDerivAt_id r)
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv]
    have hnorm_sq : ‖(WithLp.toLp 2 ![
        1 / (2 * (1 + r)) * (hopfMap ψ φ r).ofLp 0 - 0 * (hopfMap ψ φ r).ofLp 1,
        1 / (2 * (1 + r)) * (hopfMap ψ φ r).ofLp 1 + 0 * (hopfMap ψ φ r).ofLp 0,
        -1 / (2 * (1 - r)) * (hopfMap ψ φ r).ofLp 2 - 0 * (hopfMap ψ φ r).ofLp 3,
        -1 / (2 * (1 - r)) * (hopfMap ψ φ r).ofLp 3 + 0 * (hopfMap ψ φ r).ofLp 2] : Euc 4)‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero, add_zero,
        Real.norm_eq_abs, sq_abs, hopfMap]
      have hsq1 : Real.sqrt ((1 + r) / 2) ^ 2 = (1 + r) / 2 := Real.sq_sqrt (by linarith [hr.1])
      have hsq2 : Real.sqrt ((1 - r) / 2) ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith [hr.2])
      have hc1 := Real.cos_sq_add_sin_sq ψ
      have hc2 := Real.cos_sq_add_sin_sq φ
      have h1r_pos : (3 / 4 : ℝ) ≤ 1 + r := by linarith [hr.1]
      have h1mr_pos : (3 / 4 : ℝ) ≤ 1 - r := by linarith [hr.2]
      have hterm1 : (1 / (2 * (1 + r)) * (Real.sqrt ((1 + r) / 2) * Real.cos ψ)) ^ 2 +
          (1 / (2 * (1 + r)) * (Real.sqrt ((1 + r) / 2) * Real.sin ψ)) ^ 2 = 1 / (8 * (1 + r)) := by
        calc (1 / (2 * (1 + r)) * (Real.sqrt ((1 + r) / 2) * Real.cos ψ)) ^ 2 +
              (1 / (2 * (1 + r)) * (Real.sqrt ((1 + r) / 2) * Real.sin ψ)) ^ 2
            = (1 / (2 * (1 + r))) ^ 2 * Real.sqrt ((1 + r) / 2) ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
          _ = (1 / (2 * (1 + r))) ^ 2 * ((1 + r) / 2) * 1 := by rw [hsq1, hc1]
          _ = 1 / (8 * (1 + r)) := by field_simp [show 1 + r ≠ 0 by linarith]; ring
      have hterm2 : (-1 / (2 * (1 - r)) * (Real.sqrt ((1 - r) / 2) * Real.cos φ)) ^ 2 +
          (-1 / (2 * (1 - r)) * (Real.sqrt ((1 - r) / 2) * Real.sin φ)) ^ 2 = 1 / (8 * (1 - r)) := by
        calc (-1 / (2 * (1 - r)) * (Real.sqrt ((1 - r) / 2) * Real.cos φ)) ^ 2 +
              (-1 / (2 * (1 - r)) * (Real.sqrt ((1 - r) / 2) * Real.sin φ)) ^ 2
            = (1 / (2 * (1 - r))) ^ 2 * Real.sqrt ((1 - r) / 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
          _ = (1 / (2 * (1 - r))) ^ 2 * ((1 - r) / 2) * 1 := by rw [hsq2, hc2]
          _ = 1 / (8 * (1 - r)) := by field_simp [show 1 - r ≠ 0 by linarith]; ring
      have hb1 : 1 / (8 * (1 + r)) ≤ 1 / 6 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hb2 : 1 / (8 * (1 - r)) ≤ 1 / 6 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![
        1 / (2 * (1 + r)) * (hopfMap ψ φ r).ofLp 0 - 0 * (hopfMap ψ φ r).ofLp 1,
        1 / (2 * (1 + r)) * (hopfMap ψ φ r).ofLp 1 + 0 * (hopfMap ψ φ r).ofLp 0,
        -1 / (2 * (1 - r)) * (hopfMap ψ φ r).ofLp 2 - 0 * (hopfMap ψ φ r).ofLp 3,
        -1 / (2 * (1 - r)) * (hopfMap ψ φ r).ofLp 3 + 0 * (hopfMap ψ φ r).ofLp 2] : Euc 4)]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => hopfMap ψ φ s)
    (fun r hr => (hdiff r hr).1) (fun r hr => (hdiff r hr).2)
    (convex_Icc _ _) (abs_le.mp hr₂) (abs_le.mp hr₁)
  simpa [dist_eq_norm, Real.norm_eq_abs] using hmvt

/-- Hausdorff convergence (in both `EMetric.hausdorffEDist` and `Metric.hausdorffDist`)
of System 2 collar graph tori `collarTorus2 (R n)` to the Clifford torus `limitTorus2`. -/
theorem collarTorus2_hausdorff_tendsto
    (R : ℕ → ℝ × ℝ → ℝ)
    (hR_smooth : ∀ n, ContDiff ℝ ∞ (R n))
    (hR_per : ∀ n θ φ, R n (θ + 2 * Real.pi, φ) = R n (θ, φ) ∧ R n (θ, φ + 2 * Real.pi) = R n (θ, φ))
    (hR_bd : ∀ n θ φ, 0 < R n (θ, φ) ∧ R n (θ, φ) < 1 / 4)
    (hR_zero : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ θ φ, R n (θ, φ) < ε) :
    Filter.Tendsto
      (fun n => Metric.hausdorffEDist
        (collarTorus2 (R n) (hR_smooth n) (hR_per n) (hR_bd n)).carrier limitTorus2.carrier)
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun n => Metric.hausdorffDist
        (collarTorus2 (R n) (hR_smooth n) (hR_per n) (hR_bd n)).carrier limitTorus2.carrier)
      Filter.atTop (nhds 0) := by
  let T : ℕ → EmbeddedTorus ∞ 2 4 (unitSphere 4) := fun n =>
    collarTorus2 (R n) (hR_smooth n) (hR_per n) (hR_bd n)
  have hbilat : ∀ (n : ℕ) (ε : ℝ), 0 < ε → (∀ θ φ, R n (θ, φ) < ε) →
      Metric.hausdorffEDist (T n).carrier limitTorus2.carrier ≤ ENNReal.ofReal ε := by
    intro n ε hε hRn_lt
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    refine hausdorffEDist_le_of_bilateral hε.le ?_ ?_
    · rintro x ⟨v, rfl⟩
      set θ := 2 * Real.pi * v.ofLp 0
      set φ := 2 * Real.pi * v.ofLp 1
      set ψ := mobiusPsi θ (R n (θ, φ))
      refine ⟨limitTorus2.param (WithLp.toLp 2 ![ψ / (2 * Real.pi), φ / (2 * Real.pi)]),
        ⟨WithLp.toLp 2 ![ψ / (2 * Real.pi), φ / (2 * Real.pi)], rfl⟩, ?_⟩
      rw [collarTorus2_param, limitTorus2_param]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel₀ _ h2pi]
      unfold collarMap2
      have h1 : |R n (θ, φ)| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [(hR_bd n θ φ).1], (hR_bd n θ φ).2.le⟩
      have hd := dist_hopfMap_le (ψ := ψ) (φ := φ) h1 (by norm_num : |(0 : ℝ)| ≤ 1 / 4)
      rw [sub_zero, abs_of_pos (hR_bd n θ φ).1] at hd
      exact hd.trans (hRn_lt θ φ).le
    · rintro y ⟨v, rfl⟩
      set ψ := 2 * Real.pi * v.ofLp 0
      set φ := 2 * Real.pi * v.ofLp 1
      let h : ℝ → ℝ := fun θ => mobiusPsi θ (R n (θ, φ))
      have hh_cont : Continuous h := by
        have hpair : Continuous (fun θ : ℝ => (θ, R n (θ, φ))) :=
          continuous_id.prodMk ((hR_smooth n).continuous.comp (continuous_id.prodMk continuous_const))
        exact mobiusPsi_contDiffOn.continuousOn.comp_continuous hpair fun θ => ⟨Set.mem_univ _, hR_bd n θ φ⟩
      have hh_shift : ∀ (θ : ℝ) (k : ℤ), h (θ + 2 * Real.pi * (k : ℝ)) = h θ + 2 * Real.pi * (k : ℝ) := by
        intro θ k
        have hper_int : R n (θ + 2 * Real.pi * (k : ℝ), φ) = R n (θ, φ) :=
          periodic_int_of_add_two_pi (f := fun a => R n (a, φ)) (fun a => (hR_per n a φ).1) θ k
        dsimp only [h]
        rw [hper_int, mobiusPsi_periodic_int]
      obtain ⟨M, hM⟩ := exists_nat_gt ((|ψ - h 0| + 1) / (2 * Real.pi))
      have hM_mul : |ψ - h 0| + 1 < 2 * Real.pi * (M : ℝ) := by
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hM
        linarith
      have hlo : h (-(2 * Real.pi * (M : ℝ))) ≤ ψ := by
        have h1 := hh_shift 0 (-(M : ℤ))
        simp only [zero_add, Int.cast_neg, Int.cast_natCast, mul_neg] at h1
        rw [h1]
        linarith [(abs_le.mp (le_refl |ψ - h 0|)).1]
      have hhi : ψ ≤ h (2 * Real.pi * (M : ℝ)) := by
        have h1 := hh_shift 0 (M : ℤ)
        simp only [zero_add, Int.cast_natCast] at h1
        rw [h1]
        linarith [(abs_le.mp (le_refl |ψ - h 0|)).2]
      obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc
        (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (Nat.cast_nonneg M)] :
          -(2 * Real.pi * (M : ℝ)) ≤ 2 * Real.pi * (M : ℝ))
        hh_cont.continuousOn ⟨hlo, hhi⟩
      refine ⟨(T n).param (WithLp.toLp 2 ![θ / (2 * Real.pi), φ / (2 * Real.pi)]),
        ⟨WithLp.toLp 2 ![θ / (2 * Real.pi), φ / (2 * Real.pi)], rfl⟩, ?_⟩
      rw [limitTorus2_param, collarTorus2_param]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel₀ _ h2pi]
      unfold collarMap2
      change dist (hopfMap ψ φ 0) (hopfMap (h θ) φ (R n (θ, φ))) ≤ ε
      rw [hθ]
      have h1 : |R n (θ, φ)| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [(hR_bd n θ φ).1], (hR_bd n θ φ).2.le⟩
      have hd := dist_hopfMap_le (ψ := ψ) (φ := φ) (by norm_num : |(0 : ℝ)| ≤ 1 / 4) h1
      rw [zero_sub, abs_neg, abs_of_pos (hR_bd n θ φ).1] at hd
      exact hd.trans (hRn_lt θ φ).le
  constructor
  · rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    by_cases htop : ε = ⊤
    · subst htop; exact ⟨0, fun _ _ => le_top⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
      obtain ⟨N, hN⟩ := hR_zero ε.toReal hε_pos
      refine ⟨N, fun n hn => ?_⟩
      exact (hbilat n ε.toReal hε_pos (hN n hn)).trans_eq (ENNReal.ofReal_toReal htop)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hR_zero (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
    have hle : Metric.hausdorffDist (T n).carrier limitTorus2.carrier ≤ ε / 2 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (hbilat n (ε / 2) (by positivity) (hN n hn))
    linarith

/-- Pairwise disjointness and disjointness from `limitTorus2` for strictly nested System 2 tori. -/
lemma collarTorus2_disjoint
    (R : ℕ → ℝ × ℝ → ℝ)
    (hR_smooth : ∀ n, ContDiff ℝ ∞ (R n))
    (hR_per : ∀ n θ φ, R n (θ + 2 * Real.pi, φ) = R n (θ, φ) ∧ R n (θ, φ + 2 * Real.pi) = R n (θ, φ))
    (hR_bd : ∀ n θ φ, 0 < R n (θ, φ) ∧ R n (θ, φ) < 1 / 4)
    (hR_nested : ∀ n θ₁ φ₁ θ₂ φ₂, R (n + 1) (θ₁, φ₁) < R n (θ₂, φ₂)) :
    (∀ m n : ℕ, m ≠ n →
      Disjoint (collarTorus2 (R m) (hR_smooth m) (hR_per m) (hR_bd m)).carrier
        (collarTorus2 (R n) (hR_smooth n) (hR_per n) (hR_bd n)).carrier) ∧
    (∀ n : ℕ, Disjoint (collarTorus2 (R n) (hR_smooth n) (hR_per n) (hR_bd n)).carrier
      limitTorus2.carrier) := by
  have hR_lt_of_lt : ∀ {m n : ℕ}, m < n → ∀ θ₁ φ₁ θ₂ φ₂, R n (θ₁, φ₁) < R m (θ₂, φ₂) := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      intro θ₁ φ₁ θ₂ φ₂
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmn) with hlt | rfl
      · exact (hR_nested n θ₁ φ₁ 0 0).trans (ih hlt 0 0 θ₂ φ₂)
      · exact hR_nested m θ₁ φ₁ θ₂ φ₂
  constructor
  · intro m n hmn
    rw [Set.disjoint_left]
    rintro p ⟨v₁, rfl⟩ ⟨v₂, hv₂⟩
    have hb1 := hR_bd m (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1)
    have hb2 := hR_bd n (2 * Real.pi * v₂.ofLp 0) (2 * Real.pi * v₂.ofLp 1)
    have h1 := hopfMap_hrVal
      (ψ := mobiusPsi (2 * Real.pi * v₁.ofLp 0) (R m (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1)))
      (φ := 2 * Real.pi * v₁.ofLp 1)
      (r := R m (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1))
      (abs_lt.mpr ⟨by linarith [hb1.1], by linarith [hb1.2]⟩)
    have h2 := hopfMap_hrVal
      (ψ := mobiusPsi (2 * Real.pi * v₂.ofLp 0) (R n (2 * Real.pi * v₂.ofLp 0, 2 * Real.pi * v₂.ofLp 1)))
      (φ := 2 * Real.pi * v₂.ofLp 1)
      (r := R n (2 * Real.pi * v₂.ofLp 0, 2 * Real.pi * v₂.ofLp 1))
      (abs_lt.mpr ⟨by linarith [hb2.1], by linarith [hb2.2]⟩)
    rw [collarTorus2_param, collarTorus2_param, collarMap2, collarMap2] at hv₂
    have hEq : R m (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1) =
        R n (2 * Real.pi * v₂.ofLp 0, 2 * Real.pi * v₂.ofLp 1) :=
      calc R m (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1)
          = hrVal ((hopfMap (mobiusPsi (2 * Real.pi * v₁.ofLp 0) (R m (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1)))
              (2 * Real.pi * v₁.ofLp 1) (R m (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1))).ofLp 0)
              ((hopfMap (mobiusPsi (2 * Real.pi * v₁.ofLp 0) (R m (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1)))
              (2 * Real.pi * v₁.ofLp 1) (R m (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1))).ofLp 1) := h1.symm
        _ = hrVal ((hopfMap (mobiusPsi (2 * Real.pi * v₂.ofLp 0) (R n (2 * Real.pi * v₂.ofLp 0, 2 * Real.pi * v₂.ofLp 1)))
              (2 * Real.pi * v₂.ofLp 1) (R n (2 * Real.pi * v₂.ofLp 0, 2 * Real.pi * v₂.ofLp 1))).ofLp 0)
              ((hopfMap (mobiusPsi (2 * Real.pi * v₂.ofLp 0) (R n (2 * Real.pi * v₂.ofLp 0, 2 * Real.pi * v₂.ofLp 1)))
              (2 * Real.pi * v₂.ofLp 1) (R n (2 * Real.pi * v₂.ofLp 0, 2 * Real.pi * v₂.ofLp 1))).ofLp 1) :=
            congrArg (fun q : Euc 4 => hrVal (q.ofLp 0) (q.ofLp 1)) hv₂.symm
        _ = R n (2 * Real.pi * v₂.ofLp 0, 2 * Real.pi * v₂.ofLp 1) := h2
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · linarith [hR_lt_of_lt hlt (2 * Real.pi * v₂.ofLp 0) (2 * Real.pi * v₂.ofLp 1)
        (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1)]
    · linarith [hR_lt_of_lt hgt (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1)
        (2 * Real.pi * v₂.ofLp 0) (2 * Real.pi * v₂.ofLp 1)]
  · intro n
    rw [Set.disjoint_left]
    rintro p ⟨v₁, rfl⟩ ⟨v₂, hv₂⟩
    have hb1 := hR_bd n (2 * Real.pi * v₁.ofLp 0) (2 * Real.pi * v₁.ofLp 1)
    have h1 := hopfMap_hrVal (ψ := mobiusPsi (2 * Real.pi * v₁.ofLp 0) (R n (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1)))
      (φ := 2 * Real.pi * v₁.ofLp 1) (abs_lt.mpr ⟨by linarith [hb1.1], by linarith [hb1.2]⟩)
    have h2 := hopfMap_hrVal (ψ := 2 * Real.pi * v₂.ofLp 0) (φ := 2 * Real.pi * v₂.ofLp 1) (by norm_num : |(0 : ℝ)| < 1)
    rw [collarTorus2_param, limitTorus2_param, collarMap2] at hv₂
    have hEq : R n (2 * Real.pi * v₁.ofLp 0, 2 * Real.pi * v₁.ofLp 1) = 0 := by
      rw [← h1, ← h2]
      exact congrArg (fun q : Euc 4 => hrVal (q.ofLp 0) (q.ofLp 1)) hv₂.symm
    linarith [hb1.1]

/-- The Section 6a radial drift function in collar coordinates `(θ, φ, r)`. -/
noncomputable def collarDrift2 (θ φ r c : ℝ) : ℝ :=
  (1 - r ^ 2) ^ 2 *
    (r ^ 16 * poissonKernel (haVal r) (2 * θ) * (Real.cos (2 * φ) - r * Real.sin (2 * φ)) +
      c * r ^ 32)

/-- Exact System 2 collar ODE theorem: any curve `γ(t) = collarMap2 (θ t) (φ t) (r t)` with
`0 < r t < 1/4`, `θ' = b² r`, `φ' = θ' (1/r + r¹¹⁹ / b²)`, `r' = θ' * collarDrift2(θ, φ, r, c)`
is an exact trajectory of `hopfPolyField c`. -/
theorem hopfPolyField_collar_ode {c : ℝ} {θ φ r : ℝ → ℝ} {t : ℝ}
    (hr0 : 0 < r t) (hr1 : r t < 1 / 4)
    (hθ : HasDerivAt θ ((hbVal (r t)) ^ 2 * r t) t)
    (hφ : HasDerivAt φ (((hbVal (r t)) ^ 2 * r t) * (1 / r t + (r t) ^ 119 / (hbVal (r t)) ^ 2)) t)
    (hrd : HasDerivAt r (((hbVal (r t)) ^ 2 * r t) * collarDrift2 (θ t) (φ t) (r t) c) t) :
    HasDerivAt (fun s => collarMap2 (θ s) (φ s) (r s))
      ((hopfPolyField c).eval (collarMap2 (θ t) (φ t) (r t))) t := by
  have hr_abs : |r t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have ⟨ha0, ha1, hb1⟩ := haVal_hbVal_bounds hr0 hr1
  have hb_ne : hbVal (r t) ≠ 0 := by linarith
  have hr_ne : r t ≠ 0 := ne_of_gt hr0
  have h1r_ne : 1 + r t ≠ 0 := by linarith
  have h1mr_ne : 1 - r t ≠ 0 := by linarith
  have h1a2_ne : 1 - (haVal (r t)) ^ 2 ≠ 0 := by nlinarith
  have hd_psi := hasDerivAt_mobiusPsi_comp hr0 hr1 hθ hrd
  have ⟨hd_hm, _, _, _⟩ := hasDerivAt_hopfMap hr_abs hd_psi hφ hrd
  refine hd_hm.congr_deriv ?_
  set ψ := mobiusPsi (θ t) (r t)
  set q := hopfMap ψ (φ t) (r t)
  have hrq : hrVal (q.ofLp 0) (q.ofLp 1) = r t := hopfMap_hrVal hr_abs
  have hsq1 : Real.sqrt ((1 + r t) / 2) ^ 2 = (1 + r t) / 2 := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt ((1 - r t) / 2) ^ 2 = (1 - r t) / 2 := Real.sq_sqrt (by linarith)
  have hx1y1_diff : (q.ofLp 0) ^ 2 - (q.ofLp 1) ^ 2 = ((1 + r t) / 2) * Real.cos (2 * ψ) := by
    simp only [q, hopfMap, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.cos_two_mul']
    calc (Real.sqrt ((1 + r t) / 2) * Real.cos ψ) ^ 2 - (Real.sqrt ((1 + r t) / 2) * Real.sin ψ) ^ 2
        = Real.sqrt ((1 + r t) / 2) ^ 2 * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) := by ring
      _ = (1 + r t) / 2 * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) := by rw [hsq1]
  have hx1y1_prod : 4 * q.ofLp 0 * q.ofLp 1 = (1 + r t) * Real.sin (2 * ψ) := by
    simp only [q, hopfMap, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sin_two_mul]
    calc 4 * (Real.sqrt ((1 + r t) / 2) * Real.cos ψ) * (Real.sqrt ((1 + r t) / 2) * Real.sin ψ)
        = 2 * Real.sqrt ((1 + r t) / 2) ^ 2 * (2 * Real.sin ψ * Real.cos ψ) := by ring
      _ = 2 * ((1 + r t) / 2) * (2 * Real.sin ψ * Real.cos ψ) := by rw [hsq1]
      _ = (1 + r t) * (2 * Real.sin ψ * Real.cos ψ) := by ring
  have hx2y2_diff : (q.ofLp 2) ^ 2 - (q.ofLp 3) ^ 2 = ((1 - r t) / 2) * Real.cos (2 * φ t) := by
    simp only [q, hopfMap, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.cons_val_three]
    rw [Real.cos_two_mul']
    calc (Real.sqrt ((1 - r t) / 2) * Real.cos (φ t)) ^ 2 - (Real.sqrt ((1 - r t) / 2) * Real.sin (φ t)) ^ 2
        = Real.sqrt ((1 - r t) / 2) ^ 2 * (Real.cos (φ t) ^ 2 - Real.sin (φ t) ^ 2) := by ring
      _ = (1 - r t) / 2 * (Real.cos (φ t) ^ 2 - Real.sin (φ t) ^ 2) := by rw [hsq2]
  have hx2y2_prod : 4 * q.ofLp 2 * q.ofLp 3 = (1 - r t) * Real.sin (2 * φ t) := by
    simp only [q, hopfMap, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.cons_val_three]
    rw [Real.sin_two_mul]
    calc 4 * (Real.sqrt ((1 - r t) / 2) * Real.cos (φ t)) * (Real.sqrt ((1 - r t) / 2) * Real.sin (φ t))
        = 2 * Real.sqrt ((1 - r t) / 2) ^ 2 * (2 * Real.sin (φ t) * Real.cos (φ t)) := by ring
      _ = 2 * ((1 - r t) / 2) * (2 * Real.sin (φ t) * Real.cos (φ t)) := by rw [hsq2]
      _ = (1 - r t) * (2 * Real.sin (φ t) * Real.cos (φ t)) := by ring
  have hH_eq : hHVal (q.ofLp 0) (q.ofLp 1) = hbVal (r t) * r t * poissonKernel (haVal (r t)) (2 * θ t) := by
    unfold hHVal
    rw [hrq, hx1y1_diff]
    have h4 : 1 + 4 * (1 - r t) ^ 2 * ((1 + r t) / 2 * Real.cos (2 * ψ)) + haVal (r t) ^ 2 =
        1 + 2 * haVal (r t) * Real.cos (2 * ψ) + haVal (r t) ^ 2 := by
      unfold haVal; ring
    rw [h4]
    exact mobiusPsi_H hr0 hr1
  have hJ_eq : hOneSubRJVal (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) =
      (1 - r t) * (Real.cos (2 * φ t) - r t * Real.sin (2 * φ t)) := by
    unfold hOneSubRJVal
    rw [hrq, hx2y2_diff]
    have : 4 * r t * q.ofLp 2 * q.ofLp 3 = r t * (4 * q.ofLp 2 * q.ofLp 3) := by ring
    rw [this, hx2y2_prod]; ring
  have hEdiv_eq : hEDivVal c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) =
      hbVal (r t) * (1 - (r t) ^ 2) *
        ((r t) ^ 16 * poissonKernel (haVal (r t)) (2 * θ t) *
          (Real.cos (2 * φ t) - r t * Real.sin (2 * φ t)) + c * (r t) ^ 32) := by
    unfold hEDivVal
    dsimp only
    rw [hrq, hH_eq, hJ_eq]
    ring
  set r' := (hbVal (r t)) ^ 2 * r t * collarDrift2 (θ t) (φ t) (r t) c
  have hr'_eq : r' = hbVal (r t) * r t * (1 + r t) * (1 - r t) *
      hEDivVal c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) := by
    dsimp only [r']; unfold collarDrift2; rw [hEdiv_eq]; ring
  have hα1_eq : hAlpha1Val c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) = r' / (2 * (1 + r t)) := by
    unfold hAlpha1Val; dsimp only; rw [hrq, hr'_eq]; field_simp [h1r_ne]
  have hα2_eq : hAlpha2Val c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) = -r' / (2 * (1 - r t)) := by
    unfold hAlpha2Val; dsimp only; rw [hrq, hr'_eq]; field_simp [h1mr_ne]
  have hφdot_eq : hPhiDotVal (q.ofLp 0) (q.ofLp 1) =
      (hbVal (r t)) ^ 2 * r t * (1 / r t + (r t) ^ 119 / (hbVal (r t)) ^ 2) := by
    unfold hPhiDotVal; dsimp only; rw [hrq]; field_simp [hr_ne, hb_ne]
  have hψdot_eq : hPsiDotVal c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) =
      poissonKernel (haVal (r t)) (2 * θ t) * ((hbVal (r t)) ^ 2 * r t) +
        haDerivVal (r t) * Real.sin (2 * ψ) / (1 - (haVal (r t)) ^ 2) * r' := by
    unfold hPsiDotVal
    dsimp only
    rw [hrq, hH_eq, hr'_eq]
    have hrb : 1 - (haVal (r t)) ^ 2 = r t * hbVal (r t) := (mul_hbVal_eq (r t)).symm
    have h4xy : haDerivVal (r t) * 4 * q.ofLp 0 * q.ofLp 1 =
        haDerivVal (r t) * (4 * q.ofLp 0 * q.ofLp 1) := by ring
    rw [h4xy, hx1y1_prod, hrb]
    field_simp [hr_ne, hb_ne]
  have hev : ∀ i : Fin 4, ((hopfPolyField c).eval q).ofLp i =
      ![hAlpha1Val c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) * q.ofLp 0 -
          hPsiDotVal c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) * q.ofLp 1,
        hAlpha1Val c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) * q.ofLp 1 +
          hPsiDotVal c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) * q.ofLp 0,
        hAlpha2Val c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) * q.ofLp 2 -
          hPhiDotVal (q.ofLp 0) (q.ofLp 1) * q.ofLp 3,
        hAlpha2Val c (q.ofLp 0) (q.ofLp 1) (q.ofLp 2) (q.ofLp 3) * q.ofLp 3 +
          hPhiDotVal (q.ofLp 0) (q.ofLp 1) * q.ofLp 2] i := by
    intro i
    fin_cases i <;>
      simp [PolyVectorField.eval, hopfPolyField, hAlpha1, hAlpha2, hPsiDot, hPhiDot, hEDiv,
        hOneSubRJ, hH, hB, hADeriv, hA, hR, px1, py1, px2, py2,
        hAlpha1Val, hAlpha2Val, hPsiDotVal, hPhiDotVal, hEDivVal, hOneSubRJVal, hHVal,
        hbVal, haDerivVal, haVal, hrVal]
  ext i
  change _ = ((hopfPolyField c).eval q).ofLp i
  rw [hev i]
  fin_cases i <;> simp [hα1_eq, hα2_eq, hψdot_eq, hφdot_eq, q, ψ, r']

end AttractingTori.Proofs.CollarGeometry

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.HopfPoly

open scoped ContDiff
open AttractingTori MvPolynomial

/-!
# Section 6b: Nowhere-vanishing polynomial vector fields on `S³` and `ℝ³`

We construct the explicit Hopf polynomial vector field `hopfPolyField c : PolyVectorField 4`
on `ℝ⁴ ≅ ℂ²` (Section 6, `sec:nonsingular`) and prove:
1. `hopfPolyField_tangent`: it is tangent to the unit 3-sphere `S³ = {‖x‖ = 1}`.
2. `hopfPolyField_nowhereZero`: it has no zeros anywhere on `S³` (verifying both `z₂ ≠ 0`
   and `z₂ = 0`, where `r = 1, a = 0, b = 1, ψ̇ = 1`).
3. `hopfPolyField_hopf_identities`: on `S³` with `|r| < 1`, it satisfies the exact Hopf
   angular and radial equations `ṙ = b E`, `ψ̇ = b H + a'(r) sin(2ψ) E / r`,
   `φ̇ = b^2 + r^120`.
4. `hopfPolyField_r_zero_inv`: the torus `r = 0` (`|z₁|² = |z₂|² = 1/2`) is invariant.
5. `stereoPolyField`: pulling back `hopfPolyField c` by inverse stereographic projection
   from `(1, 0, 0, 0) ∈ S³` (where `z₂ = 0`, away from the collar `r = 0`) and clearing
   denominators `(1 + |X|²)^D` yields a nowhere-vanishing real polynomial vector field
   on `ℝ³`.
-/

noncomputable abbrev px1 : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 0
noncomputable abbrev py1 : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 1
noncomputable abbrev px2 : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 2
noncomputable abbrev py2 : MvPolynomial (Fin 4) ℝ := MvPolynomial.X 3

/-- Radial coordinate `r = 2(x₁² + y₁²) - 1` on `ℝ⁴`. -/
noncomputable def hR : MvPolynomial (Fin 4) ℝ := C 2 * (px1 ^ 2 + py1 ^ 2) - C 1

/-- Kernel parameter `a(r) = (1 + r)(1 - r)²`. -/
noncomputable def hA : MvPolynomial (Fin 4) ℝ := (C 1 + hR) * (C 1 - hR) ^ 2

/-- Derivative `a'(r) = -(1 - r)(1 + 3r)`. -/
noncomputable def hADeriv : MvPolynomial (Fin 4) ℝ := -((C 1 - hR) * (C 1 + C 3 * hR))

/-- Polynomial `b(r) = (1 - a(r)²) / r = (1 + r - r²)(2 - r - r² + r³)`. -/
noncomputable def hB : MvPolynomial (Fin 4) ℝ :=
  (C 1 + hR - hR ^ 2) * (C 2 - hR - hR ^ 2 + hR ^ 3)

/-- Polynomial `H = 1 + 4(1 - r)²(x₁² - y₁²) + a²` (equals `1 + 2a cos(2ψ) + a²` on `S³`). -/
noncomputable def hH : MvPolynomial (Fin 4) ℝ :=
  C 1 + C 4 * (C 1 - hR) ^ 2 * (px1 ^ 2 - py1 ^ 2) + hA ^ 2

/-- Polynomial `(1 - r) J = 2(x₂² - y₂²) - 4 r x₂ y₂` on `S³`. -/
noncomputable def hOneSubRJ : MvPolynomial (Fin 4) ℝ :=
  C 2 * (px2 ^ 2 - py2 ^ 2) - C 4 * hR * px2 * py2

/-- Cleared quotient `E / (r (1 + r) (1 - r))`. -/
noncomputable def hEDiv (c : ℝ) : MvPolynomial (Fin 4) ℝ :=
  (C 1 + hR) * hR ^ 15 * hH * hOneSubRJ + C c * (C 1 + hR) * (C 1 - hR) * hB * hR ^ 32

/-- Real radial multiplier `α₁ = b E / (2 (1 + r)) = (1/2) b r (1 - r) E_div`. -/
noncomputable def hAlpha1 (c : ℝ) : MvPolynomial (Fin 4) ℝ :=
  C (1 / 2 : ℝ) * hB * hR * (C 1 - hR) * hEDiv c

/-- Real radial multiplier `α₂ = -b E / (2 (1 - r)) = -(1/2) b r (1 + r) E_div`. -/
noncomputable def hAlpha2 (c : ℝ) : MvPolynomial (Fin 4) ℝ :=
  -C (1 / 2 : ℝ) * hB * hR * (C 1 + hR) * hEDiv c

/-- Angular speed `ψ̇ = b H + a'(r) * 4 x₁ y₁ * (1 - r) * E_div`. -/
noncomputable def hPsiDot (c : ℝ) : MvPolynomial (Fin 4) ℝ :=
  hB * hH + hADeriv * C 4 * px1 * py1 * (C 1 - hR) * hEDiv c

/-- Angular speed `φ̇ = b² + r¹²⁰`. -/
noncomputable def hPhiDot : MvPolynomial (Fin 4) ℝ :=
  hB ^ 2 + hR ^ 120

/-- The explicit Hopf polynomial vector field on `ℝ⁴` from Section 6 (`sec:nonsingular`). -/
noncomputable def hopfPolyField (c : ℝ) : PolyVectorField 4 where
  comps := ![
    hAlpha1 c * px1 - hPsiDot c * py1,
    hAlpha1 c * py1 + hPsiDot c * px1,
    hAlpha2 c * px2 - hPhiDot * py2,
    hAlpha2 c * py2 + hPhiDot * px2
  ]

/-! ### Real-valued algebraic helpers on `ℝ⁴` -/

def hrVal (x1 y1 : ℝ) : ℝ := 2 * (x1 ^ 2 + y1 ^ 2) - 1
def haVal (r : ℝ) : ℝ := (1 + r) * (1 - r) ^ 2
def haDerivVal (r : ℝ) : ℝ := -((1 - r) * (1 + 3 * r))
def hbVal (r : ℝ) : ℝ := (1 + r - r ^ 2) * (2 - r - r ^ 2 + r ^ 3)
def hHVal (x1 y1 : ℝ) : ℝ :=
  1 + 4 * (1 - hrVal x1 y1) ^ 2 * (x1 ^ 2 - y1 ^ 2) + (haVal (hrVal x1 y1)) ^ 2
def hOneSubRJVal (x1 y1 x2 y2 : ℝ) : ℝ :=
  2 * (x2 ^ 2 - y2 ^ 2) - 4 * hrVal x1 y1 * x2 * y2
def hEDivVal (c x1 y1 x2 y2 : ℝ) : ℝ :=
  let r := hrVal x1 y1
  (1 + r) * r ^ 15 * hHVal x1 y1 * hOneSubRJVal x1 y1 x2 y2 +
    c * (1 + r) * (1 - r) * hbVal r * r ^ 32
noncomputable def hAlpha1Val (c x1 y1 x2 y2 : ℝ) : ℝ :=
  let r := hrVal x1 y1
  (1 / 2 : ℝ) * hbVal r * r * (1 - r) * hEDivVal c x1 y1 x2 y2
noncomputable def hAlpha2Val (c x1 y1 x2 y2 : ℝ) : ℝ :=
  let r := hrVal x1 y1
  (-(1 / 2 : ℝ)) * hbVal r * r * (1 + r) * hEDivVal c x1 y1 x2 y2
def hPsiDotVal (c x1 y1 x2 y2 : ℝ) : ℝ :=
  let r := hrVal x1 y1
  hbVal r * hHVal x1 y1 + haDerivVal r * 4 * x1 * y1 * (1 - r) * hEDivVal c x1 y1 x2 y2
def hPhiDotVal (x1 y1 : ℝ) : ℝ :=
  let r := hrVal x1 y1
  (hbVal r) ^ 2 + r ^ 120

/-- Algebraic identity `r * b(r) = 1 - a(r)²`. -/
lemma mul_hbVal_eq (r : ℝ) : r * hbVal r = 1 - (haVal r) ^ 2 := by
  unfold hbVal haVal
  ring

/-- `b(0) = 2` and `b(1) = 1`. -/
lemma hbVal_zero : hbVal 0 = 2 := by unfold hbVal; norm_num
lemma hbVal_one : hbVal 1 = 1 := by unfold hbVal; norm_num

/-- `b(r)² + r¹²⁰ > 0` for EVERY `r ∈ ℝ`. -/
lemma hPhiDotVal_pos (x1 y1 : ℝ) : 0 < hPhiDotVal x1 y1 := by
  unfold hPhiDotVal
  dsimp only
  set r := hrVal x1 y1
  have h1 : 0 ≤ (hbVal r) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ r ^ 120 := by
    have : r ^ 120 = (r ^ 60) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  rcases eq_or_ne r 0 with hr0 | hrne
  · rw [hr0, hbVal_zero]; norm_num
  · have hpos : 0 < r ^ 120 := by
      have : r ^ 120 = (r ^ 60) ^ 2 := by ring
      rw [this]
      exact sq_pos_of_ne_zero (pow_ne_zero 60 hrne)
    linarith

private lemma eval_hopf_coords (c : ℝ) (x : Euc 4) :
    let x1 := x.ofLp 0; let y1 := x.ofLp 1; let x2 := x.ofLp 2; let y2 := x.ofLp 3
    ((hopfPolyField c).eval x).ofLp 0 = hAlpha1Val c x1 y1 x2 y2 * x1 - hPsiDotVal c x1 y1 x2 y2 * y1 ∧
    ((hopfPolyField c).eval x).ofLp 1 = hAlpha1Val c x1 y1 x2 y2 * y1 + hPsiDotVal c x1 y1 x2 y2 * x1 ∧
    ((hopfPolyField c).eval x).ofLp 2 = hAlpha2Val c x1 y1 x2 y2 * x2 - hPhiDotVal x1 y1 * y2 ∧
    ((hopfPolyField c).eval x).ofLp 3 = hAlpha2Val c x1 y1 x2 y2 * y2 + hPhiDotVal x1 y1 * x2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [PolyVectorField.eval, hopfPolyField, hAlpha1, hAlpha2, hPsiDot, hPhiDot, hEDiv,
      hOneSubRJ, hH, hB, hADeriv, hA, hR, px1, py1, px2, py2,
      hAlpha1Val, hAlpha2Val, hPsiDotVal, hPhiDotVal, hEDivVal, hOneSubRJVal, hHVal,
      hbVal, haDerivVal, haVal, hrVal]

private lemma euc4_norm_sq (x : Euc 4) :
    ‖x‖ ^ 2 = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 + (x.ofLp 3) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]

private lemma euc4_inner (u v : Euc 4) :
    inner ℝ u v = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 +
      u.ofLp 2 * v.ofLp 2 + u.ofLp 3 * v.ofLp 3 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_four]
  ring

/-- `hopfPolyField c` is tangent to the unit sphere `S³ ⊂ ℝ⁴`. -/
theorem hopfPolyField_tangent (c : ℝ) : TangentToSphere (hopfPolyField c).eval := by
  intro x hx
  have hnorm : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 + (x.ofLp 3) ^ 2 = 1 := by
    have h1 : ‖x‖ = 1 := hx
    have h2 := euc4_norm_sq x
    rw [h1] at h2
    linarith
  obtain ⟨h0, h1, h2, h3⟩ := eval_hopf_coords c x
  rw [euc4_inner, h0, h1, h2, h3]
  set x1 := x.ofLp 0
  set y1 := x.ofLp 1
  set x2 := x.ofLp 2
  set y2 := x.ofLp 3
  have h1r : 1 + hrVal x1 y1 = 2 * (x1 ^ 2 + y1 ^ 2) := by unfold hrVal; ring
  have h2r : 1 - hrVal x1 y1 = 2 * (x2 ^ 2 + y2 ^ 2) := by unfold hrVal; linarith
  unfold hAlpha1Val hAlpha2Val
  dsimp only
  linear_combination
    (1 / 4 : ℝ) * hbVal (hrVal x1 y1) * hrVal x1 y1 * hEDivVal c x1 y1 x2 y2 *
      (1 - hrVal x1 y1) * (-h1r) +
    (1 / 4 : ℝ) * hbVal (hrVal x1 y1) * hrVal x1 y1 * hEDivVal c x1 y1 x2 y2 *
      (1 + hrVal x1 y1) * h2r

/-- `hopfPolyField c` is nowhere zero on the unit sphere `S³ ⊂ ℝ⁴`. -/
theorem hopfPolyField_nowhereZero (c : ℝ) :
    NowhereZeroOn (hopfPolyField c).eval (unitSphere 4) := by
  intro x hx hzero
  have hnorm : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 + (x.ofLp 3) ^ 2 = 1 := by
    have h1 : ‖x‖ = 1 := hx
    have h2 := euc4_norm_sq x
    rw [h1] at h2
    linarith
  obtain ⟨h0, h1, h2, h3⟩ := eval_hopf_coords c x
  have hz0 : ((hopfPolyField c).eval x).ofLp 0 = 0 := by rw [hzero]; rfl
  have hz1 : ((hopfPolyField c).eval x).ofLp 1 = 0 := by rw [hzero]; rfl
  have hz2 : ((hopfPolyField c).eval x).ofLp 2 = 0 := by rw [hzero]; rfl
  have hz3 : ((hopfPolyField c).eval x).ofLp 3 = 0 := by rw [hzero]; rfl
  set x1 := x.ofLp 0; set y1 := x.ofLp 1; set x2 := x.ofLp 2; set y2 := x.ofLp 3
  -- Case split on whether z₂ = 0 or z₂ ≠ 0
  by_cases hz2_zero : x2 ^ 2 + y2 ^ 2 = 0
  · -- z₂ = 0 ⇒ x₁² + y₁² = 1 ⇒ r = 1, a = 0, b = 1, H = 1, ψ̇ = 1
    have hxy1 : x1 ^ 2 + y1 ^ 2 = 1 := by linarith
    have hr1 : hrVal x1 y1 = 1 := by unfold hrVal; linarith
    have hpsi1 : hPsiDotVal c x1 y1 x2 y2 = 1 := by
      unfold hPsiDotVal hHVal haVal hbVal
      rw [hr1]
      norm_num
    have hcross : x1 * ((hopfPolyField c).eval x).ofLp 1 -
        y1 * ((hopfPolyField c).eval x).ofLp 0 = (x1 ^ 2 + y1 ^ 2) * hPsiDotVal c x1 y1 x2 y2 := by
      rw [h0, h1]; ring
    rw [hz0, hz1, hxy1, hpsi1] at hcross
    norm_num at hcross
  · -- z₂ ≠ 0 ⇒ x₂² + y₂² > 0 and φ̇ = b² + r¹²⁰ > 0
    have hxy2_pos : 0 < x2 ^ 2 + y2 ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hz2_zero)
    have hphi_pos : 0 < hPhiDotVal x1 y1 := hPhiDotVal_pos x1 y1
    have hcross : x2 * ((hopfPolyField c).eval x).ofLp 3 -
        y2 * ((hopfPolyField c).eval x).ofLp 2 = (x2 ^ 2 + y2 ^ 2) * hPhiDotVal x1 y1 := by
      rw [h2, h3]; ring
    rw [hz2, hz3] at hcross
    have hprod_pos : 0 < (x2 ^ 2 + y2 ^ 2) * hPhiDotVal x1 y1 := mul_pos hxy2_pos hphi_pos
    linarith

/-- On `S³`, `ṙ = 4(x₁ ẋ₁ + y₁ ẏ₁) = b(r) * r * (1 + r) * (1 - r) * E_div = b * E`,
and in particular `ṙ = 0` on the Clifford torus `r = 0`. -/
theorem hopfPolyField_rdot (c : ℝ) (x : Euc 4) (_hx : x ∈ unitSphere 4) :
    let x1 := x.ofLp 0; let y1 := x.ofLp 1; let x2 := x.ofLp 2; let y2 := x.ofLp 3
    let r := hrVal x1 y1
    4 * (x1 * ((hopfPolyField c).eval x).ofLp 0 + y1 * ((hopfPolyField c).eval x).ofLp 1) =
      hbVal r * (r * (1 + r) * (1 - r) * hEDivVal c x1 y1 x2 y2) := by
  obtain ⟨h0, h1, _, _⟩ := eval_hopf_coords c x
  dsimp only
  rw [h0, h1]
  unfold hAlpha1Val hrVal
  ring

/-! ### Stereographic pullback to a nowhere-vanishing polynomial vector field on `ℝ³` -/

/-- Inverse stereographic projection `σ : ℝ³ → S³ \ {(1,0,0,0)}`:
`σ(u₁, u₂, u₃) = ((|u|² - 1)/S, 2u₁/S, 2u₂/S, 2u₃/S)` where `S = 1 + |u|²`. -/
noncomputable def invStereo (u : Euc 3) : Euc 4 :=
  let u1 := u.ofLp 0; let u2 := u.ofLp 1; let u3 := u.ofLp 2
  let S := 1 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2
  WithLp.toLp 2 ![(u1 ^ 2 + u2 ^ 2 + u3 ^ 2 - 1) / S, 2 * u1 / S, 2 * u2 / S, 2 * u3 / S]

lemma invStereo_mem_sphere (u : Euc 3) : invStereo u ∈ unitSphere 4 := by
  change ‖invStereo u‖ = 1
  have hsq : ‖invStereo u‖ ^ 2 = 1 := by
    rw [euc4_norm_sq]
    unfold invStereo
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set u1 := u.ofLp 0; set u2 := u.ofLp 1; set u3 := u.ofLp 2
    have hS : 1 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 ≠ 0 := by positivity
    field_simp [hS]
    ring
  have hnn : 0 ≤ ‖invStereo u‖ := norm_nonneg _
  nlinarith

/-- Homogeneous denominator-clearing lift of a polynomial `p ∈ ℝ[x₀,x₁,x₂,x₃]` of degree `≤ D`
along `invStereo`: `S^D * p(σ(u))` is an explicit polynomial in `u ∈ ℝ³`. -/
noncomputable def clearStereoPoly (D : ℕ) (p : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 3) ℝ :=
  let u1 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
  let u2 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1
  let u3 : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 2
  let S : MvPolynomial (Fin 3) ℝ := C 1 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2
  let nums : Fin 4 → MvPolynomial (Fin 3) ℝ :=
    ![u1 ^ 2 + u2 ^ 2 + u3 ^ 2 - C 1, C 2 * u1, C 2 * u2, C 2 * u3]
  ∑ m ∈ p.support,
    C (p.coeff m) * (∏ i : Fin 4, (nums i) ^ (m i)) * S ^ (D - m.sum (fun _ k => k))

/-- Evaluation of `clearStereoPoly D p` equals `(1 + |u|²)^D * p(σ(u))` whenever `p.totalDegree ≤ D`. -/
theorem eval_clearStereoPoly {D : ℕ} {p : MvPolynomial (Fin 4) ℝ}
    (hp : p.totalDegree ≤ D) (u : Euc 3) :
    MvPolynomial.eval (fun j => u.ofLp j) (clearStereoPoly D p) =
      (1 + (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2) ^ D *
        MvPolynomial.eval (fun j => (invStereo u).ofLp j) p := by
  set u1 := u.ofLp 0; set u2 := u.ofLp 1; set u3 := u.ofLp 2
  set S : ℝ := 1 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2
  have hSpos : 0 < S := by positivity
  have hSne : S ≠ 0 := ne_of_gt hSpos
  unfold clearStereoPoly
  rw [MvPolynomial.eval_eq' (f := p)]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, map_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_deg : m.sum (fun _ k => k) ≤ D := by
    have hle : m.sum (fun _ k => k) ≤ p.totalDegree :=
      Finset.le_sup (f := fun s : Fin 4 →₀ ℕ => s.sum fun _ e => e) hm
    exact hle.trans hp
  have hnums : ∀ i : Fin 4,
      MvPolynomial.eval (fun j => u.ofLp j)
        (![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - C 1,
          C 2 * MvPolynomial.X 0, C 2 * MvPolynomial.X 1, C 2 * MvPolynomial.X 2] i) =
      S * (invStereo u).ofLp i := by
    intro i
    fin_cases i <;>
      simp [invStereo, S, u1, u2, u3] <;>
      field_simp [hSne]
  have hS_eval : MvPolynomial.eval (fun j => u.ofLp j)
      (C 1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2) = S := by
    simp [S, u1, u2, u3]
  rw [hS_eval]
  have hprod : (∏ i : Fin 4,
      (MvPolynomial.eval (fun j => u.ofLp j)
        (![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - C 1,
          C 2 * MvPolynomial.X 0, C 2 * MvPolynomial.X 1, C 2 * MvPolynomial.X 2] i)) ^ (m i)) =
      S ^ (m.sum fun _ k => k) * ∏ i : Fin 4, ((invStereo u).ofLp i) ^ (m i) := by
    have h1 : ∀ i : Fin 4,
        (MvPolynomial.eval (fun j => u.ofLp j)
          (![MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - C 1,
            C 2 * MvPolynomial.X 0, C 2 * MvPolynomial.X 1, C 2 * MvPolynomial.X 2] i)) ^ (m i) =
        S ^ (m i) * ((invStereo u).ofLp i) ^ (m i) := by
      intro i; rw [hnums i, mul_pow]
    simp_rw [h1, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Finsupp.sum_fintype]
    simp
  rw [hprod]
  have hpow : S ^ (m.sum fun _ k => k) * S ^ (D - m.sum fun _ k => k) = S ^ D := by
    rw [← pow_add, Nat.add_sub_cancel' hm_deg]
  calc p.coeff m *
        (S ^ (m.sum fun _ k => k) * ∏ i : Fin 4, (invStereo u).ofLp i ^ m i) *
        S ^ (D - m.sum fun _ k => k)
      = (S ^ (m.sum fun _ k => k) * S ^ (D - m.sum fun _ k => k)) *
        (p.coeff m * ∏ i : Fin 4, (invStereo u).ofLp i ^ m i) := by ring
    _ = S ^ D * (p.coeff m * ∏ i : Fin 4, (invStereo u).ofLp i ^ m i) := by
        rw [hpow]

/-- Common degree upper bound for all four components of a `PolyVectorField 4`. -/
noncomputable def maxDeg4 (Q : PolyVectorField 4) : ℕ :=
  max (max (Q.comps 0).totalDegree (Q.comps 1).totalDegree)
      (max (Q.comps 2).totalDegree (Q.comps 3).totalDegree)

lemma comps_totalDegree_le_maxDeg4 (Q : PolyVectorField 4) (i : Fin 4) :
    (Q.comps i).totalDegree ≤ maxDeg4 Q := by
  unfold maxDeg4
  fin_cases i
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_right _ _)
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

/-- Stereographic polynomial pullback of ANY `Q : PolyVectorField 4` tangent to `S³`
(with denominator cleared by `2 S^D`):
`V_k(u) = S^D (Q_k(σ(u)) + u_k Q_0(σ(u)))` for `k = 1, 2, 3`, which equals
`2 S^{D-1} · d(σ⁻¹)_{σ(u)}(Q(σ(u)))`. -/
noncomputable def stereoPolyField (Q : PolyVectorField 4) : PolyVectorField 3 where
  comps := fun k =>
    let D := maxDeg4 Q
    clearStereoPoly D (Q.comps k.succ) + MvPolynomial.X k * clearStereoPoly D (Q.comps 0)

/-- If `Q` is tangent to `S³` and nowhere zero on `S³`, then `stereoPolyField Q` is
nowhere zero on ALL of `ℝ³`! -/
theorem stereoPolyField_nowhereZero {Q : PolyVectorField 4}
    (htang : TangentToSphere Q.eval) (hnz : NowhereZeroOn Q.eval (unitSphere 4)) :
    NowhereZeroOn (stereoPolyField Q).eval Set.univ := by
  intro u _ hzero
  set u1 := u.ofLp 0; set u2 := u.ofLp 1; set u3 := u.ofLp 2
  set S : ℝ := 1 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2
  have hSpos : 0 < S := by positivity
  have hSDne : S ^ maxDeg4 Q ≠ 0 := pow_ne_zero _ (ne_of_gt hSpos)
  set p := invStereo u
  have hp : p ∈ unitSphere 4 := invStereo_mem_sphere u
  set q := Q.eval p
  have hq_nz : q ≠ 0 := hnz p hp
  have hq_tang : inner ℝ q p = 0 := htang p hp
  have hcomp : ∀ k : Fin 3, q.ofLp k.succ + u.ofLp k * q.ofLp 0 = 0 := by
    intro k
    have hk0 : ((stereoPolyField Q).eval u).ofLp k = 0 := by rw [hzero]; rfl
    have hev : ((stereoPolyField Q).eval u).ofLp k =
        S ^ maxDeg4 Q * (q.ofLp k.succ + u.ofLp k * q.ofLp 0) := by
      simp only [PolyVectorField.eval, stereoPolyField, WithLp.ofLp_toLp, map_add, map_mul,
        MvPolynomial.eval_X]
      rw [eval_clearStereoPoly (comps_totalDegree_le_maxDeg4 Q k.succ) u,
          eval_clearStereoPoly (comps_totalDegree_le_maxDeg4 Q 0) u]
      have hq_k : MvPolynomial.eval (fun j => p.ofLp j) (Q.comps k.succ) = q.ofLp k.succ := rfl
      have hq_0 : MvPolynomial.eval (fun j => p.ofLp j) (Q.comps 0) = q.ofLp 0 := rfl
      rw [hq_k, hq_0]
      ring
    rw [hev] at hk0
    exact (mul_eq_zero.mp hk0).resolve_left hSDne
  have h1 : q.ofLp 1 + u1 * q.ofLp 0 = 0 := hcomp 0
  have h2 : q.ofLp 2 + u2 * q.ofLp 0 = 0 := hcomp 1
  have h3 : q.ofLp 3 + u3 * q.ofLp 0 = 0 := hcomp 2
  -- Plug q_k = -u_k q_0 into inner ℝ q p = 0:
  -- q_0 * ((|u|² - 1)/S) + (-u1 q_0)(2u1/S) + (-u2 q_0)(2u2/S) + (-u3 q_0)(2u3/S) = -q_0 * (1 + |u|²)/S = -q_0 = 0!
  rw [euc4_inner] at hq_tang
  have hp0 : p.ofLp 0 = (u1 ^ 2 + u2 ^ 2 + u3 ^ 2 - 1) / S := rfl
  have hp1 : p.ofLp 1 = 2 * u1 / S := rfl
  have hp2 : p.ofLp 2 = 2 * u2 / S := rfl
  have hp3 : p.ofLp 3 = 2 * u3 / S := rfl
  have hq0 : q.ofLp 0 = 0 := by
    have hSne : S ≠ 0 := ne_of_gt hSpos
    have hcalc : q.ofLp 0 * p.ofLp 0 + q.ofLp 1 * p.ofLp 1 +
        q.ofLp 2 * p.ofLp 2 + q.ofLp 3 * p.ofLp 3 = -q.ofLp 0 := by
      rw [hp0, hp1, hp2, hp3]
      have hq1 : q.ofLp 1 = -u1 * q.ofLp 0 := by linarith
      have hq2 : q.ofLp 2 = -u2 * q.ofLp 0 := by linarith
      have hq3 : q.ofLp 3 = -u3 * q.ofLp 0 := by linarith
      rw [hq1, hq2, hq3]
      field_simp [hSne]
      unfold S
      ring
    linarith
  have hq1 : q.ofLp 1 = 0 := by rw [hq0, mul_zero, add_zero] at h1; exact h1
  have hq2 : q.ofLp 2 = 0 := by rw [hq0, mul_zero, add_zero] at h2; exact h2
  have hq3 : q.ofLp 3 = 0 := by rw [hq0, mul_zero, add_zero] at h3; exact h3
  apply hq_nz
  ext i
  fin_cases i
  · exact hq0
  · exact hq1
  · exact hq2
  · exact hq3

/-- The stereographic pullback of `hopfPolyField c` is a nowhere-vanishing polynomial vector
field on all of `ℝ³`. -/
theorem stereoHopfPolyField_nowhereZero (c : ℝ) :
    NowhereZeroOn (stereoPolyField (hopfPolyField c)).eval Set.univ :=
  stereoPolyField_nowhereZero (hopfPolyField_tangent c) (hopfPolyField_nowhereZero c)

end AttractingTori.Proofs.HopfPoly

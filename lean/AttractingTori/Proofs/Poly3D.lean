-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.Poly3D

open scoped ContDiff
open AttractingTori MvPolynomial

/-!
# Section 5a: Explicit degree `≤ 159` polynomial vector field on `ℝ³`

We construct the explicit polynomial vector field of Section 5 (`sec:polytransfer`) in
coordinates `(X, Y, Z) ∈ ℝ³`:
* `B = X^2 + Y^2`, `U = B - 3`, `V = U^2 + Z^2`, `r = V - 1`, `a = 1 - r`,
* `D_+ = B (1 + a^2) - 2 a (X^2 - Y^2)`, `D_- = B (1 + a^2) + 2 a (X^2 - Y^2)`,
* `W = 4 B r V^2 D_+ D_-`,
* `g = r^16 (1 - a^2) (B / V) ((U^2 - Z^2) / D_+ + 2 r U Z / D_-) + c r^32`.

All denominators cancel identically, producing a real polynomial vector field of total
degree at most `159` whose collar equations on `0 < r < 1/2` are exact:
`θ̇ = W`, `φ̇ = W / r`, `ṙ = W g`.
-/

/-- Coordinate indeterminates `X, Y, Z` in `MvPolynomial (Fin 3) ℝ`. -/
noncomputable abbrev polyX : MvPolynomial (Fin 3) ℝ := MvPolynomial.X (0 : Fin 3)
noncomputable abbrev polyY : MvPolynomial (Fin 3) ℝ := MvPolynomial.X (1 : Fin 3)
noncomputable abbrev polyZ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X (2 : Fin 3)

noncomputable def polyB : MvPolynomial (Fin 3) ℝ := polyX ^ 2 + polyY ^ 2
noncomputable def polyU : MvPolynomial (Fin 3) ℝ := polyB - C 3
noncomputable def polyV : MvPolynomial (Fin 3) ℝ := polyU ^ 2 + polyZ ^ 2
noncomputable def polyR : MvPolynomial (Fin 3) ℝ := polyV - C 1
noncomputable def polyA : MvPolynomial (Fin 3) ℝ := C 1 - polyR
noncomputable def polyOneSubASq : MvPolynomial (Fin 3) ℝ := C 1 - polyA ^ 2

noncomputable def polyDPlus : MvPolynomial (Fin 3) ℝ :=
  polyB * (C 1 + polyA ^ 2) - C 2 * polyA * (polyX ^ 2 - polyY ^ 2)

noncomputable def polyDMinus : MvPolynomial (Fin 3) ℝ :=
  polyB * (C 1 + polyA ^ 2) + C 2 * polyA * (polyX ^ 2 - polyY ^ 2)

noncomputable def polyW : MvPolynomial (Fin 3) ℝ :=
  C 4 * polyB * polyR * polyV ^ 2 * polyDPlus * polyDMinus

/-- Cleared polynomial `W * g / (4 B V) = r V D_+ D_- g`. -/
noncomputable def polyWgDiv4BV (c : ℝ) : MvPolynomial (Fin 3) ℝ :=
  polyR ^ 17 * polyOneSubASq * polyB *
    (polyDMinus * (polyU ^ 2 - polyZ ^ 2) + polyDPlus * (C 2 * polyR * polyU * polyZ)) +
  C c * polyR ^ 33 * polyV * polyDPlus * polyDMinus

/-- Cleared polynomial `W * g / (2 V) = 2 B * (W * g / (4 B V))`. -/
noncomputable def polyWgDiv2V (c : ℝ) : MvPolynomial (Fin 3) ℝ :=
  C 2 * polyB * polyWgDiv4BV c

/-- The three coordinate polynomials of the degree `≤ 159` vector field in `ℝ³`. -/
noncomputable def polyCompX (c : ℝ) : MvPolynomial (Fin 3) ℝ :=
  polyX * polyU * polyWgDiv4BV c - C 2 * polyX * polyZ * polyV ^ 2 * polyDPlus * polyDMinus -
    polyW * polyY

noncomputable def polyCompY (c : ℝ) : MvPolynomial (Fin 3) ℝ :=
  polyY * polyU * polyWgDiv4BV c - C 2 * polyY * polyZ * polyV ^ 2 * polyDPlus * polyDMinus +
    polyW * polyX

noncomputable def polyCompZ (c : ℝ) : MvPolynomial (Fin 3) ℝ :=
  polyZ * polyWgDiv2V c + C 4 * polyB * polyU * polyV ^ 2 * polyDPlus * polyDMinus

/-- The explicit 3D polynomial vector field of Section 5 (`sec:polytransfer`). -/
noncomputable def polyField3D (c : ℝ) : PolyVectorField 3 where
  comps := ![polyCompX c, polyCompY c, polyCompZ c]

/-! ### Degree bounds (total degree `≤ 159`) -/

private lemma totalDegree_polyX : polyX.totalDegree ≤ 1 := by
  simp [polyX]

private lemma totalDegree_polyY : polyY.totalDegree ≤ 1 := by
  simp [polyY]

private lemma totalDegree_polyZ : polyZ.totalDegree ≤ 1 := by
  simp [polyZ]

private lemma totalDegree_add_le' {σ : Type*} {p q : MvPolynomial σ ℝ} {a b m : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) (hm : max a b ≤ m) :
    (p + q).totalDegree ≤ m :=
  (MvPolynomial.totalDegree_add p q).trans ((max_le_max hp hq).trans hm)

private lemma totalDegree_sub_le' {σ : Type*} {p q : MvPolynomial σ ℝ} {a b m : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) (hm : max a b ≤ m) :
    (p - q).totalDegree ≤ m :=
  (MvPolynomial.totalDegree_sub p q).trans ((max_le_max hp hq).trans hm)

private lemma totalDegree_mul_le' {σ : Type*} {p q : MvPolynomial σ ℝ} {a b m : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) (hm : a + b ≤ m) :
    (p * q).totalDegree ≤ m :=
  (MvPolynomial.totalDegree_mul p q).trans ((Nat.add_le_add hp hq).trans hm)

private lemma totalDegree_pow_le' {σ : Type*} {p : MvPolynomial σ ℝ} {a m : ℕ} (k : ℕ)
    (hp : p.totalDegree ≤ a) (hm : k * a ≤ m) :
    (p ^ k).totalDegree ≤ m :=
  (MvPolynomial.totalDegree_pow p k).trans ((Nat.mul_le_mul_left k hp).trans hm)

private lemma totalDegree_C_le (x : ℝ) : (C x : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 0 := by
  simp

private lemma totalDegree_polyB : polyB.totalDegree ≤ 2 :=
  totalDegree_add_le' (totalDegree_pow_le' 2 totalDegree_polyX (m := 2) (by omega))
    (totalDegree_pow_le' 2 totalDegree_polyY (m := 2) (by omega)) (by omega)

private lemma totalDegree_polyU : polyU.totalDegree ≤ 2 :=
  totalDegree_sub_le' totalDegree_polyB (totalDegree_C_le 3) (by omega)

private lemma totalDegree_polyV : polyV.totalDegree ≤ 4 :=
  totalDegree_add_le' (totalDegree_pow_le' 2 totalDegree_polyU (m := 4) (by omega))
    (totalDegree_pow_le' 2 totalDegree_polyZ (m := 2) (by omega)) (by omega)

private lemma totalDegree_polyR : polyR.totalDegree ≤ 4 :=
  totalDegree_sub_le' totalDegree_polyV (totalDegree_C_le 1) (by omega)

private lemma totalDegree_polyA : polyA.totalDegree ≤ 4 :=
  totalDegree_sub_le' (totalDegree_C_le 1) totalDegree_polyR (by omega)

private lemma totalDegree_polyOneSubASq : polyOneSubASq.totalDegree ≤ 8 :=
  totalDegree_sub_le' (totalDegree_C_le 1) (totalDegree_pow_le' 2 totalDegree_polyA (m := 8) (by omega))
    (by omega)

private lemma totalDegree_polyDPlus : polyDPlus.totalDegree ≤ 10 := by
  have h1 : (polyB * (C 1 + polyA ^ 2)).totalDegree ≤ 10 :=
    totalDegree_mul_le' totalDegree_polyB
      (totalDegree_add_le' (totalDegree_C_le 1)
        (totalDegree_pow_le' 2 totalDegree_polyA (m := 8) (by omega)) (m := 8) (by omega))
      (by omega)
  have h2 : (C 2 * polyA * (polyX ^ 2 - polyY ^ 2)).totalDegree ≤ 6 :=
    totalDegree_mul_le'
      (totalDegree_mul_le' (totalDegree_C_le 2) totalDegree_polyA (m := 4) (by omega))
      (totalDegree_sub_le' (totalDegree_pow_le' 2 totalDegree_polyX (m := 2) (by omega))
        (totalDegree_pow_le' 2 totalDegree_polyY (m := 2) (by omega)) (m := 2) (by omega))
      (by omega)
  exact totalDegree_sub_le' h1 h2 (by omega)

private lemma totalDegree_polyDMinus : polyDMinus.totalDegree ≤ 10 := by
  have h1 : (polyB * (C 1 + polyA ^ 2)).totalDegree ≤ 10 :=
    totalDegree_mul_le' totalDegree_polyB
      (totalDegree_add_le' (totalDegree_C_le 1)
        (totalDegree_pow_le' 2 totalDegree_polyA (m := 8) (by omega)) (m := 8) (by omega))
      (by omega)
  have h2 : (C 2 * polyA * (polyX ^ 2 - polyY ^ 2)).totalDegree ≤ 6 :=
    totalDegree_mul_le'
      (totalDegree_mul_le' (totalDegree_C_le 2) totalDegree_polyA (m := 4) (by omega))
      (totalDegree_sub_le' (totalDegree_pow_le' 2 totalDegree_polyX (m := 2) (by omega))
        (totalDegree_pow_le' 2 totalDegree_polyY (m := 2) (by omega)) (m := 2) (by omega))
      (by omega)
  exact totalDegree_add_le' h1 h2 (by omega)

private lemma totalDegree_polyW : polyW.totalDegree ≤ 34 := by
  unfold polyW
  have h1 := totalDegree_mul_le' (totalDegree_C_le 4) totalDegree_polyB (m := 2) (by omega)
  have h2 := totalDegree_mul_le' h1 totalDegree_polyR (m := 6) (by omega)
  have h3 := totalDegree_mul_le' h2 (totalDegree_pow_le' 2 totalDegree_polyV (m := 8) (by omega))
    (m := 14) (by omega)
  have h4 := totalDegree_mul_le' h3 totalDegree_polyDPlus (m := 24) (by omega)
  exact totalDegree_mul_le' h4 totalDegree_polyDMinus (m := 34) (by omega)

private lemma totalDegree_polyWgDiv4BV (c : ℝ) : (polyWgDiv4BV c).totalDegree ≤ 156 := by
  unfold polyWgDiv4BV
  have ha1 := totalDegree_pow_le' 17 totalDegree_polyR (m := 68) (by omega)
  have ha2 := totalDegree_mul_le' ha1 totalDegree_polyOneSubASq (m := 76) (by omega)
  have ha3 := totalDegree_mul_le' ha2 totalDegree_polyB (m := 78) (by omega)
  have hb1 := totalDegree_mul_le' totalDegree_polyDMinus
    (totalDegree_sub_le' (totalDegree_pow_le' 2 totalDegree_polyU (m := 4) (by omega))
      (totalDegree_pow_le' 2 totalDegree_polyZ (m := 2) (by omega)) (m := 4) (by omega))
    (m := 14) (by omega)
  have hb2a := totalDegree_mul_le' (totalDegree_C_le 2) totalDegree_polyR (m := 4) (by omega)
  have hb2b := totalDegree_mul_le' hb2a totalDegree_polyU (m := 6) (by omega)
  have hb2c := totalDegree_mul_le' hb2b totalDegree_polyZ (m := 7) (by omega)
  have hb2 := totalDegree_mul_le' totalDegree_polyDPlus hb2c (m := 17) (by omega)
  have hterm1 := totalDegree_mul_le' ha3 (totalDegree_add_le' hb1 hb2 (m := 17) (by omega))
    (m := 95) (by omega)
  have hc1 := totalDegree_mul_le' (totalDegree_C_le c)
    (totalDegree_pow_le' 33 totalDegree_polyR (m := 132) (by omega)) (m := 132) (by omega)
  have hc2 := totalDegree_mul_le' hc1 totalDegree_polyV (m := 136) (by omega)
  have hc3 := totalDegree_mul_le' hc2 totalDegree_polyDPlus (m := 146) (by omega)
  have hterm2 := totalDegree_mul_le' hc3 totalDegree_polyDMinus (m := 156) (by omega)
  exact totalDegree_add_le' hterm1 hterm2 (by omega)

private lemma totalDegree_polyWgDiv2V (c : ℝ) : (polyWgDiv2V c).totalDegree ≤ 158 := by
  unfold polyWgDiv2V
  have h1 := totalDegree_mul_le' (totalDegree_C_le 2) totalDegree_polyB (m := 2) (by omega)
  exact totalDegree_mul_le' h1 (totalDegree_polyWgDiv4BV c) (m := 158) (by omega)

/-- The 3D polynomial vector field `polyField3D c` has total degree at most `159` for every `c`. -/
theorem polyField3D_degLe (c : ℝ) : (polyField3D c).degLe 159 := by
  intro i
  fin_cases i
  · -- X component
    change (polyCompX c).totalDegree ≤ 159
    unfold polyCompX
    have h1 := totalDegree_mul_le'
      (totalDegree_mul_le' totalDegree_polyX totalDegree_polyU (m := 3) (by omega))
      (totalDegree_polyWgDiv4BV c) (m := 159) (by omega)
    have h2a := totalDegree_mul_le' (totalDegree_C_le 2) totalDegree_polyX (m := 1) (by omega)
    have h2b := totalDegree_mul_le' h2a totalDegree_polyZ (m := 2) (by omega)
    have h2c := totalDegree_mul_le' h2b
      (totalDegree_pow_le' 2 totalDegree_polyV (m := 8) (by omega)) (m := 10) (by omega)
    have h2d := totalDegree_mul_le' h2c totalDegree_polyDPlus (m := 20) (by omega)
    have h2 := totalDegree_mul_le' h2d totalDegree_polyDMinus (m := 30) (by omega)
    have h3 := totalDegree_mul_le' totalDegree_polyW totalDegree_polyY (m := 35) (by omega)
    exact totalDegree_sub_le' (totalDegree_sub_le' h1 h2 (m := 159) (by omega)) h3 (by omega)
  · -- Y component
    change (polyCompY c).totalDegree ≤ 159
    unfold polyCompY
    have h1 := totalDegree_mul_le'
      (totalDegree_mul_le' totalDegree_polyY totalDegree_polyU (m := 3) (by omega))
      (totalDegree_polyWgDiv4BV c) (m := 159) (by omega)
    have h2a := totalDegree_mul_le' (totalDegree_C_le 2) totalDegree_polyY (m := 1) (by omega)
    have h2b := totalDegree_mul_le' h2a totalDegree_polyZ (m := 2) (by omega)
    have h2c := totalDegree_mul_le' h2b
      (totalDegree_pow_le' 2 totalDegree_polyV (m := 8) (by omega)) (m := 10) (by omega)
    have h2d := totalDegree_mul_le' h2c totalDegree_polyDPlus (m := 20) (by omega)
    have h2 := totalDegree_mul_le' h2d totalDegree_polyDMinus (m := 30) (by omega)
    have h3 := totalDegree_mul_le' totalDegree_polyW totalDegree_polyX (m := 35) (by omega)
    exact totalDegree_add_le' (totalDegree_sub_le' h1 h2 (m := 159) (by omega)) h3 (by omega)
  · -- Z component
    change (polyCompZ c).totalDegree ≤ 159
    unfold polyCompZ
    have h1 := totalDegree_mul_le' totalDegree_polyZ (totalDegree_polyWgDiv2V c)
      (m := 159) (by omega)
    have h2a := totalDegree_mul_le' (totalDegree_C_le 4) totalDegree_polyB (m := 2) (by omega)
    have h2b := totalDegree_mul_le' h2a totalDegree_polyU (m := 4) (by omega)
    have h2c := totalDegree_mul_le' h2b
      (totalDegree_pow_le' 2 totalDegree_polyV (m := 8) (by omega)) (m := 12) (by omega)
    have h2d := totalDegree_mul_le' h2c totalDegree_polyDPlus (m := 22) (by omega)
    have h2 := totalDegree_mul_le' h2d totalDegree_polyDMinus (m := 32) (by omega)
    exact totalDegree_add_le' h1 h2 (by omega)

/-! ### Real-valued algebraic evaluations and exact collar coordinate identities -/

def valB (X Y : ℝ) : ℝ := X ^ 2 + Y ^ 2
def valU (X Y : ℝ) : ℝ := valB X Y - 3
def valV (X Y Z : ℝ) : ℝ := (valU X Y) ^ 2 + Z ^ 2
def valR (X Y Z : ℝ) : ℝ := valV X Y Z - 1
def valA (X Y Z : ℝ) : ℝ := 1 - valR X Y Z

def valDPlus (X Y Z : ℝ) : ℝ :=
  valB X Y * (1 + (valA X Y Z) ^ 2) - 2 * valA X Y Z * (X ^ 2 - Y ^ 2)

def valDMinus (X Y Z : ℝ) : ℝ :=
  valB X Y * (1 + (valA X Y Z) ^ 2) + 2 * valA X Y Z * (X ^ 2 - Y ^ 2)

def valW (X Y Z : ℝ) : ℝ :=
  4 * valB X Y * valR X Y Z * (valV X Y Z) ^ 2 * valDPlus X Y Z * valDMinus X Y Z

noncomputable def valG (c X Y Z : ℝ) : ℝ :=
  (valR X Y Z) ^ 16 * (1 - (valA X Y Z) ^ 2) * (valB X Y / valV X Y Z) *
    (((valU X Y) ^ 2 - Z ^ 2) / valDPlus X Y Z +
      2 * valR X Y Z * valU X Y * Z / valDMinus X Y Z) +
  c * (valR X Y Z) ^ 32

/-- On the collar `|r| < 1/2`, we have `V > 1/2 > 0` and `B > 3 - √(3/2) > 1 > 0`. -/
lemma collar_V_B_pos {X Y Z : ℝ} (hr : |valR X Y Z| < 1 / 2) :
    1 / 2 < valV X Y Z ∧ 1 < valB X Y := by
  have h1 : -(1 / 2 : ℝ) < valR X Y Z := (abs_lt.mp hr).1
  have h2 : valR X Y Z < 1 / 2 := (abs_lt.mp hr).2
  have hV : 1 / 2 < valV X Y Z := by unfold valR at h1; linarith
  have hV_hi : valV X Y Z < 3 / 2 := by unfold valR at h2; linarith
  have hUsq : (valU X Y) ^ 2 < 3 / 2 := by
    have hZsq : 0 ≤ Z ^ 2 := sq_nonneg Z
    unfold valV at hV_hi; linarith
  have hU_lo : -2 < valU X Y := by nlinarith
  have hB : 1 < valB X Y := by unfold valU at hU_lo; linarith
  exact ⟨hV, hB⟩

/-- On the positive collar `0 < r < 1/2`, both `D_+` and `D_-` are strictly positive. -/
lemma collar_D_pos {X Y Z : ℝ} (hr0 : 0 < valR X Y Z) (hr1 : valR X Y Z < 1 / 2) :
    0 < valDPlus X Y Z ∧ 0 < valDMinus X Y Z := by
  have hr_abs : |valR X Y Z| < 1 / 2 := abs_lt.mpr ⟨by linarith, hr1⟩
  have hB : 1 < valB X Y := (collar_V_B_pos hr_abs).2
  have ha0 : 0 < valA X Y Z := by unfold valA; linarith
  have ha1 : valA X Y Z < 1 := by unfold valA; linarith
  have h1a : 0 < (1 - valA X Y Z) ^ 2 := sq_pos_of_pos (by linarith)
  have hXY_le : X ^ 2 - Y ^ 2 ≤ valB X Y := by unfold valB; nlinarith [sq_nonneg Y]
  have hYX_le : -(valB X Y) ≤ X ^ 2 - Y ^ 2 := by unfold valB; nlinarith [sq_nonneg X]
  constructor
  · unfold valDPlus
    nlinarith
  · unfold valDMinus
    nlinarith

/-- On `0 < r < 1/2`, the polynomial evaluation matches the exact rational formula
`W (X Q / (2B) - Y, Y Q / (2B) + X, Z g / (2V) + U / r)` and satisfies the exact
angular and radial derivative identities `θ̇ = W`, `φ̇ = W / r`, `ṙ = W g`. -/
theorem polyField3D_collar_identities (c X Y Z : ℝ)
    (hr0 : 0 < valR X Y Z) (hr1 : valR X Y Z < 1 / 2) :
    let p : Euc 3 := WithLp.toLp 2 ![X, Y, Z]
    let dX := ((polyField3D c).eval p).ofLp 0
    let dY := ((polyField3D c).eval p).ofLp 1
    let dZ := ((polyField3D c).eval p).ofLp 2
    let B := valB X Y
    let U := valU X Y
    let V := valV X Y Z
    let r := valR X Y Z
    let W := valW X Y Z
    let g := valG c X Y Z
    (X * dY - Y * dX = W * B) ∧
    (U * dZ - Z * (2 * X * dX + 2 * Y * dY) = W * V / r) ∧
    (2 * U * (2 * X * dX + 2 * Y * dY) + 2 * Z * dZ = W * g) := by
  have hr_abs : |valR X Y Z| < 1 / 2 := abs_lt.mpr ⟨by linarith, hr1⟩
  have ⟨hVpos, hBpos⟩ := collar_V_B_pos hr_abs
  have ⟨hDp, hDm⟩ := collar_D_pos hr0 hr1
  have hBne : valB X Y ≠ 0 := by linarith
  have hVne : valV X Y Z ≠ 0 := by linarith
  have hrne : valR X Y Z ≠ 0 := ne_of_gt hr0
  have hDpne : valDPlus X Y Z ≠ 0 := ne_of_gt hDp
  have hDmne : valDMinus X Y Z ≠ 0 := ne_of_gt hDm
  dsimp only
  have eval_p : ∀ i : Fin 3, (WithLp.toLp 2 ![X, Y, Z] : Euc 3).ofLp i = ![X, Y, Z] i :=
    fun _ => rfl
  have h_dX : ((polyField3D c).eval (WithLp.toLp 2 ![X, Y, Z])).ofLp 0 =
      X * valU X Y *
        ((valR X Y Z) ^ 17 * (1 - (valA X Y Z) ^ 2) * valB X Y *
          (valDMinus X Y Z * ((valU X Y) ^ 2 - Z ^ 2) +
            valDPlus X Y Z * (2 * valR X Y Z * valU X Y * Z)) +
          c * (valR X Y Z) ^ 33 * valV X Y Z * valDPlus X Y Z * valDMinus X Y Z) -
      2 * X * Z * (valV X Y Z) ^ 2 * valDPlus X Y Z * valDMinus X Y Z -
      valW X Y Z * Y := by
    simp [PolyVectorField.eval, polyField3D, polyCompX, polyWgDiv4BV, polyW, polyDPlus, polyDMinus,
      polyOneSubASq, polyA, polyR, polyV, polyU, polyB, polyX, polyY, polyZ,
      valW, valDPlus, valDMinus, valA, valR, valV, valU, valB]
  have h_dY : ((polyField3D c).eval (WithLp.toLp 2 ![X, Y, Z])).ofLp 1 =
      Y * valU X Y *
        ((valR X Y Z) ^ 17 * (1 - (valA X Y Z) ^ 2) * valB X Y *
          (valDMinus X Y Z * ((valU X Y) ^ 2 - Z ^ 2) +
            valDPlus X Y Z * (2 * valR X Y Z * valU X Y * Z)) +
          c * (valR X Y Z) ^ 33 * valV X Y Z * valDPlus X Y Z * valDMinus X Y Z) -
      2 * Y * Z * (valV X Y Z) ^ 2 * valDPlus X Y Z * valDMinus X Y Z +
      valW X Y Z * X := by
    simp [PolyVectorField.eval, polyField3D, polyCompY, polyWgDiv4BV, polyW, polyDPlus, polyDMinus,
      polyOneSubASq, polyA, polyR, polyV, polyU, polyB, polyX, polyY, polyZ,
      valW, valDPlus, valDMinus, valA, valR, valV, valU, valB]
  have h_dZ : ((polyField3D c).eval (WithLp.toLp 2 ![X, Y, Z])).ofLp 2 =
      Z * (2 * valB X Y *
        ((valR X Y Z) ^ 17 * (1 - (valA X Y Z) ^ 2) * valB X Y *
          (valDMinus X Y Z * ((valU X Y) ^ 2 - Z ^ 2) +
            valDPlus X Y Z * (2 * valR X Y Z * valU X Y * Z)) +
          c * (valR X Y Z) ^ 33 * valV X Y Z * valDPlus X Y Z * valDMinus X Y Z)) +
      4 * valB X Y * valU X Y * (valV X Y Z) ^ 2 * valDPlus X Y Z * valDMinus X Y Z := by
    simp [PolyVectorField.eval, polyField3D, polyCompZ, polyWgDiv2V, polyWgDiv4BV,
      polyDPlus, polyDMinus, polyOneSubASq, polyA, polyR, polyV, polyU, polyB, polyX, polyY, polyZ,
      valDPlus, valDMinus, valA, valR, valV, valU, valB]
  rw [h_dX, h_dY, h_dZ]
  refine ⟨?_, ?_, ?_⟩
  · -- X dY - Y dX = W * B
    unfold valB
    ring
  · -- U dZ - Z (2X dX + 2Y dY) = W * V / r
    field_simp [hrne]
    unfold valW valV valB
    ring
  · -- 2 U (2X dX + 2Y dY) + 2 Z dZ = W * g
    unfold valG valW
    field_simp [hVne, hDpne, hDmne]
    unfold valV valB
    ring

/-- The radial vector field vanishes identically on the limit torus `r = 0` (`V = 1`) for the
`r`-component, making `r = 0` invariant: in fact at `r = 0`, `polyField3D c` is tangent to
`r = 0` (since `W = 0` and `r = 0` makes `ṙ = 0`, while `θ̇ = 0` and `φ̇ = 4 B V^2 D_+ D_-`). -/
theorem polyField3D_eval_at_r_zero (c X Y Z : ℝ) (hr : valR X Y Z = 0) :
    let p : Euc 3 := WithLp.toLp 2 ![X, Y, Z]
    let dX := ((polyField3D c).eval p).ofLp 0
    let dY := ((polyField3D c).eval p).ofLp 1
    let dZ := ((polyField3D c).eval p).ofLp 2
    2 * valU X Y * (2 * X * dX + 2 * Y * dY) + 2 * Z * dZ = 0 := by
  dsimp only
  have h_dX_gen : ((polyField3D c).eval (WithLp.toLp 2 ![X, Y, Z])).ofLp 0 =
      X * valU X Y *
        ((valR X Y Z) ^ 17 * (1 - (valA X Y Z) ^ 2) * valB X Y *
          (valDMinus X Y Z * ((valU X Y) ^ 2 - Z ^ 2) +
            valDPlus X Y Z * (2 * valR X Y Z * valU X Y * Z)) +
          c * (valR X Y Z) ^ 33 * valV X Y Z * valDPlus X Y Z * valDMinus X Y Z) -
      2 * X * Z * (valV X Y Z) ^ 2 * valDPlus X Y Z * valDMinus X Y Z -
      valW X Y Z * Y := by
    simp [PolyVectorField.eval, polyField3D, polyCompX, polyWgDiv4BV, polyW, polyDPlus, polyDMinus,
      polyOneSubASq, polyA, polyR, polyV, polyU, polyB, polyX, polyY, polyZ,
      valW, valDPlus, valDMinus, valA, valR, valV, valU, valB]
  have h_dY_gen : ((polyField3D c).eval (WithLp.toLp 2 ![X, Y, Z])).ofLp 1 =
      Y * valU X Y *
        ((valR X Y Z) ^ 17 * (1 - (valA X Y Z) ^ 2) * valB X Y *
          (valDMinus X Y Z * ((valU X Y) ^ 2 - Z ^ 2) +
            valDPlus X Y Z * (2 * valR X Y Z * valU X Y * Z)) +
          c * (valR X Y Z) ^ 33 * valV X Y Z * valDPlus X Y Z * valDMinus X Y Z) -
      2 * Y * Z * (valV X Y Z) ^ 2 * valDPlus X Y Z * valDMinus X Y Z +
      valW X Y Z * X := by
    simp [PolyVectorField.eval, polyField3D, polyCompY, polyWgDiv4BV, polyW, polyDPlus, polyDMinus,
      polyOneSubASq, polyA, polyR, polyV, polyU, polyB, polyX, polyY, polyZ,
      valW, valDPlus, valDMinus, valA, valR, valV, valU, valB]
  have h_dZ_gen : ((polyField3D c).eval (WithLp.toLp 2 ![X, Y, Z])).ofLp 2 =
      Z * (2 * valB X Y *
        ((valR X Y Z) ^ 17 * (1 - (valA X Y Z) ^ 2) * valB X Y *
          (valDMinus X Y Z * ((valU X Y) ^ 2 - Z ^ 2) +
            valDPlus X Y Z * (2 * valR X Y Z * valU X Y * Z)) +
          c * (valR X Y Z) ^ 33 * valV X Y Z * valDPlus X Y Z * valDMinus X Y Z)) +
      4 * valB X Y * valU X Y * (valV X Y Z) ^ 2 * valDPlus X Y Z * valDMinus X Y Z := by
    simp [PolyVectorField.eval, polyField3D, polyCompZ, polyWgDiv2V, polyWgDiv4BV,
      polyDPlus, polyDMinus, polyOneSubASq, polyA, polyR, polyV, polyU, polyB, polyX, polyY, polyZ,
      valDPlus, valDMinus, valA, valR, valV, valU, valB]
  have hW0 : valW X Y Z = 0 := by unfold valW; rw [hr]; ring
  rw [h_dX_gen, h_dY_gen, h_dZ_gen, hr, hW0]
  unfold valB
  ring

end AttractingTori.Proofs.Poly3D

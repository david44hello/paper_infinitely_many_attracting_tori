-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import AttractingTori.Proofs.ODEFlows
public import AttractingTori.Proofs.FlowTransfer
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.HigherDimLift

open scoped ContDiff Real Topology
open Set Metric Filter AttractingTori MvPolynomial
open AttractingTori.Proofs.ODEFlows AttractingTori.Proofs.FlowTransfer

/-!
# Section 5b: Higher-dimensional exact polynomial lift

Given a polynomial vector field `G : PolyVectorField (p + 1)` of degree `≤ m` on `ℝ^{p+1}` and
a shift `b : ℝ` with `y₀ + b > 1` on a compact set `K ⊆ ℝ^{p+1}`, we replace `y₀` by `(u, v)`
with `L = u² + v² = y₀ + b` and define `liftPolyField G b : PolyVectorField (p + 2)` by:
* `u̇ = u G₀(L - b, y₁, ..., y_p) - v`,
* `v̇ = v G₀(L - b, y₁, ..., y_p) + u`,
* `ẏ_i = 2 L G_i(L - b, y₁, ..., y_p)` for `1 ≤ i ≤ p`.

We prove:
1. `liftPolyField_degLe`: `(liftPolyField G b).degLe (2 * m + 2)` (so iterating from
   degree `159 = 161 * 2^0 - 2` in `ℝ³` yields `161 * 2^{d-2} - 2` in `ℝ^{d+1}`).
2. `liftPolyField_eval`: exact evaluation formula in coordinates `(u, v, y')`.
3. `liftTorus`: every `C^∞` embedded `d`-torus `T` in `{y₀ + b > 1}` lifts to an embedded
   `C^∞` `(d + 1)`-torus in `ℝ^{p+2}`, preserving compactness and pairwise disjointness.
-/

/-! ### 1. Polynomial substitution and exact degree bound -/

/-- Substitution map `MvPolynomial (Fin (p + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (p + 2)) ℝ`
sending `X 0 ↦ X 0 ^ 2 + X 1 ^ 2 - C b` and `X (i.succ) ↦ X (i.succ.succ)`. -/
noncomputable def liftSubst {p : ℕ} (b : ℝ) :
    MvPolynomial (Fin (p + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (p + 2)) ℝ :=
  MvPolynomial.aeval (Fin.cases
    ((MvPolynomial.X (0 : Fin (p + 2))) ^ 2 + (MvPolynomial.X (1 : Fin (p + 2))) ^ 2 - C b)
    (fun i : Fin p => MvPolynomial.X (i.succ.succ)))

/-- The polynomial `L = u² + v² = X 0 ^ 2 + X 1 ^ 2` in `MvPolynomial (Fin (p + 2)) ℝ`. -/
noncomputable def polyL {p : ℕ} : MvPolynomial (Fin (p + 2)) ℝ :=
  (MvPolynomial.X (0 : Fin (p + 2))) ^ 2 + (MvPolynomial.X (1 : Fin (p + 2))) ^ 2

/-- The lifted polynomial vector field `liftPolyField G b` on `ℝ^{p+2}` from Section 5b. -/
noncomputable def liftPolyField {p : ℕ} (G : PolyVectorField (p + 1)) (b : ℝ) :
    PolyVectorField (p + 2) where
  comps := Fin.cases
    (MvPolynomial.X (0 : Fin (p + 2)) * liftSubst b (G.comps 0) - MvPolynomial.X (1 : Fin (p + 2)))
    (Fin.cases
      (MvPolynomial.X (1 : Fin (p + 2)) * liftSubst b (G.comps 0) + MvPolynomial.X (0 : Fin (p + 2)))
      (fun i : Fin p => C 2 * polyL * liftSubst b (G.comps i.succ)))

private lemma totalDegree_polyL {p : ℕ} : (polyL (p := p)).totalDegree ≤ 2 := by
  unfold polyL
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)
  · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp)

/-- Substituting polynomials of degree `≤ 2` at most doubles the total degree. -/
lemma totalDegree_liftSubst {p : ℕ} (b : ℝ) (q : MvPolynomial (Fin (p + 1)) ℝ) :
    (liftSubst b q).totalDegree ≤ 2 * q.totalDegree := by
  let g : Fin (p + 1) → MvPolynomial (Fin (p + 2)) ℝ :=
    Fin.cases
      ((MvPolynomial.X (0 : Fin (p + 2))) ^ 2 + (MvPolynomial.X (1 : Fin (p + 2))) ^ 2 - C b)
      (fun i : Fin p => MvPolynomial.X (i.succ.succ))
  have hgen : ∀ i : Fin (p + 1), (g i).totalDegree ≤ 2 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · dsimp only [g]
      rw [Fin.cases_zero]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le totalDegree_polyL ?_)
      simp
    · dsimp only [g]
      rw [Fin.cases_succ]
      simp
  have hsubst_eq : liftSubst b q = MvPolynomial.aeval g q := rfl
  rw [hsubst_eq]
  conv_lhs => rw [MvPolynomial.as_sum q]
  simp only [map_sum, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hsum_deg : ∀ (s : Finset (Fin (p + 1) →₀ ℕ)) (f : (Fin (p + 1) →₀ ℕ) → MvPolynomial (Fin (p + 2)) ℝ),
      (∀ m ∈ s, (f m).totalDegree ≤ 2 * q.totalDegree) →
      (∑ m ∈ s, f m).totalDegree ≤ 2 * q.totalDegree := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_add _ _).trans
        (max_le (hf a (Finset.mem_insert_self a s))
          (ih fun m hm => hf m (Finset.mem_insert_of_mem hm)))
  refine hsum_deg q.support (fun m => MvPolynomial.C (q.coeff m) * m.prod fun i k => g i ^ k) fun m hm => ?_
  have hm_deg : m.sum (fun _ k => k) ≤ q.totalDegree :=
    Finset.le_sup (f := fun s : Fin (p + 1) →₀ ℕ => s.sum fun _ e => e) hm
  have hprod_deg : (m.prod fun i k => g i ^ k).totalDegree ≤ ∑ i ∈ m.support, (g i ^ m i).totalDegree := by
    rw [Finsupp.prod]
    induction m.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
  calc (MvPolynomial.C (q.coeff m) * m.prod fun i k => g i ^ k).totalDegree
      ≤ (MvPolynomial.C (q.coeff m)).totalDegree + (m.prod fun i k => g i ^ k).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ m.support, (g i ^ m i).totalDegree := by
        gcongr
        · simp
    _ ≤ ∑ i ∈ m.support, m i * 2 := by
        rw [zero_add]
        refine Finset.sum_le_sum fun i _ => ?_
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (m i) (hgen i))
    _ = 2 * m.sum (fun _ k => k) := by
        rw [Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 2 * q.totalDegree := Nat.mul_le_mul_left 2 hm_deg

/-- Exact degree bound: if `G.degLe m`, then `(liftPolyField G b).degLe (2 * m + 2)`. -/
theorem liftPolyField_degLe {p m : ℕ} {G : PolyVectorField (p + 1)} (hG : G.degLe m) (b : ℝ) :
    (liftPolyField G b).degLe (2 * m + 2) := by
  intro i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
  · -- u-component: X 0 * liftSubst b (G.comps 0) - X 1
    simp only [liftPolyField, Fin.cases_zero]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.X (0 : Fin (p + 2)) : MvPolynomial (Fin (p + 2)) ℝ).totalDegree ≤ 1 := by simp
      have h2 := (totalDegree_liftSubst b (G.comps 0)).trans (Nat.mul_le_mul_left 2 (hG 0))
      omega
    · have h1 : (MvPolynomial.X (1 : Fin (p + 2)) : MvPolynomial (Fin (p + 2)) ℝ).totalDegree ≤ 1 := by simp
      omega
  · -- v-component: X 1 * liftSubst b (G.comps 0) + X 0
    simp only [liftPolyField, Fin.cases_succ, Fin.cases_zero]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have h1 : (MvPolynomial.X (1 : Fin (p + 2)) : MvPolynomial (Fin (p + 2)) ℝ).totalDegree ≤ 1 := by simp
      have h2 := (totalDegree_liftSubst b (G.comps 0)).trans (Nat.mul_le_mul_left 2 (hG 0))
      omega
    · have h1 : (MvPolynomial.X (0 : Fin (p + 2)) : MvPolynomial (Fin (p + 2)) ℝ).totalDegree ≤ 1 := by simp
      omega
  · -- y_j-component: 2 * L * liftSubst b (G.comps j.succ)
    simp only [liftPolyField, Fin.cases_succ]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (C (2 : ℝ) * polyL (p := p)).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hc : (C (2 : ℝ) : MvPolynomial (Fin (p + 2)) ℝ).totalDegree ≤ 0 := by simp
      have hl := totalDegree_polyL (p := p)
      omega
    have h2 := (totalDegree_liftSubst b (G.comps j.succ)).trans (Nat.mul_le_mul_left 2 (hG j.succ))
    omega

/-- Iterated degree recurrence: `2 * (161 * 2^k - 2) + 2 = 161 * 2^(k + 1) - 2`. -/
lemma degree_recurrence (k : ℕ) :
    2 * (161 * 2 ^ k - 2) + 2 = 161 * 2 ^ (k + 1) - 2 := by
  have hge : 2 ≤ 161 * 2 ^ k := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  omega

/-! ### 2. Projection and evaluation formulas -/

/-- Projection `π_b : ℝ^{p+2} → ℝ^{p+1}` sending `(u, v, y') ↦ (u² + v² - b, y')`. -/
noncomputable def liftProj {p : ℕ} (b : ℝ) (x : Euc (p + 2)) : Euc (p + 1) :=
  WithLp.toLp 2 (Fin.cases ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 - b) (fun i : Fin p => x.ofLp i.succ.succ))

lemma liftProj_contDiff {p : ℕ} (b : ℝ) : ContDiff ℝ ∞ (liftProj (p := p) b) := by
  apply (EuclideanSpace.equiv (Fin (p + 1)) ℝ).symm.contDiff.comp
  rw [contDiff_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cases_zero]
    have h0 : ContDiff ℝ ∞ (fun x : Euc (p + 2) => x.ofLp 0) :=
      (EuclideanSpace.proj (0 : Fin (p + 2)) : Euc (p + 2) →L[ℝ] ℝ).contDiff
    have h1 : ContDiff ℝ ∞ (fun x : Euc (p + 2) => x.ofLp 1) :=
      (EuclideanSpace.proj (1 : Fin (p + 2)) : Euc (p + 2) →L[ℝ] ℝ).contDiff
    exact ((h0.pow 2).add (h1.pow 2)).sub contDiff_const
  · simp only [Fin.cases_succ]
    exact (EuclideanSpace.proj j.succ.succ : Euc (p + 2) →L[ℝ] ℝ).contDiff

lemma eval_liftSubst {p : ℕ} (b : ℝ) (q : MvPolynomial (Fin (p + 1)) ℝ) (x : Euc (p + 2)) :
    MvPolynomial.eval (fun j => x.ofLp j) (liftSubst b q) =
      MvPolynomial.eval (fun j => (liftProj b x).ofLp j) q := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp [liftSubst]
  | add q₁ q₂ h1 h2 =>
    simp only [map_add, h1, h2]
  | mul_X q i hq =>
    simp only [map_mul, hq]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [liftSubst, liftProj]
    · simp [liftSubst, liftProj]

/-- Exact evaluation formula for `liftPolyField G b` at `x = (u, v, y') ∈ ℝ^{p+2}`:
* component `0`: `u * G₀(π_b x) - v`,
* component `1`: `v * G₀(π_b x) + u`,
* component `j + 2`: `2 (u² + v²) * G_{j+1}(π_b x)`. -/
theorem liftPolyField_eval {p : ℕ} (G : PolyVectorField (p + 1)) (b : ℝ) (x : Euc (p + 2)) :
    ((liftPolyField G b).eval x).ofLp 0 =
      x.ofLp 0 * (G.eval (liftProj b x)).ofLp 0 - x.ofLp 1 ∧
    ((liftPolyField G b).eval x).ofLp 1 =
      x.ofLp 1 * (G.eval (liftProj b x)).ofLp 0 + x.ofLp 0 ∧
    (∀ j : Fin p, ((liftPolyField G b).eval x).ofLp j.succ.succ =
      2 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) * (G.eval (liftProj b x)).ofLp j.succ) := by
  refine ⟨?_, ?_, fun j => ?_⟩
  · simp [PolyVectorField.eval, liftPolyField, eval_liftSubst]
  · change MvPolynomial.eval (fun j => x.ofLp j)
      (Fin.cases (MvPolynomial.X 0 * liftSubst b (G.comps 0) - MvPolynomial.X 1)
        (Fin.cases (MvPolynomial.X 1 * liftSubst b (G.comps 0) + MvPolynomial.X 0)
          (fun i : Fin p => C 2 * polyL * liftSubst b (G.comps i.succ)))
        (0 : Fin (p + 1)).succ) = _
    rw [Fin.cases_succ, Fin.cases_zero]
    simp [PolyVectorField.eval, eval_liftSubst]
  · simp [PolyVectorField.eval, liftPolyField, polyL, eval_liftSubst]

/-! ### 3. Polar lifting map and `C^∞` embedded torus lift -/

/-- Polar lift `liftMap b (y, α) : ℝ^{p+2}` sending `(y, α)` with `y₀ + b > 0` to
`(√(y₀ + b) cos(2πα), √(y₀ + b) sin(2πα), y₁, ..., y_p)`. -/
noncomputable def liftMap {p : ℕ} (b : ℝ) (y : Euc (p + 1)) (α : ℝ) : Euc (p + 2) :=
  WithLp.toLp 2 (Fin.cases
    (Real.sqrt (y.ofLp 0 + b) * Real.cos (2 * Real.pi * α))
    (Fin.cases
      (Real.sqrt (y.ofLp 0 + b) * Real.sin (2 * Real.pi * α))
      (fun j : Fin p => y.ofLp j.succ)))

lemma liftProj_liftMap {p : ℕ} (b : ℝ) {y : Euc (p + 1)} (hy : 0 ≤ y.ofLp 0 + b) (α : ℝ) :
    liftProj b (liftMap b y α) = y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [liftProj, liftMap, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ]
    have hsq : Real.sqrt (y.ofLp 0 + b) ^ 2 = y.ofLp 0 + b := Real.sq_sqrt hy
    have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * α)
    calc (Real.sqrt (y.ofLp 0 + b) * Real.cos (2 * Real.pi * α)) ^ 2 +
          (Real.sqrt (y.ofLp 0 + b) * Real.sin (2 * Real.pi * α)) ^ 2 - b
        = Real.sqrt (y.ofLp 0 + b) ^ 2 *
            (Real.cos (2 * Real.pi * α) ^ 2 + Real.sin (2 * Real.pi * α) ^ 2) - b := by ring
      _ = (y.ofLp 0 + b) * 1 - b := by rw [hsq, hsc]
      _ = y.ofLp 0 := by ring
  · simp [liftProj, liftMap]

/-- Exact ODE correspondence along `liftMap`: if `γ'(t) = 2 (γ(t)₀ + b) • G(γ(t))` with
`γ(t)₀ + b > 0`, then `t ↦ liftMap b (γ t) (α₀ + t / (2π))` is an exact trajectory of
`liftPolyField G b`! -/
theorem hasDerivAt_liftMap_traj {p : ℕ} (G : PolyVectorField (p + 1)) (b : ℝ)
    {γ : ℝ → Euc (p + 1)} {α₀ t : ℝ}
    (hpos : 0 < (γ t).ofLp 0 + b)
    (hγ : HasDerivAt γ ((2 * ((γ t).ofLp 0 + b)) • G.eval (γ t)) t) :
    HasDerivAt (fun s => liftMap b (γ s) (α₀ + s / (2 * Real.pi)))
      ((liftPolyField G b).eval (liftMap b (γ t) (α₀ + t / (2 * Real.pi)))) t := by
  set r := Real.sqrt ((γ t).ofLp 0 + b)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_sq : r ^ 2 = (γ t).ofLp 0 + b := Real.sq_sqrt hpos.le
  set φ := 2 * Real.pi * (α₀ + t / (2 * Real.pi))
  have hproj_deriv : ∀ i : Fin (p + 1),
      HasDerivAt (fun s => (γ s).ofLp i) (2 * ((γ t).ofLp 0 + b) * (G.eval (γ t)).ofLp i) t := by
    intro i
    have h1 := ((EuclideanSpace.proj i : Euc (p + 1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hγ)
    simpa [EuclideanSpace.proj, Function.comp_def] using h1
  have hsqrt_deriv : HasDerivAt (fun s => Real.sqrt ((γ s).ofLp 0 + b))
      (r * (G.eval (γ t)).ofLp 0) t := by
    have hadd : HasDerivAt (fun s => (γ s).ofLp 0 + b)
        (2 * ((γ t).ofLp 0 + b) * (G.eval (γ t)).ofLp 0) t := (hproj_deriv 0).add_const b
    have hsq : HasDerivAt (fun s => Real.sqrt ((γ s).ofLp 0 + b))
        (1 / (2 * Real.sqrt ((γ t).ofLp 0 + b)) * (2 * ((γ t).ofLp 0 + b) * (G.eval (γ t)).ofLp 0)) t :=
      (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp t hadd
    convert hsq using 1
    change r * (G.eval (γ t)).ofLp 0 = 1 / (2 * r) * (2 * ((γ t).ofLp 0 + b) * (G.eval (γ t)).ofLp 0)
    rw [← hr_sq]
    field_simp [hr_ne]
  have hangle_deriv : HasDerivAt (fun s => 2 * Real.pi * (α₀ + s / (2 * Real.pi))) 1 t := by
    have h1 : HasDerivAt (fun s : ℝ => α₀ + s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
      simpa using ((hasDerivAt_id t).div_const (2 * Real.pi)).const_add α₀
    convert h1.const_mul (2 * Real.pi) using 1
    field_simp [Real.pi_ne_zero]
  have hcos_deriv : HasDerivAt (fun s => Real.cos (2 * Real.pi * (α₀ + s / (2 * Real.pi))))
      (-Real.sin φ) t := by
    simpa [φ, Function.comp_def] using (Real.hasDerivAt_cos φ).comp t hangle_deriv
  have hsin_deriv : HasDerivAt (fun s => Real.sin (2 * Real.pi * (α₀ + s / (2 * Real.pi))))
      (Real.cos φ) t := by
    simpa [φ, Function.comp_def] using (Real.hasDerivAt_sin φ).comp t hangle_deriv
  have ⟨he0, he1, hej⟩ := liftPolyField_eval G b (liftMap b (γ t) (α₀ + t / (2 * Real.pi)))
  rw [liftProj_liftMap b hpos.le] at he0 he1 hej
  -- Assemble via EuclideanSpace.equiv.symm (coordinatewise HasDerivAt)
  have hpi : HasDerivAt (fun s => (liftMap b (γ s) (α₀ + s / (2 * Real.pi))).ofLp)
      ((liftPolyField G b).eval (liftMap b (γ t) (α₀ + t / (2 * Real.pi)))).ofLp t := by
    have hcoord : ∀ i : Fin (p + 2),
        HasDerivAt (fun s => (liftMap b (γ s) (α₀ + s / (2 * Real.pi))).ofLp i)
          (((liftPolyField G b).eval (liftMap b (γ t) (α₀ + t / (2 * Real.pi)))).ofLp i) t := by
      intro i
      refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
      · rw [he0]
        change HasDerivAt (fun s => Real.sqrt ((γ s).ofLp 0 + b) * Real.cos (2 * Real.pi * (α₀ + s / (2 * Real.pi))))
          ((liftMap b (γ t) (α₀ + t / (2 * Real.pi))).ofLp 0 * (G.eval (γ t)).ofLp 0 -
            (liftMap b (γ t) (α₀ + t / (2 * Real.pi))).ofLp 1) t
        have hm := hsqrt_deriv.mul hcos_deriv
        convert hm using 1
        have h0v : (liftMap b (γ t) (α₀ + t / (2 * Real.pi))).ofLp 0 = r * Real.cos φ := rfl
        have h1v : (liftMap b (γ t) (α₀ + t / (2 * Real.pi))).ofLp 1 = r * Real.sin φ := rfl
        rw [h0v, h1v]; ring
      · change HasDerivAt (fun s => (liftMap b (γ s) (α₀ + s / (2 * Real.pi))).ofLp (0 : Fin (p + 1)).succ)
          (((liftPolyField G b).eval (liftMap b (γ t) (α₀ + t / (2 * Real.pi)))).ofLp 1) t
        rw [he1]
        change HasDerivAt (fun s => Real.sqrt ((γ s).ofLp 0 + b) * Real.sin (2 * Real.pi * (α₀ + s / (2 * Real.pi))))
          ((liftMap b (γ t) (α₀ + t / (2 * Real.pi))).ofLp 1 * (G.eval (γ t)).ofLp 0 +
            (liftMap b (γ t) (α₀ + t / (2 * Real.pi))).ofLp 0) t
        have hm := hsqrt_deriv.mul hsin_deriv
        convert hm using 1
        have h0v : (liftMap b (γ t) (α₀ + t / (2 * Real.pi))).ofLp 0 = r * Real.cos φ := rfl
        have h1v : (liftMap b (γ t) (α₀ + t / (2 * Real.pi))).ofLp 1 = r * Real.sin φ := rfl
        rw [h0v, h1v]; ring
      · rw [hej j]
        change HasDerivAt (fun s => (γ s).ofLp j.succ)
          (2 * (((liftMap b (γ t) (α₀ + t / (2 * Real.pi))).ofLp 0) ^ 2 +
            ((liftMap b (γ t) (α₀ + t / (2 * Real.pi))).ofLp 1) ^ 2) * (G.eval (γ t)).ofLp j.succ) t
        have h0v : (liftMap b (γ t) (α₀ + t / (2 * Real.pi))).ofLp 0 = r * Real.cos φ := rfl
        have h1v : (liftMap b (γ t) (α₀ + t / (2 * Real.pi))).ofLp 1 = r * Real.sin φ := rfl
        rw [h0v, h1v]
        have hsc := Real.cos_sq_add_sin_sq φ
        have hsq2 : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = (γ t).ofLp 0 + b := by
          calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
              = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
            _ = ((γ t).ofLp 0 + b) * 1 := by rw [hr_sq, hsc]
            _ = (γ t).ofLp 0 + b := mul_one _
        rw [hsq2]
        exact hproj_deriv j.succ
    have hfd : HasFDerivAt (fun s => (liftMap b (γ s) (α₀ + s / (2 * Real.pi))).ofLp)
        (ContinuousLinearMap.pi fun i =>
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (((liftPolyField G b).eval (liftMap b (γ t) (α₀ + t / (2 * Real.pi)))).ofLp i)) t :=
      hasFDerivAt_pi.mpr fun i => (hcoord i).hasFDerivAt
    simpa [hasDerivAt_iff_hasFDerivAt] using hfd.hasDerivAt
  exact (EuclideanSpace.equiv (Fin (p + 2)) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi

/-- Embedding `ℝ^d × ℝ ≃ ℝ^{d+1}` via `Fin.snoc` / splitting the last coordinate. -/
noncomputable def splitLast {d : ℕ} (θ : Euc (d + 1)) : Euc d × ℝ :=
  (WithLp.toLp 2 (fun i : Fin d => θ.ofLp i.castSucc), θ.ofLp (Fin.last d))

lemma splitLast_contDiff {d : ℕ} : ContDiff ℝ ∞ (splitLast (d := d)) := by
  refine ContDiff.prodMk ?_ (EuclideanSpace.proj (Fin.last d) : Euc (d + 1) →L[ℝ] ℝ).contDiff
  apply (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
  rw [contDiff_pi]
  exact fun i => (EuclideanSpace.proj i.castSucc : Euc (d + 1) →L[ℝ] ℝ).contDiff

/-- Lift a `C^∞` embedded `d`-torus `T` in `{y₀ + b > 0} ⊆ ℝ^{p+1}` to a `C^∞` embedded
`(d + 1)`-torus in `ℝ^{p+2}` (Section 5b). -/
noncomputable def liftTorus {d p : ℕ} (T : EmbeddedTorus ∞ d (p + 1) Set.univ) (b : ℝ)
    (hpos : ∀ θ : Euc d, 0 < (T.param θ).ofLp 0 + b) :
    EmbeddedTorus ∞ (d + 1) (p + 2) Set.univ where
  param := fun θ => liftMap b (T.param (splitLast θ).1) (splitLast θ).2
  smooth := by
    have hT : ContDiff ℝ ∞ (fun θ : Euc (d + 1) => T.param (splitLast θ).1) :=
      T.smooth.comp (contDiff_fst.comp splitLast_contDiff)
    have hα : ContDiff ℝ ∞ (fun θ : Euc (d + 1) => (splitLast θ).2) :=
      contDiff_snd.comp splitLast_contDiff
    have h0 : ContDiff ℝ ∞ (fun θ : Euc (d + 1) => (T.param (splitLast θ).1).ofLp 0 + b) :=
      ((EuclideanSpace.proj (0 : Fin (p + 1)) : Euc (p + 1) →L[ℝ] ℝ).contDiff.comp hT).add contDiff_const
    have hsqrt : ContDiff ℝ ∞ (fun θ : Euc (d + 1) => Real.sqrt ((T.param (splitLast θ).1).ofLp 0 + b)) :=
      h0.sqrt fun θ => ne_of_gt (hpos (splitLast θ).1)
    have h2piα : ContDiff ℝ ∞ (fun θ : Euc (d + 1) => 2 * Real.pi * (splitLast θ).2) :=
      contDiff_const.mul hα
    apply (EuclideanSpace.equiv (Fin (p + 2)) ℝ).symm.contDiff.comp
    rw [contDiff_pi]
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
    · change ContDiff ℝ ∞ (fun θ => Real.sqrt ((T.param (splitLast θ).1).ofLp 0 + b) *
        Real.cos (2 * Real.pi * (splitLast θ).2))
      exact hsqrt.mul h2piα.cos
    · change ContDiff ℝ ∞ (fun θ => Real.sqrt ((T.param (splitLast θ).1).ofLp 0 + b) *
        Real.sin (2 * Real.pi * (splitLast θ).2))
      exact hsqrt.mul h2piα.sin
    · change ContDiff ℝ ∞ (fun θ => (T.param (splitLast θ).1).ofLp j.succ)
      exact (EuclideanSpace.proj j.succ : Euc (p + 1) →L[ℝ] ℝ).contDiff.comp hT
  periodic := by
    intro θ k
    have hfst : (splitLast (θ + WithLp.toLp 2 (fun i => (k i : ℝ)))).1 =
        (splitLast θ).1 + WithLp.toLp 2 (fun i : Fin d => (k i.castSucc : ℝ)) := by
      ext i; simp [splitLast]
    have hsnd : (splitLast (θ + WithLp.toLp 2 (fun i => (k i : ℝ)))).2 =
        (splitLast θ).2 + (k (Fin.last d) : ℝ) := by
      simp [splitLast]
    dsimp only
    rw [hfst, hsnd, T.periodic]
    ext i
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
    · simp only [liftMap, WithLp.ofLp_toLp, Fin.cases_zero]
      have harg : 2 * Real.pi * ((splitLast θ).2 + (k (Fin.last d) : ℝ)) =
          2 * Real.pi * (splitLast θ).2 + (k (Fin.last d) : ℤ) * (2 * Real.pi) := by ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    · simp only [liftMap, WithLp.ofLp_toLp, Fin.cases_succ, Fin.cases_zero]
      have harg : 2 * Real.pi * ((splitLast θ).2 + (k (Fin.last d) : ℝ)) =
          2 * Real.pi * (splitLast θ).2 + (k (Fin.last d) : ℤ) * (2 * Real.pi) := by ring
      rw [harg, Real.sin_add_int_mul_two_pi]
    · simp [liftMap]
  injModZ := by
    intro θ₁ θ₂ heq
    have hproj : T.param (splitLast θ₁).1 = T.param (splitLast θ₂).1 := by
      have h := congrArg (liftProj b) heq
      rwa [liftProj_liftMap b (hpos _).le, liftProj_liftMap b (hpos _).le] at h
    obtain ⟨k_d, hk_d⟩ := T.injModZ _ _ hproj
    have hr_pos : 0 < Real.sqrt ((T.param (splitLast θ₁).1).ofLp 0 + b) :=
      Real.sqrt_pos.mpr (hpos _)
    have hcos : Real.cos (2 * Real.pi * (splitLast θ₁).2) =
        Real.cos (2 * Real.pi * (splitLast θ₂).2) := by
      have h0 := congrArg (fun x : Euc (p + 2) => x.ofLp 0) heq
      simp only [liftMap, WithLp.ofLp_toLp, Fin.cases_zero] at h0
      rw [hproj] at h0
      exact mul_left_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hpos _))) h0
    have hsin : Real.sin (2 * Real.pi * (splitLast θ₁).2) =
        Real.sin (2 * Real.pi * (splitLast θ₂).2) := by
      have h1 := congrArg (fun x : Euc (p + 2) => x.ofLp 1) heq
      simp only [liftMap, WithLp.ofLp_toLp, Fin.cases_succ, Fin.cases_zero] at h1
      rw [hproj] at h1
      exact mul_left_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hpos _))) h1
    have hdiff_sin : Real.sin (2 * Real.pi * ((splitLast θ₁).2 - (splitLast θ₂).2)) = 0 := by
      have : 2 * Real.pi * ((splitLast θ₁).2 - (splitLast θ₂).2) =
          2 * Real.pi * (splitLast θ₁).2 - 2 * Real.pi * (splitLast θ₂).2 := by ring
      rw [this, Real.sin_sub, hsin, hcos]; ring
    have hdiff_cos : Real.cos (2 * Real.pi * ((splitLast θ₁).2 - (splitLast θ₂).2)) = 1 := by
      have : 2 * Real.pi * ((splitLast θ₁).2 - (splitLast θ₂).2) =
          2 * Real.pi * (splitLast θ₁).2 - 2 * Real.pi * (splitLast θ₂).2 := by ring
      rw [this, Real.cos_sub, hcos, hsin]
      have := Real.cos_sq_add_sin_sq (2 * Real.pi * (splitLast θ₂).2)
      linarith
    rw [Real.sin_eq_zero_iff] at hdiff_sin
    rcases hdiff_sin with ⟨m, hm⟩
    have hm_even : Even m := by
      by_contra hodd
      have hcos_m : Real.cos (m * Real.pi) = -1 := by
        rw [Real.cos_int_mul_pi]
        rcases Int.not_even_iff_odd.mp hodd with ⟨r, rfl⟩
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
        norm_num
      rw [hm] at hcos_m
      linarith
    rcases hm_even with ⟨k_last, rfl⟩
    have hlast : (splitLast θ₁).2 - (splitLast θ₂).2 = (k_last : ℝ) := by
      have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      apply mul_left_cancel₀ hpi
      push_cast at hm
      linarith
    refine ⟨Fin.snoc k_d k_last, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [splitLast] using hlast
    · simpa [splitLast] using hk_d j
  immersion := by
    -- If fderiv (liftParam) θ v = 0, composing with liftProj gives fderiv (T.param) (splitLast θ).1 (splitLast v).1 = 0,
    -- hence (splitLast v).1 = 0 by T.immersion; then the (u, v) derivatives give 2π √(y₀+b) * (splitLast v).2 = 0!
    intro θ v₁ v₂ hfv
    set f : Euc (d + 1) → Euc (p + 2) := fun η => liftMap b (T.param (splitLast η).1) (splitLast η).2
    have hsub : fderiv ℝ f θ (v₁ - v₂) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hfv
    set w := v₁ - v₂
    have hf_diff : DifferentiableAt ℝ f θ := by
      have hT : ContDiff ℝ ∞ (fun η : Euc (d + 1) => T.param (splitLast η).1) :=
        T.smooth.comp (contDiff_fst.comp splitLast_contDiff)
      have hα : ContDiff ℝ ∞ (fun η : Euc (d + 1) => (splitLast η).2) :=
        contDiff_snd.comp splitLast_contDiff
      have h0 : ContDiff ℝ ∞ (fun η : Euc (d + 1) => (T.param (splitLast η).1).ofLp 0 + b) :=
        ((EuclideanSpace.proj (0 : Fin (p + 1)) : Euc (p + 1) →L[ℝ] ℝ).contDiff.comp hT).add contDiff_const
      have hsqrt : ContDiff ℝ ∞ (fun η : Euc (d + 1) => Real.sqrt ((T.param (splitLast η).1).ofLp 0 + b)) :=
        h0.sqrt fun η => ne_of_gt (hpos (splitLast η).1)
      have h2piα : ContDiff ℝ ∞ (fun η : Euc (d + 1) => 2 * Real.pi * (splitLast η).2) :=
        contDiff_const.mul hα
      have hf_sm : ContDiff ℝ ∞ f := by
        apply (EuclideanSpace.equiv (Fin (p + 2)) ℝ).symm.contDiff.comp
        rw [contDiff_pi]
        intro i
        refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
        · change ContDiff ℝ ∞ (fun η => Real.sqrt ((T.param (splitLast η).1).ofLp 0 + b) *
            Real.cos (2 * Real.pi * (splitLast η).2))
          exact hsqrt.mul h2piα.cos
        · change ContDiff ℝ ∞ (fun η => Real.sqrt ((T.param (splitLast η).1).ofLp 0 + b) *
            Real.sin (2 * Real.pi * (splitLast η).2))
          exact hsqrt.mul h2piα.sin
        · change ContDiff ℝ ∞ (fun η => (T.param (splitLast η).1).ofLp j.succ)
          exact (EuclideanSpace.proj j.succ : Euc (p + 1) →L[ℝ] ℝ).contDiff.comp hT
      exact hf_sm.differentiable (by simp) θ
    -- Compose f with liftProj b: liftProj b ∘ f = T.param ∘ fst ∘ splitLast
    have hcomp_eq : liftProj b ∘ f = fun η => T.param (splitLast η).1 := by
      ext η i; exact congrArg (fun y : Euc (p + 1) => y.ofLp i) (liftProj_liftMap b (hpos _).le _)
    have hproj_diff : DifferentiableAt ℝ (liftProj b) (f θ) :=
      (liftProj_contDiff b).differentiable (by simp) (f θ)
    have hchain := fderiv_comp θ hproj_diff hf_diff
    rw [hcomp_eq] at hchain
    have hw_fst_zero : fderiv ℝ (fun η => T.param (splitLast η).1) θ w = 0 := by
      rw [hchain, ContinuousLinearMap.comp_apply, hsub, map_zero]
    -- Differentiate T.param ∘ (fst ∘ splitLast) using linearity of fst ∘ splitLast
    let Lfst : Euc (d + 1) →L[ℝ] Euc d :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin d => EuclideanSpace.proj i.castSucc)
    have hLfst : ∀ η, (splitLast η).1 = Lfst η := fun η => by ext i; rfl
    have hchain2 : fderiv ℝ (fun η => T.param (splitLast η).1) θ =
        (fderiv ℝ T.param (splitLast θ).1).comp Lfst := by
      have : (fun η => T.param (splitLast η).1) = T.param ∘ Lfst := funext fun η => by rw [hLfst]; rfl
      rw [this]
      have h1 := fderiv_comp θ (T.smooth.differentiable (by simp) (Lfst θ)) Lfst.differentiableAt
      rw [Lfst.fderiv] at h1
      simpa [hLfst] using h1
    rw [hchain2, ContinuousLinearMap.comp_apply] at hw_fst_zero
    have hw_d : Lfst w = 0 := T.immersion (splitLast θ).1 (by rwa [map_zero])
    -- Now compute directional derivative along s ↦ θ + s • w at s = 0
    have hdir : HasDerivAt (fun s : ℝ => f (θ + s • w)) 0 0 := by
      have hline : HasDerivAt (fun s : ℝ => θ + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add θ
      have hf_at0 : HasFDerivAt f (fderiv ℝ f θ) (θ + (0 : ℝ) • w) := by
        simpa using hf_diff.hasFDerivAt
      have h1 := hf_at0.comp_hasDerivAt (0 : ℝ) hline
      simpa [Function.comp_def, hsub] using h1
    -- Since Lfst w = 0, (splitLast (θ + s • w)).1 = (splitLast θ).1 is CONSTANT in s!
    have hconst_fst : ∀ s : ℝ, (splitLast (θ + s • w)).1 = (splitLast θ).1 := by
      intro s
      rw [hLfst, map_add, map_smul, hw_d, smul_zero, add_zero, hLfst]
    have hsnd_line : ∀ s : ℝ, (splitLast (θ + s • w)).2 = (splitLast θ).2 + s * w.ofLp (Fin.last d) := by
      intro s; simp [splitLast]
    set r := Real.sqrt ((T.param (splitLast θ).1).ofLp 0 + b)
    set φ := 2 * Real.pi * (splitLast θ).2
    have h0_zero : HasDerivAt (fun s : ℝ => (f (θ + s • w)).ofLp 0) 0 0 := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (0 : Fin (p + 2)) : Euc (p + 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdir
    have h1_zero : HasDerivAt (fun s : ℝ => (f (θ + s • w)).ofLp 1) 0 0 := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (1 : Fin (p + 2)) : Euc (p + 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdir
    have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * ((splitLast θ).2 + s * w.ofLp (Fin.last d)))
        (2 * Real.pi * w.ofLp (Fin.last d)) (0 : ℝ) := by
      have h1 : HasDerivAt (fun s : ℝ => (splitLast θ).2 + s * w.ofLp (Fin.last d))
          (w.ofLp (Fin.last d)) (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.ofLp (Fin.last d))).const_add (splitLast θ).2
      simpa using h1.const_mul (2 * Real.pi)
    have h0_calc : HasDerivAt (fun s : ℝ => (f (θ + s • w)).ofLp 0)
        (-(r * Real.sin φ * (2 * Real.pi * w.ofLp (Fin.last d)))) (0 : ℝ) := by
      have heq_f : (fun s : ℝ => (f (θ + s • w)).ofLp 0) =
          fun s : ℝ => r * Real.cos (2 * Real.pi * ((splitLast θ).2 + s * w.ofLp (Fin.last d))) := by
        ext s; simp only [f, liftMap, WithLp.ofLp_toLp, Fin.cases_zero, hconst_fst, hsnd_line, r]
      rw [heq_f]
      have hcos0 : HasDerivAt Real.cos (-Real.sin φ)
          (2 * Real.pi * ((splitLast θ).2 + (0 : ℝ) * w.ofLp (Fin.last d))) := by
        simpa [φ] using Real.hasDerivAt_cos φ
      have hcos := (hcos0.comp (0 : ℝ) hlin).const_mul r
      have hcos' : HasDerivAt (fun s : ℝ => r * Real.cos (2 * Real.pi * ((splitLast θ).2 + s * w.ofLp (Fin.last d))))
          (r * (-Real.sin φ * (2 * Real.pi * w.ofLp (Fin.last d)))) (0 : ℝ) := hcos
      convert hcos' using 1; ring
    have h1_calc : HasDerivAt (fun s : ℝ => (f (θ + s • w)).ofLp 1)
        (r * Real.cos φ * (2 * Real.pi * w.ofLp (Fin.last d))) (0 : ℝ) := by
      have heq_f : (fun s : ℝ => (f (θ + s • w)).ofLp 1) =
          fun s : ℝ => r * Real.sin (2 * Real.pi * ((splitLast θ).2 + s * w.ofLp (Fin.last d))) := by
        ext s; change (liftMap b (T.param (splitLast (θ + s • w)).1) (splitLast (θ + s • w)).2).ofLp (0 : Fin (p + 1)).succ = _
        simp only [liftMap, WithLp.ofLp_toLp, Fin.cases_succ, Fin.cases_zero, hconst_fst, hsnd_line, r]
      rw [heq_f]
      have hsin0 : HasDerivAt Real.sin (Real.cos φ)
          (2 * Real.pi * ((splitLast θ).2 + (0 : ℝ) * w.ofLp (Fin.last d))) := by
        simpa [φ] using Real.hasDerivAt_sin φ
      have hsin := (hsin0.comp (0 : ℝ) hlin).const_mul r
      have hsin' : HasDerivAt (fun s : ℝ => r * Real.sin (2 * Real.pi * ((splitLast θ).2 + s * w.ofLp (Fin.last d))))
          (r * (Real.cos φ * (2 * Real.pi * w.ofLp (Fin.last d)))) (0 : ℝ) := hsin
      convert hsin' using 1; ring
    have heq0 := h0_calc.unique h0_zero
    have heq1 := h1_calc.unique h1_zero
    have hsq0 : (r * (2 * Real.pi * w.ofLp (Fin.last d))) ^ 2 = 0 := by
      have hsc := Real.cos_sq_add_sin_sq φ
      calc (r * (2 * Real.pi * w.ofLp (Fin.last d))) ^ 2
          = (r * (2 * Real.pi * w.ofLp (Fin.last d))) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by
            rw [hsc, mul_one]
        _ = (r * Real.cos φ * (2 * Real.pi * w.ofLp (Fin.last d))) ^ 2 +
            (-(r * Real.sin φ * (2 * Real.pi * w.ofLp (Fin.last d)))) ^ 2 := by ring
        _ = 0 ^ 2 + 0 ^ 2 := by rw [heq1, heq0]
        _ = 0 := by ring
    have hprod0 : r * (2 * Real.pi * w.ofLp (Fin.last d)) = 0 := sq_eq_zero_iff.mp hsq0
    have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hpos _))
    have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hw_last : w.ofLp (Fin.last d) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hr_ne)).resolve_left h2pi_ne
    have hw_zero : w = 0 := by
      ext i
      refine Fin.lastCases hw_last (fun j => ?_) i
      have hj := congrArg (fun x : Euc d => x.ofLp j) hw_d
      simpa [Lfst] using hj
    exact sub_eq_zero.mp hw_zero
  subset_ambient := fun _ => Set.mem_univ _

lemma liftTorus_disjoint {d p : ℕ} (T₁ T₂ : EmbeddedTorus ∞ d (p + 1) Set.univ) (b : ℝ)
    (h1 : ∀ θ, 0 < (T₁.param θ).ofLp 0 + b) (h2 : ∀ θ, 0 < (T₂.param θ).ofLp 0 + b)
    (hdisj : Disjoint T₁.carrier T₂.carrier) :
    Disjoint (liftTorus T₁ b h1).carrier (liftTorus T₂ b h2).carrier := by
  rw [Set.disjoint_left]
  rintro x ⟨θ₁, rfl⟩ ⟨θ₂, hx2⟩
  have hproj := congrArg (liftProj b) hx2
  change liftProj b (liftMap b (T₂.param (splitLast θ₂).1) (splitLast θ₂).2) =
    liftProj b (liftMap b (T₁.param (splitLast θ₁).1) (splitLast θ₁).2) at hproj
  rw [liftProj_liftMap b (h2 _).le, liftProj_liftMap b (h1 _).le] at hproj
  exact Set.disjoint_left.mp hdisj ⟨(splitLast θ₁).1, rfl⟩ ⟨(splitLast θ₂).1, hproj⟩

/-! ### 4. Compactness, projection ODE, and local maximality lift -/

lemma liftMap_add_int {p : ℕ} (b : ℝ) (y : Euc (p + 1)) (α : ℝ) (k : ℤ) :
    liftMap b y (α + (k : ℝ)) = liftMap b y α := by
  ext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
  · simp only [liftMap, WithLp.ofLp_toLp, Fin.cases_zero]
    have harg : 2 * Real.pi * (α + (k : ℝ)) = 2 * Real.pi * α + (k : ℤ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  · simp only [liftMap, WithLp.ofLp_toLp, Fin.cases_succ, Fin.cases_zero]
    have harg : 2 * Real.pi * (α + (k : ℝ)) = 2 * Real.pi * α + (k : ℤ) * (2 * Real.pi) := by ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  · simp [liftMap]

lemma liftMap_continuousOn {p : ℕ} (b : ℝ) :
    Continuous (fun q : Euc (p + 1) × ℝ => liftMap b q.1 q.2) := by
  apply (EuclideanSpace.equiv (Fin (p + 2)) ℝ).symm.continuous.comp
  rw [continuous_pi_iff]
  intro i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
  · change Continuous (fun q : Euc (p + 1) × ℝ =>
      Real.sqrt (q.1.ofLp 0 + b) * Real.cos (2 * Real.pi * q.2))
    have h0 : Continuous (fun q : Euc (p + 1) × ℝ => q.1.ofLp 0 + b) :=
      ((EuclideanSpace.proj (0 : Fin (p + 1)) : Euc (p + 1) →L[ℝ] ℝ).continuous.comp continuous_fst).add continuous_const
    exact h0.sqrt.mul (Real.continuous_cos.comp (continuous_const.mul continuous_snd))
  · change Continuous (fun q : Euc (p + 1) × ℝ =>
      Real.sqrt (q.1.ofLp 0 + b) * Real.sin (2 * Real.pi * q.2))
    have h0 : Continuous (fun q : Euc (p + 1) × ℝ => q.1.ofLp 0 + b) :=
      ((EuclideanSpace.proj (0 : Fin (p + 1)) : Euc (p + 1) →L[ℝ] ℝ).continuous.comp continuous_fst).add continuous_const
    exact h0.sqrt.mul (Real.continuous_sin.comp (continuous_const.mul continuous_snd))
  · change Continuous (fun q : Euc (p + 1) × ℝ => q.1.ofLp j.succ)
    exact (EuclideanSpace.proj j.succ : Euc (p + 1) →L[ℝ] ℝ).continuous.comp continuous_fst

/-- The lifted compact set `K' = liftMap b '' (K × [0, 1])` contains every lifted torus from `K`. -/
lemma liftTorus_compact_union {d p : ℕ} {K : Set (Euc (p + 1))} (hK : IsCompact K) (b : ℝ) :
    ∃ K' : Set (Euc (p + 2)), IsCompact K' ∧
      ∀ (T : EmbeddedTorus ∞ d (p + 1) Set.univ) (hpos : ∀ θ, 0 < (T.param θ).ofLp 0 + b),
        T.carrier ⊆ K → (liftTorus T b hpos).carrier ⊆ K' := by
  let K' : Set (Euc (p + 2)) := (fun q : Euc (p + 1) × ℝ => liftMap b q.1 q.2) '' (K ×ˢ Icc 0 1)
  refine ⟨K', (hK.prod isCompact_Icc).image (liftMap_continuousOn b), fun T hpos hTK => ?_⟩
  rintro x ⟨θ, rfl⟩
  let α := (splitLast θ).2
  let k : ℤ := ⌊α⌋
  let α' : ℝ := α - (k : ℝ)
  have hα' : α' ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le α), le_of_lt (by linarith [Int.lt_floor_add_one α])⟩
  refine ⟨(T.param (splitLast θ).1, α'), ⟨hTK ⟨(splitLast θ).1, rfl⟩, hα'⟩, ?_⟩
  change liftMap b (T.param (splitLast θ).1) α' = liftMap b (T.param (splitLast θ).1) α
  have hrew : α = α' + (k : ℝ) := by simp [α']
  conv_rhs => rw [hrew]
  exact (liftMap_add_int b _ α' k).symm

/-- Every trajectory `η` of `liftPolyField G b` projects under `liftProj b` to an exact trajectory
of the positively time-reparametrized field `y ↦ (2 * (y₀ + b)) • G.eval y`. -/
lemma hasDerivAt_liftProj_of_liftPolyField {p : ℕ} (G : PolyVectorField (p + 1)) (b : ℝ)
    {η : ℝ → Euc (p + 2)} {t : ℝ}
    (hη : HasDerivAt η ((liftPolyField G b).eval (η t)) t) :
    HasDerivAt (fun s => liftProj b (η s))
      ((2 * ((liftProj b (η t)).ofLp 0 + b)) • G.eval (liftProj b (η t))) t := by
  have hcoord : ∀ i : Fin (p + 2),
      HasDerivAt (fun s => (η s).ofLp i) (((liftPolyField G b).eval (η t)).ofLp i) t := fun i => by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj i : Euc (p + 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hη
  have ⟨he0, he1, hej⟩ := liftPolyField_eval G b (η t)
  have hpi : HasDerivAt (fun s => (liftProj b (η s)).ofLp)
      (((2 * ((liftProj b (η t)).ofLp 0 + b)) • G.eval (liftProj b (η t)))).ofLp t := by
    have hcomp : ∀ i : Fin (p + 1),
        HasDerivAt (fun s => (liftProj b (η s)).ofLp i)
          (((2 * ((liftProj b (η t)).ofLp 0 + b)) • G.eval (liftProj b (η t))).ofLp i) t := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · change HasDerivAt (fun s => (η s).ofLp 0 ^ 2 + (η s).ofLp 1 ^ 2 - b)
          (2 * (((η t).ofLp 0 ^ 2 + (η t).ofLp 1 ^ 2 - b) + b) * (G.eval (liftProj b (η t))).ofLp 0) t
        have hd0 := (hcoord 0).pow 2
        have hd1 := (hcoord 1).pow 2
        have hsum := (hd0.add hd1).sub_const b
        convert hsum using 1
        rw [he0, he1]; ring
      · change HasDerivAt (fun s => (η s).ofLp j.succ.succ)
          (2 * (((η t).ofLp 0 ^ 2 + (η t).ofLp 1 ^ 2 - b) + b) * (G.eval (liftProj b (η t))).ofLp j.succ) t
        have hdj := hcoord j.succ.succ
        rw [hej j] at hdj
        convert hdj using 1
        ring
    have hfd : HasFDerivAt (fun s => (liftProj b (η s)).ofLp)
        (ContinuousLinearMap.pi fun i =>
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (((2 * ((liftProj b (η t)).ofLp 0 + b)) • G.eval (liftProj b (η t))).ofLp i)) t :=
      hasFDerivAt_pi.mpr fun i => (hcomp i).hasFDerivAt
    exact hasDerivAt_iff_hasFDerivAt.mpr (by
      convert hfd using 1
      ext s i; simp)
  exact (EuclideanSpace.equiv (Fin (p + 1)) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi

/-- Any point `x ∈ ℝ^{p+2}` with `x₀² + x₁² > 0` lies in the image of `liftMap b` over `liftProj b x`. -/
lemma exists_alpha_liftMap_eq {p : ℕ} (b : ℝ) {x : Euc (p + 2)}
    (hpos : 0 < (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) :
    ∃ α : ℝ, liftMap b (liftProj b x) α = x := by
  let z : ℂ := ⟨x.ofLp 0, x.ofLp 1⟩
  have hz_ne : z ≠ 0 := by
    intro h0
    have hre : x.ofLp 0 = 0 := congrArg Complex.re h0
    have him : x.ofLp 1 = 0 := congrArg Complex.im h0
    rw [hre, him] at hpos; norm_num at hpos
  have hz_norm : ‖z‖ = Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [z, sq]
  refine ⟨z.arg / (2 * Real.pi), ?_⟩
  have harg : 2 * Real.pi * (z.arg / (2 * Real.pi)) = z.arg := by
    field_simp [Real.pi_ne_zero]
  have h0_eq : (liftProj b x).ofLp 0 + b = (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
    simp [liftProj]
  ext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
  · simp only [liftMap, WithLp.ofLp_toLp, Fin.cases_zero, h0_eq, harg, ← hz_norm]
    exact Complex.norm_mul_cos_arg z
  · simp only [liftMap, WithLp.ofLp_toLp, Fin.cases_succ, Fin.cases_zero, h0_eq, harg, ← hz_norm]
    exact Complex.norm_mul_sin_arg z
  · simp [liftMap, liftProj]

/-- Local maximality persists under the Section 5b lift. -/
theorem liftTorus_isLocallyMaximal {d p : ℕ} (G : PolyVectorField (p + 1)) (b : ℝ)
    (T : EmbeddedTorus ∞ d (p + 1) Set.univ)
    (hpos : ∀ θ, 0 < (T.param θ).ofLp 0 + b)
    (hmax : IsLocallyMaximal G.eval Set.univ T.carrier) :
    IsLocallyMaximal (liftPolyField G b).eval Set.univ (liftTorus T b hpos).carrier := by
  let m : Euc (p + 1) → ℝ := fun y => 2 * (y.ofLp 0 + b)
  have hm_cd : ContDiff ℝ ∞ m :=
    contDiff_const.mul (((EuclideanSpace.proj (0 : Fin (p + 1)) : Euc (p + 1) →L[ℝ] ℝ).contDiff).add contDiff_const)
  have hm_pos : ∀ y ∈ T.carrier, 0 < m y := by
    rintro y ⟨θ, rfl⟩; dsimp only [m]; linarith [hpos θ]
  obtain ⟨ε₀, hε₀, hloc_G'⟩ := timeReparam_isLocallyMaximal hm_cd T.isCompact_carrier ⟨T.param 0, 0, rfl⟩ hm_pos hmax
  let T' := liftTorus T b hpos
  have hK' : IsCompact T'.carrier := T'.isCompact_carrier
  have hK'ne : T'.carrier.Nonempty := ⟨T'.param 0, 0, rfl⟩
  -- Open neighborhood of T'.carrier where u² + v² > 0 and infDist (liftProj b x) T.carrier < ε₀!
  let W : Set (Euc (p + 2)) :=
    {x | 0 < (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 ∧ Metric.infDist (liftProj b x) T.carrier < ε₀}
  have hW_open : IsOpen W := by
    have h1 : IsOpen {x : Euc (p + 2) | 0 < (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2} :=
      isOpen_lt continuous_const
        ((((EuclideanSpace.proj (0 : Fin (p + 2)) : Euc (p + 2) →L[ℝ] ℝ).continuous).pow 2).add
         (((EuclideanSpace.proj (1 : Fin (p + 2)) : Euc (p + 2) →L[ℝ] ℝ).continuous).pow 2))
    have h2 : IsOpen {x : Euc (p + 2) | Metric.infDist (liftProj b x) T.carrier < ε₀} :=
      isOpen_lt (Metric.continuous_infDist_pt T.carrier |>.comp (liftProj_contDiff b).continuous) continuous_const
    exact h1.inter h2
  have hK'W : T'.carrier ⊆ W := by
    rintro x ⟨θ, rfl⟩
    have hproj : liftProj b (T'.param θ) = T.param (splitLast θ).1 :=
      liftProj_liftMap b (hpos _).le _
    show 0 < (T'.param θ).ofLp 0 ^ 2 + (T'.param θ).ofLp 1 ^ 2 ∧
      Metric.infDist (liftProj b (T'.param θ)) T.carrier < ε₀
    refine ⟨?_, ?_⟩
    · have h0 : (liftProj b (T'.param θ)).ofLp 0 = (T'.param θ).ofLp 0 ^ 2 + (T'.param θ).ofLp 1 ^ 2 - b := by
        simp [liftProj]
      have hpos' := hpos (splitLast θ).1
      rw [← hproj, h0] at hpos'
      linarith
    · have hmem_T : T.param (splitLast θ).1 ∈ T.carrier := ⟨(splitLast θ).1, rfl⟩
      rw [hproj, Metric.infDist_zero_of_mem hmem_T]
      exact hε₀
  -- Compactness of T'.carrier gives ε₁ > 0 such that infDist x T'.carrier < ε₁ → x ∈ W
  have hex_ε₁ : ∃ ε₁ > (0 : ℝ), ∀ x : Euc (p + 2), Metric.infDist x T'.carrier < ε₁ → x ∈ W := by
    have hpt : ∀ z ∈ T'.carrier, ∃ r > 0, ball z (2 * r) ⊆ W := fun z hz => by
      rcases Metric.isOpen_iff.mp hW_open z (hK'W hz) with ⟨r, hr, hsub⟩
      exact ⟨r / 2, by linarith, by simpa [mul_div_cancel₀] using hsub⟩
    have hpt_all : ∀ z : Euc (p + 2), ∃ r > 0, z ∈ T'.carrier → ball z (2 * r) ⊆ W := fun z => by
      by_cases hz : z ∈ T'.carrier
      · obtain ⟨r, hr, hs⟩ := hpt z hz; exact ⟨r, hr, fun _ => hs⟩
      · exact ⟨1, zero_lt_one, fun h => (hz h).elim⟩
    choose r_of hr_pos hr_sub using hpt_all
    obtain ⟨s, hsK, hs_fin, hcov⟩ := hK'.elim_finite_subcover_image
      (fun z _ => isOpen_ball (x := z) (ε := r_of z))
      (fun z hz => mem_biUnion hz (mem_ball_self (hr_pos z)))
    let sf : Finset (Euc (p + 2)) := hs_fin.toFinset
    have hsf_ne : sf.Nonempty := by
      rcases hK'ne with ⟨z₀, hz₀⟩
      rcases mem_iUnion₂.mp (hcov hz₀) with ⟨z, hz, _⟩
      exact ⟨z, hs_fin.mem_toFinset.mpr hz⟩
    let ε₁ : ℝ := sf.inf' hsf_ne r_of
    refine ⟨ε₁, (Finset.lt_inf'_iff hsf_ne).mpr fun z _ => hr_pos z, fun x hx => ?_⟩
    obtain ⟨z, hzK, hzdist⟩ := hK'.exists_infDist_eq_dist hK'ne x
    rw [hzdist] at hx
    rcases mem_iUnion₂.mp (hcov hzK) with ⟨w, hws, hzw⟩
    have hεw : ε₁ ≤ r_of w := Finset.inf'_le _ (hs_fin.mem_toFinset.mpr hws)
    exact hr_sub w (hsK hws) (mem_ball.mpr (by linarith [dist_triangle x z w, mem_ball.mp hzw]))
  obtain ⟨ε₁, hε₁, hε₁_W⟩ := hex_ε₁
  refine ⟨ε₁, hε₁, fun η hη hnear t => ?_⟩
  have hproj_traj : ∀ s : ℝ, liftProj b (η s) ∈ Set.univ ∧
      HasDerivAt (fun r => liftProj b (η r)) (m (liftProj b (η s)) • G.eval (liftProj b (η s))) s :=
    fun s => ⟨trivial, hasDerivAt_liftProj_of_liftPolyField G b (hη s).2⟩
  have hproj_near : ∀ s : ℝ, Metric.infDist (liftProj b (η s)) T.carrier < ε₀ :=
    fun s => (hε₁_W (η s) (hnear s)).2
  have hmem_T : liftProj b (η t) ∈ T.carrier := hloc_G' (fun s => liftProj b (η s)) hproj_traj hproj_near t
  rcases hmem_T with ⟨θ₀, hθ₀⟩
  obtain ⟨α, hα⟩ := exists_alpha_liftMap_eq b (hε₁_W (η t) (hnear t)).1
  rw [← hα, ← hθ₀]
  refine ⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin d => θ₀.ofLp i) α), ?_⟩
  change liftMap b (T.param (splitLast _).1) (splitLast _).2 = liftMap b (T.param θ₀) α
  have h1 : (splitLast (WithLp.toLp 2 (Fin.snoc (fun i : Fin d => θ₀.ofLp i) α))).1 = θ₀ := by
    ext i; simp [splitLast]
  have h2 : (splitLast (WithLp.toLp 2 (Fin.snoc (fun i : Fin d => θ₀.ofLp i) α))).2 = α := by
    simp [splitLast]
  rw [h1, h2]

/-! ### 5. Explicit lifted flow and absolute `j`-normal attraction lift -/

/-- Explicit lifted flow on `{u² + v² > 0} ⊆ ℝ^{p+2}` induced by a flow `Φ` of `2(y₀ + b) • G`. -/
noncomputable def liftFlow {p : ℕ} (b : ℝ) (Φ : ℝ → Euc (p + 1) → Euc (p + 1))
    (t : ℝ) (x : Euc (p + 2)) : Euc (p + 2) :=
  let u := x.ofLp 0
  let v := x.ofLp 1
  let r0 := Real.sqrt (u ^ 2 + v ^ 2)
  let y := Φ t (liftProj b x)
  let rt := Real.sqrt (y.ofLp 0 + b)
  let ratio := rt / r0
  WithLp.toLp 2 (Fin.cases
    (ratio * (u * Real.cos t - v * Real.sin t))
    (Fin.cases
      (ratio * (u * Real.sin t + v * Real.cos t))
      (fun j : Fin p => y.ofLp j.succ)))

lemma liftProj_liftFlow {p : ℕ} (b : ℝ) (Φ : ℝ → Euc (p + 1) → Euc (p + 1))
    (t : ℝ) (x : Euc (p + 2))
    (hx : 0 < (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2)
    (hy : 0 ≤ (Φ t (liftProj b x)).ofLp 0 + b) :
    liftProj b (liftFlow b Φ t x) = Φ t (liftProj b x) := by
  set u := x.ofLp 0; set v := x.ofLp 1
  set r0 := Real.sqrt (u ^ 2 + v ^ 2)
  set y := Φ t (liftProj b x)
  set rt := Real.sqrt (y.ofLp 0 + b)
  have hr0_sq : r0 ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hx.le
  have hr0_ne : r0 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  have hrt_sq : rt ^ 2 = y.ofLp 0 + b := Real.sq_sqrt hy
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [liftProj, liftFlow, WithLp.ofLp_toLp, Fin.cases_zero, Fin.cases_succ]
    change (rt / r0 * (u * Real.cos t - v * Real.sin t)) ^ 2 +
      (rt / r0 * (u * Real.sin t + v * Real.cos t)) ^ 2 - b = y.ofLp 0
    have hsc := Real.cos_sq_add_sin_sq t
    have hrot : (u * Real.cos t - v * Real.sin t) ^ 2 + (u * Real.sin t + v * Real.cos t) ^ 2 =
        (u ^ 2 + v ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    calc (rt / r0 * (u * Real.cos t - v * Real.sin t)) ^ 2 +
          (rt / r0 * (u * Real.sin t + v * Real.cos t)) ^ 2 - b
        = (rt / r0) ^ 2 * ((u * Real.cos t - v * Real.sin t) ^ 2 +
            (u * Real.sin t + v * Real.cos t) ^ 2) - b := by ring
      _ = (rt ^ 2 / r0 ^ 2) * ((u ^ 2 + v ^ 2) * 1) - b := by rw [div_pow, hrot, hsc]
      _ = (y.ofLp 0 + b) - b := by rw [hrt_sq, hr0_sq, mul_one, div_mul_cancel₀ _ (ne_of_gt hx)]
      _ = y.ofLp 0 := by ring
  · simp [liftProj, liftFlow, y]

lemma liftFlow_liftMap {p : ℕ} (b : ℝ) (Φ : ℝ → Euc (p + 1) → Euc (p + 1))
    (t : ℝ) (y : Euc (p + 1)) (α : ℝ) (hy : 0 < y.ofLp 0 + b) :
    liftFlow b Φ t (liftMap b y α) = liftMap b (Φ t y) (α + t / (2 * Real.pi)) := by
  set r0 := Real.sqrt (y.ofLp 0 + b)
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr hy
  have hr0_ne : r0 ≠ 0 := ne_of_gt hr0_pos
  have hr0_sq : r0 ^ 2 = y.ofLp 0 + b := Real.sq_sqrt hy.le
  have hproj : liftProj b (liftMap b y α) = y := liftProj_liftMap b hy.le α
  have hsq : (r0 * Real.cos (2 * Real.pi * α)) ^ 2 + (r0 * Real.sin (2 * Real.pi * α)) ^ 2 = r0 ^ 2 := by
    have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * α)
    calc (r0 * Real.cos (2 * Real.pi * α)) ^ 2 + (r0 * Real.sin (2 * Real.pi * α)) ^ 2
        = r0 ^ 2 * (Real.cos (2 * Real.pi * α) ^ 2 + Real.sin (2 * Real.pi * α) ^ 2) := by ring
      _ = r0 ^ 2 := by rw [hsc, mul_one]
  have hsqrt_eq : Real.sqrt ((r0 * Real.cos (2 * Real.pi * α)) ^ 2 +
      (r0 * Real.sin (2 * Real.pi * α)) ^ 2) = r0 := by
    rw [hsq, Real.sqrt_sq hr0_pos.le]
  have harg : 2 * Real.pi * (α + t / (2 * Real.pi)) = 2 * Real.pi * α + t := by
    field_simp [Real.pi_ne_zero]
  have h0m : (liftMap b y α).ofLp 0 = r0 * Real.cos (2 * Real.pi * α) := rfl
  have h1m : (liftMap b y α).ofLp 1 = r0 * Real.sin (2 * Real.pi * α) := rfl
  ext i
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
  · change Real.sqrt ((Φ t (liftProj b (liftMap b y α))).ofLp 0 + b) /
        Real.sqrt (((liftMap b y α).ofLp 0) ^ 2 + ((liftMap b y α).ofLp 1) ^ 2) *
        ((liftMap b y α).ofLp 0 * Real.cos t - (liftMap b y α).ofLp 1 * Real.sin t) =
      Real.sqrt ((Φ t y).ofLp 0 + b) * Real.cos (2 * Real.pi * (α + t / (2 * Real.pi)))
    rw [hproj, h0m, h1m, hsqrt_eq, harg, Real.cos_add]
    field_simp [hr0_ne]
  · change Real.sqrt ((Φ t (liftProj b (liftMap b y α))).ofLp 0 + b) /
        Real.sqrt (((liftMap b y α).ofLp 0) ^ 2 + ((liftMap b y α).ofLp 1) ^ 2) *
        ((liftMap b y α).ofLp 0 * Real.sin t + (liftMap b y α).ofLp 1 * Real.cos t) =
      Real.sqrt ((Φ t y).ofLp 0 + b) * Real.sin (2 * Real.pi * (α + t / (2 * Real.pi)))
    rw [hproj, h0m, h1m, hsqrt_eq, harg, Real.sin_add]
    field_simp [hr0_ne]; ring
  · change (Φ t (liftProj b (liftMap b y α))).ofLp j.succ = (Φ t y).ofLp j.succ
    rw [hproj]

/-- Top-level helper: angular tangent vector `(-v, u, 0) ∈ ℝ^{p+2}`. -/
noncomputable def angVec {p : ℕ} (x : Euc (p + 2)) : Euc (p + 2) :=
  WithLp.toLp 2 (Fin.cases (-x.ofLp 1) (Fin.cases (x.ofLp 0) (fun _ : Fin p => (0 : ℝ))))

/-- Top-level helper: explicit right-inverse to `D(liftProj b)_x`. -/
noncomputable def liftVec {p : ℕ} (x : Euc (p + 2)) (z : Euc (p + 1)) : Euc (p + 2) :=
  let Lx := (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
  WithLp.toLp 2 (Fin.cases
    (z.ofLp 0 * x.ofLp 0 / (2 * Lx))
    (Fin.cases
      (z.ofLp 0 * x.ofLp 1 / (2 * Lx))
      (fun j : Fin p => z.ofLp j.succ)))

lemma angVec_coord {p : ℕ} (x : Euc (p + 2)) :
    (angVec x).ofLp 0 = -x.ofLp 1 ∧
    (angVec x).ofLp 1 = x.ofLp 0 ∧
    (∀ j : Fin p, (angVec x).ofLp j.succ.succ = 0) :=
  ⟨rfl, rfl, fun _ => rfl⟩

lemma liftVec_coord {p : ℕ} (x : Euc (p + 2)) (z : Euc (p + 1)) :
    (liftVec x z).ofLp 0 = z.ofLp 0 * x.ofLp 0 / (2 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2)) ∧
    (liftVec x z).ofLp 1 = z.ofLp 0 * x.ofLp 1 / (2 * ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2)) ∧
    (∀ j : Fin p, (liftVec x z).ofLp j.succ.succ = z.ofLp j.succ) :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- Absolute `j`-normal attraction for all `j ≥ 1` persists under the Section 5b lift! -/
theorem liftTorus_isAbsJNormallyAttracting_all {d p : ℕ} (G : PolyVectorField (p + 1)) (b : ℝ)
    (T : EmbeddedTorus ∞ d (p + 1) Set.univ)
    (hpos : ∀ θ, 0 < (T.param θ).ofLp 0 + b)
    (hnhi : ∀ k : ℕ, 1 ≤ k → IsAbsJNormallyAttracting G.eval T k) :
    ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting (liftPolyField G b).eval (liftTorus T b hpos) j := by
  let m : Euc (p + 1) → ℝ := fun y => 2 * (y.ofLp 0 + b)
  have hm_cd : ContDiff ℝ ∞ m :=
    contDiff_const.mul (((EuclideanSpace.proj (0 : Fin (p + 1)) : Euc (p + 1) →L[ℝ] ℝ).contDiff).add contDiff_const)
  have hm_pos : ∀ y ∈ T.carrier, 0 < m y := by rintro y ⟨θ, rfl⟩; dsimp only [m]; linarith [hpos θ]
  have hG'_nhi : ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting (fun y => m y • G.eval y) T j :=
    timeReparam_isAbsJNormallyAttracting_all (ODEFlows.PolyVectorField.contDiff G) hm_cd T hm_pos hnhi
  intro j hj
  obtain ⟨Φ, C, lam, nu, hC, hlam, hnu, hjl, htang, hnorm⟩ := hG'_nhi j hj
  let T' := liftTorus T b hpos
  have hinv_T' : IsInvariantSet (liftPolyField G b).eval Set.univ T'.carrier := by
    refine ⟨subset_univ _, ?_⟩
    rintro x ⟨θ, rfl⟩
    set θ₀ := (splitLast θ).1
    set α₀ := (splitLast θ).2
    refine ⟨fun t => liftMap b (Φ.flow t (T.param θ₀)) (α₀ + t / (2 * Real.pi)), ?_, fun t => ?_⟩
    · simp only [Φ.flow_zero (T.param θ₀) ⟨θ₀, rfl⟩, zero_div, add_zero]; rfl
    · have hmem_t : Φ.flow t (T.param θ₀) ∈ T.carrier := Φ.mem_inv t _ ⟨θ₀, rfl⟩
      rcases hmem_t with ⟨θ_t, hθ_t⟩
      refine ⟨⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin d => θ_t.ofLp i) (α₀ + t / (2 * Real.pi))), ?_⟩, ?_⟩
      · change liftMap b (T.param (splitLast _).1) (splitLast _).2 = _
        have h1 : (splitLast (WithLp.toLp 2 (Fin.snoc (fun i : Fin d => θ_t.ofLp i) (α₀ + t / (2 * Real.pi))))).1 = θ_t := by
          ext i; simp [splitLast]
        have h2 : (splitLast (WithLp.toLp 2 (Fin.snoc (fun i : Fin d => θ_t.ofLp i) (α₀ + t / (2 * Real.pi))))).2 =
            α₀ + t / (2 * Real.pi) := by simp [splitLast]
        rw [h1, h2, hθ_t]
      · exact hasDerivAt_liftMap_traj G b (hθ_t ▸ hpos θ_t) (Φ.is_traj _ ⟨θ₀, rfl⟩ t)
  obtain ⟨Ψ, hΨ_eq, _⟩ := localFlowAlong_of_isInvariantSet (ODEFlows.PolyVectorField.contDiff (liftPolyField G b)) T'.isCompact_carrier hinv_T'
  have hΨ_proj : ∀ (t : ℝ) (θ : Euc (d + 1)),
      ∃ U : Set (Euc (p + 2)), IsOpen U ∧ T'.param θ ∈ U ∧
        (∀ x ∈ U, liftProj b (Ψ.flow t x) = Φ.flow t (liftProj b x)) := by
    intro t θ
    let T_hor : ℝ := |t| + 1
    obtain ⟨U_Ψ, hUΨ_open, hKUΨ, hΨ0, hΨ_ode, _⟩ := Ψ.local_ode T_hor (by positivity)
    obtain ⟨U_Φ, hUΦ_open, hKUΦ, hΦ0, hΦ_ode, _⟩ := Φ.local_ode T_hor (by positivity)
    let U := U_Ψ ∩ (liftProj b) ⁻¹' U_Φ
    have hU_open : IsOpen U := hUΨ_open.inter (hUΦ_open.preimage (liftProj_contDiff b).continuous)
    have hθ_U : T'.param θ ∈ U := by
      refine ⟨hKUΨ ⟨θ, rfl⟩, ?_⟩
      change liftProj b (liftMap b (T.param (splitLast θ).1) (splitLast θ).2) ∈ U_Φ
      rw [liftProj_liftMap b (hpos _).le]
      exact hKUΦ ⟨(splitLast θ).1, rfl⟩
    refine ⟨U, hU_open, hθ_U, fun x hx => ?_⟩
    have hG'_cd : ContDiff ℝ 1 (fun y => m y • G.eval y) := (hm_cd.smul (ODEFlows.PolyVectorField.contDiff G)).of_le (by simp)
    exact ode_unique_Icc isOpen_univ hG'_cd.contDiffOn (by positivity : 0 ≤ T_hor)
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s hs => hasDerivAt_liftProj_of_liftPolyField G b (hΨ_ode x hx.1 s hs))
      (fun s hs => hΦ_ode (liftProj b x) hx.2 s hs)
      (by rw [hΨ0 x hx.1, hΦ0 (liftProj b x) hx.2])
      t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hΨ_on_T' : ∀ (t : ℝ) (θ : Euc (d + 1)),
      Ψ.flow t (T'.param θ) = liftMap b (Φ.flow t (T.param (splitLast θ).1)) ((splitLast θ).2 + t / (2 * Real.pi)) := by
    intro t θ
    let γ : ℝ → Euc (p + 2) := fun s => liftMap b (Φ.flow s (T.param (splitLast θ).1)) ((splitLast θ).2 + s / (2 * Real.pi))
    have hγ_ode : ∀ s ∈ Icc (-|t|) |t|, HasDerivAt γ ((liftPolyField G b).eval (γ s)) s := fun s _ => by
      rcases Φ.mem_inv s (T.param (splitLast θ).1) ⟨(splitLast θ).1, rfl⟩ with ⟨θs, hθs⟩
      exact hasDerivAt_liftMap_traj G b (hθs ▸ hpos θs) (Φ.is_traj _ ⟨(splitLast θ).1, rfl⟩ s)
    exact ode_unique_Icc isOpen_univ ((ODEFlows.PolyVectorField.contDiff (liftPolyField G b)).of_le (by simp)).contDiffOn (abs_nonneg t)
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s _ => Ψ.is_traj _ ⟨θ, rfl⟩ s) hγ_ode
      (by simp [γ, Ψ.flow_zero _ ⟨θ, rfl⟩, Φ.flow_zero _ ⟨(splitLast θ).1, rfl⟩]; rfl)
      t ⟨neg_abs_le t, le_abs_self t⟩
  have hK' : IsCompact T'.carrier := T'.isCompact_carrier
  have hK'ne : T'.carrier.Nonempty := ⟨T'.param 0, 0, rfl⟩
  obtain ⟨M₁_val, hM₁_val⟩ := hK'.exists_bound_of_continuousOn
    (((liftProj_contDiff b).of_le (by simp)).continuous_fderiv one_ne_zero).continuousOn
  let M₁ : ℝ := max M₁_val 0 + 1
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₁_bd : ∀ x ∈ T'.carrier, ‖fderiv ℝ (liftProj b) x‖ ≤ M₁ := fun x hx => by
    linarith [hM₁_val x hx, le_max_left M₁_val 0]
  have hrad_cont : Continuous (fun x : Euc (p + 2) => (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) :=
    (((EuclideanSpace.proj (0 : Fin (p + 2)) : Euc (p + 2) →L[ℝ] ℝ).continuous).pow 2).add
      (((EuclideanSpace.proj (1 : Fin (p + 2)) : Euc (p + 2) →L[ℝ] ℝ).continuous).pow 2)
  obtain ⟨x_min, hx_min, hrad_min⟩ := hK'.exists_isMinOn hK'ne hrad_cont.continuousOn
  obtain ⟨x_max, hx_max, hrad_max⟩ := hK'.exists_isMaxOn hK'ne hrad_cont.continuousOn
  set L_min := (x_min.ofLp 0) ^ 2 + (x_min.ofLp 1) ^ 2
  set L_max := (x_max.ofLp 0) ^ 2 + (x_max.ofLp 1) ^ 2
  have hL_min_pos : 0 < L_min := by
    rcases hx_min with ⟨θ, hθ⟩
    have hproj : liftProj b (T'.param θ) = T.param (splitLast θ).1 := liftProj_liftMap b (hpos _).le _
    have h0 : (liftProj b (T'.param θ)).ofLp 0 = (T'.param θ).ofLp 0 ^ 2 + (T'.param θ).ofLp 1 ^ 2 - b := by
      simp [liftProj]
    have hpos' := hpos (splitLast θ).1
    rw [← hproj, h0, hθ] at hpos'
    dsimp only [L_min]; linarith
  have hL_max_pos : 0 < L_max := lt_of_lt_of_le hL_min_pos (hrad_min hx_max)
  have hfderiv_proj : ∀ (x w : Euc (p + 2)),
      (fderiv ℝ (liftProj b) x w).ofLp 0 = 2 * x.ofLp 0 * w.ofLp 0 + 2 * x.ofLp 1 * w.ofLp 1 ∧
      ∀ j : Fin p, (fderiv ℝ (liftProj b) x w).ofLp j.succ = w.ofLp j.succ.succ := by
    intro x w
    have hline : HasDerivAt (fun s : ℝ => liftProj b (x + s • w)) (fderiv ℝ (liftProj b) x w) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
      have h2 := ((liftProj_contDiff b).differentiable (by simp) (x + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 h1
      simpa [Function.comp_def] using h2
    refine ⟨?_, fun j => ?_⟩
    · have h0_rhs := (EuclideanSpace.proj (0 : Fin (p + 1)) : Euc (p + 1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
      have h0_calc : HasDerivAt (fun s : ℝ => (liftProj b (x + s • w)).ofLp 0)
          (2 * x.ofLp 0 * w.ofLp 0 + 2 * x.ofLp 1 * w.ofLp 1) 0 := by
        have heq : (fun s : ℝ => (liftProj b (x + s • w)).ofLp 0) =
            fun s => (x.ofLp 0 + s * w.ofLp 0) ^ 2 + (x.ofLp 1 + s * w.ofLp 1) ^ 2 - b := by
          ext s; simp [liftProj]
        rw [heq]
        have ha : HasDerivAt (fun s : ℝ => x.ofLp 0 + s * w.ofLp 0) (w.ofLp 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.ofLp 0)).const_add (x.ofLp 0)
        have hb : HasDerivAt (fun s : ℝ => x.ofLp 1 + s * w.ofLp 1) (w.ofLp 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.ofLp 1)).const_add (x.ofLp 1)
        have hsum := ((ha.pow 2).add (hb.pow 2)).sub_const b
        convert hsum using 1; ring
      exact h0_rhs.unique h0_calc
    · have hj_rhs := (EuclideanSpace.proj j.succ : Euc (p + 1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
      have hj_calc : HasDerivAt (fun s : ℝ => (liftProj b (x + s • w)).ofLp j.succ) (w.ofLp j.succ.succ) 0 := by
        have heq : (fun s : ℝ => (liftProj b (x + s • w)).ofLp j.succ) =
            fun s => x.ofLp j.succ.succ + s * w.ofLp j.succ.succ := by
          ext s; simp [liftProj]
        rw [heq]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.ofLp j.succ.succ)).const_add (x.ofLp j.succ.succ)
      exact hj_rhs.unique hj_calc
  have hproj_maps_tang : ∀ (θ : Euc (d + 1)) (w : Euc (p + 2)),
      w ∈ T'.tangentAt θ → fderiv ℝ (liftProj b) (T'.param θ) w ∈ T.tangentAt (splitLast θ).1 := by
    rintro θ w ⟨v, rfl⟩
    have hcomp : liftProj b ∘ T'.param = fun η => T.param (splitLast η).1 := by
      ext η i; exact congrArg (fun y : Euc (p + 1) => y.ofLp i) (liftProj_liftMap b (hpos _).le _)
    have hchain := fderiv_comp θ ((liftProj_contDiff b).differentiable (by simp) (T'.param θ))
      (T'.smooth.differentiable (by simp) θ)
    rw [hcomp] at hchain
    change (fderiv ℝ (liftProj b) (T'.param θ)).comp (fderiv ℝ T'.param θ) v ∈ _
    rw [← hchain]
    let Lfst : Euc (d + 1) →L[ℝ] Euc d :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin d => EuclideanSpace.proj i.castSucc)
    have hfun : (fun η => T.param (splitLast η).1) = T.param ∘ Lfst := funext fun η => by
      congr 1
    rw [hfun, fderiv_comp θ (T.smooth.differentiable (by simp) _) Lfst.differentiableAt, Lfst.fderiv]
    exact ⟨Lfst v, rfl⟩
  have hang_mem_tang : ∀ (θ : Euc (d + 1)), angVec (T'.param θ) ∈ T'.tangentAt θ := by
    intro θ
    set x := T'.param θ
    let γ : ℝ → Euc (p + 2) := fun s => liftMap b (T.param (splitLast θ).1) ((splitLast θ).2 + s / (2 * Real.pi))
    have hγ0 : γ 0 = x := by simp [γ, x, T', liftTorus]
    have hγ_mem : ∀ s : ℝ, γ s ∈ T'.carrier := fun s => by
      refine ⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin d => (splitLast θ).1.ofLp i) ((splitLast θ).2 + s / (2 * Real.pi))), ?_⟩
      change liftMap b (T.param (splitLast _).1) (splitLast _).2 = γ s
      have h1 : (splitLast (WithLp.toLp 2 (Fin.snoc (fun i : Fin d => (splitLast θ).1.ofLp i) ((splitLast θ).2 + s / (2 * Real.pi))))).1 =
          (splitLast θ).1 := by ext i; simp [splitLast]
      have h2 : (splitLast (WithLp.toLp 2 (Fin.snoc (fun i : Fin d => (splitLast θ).1.ofLp i) ((splitLast θ).2 + s / (2 * Real.pi))))).2 =
          (splitLast θ).2 + s / (2 * Real.pi) := by simp [splitLast]
      rw [h1, h2]
    set r := Real.sqrt ((T.param (splitLast θ).1).ofLp 0 + b)
    set φ := 2 * Real.pi * (splitLast θ).2
    have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * ((splitLast θ).2 + s / (2 * Real.pi))) 1 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (splitLast θ).2 + s / (2 * Real.pi)) (1 / (2 * Real.pi)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).div_const (2 * Real.pi)).const_add (splitLast θ).2
      convert h1.const_mul (2 * Real.pi) using 1; field_simp [Real.pi_ne_zero]
    have hγ_deriv : HasDerivAt γ (angVec x) 0 := by
      have hcoord : ∀ i : Fin (p + 2), HasDerivAt (fun s => (γ s).ofLp i) ((angVec x).ofLp i) 0 := by
        intro i
        refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
        · rw [(angVec_coord x).1]
          have hcos0 : HasDerivAt Real.cos (-Real.sin φ) (2 * Real.pi * ((splitLast θ).2 + (0 : ℝ) / (2 * Real.pi))) := by
            simpa [φ] using Real.hasDerivAt_cos φ
          have hd0 : HasDerivAt (fun s => r * Real.cos (2 * Real.pi * ((splitLast θ).2 + s / (2 * Real.pi))))
              (r * (-Real.sin φ * 1)) 0 := by
            simpa [Function.comp_def] using (hcos0.comp 0 hlin).const_mul r
          have heq0 : r * (-Real.sin φ * 1) = -x.ofLp 1 := by
            change r * (-Real.sin φ * 1) = -(r * Real.sin φ); ring
          rw [heq0] at hd0
          exact hd0
        · change HasDerivAt (fun s => (γ s).ofLp 1) ((angVec x).ofLp 1) 0
          rw [(angVec_coord x).2.1]
          have hsin0 : HasDerivAt Real.sin (Real.cos φ) (2 * Real.pi * ((splitLast θ).2 + (0 : ℝ) / (2 * Real.pi))) := by
            simpa [φ] using Real.hasDerivAt_sin φ
          have hd1 : HasDerivAt (fun s => r * Real.sin (2 * Real.pi * ((splitLast θ).2 + s / (2 * Real.pi))))
              (r * (Real.cos φ * 1)) 0 := by
            simpa [Function.comp_def] using (hsin0.comp 0 hlin).const_mul r
          have heq1 : r * (Real.cos φ * 1) = x.ofLp 0 := by
            change r * (Real.cos φ * 1) = r * Real.cos φ; ring
          rw [heq1] at hd1
          exact hd1
        · rw [(angVec_coord x).2.2 j]
          change HasDerivAt (fun _ : ℝ => (T.param (splitLast θ).1).ofLp j.succ) 0 0
          exact hasDerivAt_const 0 _
      have hfd : HasFDerivAt (fun s => (γ s).ofLp)
          (ContinuousLinearMap.pi fun i => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((angVec x).ofLp i)) 0 :=
        hasFDerivAt_pi.mpr fun i => (hcoord i).hasFDerivAt
      have hpi_d : HasDerivAt (fun s => (γ s).ofLp) (angVec x).ofLp 0 :=
        hasDerivAt_iff_hasFDerivAt.mpr (by convert hfd using 1; ext s i; simp)
      exact (EuclideanSpace.equiv (Fin (p + 2)) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 hpi_d
    exact deriv_mem_tangentAt_of_mem_carrier (by simp) T' hγ0 hγ_mem hγ_deriv
  have hker_mem_tang : ∀ (θ : Euc (d + 1)) (w : Euc (p + 2)),
      w - liftVec (T'.param θ) (fderiv ℝ (liftProj b) (T'.param θ) w) ∈ T'.tangentAt θ := by
    intro θ w
    set x := T'.param θ
    set Lx := (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
    have hLx_pos : 0 < Lx := lt_of_lt_of_le hL_min_pos (hrad_min ⟨θ, rfl⟩)
    have hLx_ne : Lx ≠ 0 := ne_of_gt hLx_pos
    let c_ang : ℝ := (x.ofLp 0 * w.ofLp 1 - x.ofLp 1 * w.ofLp 0) / Lx
    have heq : w - liftVec x (fderiv ℝ (liftProj b) x w) = c_ang • angVec x := by
      have ⟨h0, hj⟩ := hfderiv_proj x w
      ext i
      refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
      · change w.ofLp 0 - (liftVec x (fderiv ℝ (liftProj b) x w)).ofLp 0 = c_ang * (angVec x).ofLp 0
        rw [(liftVec_coord x _).1, (angVec_coord x).1, h0]
        change w.ofLp 0 - (2 * x.ofLp 0 * w.ofLp 0 + 2 * x.ofLp 1 * w.ofLp 1) * x.ofLp 0 / (2 * Lx) =
          (x.ofLp 0 * w.ofLp 1 - x.ofLp 1 * w.ofLp 0) / Lx * -x.ofLp 1
        field_simp [hLx_ne]; unfold Lx; ring
      · change w.ofLp 1 - (liftVec x (fderiv ℝ (liftProj b) x w)).ofLp 1 = c_ang * (angVec x).ofLp 1
        rw [(liftVec_coord x _).2.1, (angVec_coord x).2.1, h0]
        change w.ofLp 1 - (2 * x.ofLp 0 * w.ofLp 0 + 2 * x.ofLp 1 * w.ofLp 1) * x.ofLp 1 / (2 * Lx) =
          (x.ofLp 0 * w.ofLp 1 - x.ofLp 1 * w.ofLp 0) / Lx * x.ofLp 0
        field_simp [hLx_ne]; unfold Lx; ring
      · change w.ofLp j.succ.succ - (liftVec x (fderiv ℝ (liftProj b) x w)).ofLp j.succ.succ =
          c_ang * (angVec x).ofLp j.succ.succ
        rw [(liftVec_coord x _).2.2 j, (angVec_coord x).2.2 j, hj j]; ring
    rw [heq]
    exact (T'.tangentAt θ).smul_mem c_ang (hang_mem_tang θ)
  have hliftVec_mem_tang : ∀ (θ : Euc (d + 1)) (z : Euc (p + 1)),
      z ∈ T.tangentAt (splitLast θ).1 → liftVec (T'.param θ) z ∈ T'.tangentAt θ := by
    rintro θ z ⟨v, rfl⟩
    let v' : Euc (d + 1) := WithLp.toLp 2 (Fin.snoc (fun i : Fin d => v.ofLp i) 0)
    set w := fderiv ℝ T'.param θ v'
    have hw_tang : w ∈ T'.tangentAt θ := ⟨v', rfl⟩
    have hw_proj : fderiv ℝ (liftProj b) (T'.param θ) w = fderiv ℝ T.param (splitLast θ).1 v := by
      have hcomp : liftProj b ∘ T'.param = fun η => T.param (splitLast η).1 := by
        ext η i; exact congrArg (fun y : Euc (p + 1) => y.ofLp i) (liftProj_liftMap b (hpos _).le _)
      have hchain := fderiv_comp θ ((liftProj_contDiff b).differentiable (by simp) (T'.param θ))
        (T'.smooth.differentiable (by simp) θ)
      rw [hcomp] at hchain
      change (fderiv ℝ (liftProj b) (T'.param θ)).comp (fderiv ℝ T'.param θ) v' = _
      rw [← hchain]
      let Lfst : Euc (d + 1) →L[ℝ] Euc d :=
        (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin d => EuclideanSpace.proj i.castSucc)
      have hfun : (fun η => T.param (splitLast η).1) = T.param ∘ Lfst := funext fun η =>
        congrArg T.param (by ext i; rfl)
      rw [hfun, fderiv_comp θ (T.smooth.differentiable (by simp) _) Lfst.differentiableAt, Lfst.fderiv]
      have hv' : Lfst v' = v := by ext i; simp [Lfst, v']
      have hLfst_eq : Lfst θ = (splitLast θ).1 := by ext i; rfl
      rw [ContinuousLinearMap.comp_apply, hv', hLfst_eq]
    have hdiff := hker_mem_tang θ w
    rw [hw_proj] at hdiff
    have heq : liftVec (T'.param θ) (fderiv ℝ T.param (splitLast θ).1 v) =
        w - (w - liftVec (T'.param θ) (fderiv ℝ T.param (splitLast θ).1 v)) := by abel
    have hmem : w - (w - liftVec (T'.param θ) (fderiv ℝ T.param (splitLast θ).1 v)) ∈ T'.tangentAt θ :=
      (T'.tangentAt θ).sub_mem hw_tang hdiff
    rwa [← heq] at hmem
  let M₂ : ℝ := 1 + 1 / (2 * Real.sqrt L_min)
  have hM₂_pos : 0 < M₂ := by positivity
  have hliftVec_norm : ∀ (x : Euc (p + 2)), x ∈ T'.carrier → ∀ z : Euc (p + 1),
      ‖liftVec x z‖ ≤ M₂ * ‖z‖ := by
    intro x hx z
    set Lx := (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
    have hLx_ge : L_min ≤ Lx := hrad_min hx
    have hLx_pos : 0 < Lx := lt_of_lt_of_le hL_min_pos hLx_ge
    have hsq : ‖liftVec x z‖ ^ 2 ≤ M₂ ^ 2 * ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      rw [Fin.sum_univ_succ]
      simp only [Real.norm_eq_abs, sq_abs]
      have hc0 : (liftVec x z).ofLp 0 = z.ofLp 0 * x.ofLp 0 / (2 * Lx) := (liftVec_coord x z).1
      have hc1 : (liftVec x z).ofLp (0 : Fin (p + 1)).succ = z.ofLp 0 * x.ofLp 1 / (2 * Lx) := (liftVec_coord x z).2.1
      have hcj : ∀ j : Fin p, (liftVec x z).ofLp j.succ.succ = z.ofLp j.succ := (liftVec_coord x z).2.2
      rw [hc0, hc1]; simp_rw [hcj]
      have h0_sum : (z.ofLp 0 * x.ofLp 0 / (2 * Lx)) ^ 2 + (z.ofLp 0 * x.ofLp 1 / (2 * Lx)) ^ 2 =
          (z.ofLp 0) ^ 2 / (4 * Lx) := by
        have hLx_ne : Lx ≠ 0 := ne_of_gt hLx_pos
        field_simp [hLx_ne]; unfold Lx; ring
      have h1 : 1 / (4 * Lx) ≤ M₂ ^ 2 := by
        have hsq_min : (1 / (2 * Real.sqrt L_min)) ^ 2 = 1 / (4 * L_min) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hL_min_pos.le]; ring
        have hle1 : 1 / (4 * Lx) ≤ 1 / (4 * L_min) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have hle2 : (1 / (2 * Real.sqrt L_min)) ^ 2 ≤ M₂ ^ 2 := by
          dsimp only [M₂]; nlinarith [show 0 < 1 / (2 * Real.sqrt L_min) by positivity]
        linarith
      have h2 : (1 : ℝ) ≤ M₂ ^ 2 := by
        dsimp only [M₂]; nlinarith [show 0 < 1 / (2 * Real.sqrt L_min) by positivity]
      have htail : ∑ i : Fin p, (z.ofLp i.succ) ^ 2 ≤ M₂ ^ 2 * ∑ i : Fin p, (z.ofLp i.succ) ^ 2 :=
        le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) h2
      have hhead : (z.ofLp 0) ^ 2 / (4 * Lx) ≤ M₂ ^ 2 * (z.ofLp 0) ^ 2 := by
        rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right (by simpa [one_div] using h1) (sq_nonneg _)
      rw [← add_assoc, h0_sum, mul_add]
      have h4L : 4 * (x.ofLp 0) ^ 2 + 4 * (x.ofLp 1) ^ 2 = 4 * Lx := by unfold Lx; ring
      have hhead' : (z.ofLp 0) ^ 2 / (4 * (x.ofLp 0) ^ 2 + 4 * (x.ofLp 1) ^ 2) ≤ M₂ ^ 2 * (z.ofLp 0) ^ 2 := by
        rw [h4L]; exact hhead
      linarith
    have hsq' : ‖liftVec x z‖ ^ 2 ≤ (M₂ * ‖z‖) ^ 2 := by rw [mul_pow]; exact hsq
    nlinarith [norm_nonneg (liftVec x z), mul_nonneg hM₂_pos.le (norm_nonneg z)]
  have hquot_rev : ∀ (θ : Euc (d + 1)) (w : Euc (p + 2)),
      quotNorm (T'.tangentAt θ) w ≤
        M₂ * quotNorm (T.tangentAt (splitLast θ).1) (fderiv ℝ (liftProj b) (T'.param θ) w) := by
    intro θ w
    rw [← div_le_iff₀' hM₂_pos]
    refine le_csInf (quotNorm_nonempty _ _) ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [div_le_iff₀' hM₂_pos]
    have hker := hker_mem_tang θ w
    have hlift_z := hliftVec_mem_tang θ z hz
    have hsub_mem : (w - liftVec (T'.param θ) (fderiv ℝ (liftProj b) (T'.param θ) w)) + liftVec (T'.param θ) z ∈
        T'.tangentAt θ := (T'.tangentAt θ).add_mem hker hlift_z
    have hlin : liftVec (T'.param θ) (fderiv ℝ (liftProj b) (T'.param θ) w) - liftVec (T'.param θ) z =
        liftVec (T'.param θ) (fderiv ℝ (liftProj b) (T'.param θ) w - z) := by
      ext i
      refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
      · simp only [WithLp.ofLp_sub, Pi.sub_apply, (liftVec_coord _ _).1]; ring
      · have h0s : (0 : Fin (p + 1)).succ = (1 : Fin (p + 2)) := rfl
        rw [h0s]
        simp only [WithLp.ofLp_sub, Pi.sub_apply, (liftVec_coord _ _).2.1]; ring
      · simp only [WithLp.ofLp_sub, Pi.sub_apply, (liftVec_coord _ _).2.2 j]
    calc quotNorm (T'.tangentAt θ) w
        ≤ ‖w - ((w - liftVec (T'.param θ) (fderiv ℝ (liftProj b) (T'.param θ) w)) + liftVec (T'.param θ) z)‖ :=
          quotNorm_le_norm_sub _ w hsub_mem
      _ = ‖liftVec (T'.param θ) (fderiv ℝ (liftProj b) (T'.param θ) w - z)‖ := by
          rw [← hlin]; congr 1; abel
      _ ≤ M₂ * ‖fderiv ℝ (liftProj b) (T'.param θ) w - z‖ := hliftVec_norm _ ⟨θ, rfl⟩ _
  have hc_ang_inv : ∀ (t : ℝ) (θ : Euc (d + 1)) (w : Euc (p + 2)), w ∈ T'.tangentAt θ →
      let x := T'.param θ
      let y := Ψ.flow t x
      let w' := fderiv ℝ (Ψ.flow t) x w
      (y.ofLp 0 * w'.ofLp 1 - y.ofLp 1 * w'.ofLp 0) / ((y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2) =
      (x.ofLp 0 * w.ofLp 1 - x.ofLp 1 * w.ofLp 0) / ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) := by
    rintro t θ w ⟨v, rfl⟩
    set x := T'.param θ
    set y := Ψ.flow t x
    set w' := fderiv ℝ (Ψ.flow t) x (fderiv ℝ T'.param θ v)
    have hcurve_ang : ∀ (γ : ℝ → Euc (p + 1)) (γ' : Euc (p + 1)) (α₀ v_last : ℝ),
        0 < (γ 0).ofLp 0 + b → HasDerivAt γ γ' 0 →
        ∀ (d : Euc (p + 2)),
          HasDerivAt (fun s => liftMap b (γ s) (α₀ + s * v_last)) d 0 →
          let p := liftMap b (γ 0) α₀
          (p.ofLp 0 * d.ofLp 1 - p.ofLp 1 * d.ofLp 0) / ((p.ofLp 0) ^ 2 + (p.ofLp 1) ^ 2) =
            2 * Real.pi * v_last := by
      intro γ γ' α₀ v_last hγpos hγd d hd
      set r := Real.sqrt ((γ 0).ofLp 0 + b)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hγpos
      have hr_sq : r ^ 2 = (γ 0).ofLp 0 + b := Real.sq_sqrt hγpos.le
      set φ := 2 * Real.pi * α₀
      have h0d : HasDerivAt (fun s => (γ s).ofLp 0 + b) (γ'.ofLp 0) 0 :=
        ((EuclideanSpace.proj (0 : Fin (p + 1)) : Euc (p + 1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hγd).add_const b
      have hrd : HasDerivAt (fun s => Real.sqrt ((γ s).ofLp 0 + b)) (1 / (2 * r) * γ'.ofLp 0) 0 :=
        (Real.hasDerivAt_sqrt (ne_of_gt hγpos)).comp 0 h0d
      have hlin : HasDerivAt (fun s => 2 * Real.pi * (α₀ + s * v_last)) (2 * Real.pi * v_last) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => α₀ + s * v_last) v_last 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v_last).const_add α₀
        simpa using h1.const_mul (2 * Real.pi)
      have hcosd : HasDerivAt (fun s => Real.cos (2 * Real.pi * (α₀ + s * v_last)))
          (-Real.sin φ * (2 * Real.pi * v_last)) 0 := by
        have hc : HasDerivAt Real.cos (-Real.sin φ) (2 * Real.pi * (α₀ + (0 : ℝ) * v_last)) := by
          simpa [φ] using Real.hasDerivAt_cos φ
        exact hc.comp 0 hlin
      have hsind : HasDerivAt (fun s => Real.sin (2 * Real.pi * (α₀ + s * v_last)))
          (Real.cos φ * (2 * Real.pi * v_last)) 0 := by
        have hs : HasDerivAt Real.sin (Real.cos φ) (2 * Real.pi * (α₀ + (0 : ℝ) * v_last)) := by
          simpa [φ] using Real.hasDerivAt_sin φ
        exact hs.comp 0 hlin
      have hd0_a : HasDerivAt (fun s => Real.sqrt ((γ s).ofLp 0 + b) * Real.cos (2 * Real.pi * (α₀ + s * v_last))) (d.ofLp 0) 0 :=
        (EuclideanSpace.proj (0 : Fin (p + 2)) : Euc (p + 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
      have hd1_a : HasDerivAt (fun s => Real.sqrt ((γ s).ofLp 0 + b) * Real.sin (2 * Real.pi * (α₀ + s * v_last))) (d.ofLp 1) 0 :=
        (EuclideanSpace.proj (1 : Fin (p + 2)) : Euc (p + 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
      have hd0_b := hrd.mul hcosd
      have hd1_b := hrd.mul hsind
      have hd0_eq : d.ofLp 0 = (1 / (2 * r) * γ'.ofLp 0) * Real.cos φ + r * (-Real.sin φ * (2 * Real.pi * v_last)) := by
        have h := hd0_a.unique hd0_b
        simpa [r, φ] using h
      have hd1_eq : d.ofLp 1 = (1 / (2 * r) * γ'.ofLp 0) * Real.sin φ + r * (Real.cos φ * (2 * Real.pi * v_last)) := by
        have h := hd1_a.unique hd1_b
        simpa [r, φ] using h
      change (r * Real.cos φ * d.ofLp 1 - r * Real.sin φ * d.ofLp 0) /
        ((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) = 2 * Real.pi * v_last
      rw [hd0_eq, hd1_eq]
      have hsc := Real.cos_sq_add_sin_sq φ
      have hden : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
        calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
          _ = r ^ 2 := by rw [hsc, mul_one]
      rw [hden]
      have hnum : r * Real.cos φ * (1 / (2 * r) * γ'.ofLp 0 * Real.sin φ + r * (Real.cos φ * (2 * Real.pi * v_last))) -
          r * Real.sin φ * (1 / (2 * r) * γ'.ofLp 0 * Real.cos φ + r * (-Real.sin φ * (2 * Real.pi * v_last))) =
          r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (2 * Real.pi * v_last) := by ring
      rw [hnum, hsc, mul_one]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (ne_of_gt hr_pos))
    have hline : HasDerivAt (fun s : ℝ => θ + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
    have hT'_d : HasDerivAt (fun s : ℝ => T'.param (θ + s • v)) (fderiv ℝ T'.param θ v) 0 := by
      have h := (T'.smooth.differentiable (by simp) (θ + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hline
      simpa [Function.comp_def] using h
    have hsplit_eq : ∀ s : ℝ, T'.param (θ + s • v) =
        liftMap b (T.param ((splitLast θ).1 + s • (splitLast v).1)) ((splitLast θ).2 + s * (splitLast v).2) := fun s => by
      have h1 : (splitLast (θ + s • v)).1 = (splitLast θ).1 + s • (splitLast v).1 := by ext i; simp [splitLast]
      have h2 : (splitLast (θ + s • v)).2 = (splitLast θ).2 + s * (splitLast v).2 := by simp [splitLast]
      change liftMap b (T.param (splitLast (θ + s • v)).1) (splitLast (θ + s • v)).2 = _
      rw [h1, h2]
    have hT_d : HasDerivAt (fun s : ℝ => T.param ((splitLast θ).1 + s • (splitLast v).1))
        (fderiv ℝ T.param (splitLast θ).1 (splitLast v).1) 0 := by
      have hl : HasDerivAt (fun s : ℝ => (splitLast θ).1 + s • (splitLast v).1) (splitLast v).1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (splitLast v).1).const_add (splitLast θ).1
      have h := (T.smooth.differentiable (by simp) ((splitLast θ).1 + (0 : ℝ) • (splitLast v).1)).hasFDerivAt.comp_hasDerivAt 0 hl
      simpa [Function.comp_def] using h
    have hRHS := hcurve_ang (fun s => T.param ((splitLast θ).1 + s • (splitLast v).1))
      (fderiv ℝ T.param (splitLast θ).1 (splitLast v).1) (splitLast θ).2 (splitLast v).2
      (by simpa using hpos (splitLast θ).1) hT_d (fderiv ℝ T'.param θ v)
      (by simpa only [← hsplit_eq] using hT'_d)
    obtain ⟨U_Ψ, hUΨ_open, hKUΨ, _, _, hΨ_diff⟩ := Ψ.local_ode (|t| + 1) (by positivity)
    have hΨ_at : DifferentiableAt ℝ (Ψ.flow t) (T'.param (θ + (0 : ℝ) • v)) :=
      (hΨ_diff t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩ _ (hKUΨ ⟨_, rfl⟩)).differentiableAt
        (hUΨ_open.mem_nhds (hKUΨ ⟨_, rfl⟩))
    have hLHS_d : HasDerivAt (fun s : ℝ => Ψ.flow t (T'.param (θ + s • v))) w' 0 := by
      have h1 := hΨ_at.hasFDerivAt.comp_hasDerivAt 0 hT'_d
      simpa [w', Function.comp_def, zero_smul, add_zero] using h1
    have hLHS_eq : ∀ s : ℝ, Ψ.flow t (T'.param (θ + s • v)) =
        liftMap b (Φ.flow t (T.param ((splitLast θ).1 + s • (splitLast v).1)))
          (((splitLast θ).2 + t / (2 * Real.pi)) + s * (splitLast v).2) := fun s => by
      rw [hΨ_on_T' t (θ + s • v)]
      have h1 : (splitLast (θ + s • v)).1 = (splitLast θ).1 + s • (splitLast v).1 := by ext i; simp [splitLast]
      have h2 : (splitLast (θ + s • v)).2 = (splitLast θ).2 + s * (splitLast v).2 := by simp [splitLast]
      rw [h1, h2]; congr 1; ring
    obtain ⟨U_Φ, hUΦ_open, hKUΦ, _, _, hΦ_diff⟩ := Φ.local_ode (|t| + 1) (by positivity)
    have hΦ_at : DifferentiableAt ℝ (Φ.flow t) (T.param ((splitLast θ).1 + (0 : ℝ) • (splitLast v).1)) :=
      (hΦ_diff t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩ _ (hKUΦ ⟨_, rfl⟩)).differentiableAt
        (hUΦ_open.mem_nhds (hKUΦ ⟨_, rfl⟩))
    have hΦT_d := hΦ_at.hasFDerivAt.comp_hasDerivAt 0 hT_d
    have hΦpos : 0 < (Φ.flow t (T.param ((splitLast θ).1 + (0 : ℝ) • (splitLast v).1))).ofLp 0 + b := by
      have hmem : Φ.flow t (T.param (splitLast θ).1) ∈ T.carrier := Φ.mem_inv t _ ⟨(splitLast θ).1, rfl⟩
      rcases hmem with ⟨θt, hθt⟩
      rw [zero_smul, add_zero, ← hθt]
      exact hpos θt
    have hLHS := hcurve_ang (fun s => Φ.flow t (T.param ((splitLast θ).1 + s • (splitLast v).1)))
      _ ((splitLast θ).2 + t / (2 * Real.pi)) (splitLast v).2 hΦpos hΦT_d w'
      (by simpa only [← hLHS_eq] using hLHS_d)
    have hp_eq : liftMap b (T.param ((splitLast θ).1 + (0 : ℝ) • (splitLast v).1)) (splitLast θ).2 = x := by
      simp [x, T', liftTorus]
    have hpy_eq : liftMap b (Φ.flow t (T.param ((splitLast θ).1 + (0 : ℝ) • (splitLast v).1)))
        ((splitLast θ).2 + t / (2 * Real.pi)) = y := by
      rw [zero_smul, add_zero]
      exact (hΨ_on_T' t θ).symm
    dsimp only at hLHS hRHS
    rw [hpy_eq] at hLHS
    rw [hp_eq] at hRHS
    exact hLHS.trans hRHS.symm
  let C_tang : ℝ := M₂ * C * M₁ + Real.sqrt (L_max / L_min)
  let C' : ℝ := max (M₂ * C * M₁) C_tang
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Ψ, C', lam, nu, hC'_pos, hlam, hnu, hjl, ?_, ?_⟩
  · intro t θ w hw
    set x := T'.param θ
    set y := Ψ.flow t x
    set w' := fderiv ℝ (Ψ.flow t) x w
    have hy_mem : y ∈ T'.carrier := Ψ.mem_inv t x ⟨θ, rfl⟩
    have hproj_comm : fderiv ℝ (liftProj b) y w' =
        fderiv ℝ (Φ.flow t) (T.param (splitLast θ).1) (fderiv ℝ (liftProj b) x w) := by
      obtain ⟨U, hU_open, hxU, heqU⟩ := hΨ_proj t θ
      obtain ⟨U_Ψ, hUΨ_open, hKUΨ, _, _, hΨ_diff⟩ := Ψ.local_ode (|t| + 1) (by positivity)
      obtain ⟨U_Φ, hUΦ_open, hKUΦ, _, _, hΦ_diff⟩ := Φ.local_ode (|t| + 1) (by positivity)
      have hΨ_at : DifferentiableAt ℝ (Ψ.flow t) x :=
        (hΨ_diff t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩ x (hKUΨ ⟨θ, rfl⟩)).differentiableAt
          (hUΨ_open.mem_nhds (hKUΨ ⟨θ, rfl⟩))
      have hΦ_at : DifferentiableAt ℝ (Φ.flow t) (liftProj b x) := by
        have hpx : liftProj b x = T.param (splitLast θ).1 := liftProj_liftMap b (hpos _).le _
        rw [hpx]
        exact (hΦ_diff t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩ _ (hKUΦ ⟨_, rfl⟩)).differentiableAt
          (hUΦ_open.mem_nhds (hKUΦ ⟨_, rfl⟩))
      have hev : (fun z => liftProj b (Ψ.flow t z)) =ᶠ[𝓝 x] (fun z => Φ.flow t (liftProj b z)) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hxU) heqU
      have h1 := fderiv_comp x ((liftProj_contDiff b).differentiable (by simp) y) hΨ_at
      have h2 := fderiv_comp x hΦ_at ((liftProj_contDiff b).differentiable (by simp) x)
      have hpx : liftProj b x = T.param (splitLast θ).1 := liftProj_liftMap b (hpos _).le _
      change (fderiv ℝ (liftProj b) y).comp (fderiv ℝ (Ψ.flow t) x) w = _
      rw [← h1]
      have hcomp_eq : fderiv ℝ (liftProj b ∘ Ψ.flow t) x = fderiv ℝ (Φ.flow t ∘ liftProj b) x := hev.fderiv_eq
      rw [hcomp_eq, h2, ContinuousLinearMap.comp_apply, hpx]
    set Ly := (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2
    set Lx := (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
    have hLy_pos : 0 < Ly := lt_of_lt_of_le hL_min_pos (hrad_min hy_mem)
    have hLx_pos : 0 < Lx := lt_of_lt_of_le hL_min_pos (hrad_min ⟨θ, rfl⟩)
    let c_ang : ℝ := (y.ofLp 0 * w'.ofLp 1 - y.ofLp 1 * w'.ofLp 0) / Ly
    have hdecomp : w' = liftVec y (fderiv ℝ (liftProj b) y w') + c_ang • angVec y := by
      have ⟨h0, hj⟩ := hfderiv_proj y w'
      have hLy_ne : Ly ≠ 0 := ne_of_gt hLy_pos
      ext i
      refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
      · change w'.ofLp 0 = (liftVec y (fderiv ℝ (liftProj b) y w')).ofLp 0 + c_ang * (angVec y).ofLp 0
        rw [(liftVec_coord y _).1, (angVec_coord y).1, h0]
        change w'.ofLp 0 = (2 * y.ofLp 0 * w'.ofLp 0 + 2 * y.ofLp 1 * w'.ofLp 1) * y.ofLp 0 / (2 * Ly) +
          (y.ofLp 0 * w'.ofLp 1 - y.ofLp 1 * w'.ofLp 0) / Ly * -y.ofLp 1
        field_simp [hLy_ne]; unfold Ly; ring
      · change w'.ofLp 1 = (liftVec y (fderiv ℝ (liftProj b) y w')).ofLp 1 + c_ang * (angVec y).ofLp 1
        rw [(liftVec_coord y _).2.1, (angVec_coord y).2.1, h0]
        change w'.ofLp 1 = (2 * y.ofLp 0 * w'.ofLp 0 + 2 * y.ofLp 1 * w'.ofLp 1) * y.ofLp 1 / (2 * Ly) +
          (y.ofLp 0 * w'.ofLp 1 - y.ofLp 1 * w'.ofLp 0) / Ly * y.ofLp 0
        field_simp [hLy_ne]; unfold Ly; ring
      · change w'.ofLp j.succ.succ =
          (liftVec y (fderiv ℝ (liftProj b) y w')).ofLp j.succ.succ + c_ang * (angVec y).ofLp j.succ.succ
        rw [(liftVec_coord y _).2.2 j, (angVec_coord y).2.2 j, hj j]; ring
    have hterm1 : ‖liftVec y (fderiv ℝ (liftProj b) y w')‖ ≤ M₂ * C * M₁ * Real.exp (lam * |t|) * ‖w‖ := by
      rw [hproj_comm]
      have h1 := hliftVec_norm y hy_mem (fderiv ℝ (Φ.flow t) (T.param (splitLast θ).1) (fderiv ℝ (liftProj b) x w))
      have h2 := htang t (splitLast θ).1 (fderiv ℝ (liftProj b) x w) (hproj_maps_tang θ w hw)
      have h3 : ‖fderiv ℝ (liftProj b) x w‖ ≤ M₁ * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right (hM₁_bd x ⟨θ, rfl⟩) (norm_nonneg w))
      calc ‖liftVec y _‖ ≤ M₂ * ‖fderiv ℝ (Φ.flow t) (T.param (splitLast θ).1) (fderiv ℝ (liftProj b) x w)‖ := h1
        _ ≤ M₂ * (C * Real.exp (lam * |t|) * ‖fderiv ℝ (liftProj b) x w‖) := mul_le_mul_of_nonneg_left h2 hM₂_pos.le
        _ ≤ M₂ * (C * Real.exp (lam * |t|) * (M₁ * ‖w‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hM₂_pos.le
        _ = M₂ * C * M₁ * Real.exp (lam * |t|) * ‖w‖ := by ring
    have hterm2 : ‖c_ang • angVec y‖ ≤ Real.sqrt (L_max / L_min) * ‖w‖ := by
      have hc_eq : c_ang = (x.ofLp 0 * w.ofLp 1 - x.ofLp 1 * w.ofLp 0) / Lx := hc_ang_inv t θ w hw
      have hang_norm : ‖angVec y‖ = Real.sqrt Ly := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Real.norm_eq_abs, sq_abs]
        have ha0 : (angVec y).ofLp 0 = -y.ofLp 1 := (angVec_coord y).1
        have ha1 : (angVec y).ofLp (0 : Fin (p + 1)).succ = y.ofLp 0 := (angVec_coord y).2.1
        have haj : ∀ j : Fin p, (angVec y).ofLp j.succ.succ = 0 := (angVec_coord y).2.2
        rw [ha0, ha1]; simp_rw [haj]
        simp only [neg_sq, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero]
        congr 1; unfold Ly; ring
      have hcs : |x.ofLp 0 * w.ofLp 1 - x.ofLp 1 * w.ofLp 0| ≤ Real.sqrt Lx * ‖w‖ := by
        have hsq_le : (x.ofLp 0 * w.ofLp 1 - x.ofLp 1 * w.ofLp 0) ^ 2 ≤ Lx * ‖w‖ ^ 2 := by
          have hw_ge : (w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2 ≤ ‖w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
            simp only [Real.norm_eq_abs, sq_abs]
            have hnn : 0 ≤ ∑ i : Fin p, (w.ofLp i.succ.succ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            have h1_eq : (w.ofLp (0 : Fin (p + 1)).succ) = w.ofLp 1 := rfl
            rw [h1_eq]; linarith
          have hlag : (x.ofLp 0 * w.ofLp 1 - x.ofLp 1 * w.ofLp 0) ^ 2 ≤
              ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) * ((w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2) := by
            nlinarith [sq_nonneg (x.ofLp 0 * w.ofLp 0 + x.ofLp 1 * w.ofLp 1)]
          exact hlag.trans (mul_le_mul_of_nonneg_left hw_ge hLx_pos.le)
        have hsq' : |x.ofLp 0 * w.ofLp 1 - x.ofLp 1 * w.ofLp 0| ^ 2 ≤ (Real.sqrt Lx * ‖w‖) ^ 2 := by
          rw [sq_abs, mul_pow, Real.sq_sqrt hLx_pos.le]; exact hsq_le
        nlinarith [abs_nonneg (x.ofLp 0 * w.ofLp 1 - x.ofLp 1 * w.ofLp 0),
          mul_nonneg (Real.sqrt_nonneg Lx) (norm_nonneg w)]
      rw [norm_smul, Real.norm_eq_abs, hc_eq, abs_div, abs_of_pos hLx_pos, hang_norm]
      have hrat : Real.sqrt Ly / Real.sqrt Lx ≤ Real.sqrt (L_max / L_min) := by
        rw [← Real.sqrt_div hLy_pos.le]
        exact Real.sqrt_le_sqrt (div_le_div₀ hL_max_pos.le (hrad_max hy_mem) hL_min_pos (hrad_min ⟨θ, rfl⟩))
      calc |x.ofLp 0 * w.ofLp 1 - x.ofLp 1 * w.ofLp 0| / Lx * Real.sqrt Ly
          ≤ (Real.sqrt Lx * ‖w‖) / Lx * Real.sqrt Ly := by gcongr
        _ = (Real.sqrt Ly / Real.sqrt Lx) * ‖w‖ := by
            have hne : Real.sqrt Lx ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hLx_pos)
            field_simp [hne, ne_of_gt hLx_pos]
            rw [Real.sq_sqrt hLx_pos.le]; ring
        _ ≤ Real.sqrt (L_max / L_min) * ‖w‖ := mul_le_mul_of_nonneg_right hrat (norm_nonneg w)
    have h1_exp : (1 : ℝ) ≤ Real.exp (lam * |t|) := Real.one_le_exp (mul_nonneg hlam.le (abs_nonneg t))
    calc ‖w'‖ = ‖liftVec y (fderiv ℝ (liftProj b) y w') + c_ang • angVec y‖ := by rw [← hdecomp]
      _ ≤ ‖liftVec y (fderiv ℝ (liftProj b) y w')‖ + ‖c_ang • angVec y‖ := norm_add_le _ _
      _ ≤ M₂ * C * M₁ * Real.exp (lam * |t|) * ‖w‖ + Real.sqrt (L_max / L_min) * ‖w‖ := add_le_add hterm1 hterm2
      _ ≤ M₂ * C * M₁ * Real.exp (lam * |t|) * ‖w‖ + Real.sqrt (L_max / L_min) * Real.exp (lam * |t|) * ‖w‖ := by
          gcongr; exact le_mul_of_one_le_right (Real.sqrt_nonneg _) h1_exp
      _ = C_tang * Real.exp (lam * |t|) * ‖w‖ := by dsimp only [C_tang]; ring
      _ ≤ C' * Real.exp (lam * |t|) * ‖w‖ := by
          gcongr; exact le_max_right _ _
  · intro t ht θ w _
    set x := T'.param θ
    set y := Ψ.flow t x
    set w' := fderiv ℝ (Ψ.flow t) x w
    have hy_mem : y ∈ T'.carrier := Ψ.mem_inv t x ⟨θ, rfl⟩
    rcases hy_mem with ⟨θ_t, hθ_t⟩
    have hproj_comm : fderiv ℝ (liftProj b) y w' =
        fderiv ℝ (Φ.flow t) (T.param (splitLast θ).1) (fderiv ℝ (liftProj b) x w) := by
      obtain ⟨U, hU_open, hxU, heqU⟩ := hΨ_proj t θ
      obtain ⟨U_Ψ, hUΨ_open, hKUΨ, _, _, hΨ_diff⟩ := Ψ.local_ode (|t| + 1) (by positivity)
      obtain ⟨U_Φ, hUΦ_open, hKUΦ, _, _, hΦ_diff⟩ := Φ.local_ode (|t| + 1) (by positivity)
      have hΨ_at : DifferentiableAt ℝ (Ψ.flow t) x :=
        (hΨ_diff t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩ x (hKUΨ ⟨θ, rfl⟩)).differentiableAt
          (hUΨ_open.mem_nhds (hKUΨ ⟨θ, rfl⟩))
      have hpx : liftProj b x = T.param (splitLast θ).1 := liftProj_liftMap b (hpos _).le _
      have hΦ_at : DifferentiableAt ℝ (Φ.flow t) (liftProj b x) := by
        rw [hpx]
        exact (hΦ_diff t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩ _ (hKUΦ ⟨_, rfl⟩)).differentiableAt
          (hUΦ_open.mem_nhds (hKUΦ ⟨_, rfl⟩))
      have hev : (fun z => liftProj b (Ψ.flow t z)) =ᶠ[𝓝 x] (fun z => Φ.flow t (liftProj b z)) :=
        Filter.eventually_of_mem (hU_open.mem_nhds hxU) heqU
      have h1 := fderiv_comp x ((liftProj_contDiff b).differentiable (by simp) y) hΨ_at
      have h2 := fderiv_comp x hΦ_at ((liftProj_contDiff b).differentiable (by simp) x)
      change (fderiv ℝ (liftProj b) y).comp (fderiv ℝ (Ψ.flow t) x) w = _
      rw [← h1]
      have hcomp_eq : fderiv ℝ (liftProj b ∘ Ψ.flow t) x = fderiv ℝ (Φ.flow t ∘ liftProj b) x := hev.fderiv_eq
      rw [hcomp_eq, h2, ContinuousLinearMap.comp_apply, hpx]
    have hy_proj : T.param (splitLast θ_t).1 = Φ.flow t (T.param (splitLast θ).1) := by
      have h1 : liftProj b (T'.param θ_t) = T.param (splitLast θ_t).1 := liftProj_liftMap b (hpos _).le _
      rw [← h1, hθ_t]
      obtain ⟨U, _, hxU, heqU⟩ := hΨ_proj t θ
      have hpx : liftProj b x = T.param (splitLast θ).1 := liftProj_liftMap b (hpos _).le _
      rw [show y = Ψ.flow t x from rfl, heqU x hxU, hpx]
    have hq1 : quotNorm (T'.tangentSpace y) w' ≤
        M₂ * quotNorm (T.tangentSpace (Φ.flow t (T.param (splitLast θ).1))) (fderiv ℝ (liftProj b) y w') := by
      rw [← hθ_t, T'.tangentSpace_param θ_t, ← hy_proj, T.tangentSpace_param (splitLast θ_t).1]
      exact hquot_rev θ_t w'
    have hq2 : quotNorm (T.tangentSpace (Φ.flow t (T.param (splitLast θ).1)))
        (fderiv ℝ (Φ.flow t) (T.param (splitLast θ).1) (fderiv ℝ (liftProj b) x w)) ≤
        C * Real.exp (-nu * t) * quotNorm (T.tangentAt (splitLast θ).1) (fderiv ℝ (liftProj b) x w) :=
      hnorm t ht (splitLast θ).1 (fderiv ℝ (liftProj b) x w) (by simp [ambientTangent])
    have hq3 : quotNorm (T.tangentAt (splitLast θ).1) (fderiv ℝ (liftProj b) x w) ≤
        M₁ * quotNorm (T'.tangentAt θ) w :=
      (quotNorm_map_le (fderiv ℝ (liftProj b) x) (hproj_maps_tang θ) w).trans
        (mul_le_mul_of_nonneg_right (hM₁_bd x ⟨θ, rfl⟩) (quotNorm_nonneg _ _))
    calc quotNorm (T'.tangentSpace y) w'
        ≤ M₂ * quotNorm (T.tangentSpace (Φ.flow t (T.param (splitLast θ).1))) (fderiv ℝ (liftProj b) y w') := hq1
      _ = M₂ * quotNorm (T.tangentSpace (Φ.flow t (T.param (splitLast θ).1)))
            (fderiv ℝ (Φ.flow t) (T.param (splitLast θ).1) (fderiv ℝ (liftProj b) x w)) := by rw [hproj_comm]
      _ ≤ M₂ * (C * Real.exp (-nu * t) * quotNorm (T.tangentAt (splitLast θ).1) (fderiv ℝ (liftProj b) x w)) :=
          mul_le_mul_of_nonneg_left hq2 hM₂_pos.le
      _ ≤ M₂ * (C * Real.exp (-nu * t) * (M₁ * quotNorm (T'.tangentAt θ) w)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq3 (by positivity)) hM₂_pos.le
      _ = (M₂ * C * M₁) * Real.exp (-nu * t) * quotNorm (T'.tangentAt θ) w := by ring
      _ ≤ C' * Real.exp (-nu * t) * quotNorm (T'.tangentAt θ) w :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
            (quotNorm_nonneg _ _)

/-! ### 6. Closing Theorem 1.1(b) from a base `d = 2` realization -/

/-- Inductive higher-dimensional realization: given the `d = 2` base case (degree `≤ 159`,
infinitely many disjoint locally maximal `C^∞` `2`-tori in a compact set, each absolutely
`j`-normally attracting for all `j ≥ 1`), constructs the `d`-torus realization in `ℝ^{d+1}`
of degree `≤ 161 * 2^(d - 2) - 2` for every `d ≥ 2`. -/
theorem theorem_1_1_b_of_base
    (hbase : ∃ (P : PolyVectorField 3), P.degLe 159 ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ 2 3 Set.univ) (K : Set (Euc 3)),
        IsCompact K ∧
        (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
        (∀ n : ℕ, (T n).carrier ⊆ K) ∧
        (∀ n : ℕ, IsLocallyMaximal P.eval Set.univ (T n).carrier) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting P.eval (T n) j)) :
    ∀ (d : ℕ), 2 ≤ d →
      ∃ (P : PolyVectorField (d + 1)), P.degLe (161 * 2 ^ (d - 2) - 2) ∧
        ∃ (T : ℕ → EmbeddedTorus ∞ d (d + 1) Set.univ) (K : Set (Euc (d + 1))),
          IsCompact K ∧
          (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
          (∀ n : ℕ, (T n).carrier ⊆ K) ∧
          (∀ n : ℕ, IsLocallyMaximal P.eval Set.univ (T n).carrier) ∧
          (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting P.eval (T n) j) := by
  intro d hd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  induction k with
  | zero => simpa using hbase
  | succ k ih =>
    obtain ⟨G, hG_deg, T, K, hK, hdisj, hTK, hloc, hnhi⟩ := ih (by omega)
    have hb_ex : ∃ b : ℝ, ∀ y ∈ K, 0 < y.ofLp 0 + b := by
      by_cases hKne : K.Nonempty
      · obtain ⟨y₀, _, hy₀⟩ := hK.exists_isMinOn hKne
          (EuclideanSpace.proj (0 : Fin (k + 2 + 1)) : Euc (k + 2 + 1) →L[ℝ] ℝ).continuous.continuousOn
        exact ⟨1 - y₀.ofLp 0, fun y hy => by
          have hmin : y₀.ofLp 0 ≤ y.ofLp 0 := hy₀ hy
          linarith⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
        exact ⟨1, fun _ h => h.elim⟩
    obtain ⟨b, hb_pos⟩ := hb_ex
    have hpos : ∀ (n : ℕ) (θ : Euc (k + 2)), 0 < ((T n).param θ).ofLp 0 + b :=
      fun n θ => hb_pos _ (hTK n ⟨θ, rfl⟩)
    obtain ⟨K', hK', hK'_sub⟩ := liftTorus_compact_union hK b
    have hdeg_eq : 2 * (161 * 2 ^ (k + 2 - 2) - 2) + 2 = 161 * 2 ^ (k + 1 + 2 - 2) - 2 := by
      simpa using degree_recurrence k
    refine ⟨liftPolyField G b, hdeg_eq ▸ liftPolyField_degLe hG_deg b,
      fun n => liftTorus (T n) b (hpos n), K', hK',
      fun m n hmn => liftTorus_disjoint (T m) (T n) b (hpos m) (hpos n) (hdisj m n hmn),
      fun n => hK'_sub (T n) (hpos n) (hTK n),
      fun n => liftTorus_isLocallyMaximal G b (T n) (hpos n) (hloc n),
      fun n => liftTorus_isAbsJNormallyAttracting_all G b (T n) (hpos n) (hnhi n)⟩

end AttractingTori.Proofs.HigherDimLift

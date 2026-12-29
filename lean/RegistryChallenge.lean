-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.ENat.Basic
public import Mathlib.SetTheory.Cardinal.ENat
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace AttractingTori

open scoped ContDiff RealInnerProductSpace

/-- Standard `n`-dimensional Euclidean space `ℝⁿ` with the Euclidean norm and inner product. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- A real polynomial vector field on `ℝⁿ`, given by its `n` coordinate polynomials. -/
structure PolyVectorField (n : ℕ) where
  comps : Fin n → MvPolynomial (Fin n) ℝ

/-- Evaluation of a polynomial vector field at a point `x ∈ ℝⁿ`. -/
noncomputable def PolyVectorField.eval {n : ℕ} (P : PolyVectorField n) (x : Euc n) : Euc n :=
  WithLp.toLp 2 (fun i => MvPolynomial.eval (fun j => x.ofLp j) (P.comps i))

/-- A polynomial vector field has degree at most `m` if every coordinate polynomial has
total degree at most `m`. -/
def PolyVectorField.degLe {n : ℕ} (P : PolyVectorField n) (m : ℕ) : Prop :=
  ∀ i : Fin n, (P.comps i).totalDegree ≤ m

/-- The unit sphere `S^{n-1} ⊂ ℝⁿ`. -/
def unitSphere (n : ℕ) : Set (Euc n) := {x | ‖x‖ = 1}

/-- A vector field on `ℝⁿ` is tangent to the unit sphere `S^{n-1}` if `⟨V(x), x⟩ = 0`
for every `x ∈ S^{n-1}`. -/
def TangentToSphere {n : ℕ} (V : Euc n → Euc n) : Prop :=
  ∀ x ∈ unitSphere n, inner ℝ (V x) x = 0

/-- A vector field `V` is nowhere zero on a subset `M ⊆ ℝⁿ`. -/
def NowhereZeroOn {n : ℕ} (V : Euc n → Euc n) (M : Set (Euc n)) : Prop :=
  ∀ x ∈ M, V x ≠ 0

/-- Ambient tangent space `T_x M ⊆ ℝⁿ` for `M = ℝⁿ` (`Set.univ`) or `M = S^{n-1}` (`unitSphere n`).
For `M = Set.univ` this is `⊤`; for `M = unitSphere n` it is `{v | ⟪v, x⟫ = 0}`. -/
noncomputable def ambientTangent {n : ℕ} (M : Set (Euc n)) (x : Euc n) : Submodule ℝ (Euc n) :=
  open Classical in
  if M = Set.univ then ⊤ else (Submodule.span ℝ ({x} : Set (Euc n)))ᗮ

/-- Euclidean quotient norm `inf_{w ∈ W} ‖v - w‖` on `ℝⁿ / W`. -/
noncomputable def quotNorm {n : ℕ} (W : Submodule ℝ (Euc n)) (v : Euc n) : ℝ :=
  sInf ((fun w => ‖v - w‖) '' (W : Set (Euc n)))

/-- Integer-lattice periodicity `e(θ + k) = e(θ)` for all `k ∈ ℤᵈ`. -/
def IsZPeriodic {d n : ℕ} (e : Euc d → Euc n) : Prop :=
  ∀ (θ : Euc d) (k : Fin d → ℤ),
    e (θ + WithLp.toLp 2 (fun i => (k i : ℝ))) = e θ

/-- Injectivity modulo `ℤᵈ`: `e(θ₁) = e(θ₂)` implies `θ₁ - θ₂ ∈ ℤᵈ`. -/
def InjectiveModZ {d n : ℕ} (e : Euc d → Euc n) : Prop :=
  ∀ θ₁ θ₂ : Euc d, e θ₁ = e θ₂ →
    ∃ k : Fin d → ℤ, ∀ i : Fin d, θ₁.ofLp i - θ₂.ofLp i = (k i : ℝ)

/-- An embedded `C^r` `d`-torus in `M ⊆ ℝⁿ`, parametrized by a `ℤᵈ`-periodic `C^r` immersion
`param : ℝᵈ → ℝⁿ` that is injective modulo `ℤᵈ` (hence induces a homeomorphism
`(ℝ/ℤ)ᵈ ≃ₜ range param`) and lands in `M`. -/
structure EmbeddedTorus (r : WithTop ℕ∞) (d n : ℕ) (M : Set (Euc n)) where
  param : Euc d → Euc n
  smooth : ContDiff ℝ r param
  periodic : IsZPeriodic param
  injModZ : InjectiveModZ param
  immersion : ∀ θ : Euc d, Function.Injective (fderiv ℝ param θ)
  subset_ambient : ∀ θ : Euc d, param θ ∈ M

/-- Underlying point set of an embedded torus. -/
def EmbeddedTorus.carrier {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    (T : EmbeddedTorus r d n M) : Set (Euc n) :=
  Set.range T.param

/-- Tangent space `T_{param θ} T ⊆ ℝⁿ` of an embedded torus at parameter `θ`. -/
noncomputable def EmbeddedTorus.tangentAt {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    (T : EmbeddedTorus r d n M) (θ : Euc d) : Submodule ℝ (Euc n) :=
  LinearMap.range (fderiv ℝ T.param θ).toLinearMap

/-- Tangent space `T_p T ⊆ ℝⁿ` at a point `p ∈ T.carrier` (chosen via any preimage `θ`,
which is independent of `θ` by `periodic` and `injModZ`). -/
noncomputable def EmbeddedTorus.tangentSpace {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    (T : EmbeddedTorus r d n M) (p : Euc n) : Submodule ℝ (Euc n) :=
  open Classical in
  if h : p ∈ T.carrier then T.tangentAt (Classical.choose h) else ⊥

/-- A subset `K ⊆ M` is invariant under the vector field `V` if every point of `K` admits a
full trajectory `γ : ℝ → K` solving `γ'(t) = V(γ(t))` with `γ(0) = p`. -/
def IsInvariantSet {n : ℕ} (V : Euc n → Euc n) (M K : Set (Euc n)) : Prop :=
  K ⊆ M ∧ ∀ p ∈ K, ∃ γ : ℝ → Euc n,
    γ 0 = p ∧ ∀ t : ℝ, γ t ∈ K ∧ HasDerivAt γ (V (γ t)) t

/-- Local flow of an autonomous vector field `V` along an invariant set `K ⊆ M`:
`flow t p` is defined for all `t ∈ ℝ` on `K` (staying in `K`), satisfies the group law and ODE
on `K`, and for every finite time horizon `T > 0` solves the ODE and is spatially differentiable
on an open neighborhood `U ⊇ K` for all `t ∈ [-T, T]`. -/
structure LocalFlowAlong {n : ℕ} (V : Euc n → Euc n) (M K : Set (Euc n)) where
  flow : ℝ → Euc n → Euc n
  mem_inv : ∀ t : ℝ, ∀ p ∈ K, flow t p ∈ K
  flow_zero : ∀ p ∈ K, flow 0 p = p
  flow_add : ∀ s t : ℝ, ∀ p ∈ K, flow (s + t) p = flow s (flow t p)
  is_traj : ∀ p ∈ K, ∀ t : ℝ, HasDerivAt (fun τ => flow τ p) (V (flow t p)) t
  local_ode : ∀ T : ℝ, 0 < T → ∃ U : Set (Euc n), IsOpen U ∧ K ⊆ U ∧
    (∀ x ∈ U, flow 0 x = x) ∧
    (∀ x ∈ U, ∀ t ∈ Set.Icc (-T) T,
      HasDerivAt (fun τ => flow τ x) (V (flow t x)) t) ∧
    (∀ t ∈ Set.Icc (-T) T, DifferentiableOn ℝ (flow t) U)

/-- Absolute `j`-normal hyperbolicity in the forward (attracting) time direction
(Novaes--Pereira, Definition 1): there exist a local flow `Φ` of `V` along `T` and constants
`C, λ, ν > 0` with `ν > j * λ` such that
- `‖DΦ_t(p) v‖ ≤ C e^{λ |t|} ‖v‖` for all `t ∈ ℝ`, `p ∈ T`, `v ∈ T_p T`, and
- `quotNorm (T_{Φ_t(p)} T) (DΦ_t(p) v) ≤ C e^{-ν t} quotNorm (T_p T) v`
  for all `t ≥ 0`, `p ∈ T`, `v ∈ T_p M`. -/
def IsAbsJNormallyAttracting {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    (V : Euc n → Euc n) (T : EmbeddedTorus r d n M) (j : ℕ) : Prop :=
  ∃ (Φ : LocalFlowAlong V M T.carrier) (C lam nu : ℝ),
    0 < C ∧ 0 < lam ∧ 0 < nu ∧ (j : ℝ) * lam < nu ∧
    (∀ (t : ℝ) (θ : Euc d) (v : Euc n), v ∈ T.tangentAt θ →
      ‖fderiv ℝ (Φ.flow t) (T.param θ) v‖ ≤ C * Real.exp (lam * |t|) * ‖v‖) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ (θ : Euc d) (v : Euc n), v ∈ ambientTangent M (T.param θ) →
      quotNorm (T.tangentSpace (Φ.flow t (T.param θ))) (fderiv ℝ (Φ.flow t) (T.param θ) v) ≤
        C * Real.exp (-nu * t) * quotNorm (T.tangentAt θ) v)

/-- Absolute `j`-normal hyperbolicity in either time direction (forward or reversed). -/
def IsAbsJNormallyHyperbolic {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    (V : Euc n → Euc n) (T : EmbeddedTorus r d n M) (j : ℕ) : Prop :=
  IsAbsJNormallyAttracting V T j ∨ IsAbsJNormallyAttracting (fun x => -V x) T j

/-- Normally attracting invariant torus (`j = 1` in forward time). -/
def IsNormallyAttracting {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    (V : Euc n → Euc n) (T : EmbeddedTorus r d n M) : Prop :=
  IsAbsJNormallyAttracting V T 1

/-- Normally repelling invariant torus (`j = 1` in reversed time). -/
def IsNormallyRepelling {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    (V : Euc n → Euc n) (T : EmbeddedTorus r d n M) : Prop :=
  IsAbsJNormallyAttracting (fun x => -V x) T 1

/-- Local maximality: there is an open `ε`-neighborhood of `K` in which every full trajectory
of `V` inside `M` is contained in `K`. -/
def IsLocallyMaximal {n : ℕ} (V : Euc n → Euc n) (M K : Set (Euc n)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ γ : ℝ → Euc n,
    (∀ t : ℝ, γ t ∈ M ∧ HasDerivAt γ (V (γ t)) t) →
    (∀ t : ℝ, Metric.infDist (γ t) K < ε) →
    ∀ t : ℝ, γ t ∈ K

/-- Diophantine frequency vector `ω ∈ ℝᵈ`: there exist `γ, τ > 0` such that
`|k · ω| ≥ γ (∑ |kᵢ|)^{-τ}` for all nonzero `k ∈ ℤᵈ`. -/
def IsDiophantine {d : ℕ} (freq : Fin d → ℝ) : Prop :=
  ∃ γ τ : ℝ, 0 < γ ∧ 0 < τ ∧
    ∀ k : Fin d → ℤ, k ≠ 0 →
      γ * (∑ i : Fin d, |(k i : ℝ)|) ^ (-τ) ≤ |∑ i : Fin d, (k i : ℝ) * freq i|

/-- Smooth conjugacy of the actual-time flow of `V` on `T` to a Diophantine linear flow:
there exist a Diophantine frequency vector `freq ∈ ℝᵈ` and a `C^∞` torus parametrization `e`
with `e.carrier = T.carrier` such that every linear ray `t ↦ e(θ + t freq)` is an exact
trajectory of `V`. -/
def SmoothlyConjToDiophantineFlow {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    (V : Euc n → Euc n) (T : EmbeddedTorus r d n M) : Prop :=
  ∃ (freq : Fin d → ℝ), IsDiophantine freq ∧
    ∃ (e : EmbeddedTorus ∞ d n M), e.carrier = T.carrier ∧
      ∀ (θ : Euc d) (t : ℝ),
        HasDerivAt (fun s => e.param (θ + s • WithLp.toLp 2 freq))
          (V (e.param (θ + t • WithLp.toLp 2 freq))) t

/-- A sequence of pairwise disjoint `C^∞` two-tori `T n` in `ℝ³` is nested in a one-sided
product neighborhood of a limit two-torus `T_inf` and converges to `T_inf` in Hausdorff
distance: within the product neighborhood `Ψ(𝕋² × [0, δ))` with `Ψ(𝕋² × {0}) = T_inf`,
every `T n` lies in `Ψ(𝕋² × (0, δ))`, separates every preceding `T m` (`m < n`) from `T_inf`,
and `hausdorffDist (T n) T_inf → 0`. -/
def IsNestedConvergingToriSeq
    (T : ℕ → EmbeddedTorus ∞ 2 3 Set.univ)
    (T_inf : EmbeddedTorus ∞ 2 3 Set.univ) : Prop :=
  (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
  (∀ n : ℕ, Disjoint (T n).carrier T_inf.carrier) ∧
  (∃ (δ : ℝ) (Ψ : Euc 2 × ℝ → Euc 3), 0 < δ ∧
    ContDiff ℝ ∞ Ψ ∧
    (∀ (θ : Euc 2) (k : Fin 2 → ℤ) (s : ℝ),
      Ψ (θ + WithLp.toLp 2 (fun i => (k i : ℝ)), s) = Ψ (θ, s)) ∧
    (∀ θ₁ θ₂ : Euc 2, ∀ s₁ ∈ Set.Ico 0 δ, ∀ s₂ ∈ Set.Ico 0 δ,
      Ψ (θ₁, s₁) = Ψ (θ₂, s₂) →
        s₁ = s₂ ∧ ∃ k : Fin 2 → ℤ, ∀ i : Fin 2, θ₁.ofLp i - θ₂.ofLp i = (k i : ℝ)) ∧
    (∀ θ : Euc 2, ∀ s ∈ Set.Ico 0 δ, Function.Injective (fderiv ℝ Ψ (θ, s))) ∧
    (Ψ '' (Set.univ ×ˢ ({0} : Set ℝ)) = T_inf.carrier) ∧
    (∀ n : ℕ, (T n).carrier ⊆ Ψ '' (Set.univ ×ˢ Set.Ioo 0 δ)) ∧
    (∀ n m : ℕ, m < n → ∀ γ : ℝ → Euc 3,
      ContinuousOn γ (Set.Icc 0 1) →
      (∀ t ∈ Set.Icc 0 1, γ t ∈ Ψ '' (Set.univ ×ˢ Set.Ico 0 δ)) →
      γ 0 ∈ (T m).carrier → γ 1 ∈ T_inf.carrier →
      ∃ t ∈ Set.Icc 0 1, γ t ∈ (T n).carrier)) ∧
  Filter.Tendsto (fun n => Metric.hausdorffDist (T n).carrier T_inf.carrier)
    Filter.atTop (nhds 0)

/-- The Novaes--Pereira counting quantity `N^d_j(m) ∈ ℕ∞`: the supremum, over all polynomial
vector fields of degree at most `m` on `ℝ^{d+1}`, of the cardinality of the set of
absolutely `j`-normally hyperbolic embedded `C^1` invariant `d`-tori. -/
noncomputable def maxNHIToriCount (d j m : ℕ) : ℕ∞ :=
  ⨆ (P : PolyVectorField (d + 1)) (_ : P.degLe m),
    ENat.card {S : Set (Euc (d + 1)) //
      ∃ T : EmbeddedTorus 1 d (d + 1) Set.univ,
        T.carrier = S ∧ IsAbsJNormallyHyperbolic P.eval T j}

end AttractingTori

namespace AttractingTori.Paper

open scoped ContDiff
open AttractingTori

/-- **Theorem 1.1(a)** (`thm:main`, Part 1):
There exists a polynomial vector field of degree at most `159` on `ℝ³` admitting an infinite
sequence of pairwise disjoint, nested, locally maximal `C^∞` invariant `2`-tori in a compact
set, alternately attracting and repelling, converging in Hausdorff distance to an invariant
`2`-torus. Every torus in the sequence is smoothly conjugate in actual time to a Diophantine
linear flow and is absolutely `j`-normally hyperbolic for every positive integer `j` (in
forward time on even-indexed tori and reversed time on odd-indexed tori). -/
theorem theorem_1_1_a :
    ∃ (P : PolyVectorField 3), P.degLe 159 ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ 2 3 Set.univ)
        (T_inf : EmbeddedTorus ∞ 2 3 Set.univ)
        (K : Set (Euc 3)),
        IsCompact K ∧
        T_inf.carrier ⊆ K ∧
        (∀ n : ℕ, (T n).carrier ⊆ K) ∧
        IsInvariantSet P.eval Set.univ T_inf.carrier ∧
        IsNestedConvergingToriSeq T T_inf ∧
        (∀ n : ℕ, IsLocallyMaximal P.eval Set.univ (T n).carrier) ∧
        (∀ n : ℕ, SmoothlyConjToDiophantineFlow P.eval (T n)) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j →
          if Even n then IsAbsJNormallyAttracting P.eval (T n) j
          else IsAbsJNormallyAttracting (fun x => -P.eval x) (T n) j) := by
  sorry

/-- **Theorem 1.1(b)** (`thm:main`, Part 2):
For every `d ≥ 2`, there exists a polynomial vector field of degree at most
`161 * 2^(d - 2) - 2` on `ℝ^{d+1}` with infinitely many pairwise disjoint `C^∞` normally
attracting invariant `d`-tori in a compact set, each locally maximal and absolutely
`j`-normally hyperbolic for every positive integer `j`. -/
theorem theorem_1_1_b (d : ℕ) (hd : 2 ≤ d) :
    ∃ (P : PolyVectorField (d + 1)), P.degLe (161 * 2 ^ (d - 2) - 2) ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ d (d + 1) Set.univ)
        (K : Set (Euc (d + 1))),
        IsCompact K ∧
        (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
        (∀ n : ℕ, (T n).carrier ⊆ K) ∧
        (∀ n : ℕ, IsLocallyMaximal P.eval Set.univ (T n).carrier) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting P.eval (T n) j) := by
  sorry

/-- **Theorem 1.1(c)** (`thm:main`, Part 3):
There exist a nowhere-vanishing polynomial vector field on `ℝ³` and a polynomial vector field
on `ℝ⁴` tangent to the unit sphere `S³` and nowhere vanishing on `S³`, such that each of the
two flows has infinitely many pairwise disjoint `C^∞` normally attracting invariant `2`-tori
accumulating in Hausdorff distance on a regular invariant `2`-torus (in a compact set for
`ℝ³`), each absolutely `j`-normally hyperbolic for every positive integer `j` and smoothly
conjugate in actual time to a Diophantine linear flow. -/
theorem theorem_1_1_c :
    (∃ (P : PolyVectorField 3), NowhereZeroOn P.eval Set.univ ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ 2 3 Set.univ)
        (T_inf : EmbeddedTorus ∞ 2 3 Set.univ)
        (K : Set (Euc 3)),
        IsCompact K ∧
        T_inf.carrier ⊆ K ∧
        (∀ n : ℕ, (T n).carrier ⊆ K) ∧
        IsInvariantSet P.eval Set.univ T_inf.carrier ∧
        (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
        Filter.Tendsto (fun n => Metric.hausdorffDist (T n).carrier T_inf.carrier)
          Filter.atTop (nhds 0) ∧
        (∀ n : ℕ, SmoothlyConjToDiophantineFlow P.eval (T n)) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting P.eval (T n) j)) ∧
    (∃ (Q : PolyVectorField 4), TangentToSphere Q.eval ∧ NowhereZeroOn Q.eval (unitSphere 4) ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ 2 4 (unitSphere 4))
        (T_inf : EmbeddedTorus ∞ 2 4 (unitSphere 4)),
        IsInvariantSet Q.eval (unitSphere 4) T_inf.carrier ∧
        (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
        Filter.Tendsto (fun n => Metric.hausdorffDist (T n).carrier T_inf.carrier)
          Filter.atTop (nhds 0) ∧
        (∀ n : ℕ, SmoothlyConjToDiophantineFlow Q.eval (T n)) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting Q.eval (T n) j)) := by
  sorry

/-- **Corollary 1.2** (`cor:count`):
For all integers `d ≥ 2`, `j ≥ 1`, and `m ≥ 161 * 2^(d - 2) - 2`,
`N^d_j(m) = ∞`. -/
theorem corollary_1_2 (d j m : ℕ) (hd : 2 ≤ d) (hj : 1 ≤ j)
    (hm : 161 * 2 ^ (d - 2) - 2 ≤ m) :
    maxNHIToriCount d j m = ⊤ := by
  sorry

end AttractingTori.Paper

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.GraphTransform

open scoped ContDiff Topology BoundedContinuousFunction
open Set Metric Filter

/-!
# Section 3 & 4b: Graph transform on Lipschitz 1-periodic graphs

We work with period `1` in the angular coordinate `u ∈ ℝ` and radial coordinate `s ∈ Icc a b`.
Given a map `(X, S) : ℝ × ℝ → ℝ × ℝ` with:
* `X (u + 1, s) = X (u, s) + 1`, `S (u + 1, s) = S (u, s)`,
* `S` maps `ℝ × Icc a b` into `Icc a b`,
* `|X(u₂, s) - X(u₁, s) - (u₂ - u₁)| ≤ ε_x |u₂ - u₁|`, `|X(u, s₂) - X(u, s₁)| ≤ C_X |s₂ - s₁|`,
* `|S(u₂, s) - S(u₁, s)| ≤ ε_x |u₂ - u₁|`, `|S(u, s₂) - S(u, s₁)| ≤ κ |s₂ - s₁|`,

whenever `δ_A := 1 - ε_x - C_X * L > 0`, `(ε_x + κ * L) / δ_A ≤ L`, and `q := κ + C_X * L < 1`:
1. For every `L`-Lipschitz `1`-periodic graph `h : ℝ → Icc a b`, `A_h(u) = X(u, h u)` is a
   strictly increasing degree-1 homeomorphism `ℝ → ℝ` with Lipschitz inverse `A_h⁻¹`.
2. The graph transform `(T h)(v) = S(A_h⁻¹ v, h (A_h⁻¹ v))` is a `q`-contraction on the complete
   metric space of `L`-Lipschitz `1`-periodic graphs into `Icc a b`.
3. There exists a unique invariant graph `h_*`, uniformly approached by iterates `T^[n] h₀`.
4. Strip attraction: `|S(u, s) - h_* (X(u, s))| ≤ q * |s - h_* u|`, so every complete orbit
   remaining in `ℝ × Icc a b` lies on `h_*` (local maximality).
5. Parameter Lipschitz estimate: `dist h_* h'_* ≤ (1 - q)⁻¹ * (sup |S - S'| + L * sup |X - X'|)`.
-/

/-- Data of a strip map `(X, S)` on `ℝ × Icc a b` satisfying the Section 3 contraction bounds. -/
structure StripMap (a b : ℝ) where
  X : ℝ → ℝ → ℝ
  S : ℝ → ℝ → ℝ
  hab : a ≤ b
  X_periodic : ∀ u s, X (u + 1) s = X u s + 1
  S_periodic : ∀ u s, S (u + 1) s = S u s
  S_mem : ∀ u, ∀ s ∈ Icc a b, S u s ∈ Icc a b
  ε_x : ℝ
  C_X : ℝ
  κ : ℝ
  L : ℝ
  hε_x : 0 ≤ ε_x
  hC_X : 0 ≤ C_X
  hκ : 0 ≤ κ
  hL : 0 ≤ L
  X_u_lip : ∀ u₁ u₂, ∀ s ∈ Icc a b, |(X u₂ s - X u₁ s) - (u₂ - u₁)| ≤ ε_x * |u₂ - u₁|
  X_s_lip : ∀ u, ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, |X u s₂ - X u s₁| ≤ C_X * |s₂ - s₁|
  S_u_lip : ∀ u₁ u₂, ∀ s ∈ Icc a b, |S u₂ s - S u₁ s| ≤ ε_x * |u₂ - u₁|
  S_s_lip : ∀ u, ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, |S u s₂ - S u s₁| ≤ κ * |s₂ - s₁|
  hδ_pos : 0 < 1 - ε_x - C_X * L
  hL_pres : ε_x + κ * L ≤ L * (1 - ε_x - C_X * L)
  hq_lt1 : κ + C_X * L < 1

/-- The complete metric subspace of `L`-Lipschitz `1`-periodic functions `ℝ → Icc a b`,
embedded inside `BoundedContinuousFunction ℝ ℝ`. -/
def LipGraphSet (a b L : ℝ) : Set (ℝ →ᵇ ℝ) :=
  { h | (∀ u, h (u + 1) = h u) ∧ (∀ u, h u ∈ Icc a b) ∧
        (∀ u₁ u₂, |h u₂ - h u₁| ≤ L * |u₂ - u₁|) }

lemma isClosed_lipGraphSet (a b L : ℝ) : IsClosed (LipGraphSet a b L) := by
  have heval : ∀ u : ℝ, Continuous (fun h : ℝ →ᵇ ℝ => h u) := fun u =>
    Metric.continuous_iff.mpr fun f ε hε =>
      ⟨ε, hε, fun g hg => lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist u) hg⟩
  have h1 : IsClosed { h : ℝ →ᵇ ℝ | ∀ u, h (u + 1) = h u } := by
    have : { h : ℝ →ᵇ ℝ | ∀ u, h (u + 1) = h u } = ⋂ u : ℝ, { h : ℝ →ᵇ ℝ | h (u + 1) = h u } := by
      ext h; simp
    rw [this]
    exact isClosed_iInter fun u => isClosed_eq (heval (u + 1)) (heval u)
  have h2 : IsClosed { h : ℝ →ᵇ ℝ | ∀ u, h u ∈ Icc a b } := by
    have : { h : ℝ →ᵇ ℝ | ∀ u, h u ∈ Icc a b } = ⋂ u : ℝ, (fun h : ℝ →ᵇ ℝ => h u) ⁻¹' Icc a b := by
      ext h; simp
    rw [this]
    exact isClosed_iInter fun u => isClosed_Icc.preimage (heval u)
  have h3 : IsClosed { h : ℝ →ᵇ ℝ | ∀ u₁ u₂, |h u₂ - h u₁| ≤ L * |u₂ - u₁| } := by
    have : { h : ℝ →ᵇ ℝ | ∀ u₁ u₂, |h u₂ - h u₁| ≤ L * |u₂ - u₁| } =
        ⋂ u₁ : ℝ, ⋂ u₂ : ℝ, { h : ℝ →ᵇ ℝ | |h u₂ - h u₁| ≤ L * |u₂ - u₁| } := by
      ext h; simp
    rw [this]
    refine isClosed_iInter fun u₁ => isClosed_iInter fun u₂ => isClosed_le ?_ continuous_const
    exact ((heval u₂).sub (heval u₁)).abs
  have heq : LipGraphSet a b L =
      { h : ℝ →ᵇ ℝ | ∀ u, h (u + 1) = h u } ∩
      ({ h : ℝ →ᵇ ℝ | ∀ u, h u ∈ Icc a b } ∩
       { h : ℝ →ᵇ ℝ | ∀ u₁ u₂, |h u₂ - h u₁| ≤ L * |u₂ - u₁| }) := by
    ext h; simp [LipGraphSet]
  rw [heq]
  exact h1.inter (h2.inter h3)

/-- Any `1`-periodic function into `Icc a b` that is `L`-Lipschitz defines an element of `LipGraphSet`. -/
noncomputable def mkLipGraph {a b L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hper : ∀ u, f (u + 1) = f u)
    (hmem : ∀ u, f u ∈ Icc a b)
    (hlip : ∀ u₁ u₂, |f u₂ - f u₁| ≤ L * |u₂ - u₁|) :
    LipGraphSet a b L :=
  ⟨BoundedContinuousFunction.mkOfBound
    ⟨f, Metric.continuous_iff.mpr fun u ε hε => by
      refine ⟨ε / (L + 1), by positivity, fun v hv => ?_⟩
      rw [Real.dist_eq] at hv ⊢
      calc |f v - f u| ≤ L * |v - u| := hlip u v
        _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hv.le hL
        _ < (L + 1) * (ε / (L + 1)) := by
            have : 0 < ε / (L + 1) := by positivity
            nlinarith
        _ = ε := mul_div_cancel₀ ε (by linarith)⟩
    (b - a)
    (fun u v => by
      change dist (f u) (f v) ≤ b - a
      rw [Real.dist_eq, abs_le]
      have ⟨ha1, hb1⟩ := hmem u
      have ⟨ha2, hb2⟩ := hmem v
      constructor <;> linarith),
    ⟨hper, hmem, hlip⟩⟩

namespace StripMap

variable {a b : ℝ} (M : StripMap a b)

/-- The base circle lift `A_h(u) = X(u, h u)` associated to a graph `h`. -/
def baseMap (h : LipGraphSet a b M.L) (u : ℝ) : ℝ := M.X u (h.1 u)

lemma baseMap_periodic (h : LipGraphSet a b M.L) (u : ℝ) :
    M.baseMap h (u + 1) = M.baseMap h u + 1 := by
  unfold baseMap
  rw [h.2.1 u, M.X_periodic]

lemma baseMap_diff_bounds (h : LipGraphSet a b M.L) (u₁ u₂ : ℝ) :
    |(M.baseMap h u₂ - M.baseMap h u₁) - (u₂ - u₁)| ≤ (M.ε_x + M.C_X * M.L) * |u₂ - u₁| := by
  unfold baseMap
  have h1 := M.X_u_lip u₁ u₂ (h.1 u₁) (h.2.2.1 u₁)
  have h2 := M.X_s_lip u₂ (h.1 u₁) (h.2.2.1 u₁) (h.1 u₂) (h.2.2.1 u₂)
  have h3 := h.2.2.2 u₁ u₂
  have hsplit : (M.X u₂ (h.1 u₂) - M.X u₁ (h.1 u₁)) - (u₂ - u₁) =
      (M.X u₂ (h.1 u₂) - M.X u₂ (h.1 u₁)) + ((M.X u₂ (h.1 u₁) - M.X u₁ (h.1 u₁)) - (u₂ - u₁)) := by
    ring
  rw [hsplit]
  calc |(M.X u₂ (h.1 u₂) - M.X u₂ (h.1 u₁)) + ((M.X u₂ (h.1 u₁) - M.X u₁ (h.1 u₁)) - (u₂ - u₁))|
      ≤ |M.X u₂ (h.1 u₂) - M.X u₂ (h.1 u₁)| + |(M.X u₂ (h.1 u₁) - M.X u₁ (h.1 u₁)) - (u₂ - u₁)| :=
        abs_add_le _ _
    _ ≤ M.C_X * |h.1 u₂ - h.1 u₁| + M.ε_x * |u₂ - u₁| := add_le_add h2 h1
    _ ≤ M.C_X * (M.L * |u₂ - u₁|) + M.ε_x * |u₂ - u₁| := by gcongr; exact M.hC_X
    _ = (M.ε_x + M.C_X * M.L) * |u₂ - u₁| := by ring

lemma baseMap_mono_lower (h : LipGraphSet a b M.L) {u₁ u₂ : ℝ} (hu : u₁ ≤ u₂) :
    (1 - M.ε_x - M.C_X * M.L) * (u₂ - u₁) ≤ M.baseMap h u₂ - M.baseMap h u₁ := by
  have hbd := M.baseMap_diff_bounds h u₁ u₂
  rw [abs_of_nonneg (sub_nonneg.mpr hu)] at hbd
  linarith [(abs_le.mp hbd).1]

lemma baseMap_strictMono (h : LipGraphSet a b M.L) : StrictMono (M.baseMap h) := by
  intro u₁ u₂ hu
  have h1 := M.baseMap_mono_lower h hu.le
  have hpos : 0 < (1 - M.ε_x - M.C_X * M.L) * (u₂ - u₁) := mul_pos M.hδ_pos (sub_pos.mpr hu)
  linarith

lemma baseMap_continuous (h : LipGraphSet a b M.L) : Continuous (M.baseMap h) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let K : ℝ := 1 + M.ε_x + M.C_X * M.L
  have hK : 0 < K := by have := M.hε_x; have := M.hC_X; have := M.hL; positivity
  refine ⟨ε / K, div_pos hε hK, fun v hv => ?_⟩
  rw [Real.dist_eq] at hv ⊢
  have hbd := M.baseMap_diff_bounds h u v
  have htri : |M.baseMap h v - M.baseMap h u| ≤ K * |v - u| := by
    have : M.baseMap h v - M.baseMap h u = ((M.baseMap h v - M.baseMap h u) - (v - u)) + (v - u) := by ring
    rw [this]
    calc |_| ≤ |(M.baseMap h v - M.baseMap h u) - (v - u)| + |v - u| := abs_add_le _ _
      _ ≤ (M.ε_x + M.C_X * M.L) * |v - u| + |v - u| := by gcongr
      _ = K * |v - u| := by ring
  calc |M.baseMap h v - M.baseMap h u| ≤ K * |v - u| := htri
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hv hK
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hK)

lemma baseMap_surjective (h : LipGraphSet a b M.L) : Function.Surjective (M.baseMap h) := by
  intro y
  set δ := 1 - M.ε_x - M.C_X * M.L
  have hδ : 0 < δ := M.hδ_pos
  -- Choose R > 0 large enough that baseMap h (-R) ≤ y ≤ baseMap h R
  let R : ℝ := (|y - M.baseMap h 0| + 1) / δ
  have hR : 0 < R := by positivity
  have hhi : y ≤ M.baseMap h R := by
    have h1 := M.baseMap_mono_lower h hR.le
    rw [sub_zero] at h1
    have hδR : δ * R = |y - M.baseMap h 0| + 1 := mul_div_cancel₀ _ (ne_of_gt hδ)
    linarith [le_abs_self (y - M.baseMap h 0)]
  have hlo : M.baseMap h (-R) ≤ y := by
    have h1 := M.baseMap_mono_lower h (show -R ≤ 0 by linarith)
    rw [zero_sub, neg_neg] at h1
    have hδR : δ * R = |y - M.baseMap h 0| + 1 := mul_div_cancel₀ _ (ne_of_gt hδ)
    linarith [neg_abs_le (y - M.baseMap h 0)]
  have hmem : y ∈ Icc (M.baseMap h (-R)) (M.baseMap h R) := ⟨hlo, hhi⟩
  rcases intermediate_value_Icc (by linarith : -R ≤ R) (M.baseMap_continuous h).continuousOn hmem with
    ⟨u, _, hu⟩
  exact ⟨u, hu⟩

/-- The inverse `A_h⁻¹ : ℝ → ℝ` of `baseMap h`. -/
noncomputable def baseInv (h : LipGraphSet a b M.L) : ℝ → ℝ :=
  Function.surjInv (M.baseMap_surjective h)

lemma baseMap_baseInv (h : LipGraphSet a b M.L) (v : ℝ) :
    M.baseMap h (M.baseInv h v) = v :=
  Function.surjInv_eq (M.baseMap_surjective h) v

lemma baseInv_baseMap (h : LipGraphSet a b M.L) (u : ℝ) :
    M.baseInv h (M.baseMap h u) = u :=
  (M.baseMap_strictMono h).injective (M.baseMap_baseInv h (M.baseMap h u))

lemma baseInv_periodic (h : LipGraphSet a b M.L) (v : ℝ) :
    M.baseInv h (v + 1) = M.baseInv h v + 1 := by
  apply (M.baseMap_strictMono h).injective
  rw [M.baseMap_baseInv, M.baseMap_periodic, M.baseMap_baseInv]

lemma baseInv_lip (h : LipGraphSet a b M.L) (v₁ v₂ : ℝ) :
    |M.baseInv h v₂ - M.baseInv h v₁| ≤ (1 - M.ε_x - M.C_X * M.L)⁻¹ * |v₂ - v₁| := by
  set u₁ := M.baseInv h v₁
  set u₂ := M.baseInv h v₂
  have hv₁ : M.baseMap h u₁ = v₁ := M.baseMap_baseInv h v₁
  have hv₂ : M.baseMap h u₂ = v₂ := M.baseMap_baseInv h v₂
  have hδ : 0 < 1 - M.ε_x - M.C_X * M.L := M.hδ_pos
  have hlow : (1 - M.ε_x - M.C_X * M.L) * |u₂ - u₁| ≤ |v₂ - v₁| := by
    rcases le_total u₁ u₂ with h12 | h21
    · have h1 := M.baseMap_mono_lower h h12
      rw [hv₁, hv₂] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr h12), abs_of_nonneg (by nlinarith : 0 ≤ v₂ - v₁)]
      exact h1
    · have h1 := M.baseMap_mono_lower h h21
      rw [hv₁, hv₂] at h1
      rw [abs_sub_comm u₂ u₁, abs_sub_comm v₂ v₁,
        abs_of_nonneg (sub_nonneg.mpr h21), abs_of_nonneg (by nlinarith : 0 ≤ v₁ - v₂)]
      exact h1
  rw [← div_eq_inv_mul, le_div_iff₀' hδ]
  exact hlow

/-- The graph transform `T : LipGraphSet a b L → LipGraphSet a b L`,
characterized by `(T h)(X(u, h u)) = S(u, h u)`. -/
noncomputable def graphTransform (h : LipGraphSet a b M.L) : LipGraphSet a b M.L :=
  mkLipGraph M.hL (fun v => M.S (M.baseInv h v) (h.1 (M.baseInv h v)))
    (fun v => by rw [M.baseInv_periodic, h.2.1, M.S_periodic])
    (fun v => M.S_mem _ _ (h.2.2.1 _))
    (fun v₁ v₂ => by
      set u₁ := M.baseInv h v₁
      set u₂ := M.baseInv h v₂
      have h1 := M.S_u_lip u₁ u₂ (h.1 u₁) (h.2.2.1 u₁)
      have h2 := M.S_s_lip u₂ (h.1 u₁) (h.2.2.1 u₁) (h.1 u₂) (h.2.2.1 u₂)
      have h3 := h.2.2.2 u₁ u₂
      have hsplit : M.S u₂ (h.1 u₂) - M.S u₁ (h.1 u₁) =
          (M.S u₂ (h.1 u₂) - M.S u₂ (h.1 u₁)) + (M.S u₂ (h.1 u₁) - M.S u₁ (h.1 u₁)) := by ring
      have hS_lip : |M.S u₂ (h.1 u₂) - M.S u₁ (h.1 u₁)| ≤ (M.ε_x + M.κ * M.L) * |u₂ - u₁| := by
        rw [hsplit]
        calc |_| ≤ |M.S u₂ (h.1 u₂) - M.S u₂ (h.1 u₁)| + |M.S u₂ (h.1 u₁) - M.S u₁ (h.1 u₁)| :=
              abs_add_le _ _
          _ ≤ M.κ * |h.1 u₂ - h.1 u₁| + M.ε_x * |u₂ - u₁| := add_le_add h2 h1
          _ ≤ M.κ * (M.L * |u₂ - u₁|) + M.ε_x * |u₂ - u₁| := by gcongr; exact M.hκ
          _ = (M.ε_x + M.κ * M.L) * |u₂ - u₁| := by ring
      have hu_lip := M.baseInv_lip h v₁ v₂
      calc |M.S u₂ (h.1 u₂) - M.S u₁ (h.1 u₁)|
          ≤ (M.ε_x + M.κ * M.L) * |u₂ - u₁| := hS_lip
        _ ≤ (M.ε_x + M.κ * M.L) * ((1 - M.ε_x - M.C_X * M.L)⁻¹ * |v₂ - v₁|) := by
            gcongr; have := M.hε_x; have := M.hκ; have := M.hL; positivity
        _ = ((M.ε_x + M.κ * M.L) / (1 - M.ε_x - M.C_X * M.L)) * |v₂ - v₁| := by ring
        _ ≤ M.L * |v₂ - v₁| := by
            gcongr
            exact (div_le_iff₀ M.hδ_pos).mpr M.hL_pres)

lemma graphTransform_apply_baseMap (h : LipGraphSet a b M.L) (u : ℝ) :
    (M.graphTransform h).1 (M.baseMap h u) = M.S u (h.1 u) := by
  dsimp only [graphTransform, mkLipGraph, BoundedContinuousFunction.mkOfBound,
    BoundedContinuousFunction.coe_mk, ContinuousMap.coe_mk]
  rw [M.baseInv_baseMap]

/-- Contraction rate `q = κ + C_X * L < 1`. -/
def contrRate : NNReal := ⟨M.κ + M.C_X * M.L, by have := M.hκ; have := M.hC_X; have := M.hL; positivity⟩

lemma contrRate_lt_one : M.contrRate < 1 := by
  exact_mod_cast M.hq_lt1

/-- `graphTransform` is a `contrRate`-contraction on `LipGraphSet a b M.L`. -/
theorem graphTransform_contracting : ContractingWith M.contrRate M.graphTransform := by
  refine ⟨M.contrRate_lt_one, LipschitzWith.of_dist_le_mul fun h k => ?_⟩
  change dist (M.graphTransform h).1 (M.graphTransform k).1 ≤ (M.contrRate : ℝ) * dist h.1 k.1
  refine (BoundedContinuousFunction.dist_le (mul_nonneg M.contrRate.2 dist_nonneg)).mpr fun v => ?_
  set u := M.baseInv h v
  have hv : M.baseMap h u = v := M.baseMap_baseInv h v
  rw [← hv, M.graphTransform_apply_baseMap h u]
  rw [Real.dist_eq]
  have hsplit : M.S u (h.1 u) - (M.graphTransform k).1 (M.baseMap h u) =
      (M.S u (h.1 u) - M.S u (k.1 u)) +
      ((M.graphTransform k).1 (M.baseMap k u) - (M.graphTransform k).1 (M.baseMap h u)) := by
    rw [M.graphTransform_apply_baseMap k u]; ring
  rw [hsplit]
  have h1 : |M.S u (h.1 u) - M.S u (k.1 u)| ≤ M.κ * |h.1 u - k.1 u| :=
    M.S_s_lip u (k.1 u) (k.2.2.1 u) (h.1 u) (h.2.2.1 u)
  have h2 : |(M.graphTransform k).1 (M.baseMap k u) - (M.graphTransform k).1 (M.baseMap h u)| ≤
      M.L * |M.baseMap k u - M.baseMap h u| :=
    (M.graphTransform k).2.2.2 (M.baseMap h u) (M.baseMap k u)
  have h3 : |M.baseMap k u - M.baseMap h u| ≤ M.C_X * |k.1 u - h.1 u| :=
    M.X_s_lip u (h.1 u) (h.2.2.1 u) (k.1 u) (k.2.2.1 u)
  have h4 : |h.1 u - k.1 u| ≤ dist h.1 k.1 := by
    simpa [Real.dist_eq] using BoundedContinuousFunction.dist_coe_le_dist u (f := h.1) (g := k.1)
  have h5 : |k.1 u - h.1 u| ≤ dist h.1 k.1 := by rw [abs_sub_comm]; exact h4
  calc |M.S u (h.1 u) - M.S u (k.1 u) +
          ((M.graphTransform k).1 (M.baseMap k u) - (M.graphTransform k).1 (M.baseMap h u))|
      ≤ |M.S u (h.1 u) - M.S u (k.1 u)| +
        |(M.graphTransform k).1 (M.baseMap k u) - (M.graphTransform k).1 (M.baseMap h u)| :=
        abs_add_le _ _
    _ ≤ M.κ * |h.1 u - k.1 u| + M.L * (M.C_X * |k.1 u - h.1 u|) := by
        gcongr
        exact le_trans h2 (mul_le_mul_of_nonneg_left h3 M.hL)
    _ ≤ M.κ * dist h.1 k.1 + M.L * (M.C_X * dist h.1 k.1) := by
        gcongr; exact M.hκ; exact M.hL; exact M.hC_X
    _ = (M.contrRate : ℝ) * dist h.1 k.1 := by
        change M.κ * dist h.1 k.1 + M.L * (M.C_X * dist h.1 k.1) =
          (M.κ + M.C_X * M.L) * dist h.1 k.1
        ring

/-- The constant midpoint graph `(a + b) / 2` lies in `LipGraphSet a b M.L`. -/
noncomputable def midpointGraph : LipGraphSet a b M.L :=
  mkLipGraph M.hL (fun _ => (a + b) / 2)
    (fun _ => rfl)
    (fun _ => ⟨by linarith [M.hab], by linarith [M.hab]⟩)
    (fun _ _ => by simp; exact mul_nonneg M.hL (abs_nonneg _))

/-- Existence and uniqueness of the invariant graph `h_* ∈ LipGraphSet a b M.L`,
obtained as the uniform limit of iterates from `midpointGraph`. -/
noncomputable def fixedGraph : LipGraphSet a b M.L :=
  haveI : CompleteSpace (LipGraphSet a b M.L) := (isClosed_lipGraphSet a b M.L).completeSpace_coe
  haveI : Nonempty (LipGraphSet a b M.L) := ⟨M.midpointGraph⟩
  M.graphTransform_contracting.fixedPoint M.graphTransform

lemma graphTransform_fixedGraph : M.graphTransform M.fixedGraph = M.fixedGraph := by
  haveI : CompleteSpace (LipGraphSet a b M.L) := (isClosed_lipGraphSet a b M.L).completeSpace_coe
  haveI : Nonempty (LipGraphSet a b M.L) := ⟨M.midpointGraph⟩
  exact M.graphTransform_contracting.fixedPoint_isFixedPt

/-- Invariance identity: `h_*(X(u, h_* u)) = S(u, h_* u)` for all `u ∈ ℝ`. -/
theorem fixedGraph_invariant (u : ℝ) :
    M.fixedGraph.1 (M.X u (M.fixedGraph.1 u)) = M.S u (M.fixedGraph.1 u) := by
  have h := M.graphTransform_apply_baseMap M.fixedGraph u
  rw [M.graphTransform_fixedGraph] at h
  exact h

/-- Iterates from any starting graph converge uniformly to `fixedGraph`. -/
theorem tendsto_iterate_fixedGraph (h₀ : LipGraphSet a b M.L) :
    Tendsto (fun n : ℕ => M.graphTransform^[n] h₀) atTop (nhds M.fixedGraph) := by
  haveI : CompleteSpace (LipGraphSet a b M.L) := (isClosed_lipGraphSet a b M.L).completeSpace_coe
  haveI : Nonempty (LipGraphSet a b M.L) := ⟨M.midpointGraph⟩
  exact M.graphTransform_contracting.tendsto_iterate_fixedPoint h₀

/-- Strip attraction estimate: for every `(u, s) ∈ ℝ × Icc a b`,
`|S(u, s) - h_*(X(u, s))| ≤ q * |s - h_* u|`. -/
theorem strip_attraction (u : ℝ) {s : ℝ} (hs : s ∈ Icc a b) :
    |M.S u s - M.fixedGraph.1 (M.X u s)| ≤ (M.contrRate : ℝ) * |s - M.fixedGraph.1 u| := by
  have hsplit : M.S u s - M.fixedGraph.1 (M.X u s) =
      (M.S u s - M.S u (M.fixedGraph.1 u)) +
      (M.fixedGraph.1 (M.X u (M.fixedGraph.1 u)) - M.fixedGraph.1 (M.X u s)) := by
    rw [M.fixedGraph_invariant u]; ring
  rw [hsplit]
  have h1 := M.S_s_lip u (M.fixedGraph.1 u) (M.fixedGraph.2.2.1 u) s hs
  have h2 := M.fixedGraph.2.2.2 (M.X u s) (M.X u (M.fixedGraph.1 u))
  have h3 := M.X_s_lip u s hs (M.fixedGraph.1 u) (M.fixedGraph.2.2.1 u)
  rw [abs_sub_comm (M.fixedGraph.1 u) s] at h3
  have h23 : |M.fixedGraph.1 (M.X u (M.fixedGraph.1 u)) - M.fixedGraph.1 (M.X u s)| ≤
      M.L * (M.C_X * |s - M.fixedGraph.1 u|) :=
    le_trans h2 (mul_le_mul_of_nonneg_left h3 M.hL)
  have htri := abs_add_le (M.S u s - M.S u (M.fixedGraph.1 u))
    (M.fixedGraph.1 (M.X u (M.fixedGraph.1 u)) - M.fixedGraph.1 (M.X u s))
  change _ ≤ (M.κ + M.C_X * M.L) * |s - M.fixedGraph.1 u|
  linarith

/-- Local maximality on the strip: any bi-infinite orbit `(u_k, s_k)_{k ∈ ℤ}` of `(X, S)`
staying in `ℝ × Icc a b` lies identically on `fixedGraph`. -/
theorem complete_orbit_on_fixedGraph (u s : ℤ → ℝ)
    (hs_mem : ∀ k : ℤ, s k ∈ Icc a b)
    (horbit : ∀ k : ℤ, u (k + 1) = M.X (u k) (s k) ∧ s (k + 1) = M.S (u k) (s k)) :
    ∀ k : ℤ, s k = M.fixedGraph.1 (u k) := by
  intro k
  have hpow : ∀ n : ℕ, |s k - M.fixedGraph.1 (u k)| ≤ (M.contrRate : ℝ) ^ n * (b - a) := by
    intro n
    induction n generalizing k with
    | zero =>
      simp only [pow_zero, one_mul]
      have ⟨ha1, hb1⟩ := hs_mem k
      have ⟨ha2, hb2⟩ := M.fixedGraph.2.2.1 (u k)
      rw [abs_le]; constructor <;> linarith
    | succ n ih =>
      have ⟨hu, hs⟩ := horbit (k - 1)
      have hk1 : k - 1 + 1 = k := by ring
      rw [hk1] at hu hs
      rw [hu, hs]
      calc |M.S (u (k - 1)) (s (k - 1)) - M.fixedGraph.1 (M.X (u (k - 1)) (s (k - 1)))|
          ≤ (M.contrRate : ℝ) * |s (k - 1) - M.fixedGraph.1 (u (k - 1))| :=
            M.strip_attraction (u (k - 1)) (hs_mem (k - 1))
        _ ≤ (M.contrRate : ℝ) * ((M.contrRate : ℝ) ^ n * (b - a)) :=
            mul_le_mul_of_nonneg_left (ih (k - 1)) M.contrRate.2
        _ = (M.contrRate : ℝ) ^ (n + 1) * (b - a) := by rw [pow_succ']; ring
  have htend : Tendsto (fun n : ℕ => (M.contrRate : ℝ) ^ n * (b - a)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one M.contrRate.2 M.hq_lt1).mul_const (b - a)
  have hle0 : |s k - M.fixedGraph.1 (u k)| ≤ 0 :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨0, fun n _ => hpow n⟩)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Parameter comparison (Section 4b): comparing two `StripMap`s `M₁, M₂` on the same strip
`Icc a b` with the same `L` bounds `dist fixedGraph₁ fixedGraph₂` by `(1 - q₁)⁻¹` times
the perturbation of `(S, X)` evaluated along `fixedGraph₂`. -/
theorem dist_fixedGraph_le (M₁ M₂ : StripMap a b) (hL_eq : M₁.L = M₂.L)
    {ΔS ΔX : ℝ} (hΔS : 0 ≤ ΔS) (hΔX : 0 ≤ ΔX)
    (hS_diff : ∀ u, |M₁.S u (M₂.fixedGraph.1 u) - M₂.S u (M₂.fixedGraph.1 u)| ≤ ΔS)
    (hX_diff : ∀ u, |M₁.X u (M₂.fixedGraph.1 u) - M₂.X u (M₂.fixedGraph.1 u)| ≤ ΔX) :
    dist M₁.fixedGraph.1 M₂.fixedGraph.1 ≤
      (1 - (M₁.contrRate : ℝ))⁻¹ * (ΔS + M₁.L * ΔX) := by
  let h₂ : LipGraphSet a b M₁.L := ⟨M₂.fixedGraph.1, by rw [hL_eq]; exact M₂.fixedGraph.2⟩
  have h1q : 0 < 1 - (M₁.contrRate : ℝ) := sub_pos.mpr M₁.hq_lt1
  have hstep : dist (M₁.graphTransform h₂).1 h₂.1 ≤ ΔS + M₁.L * ΔX := by
    rw [BoundedContinuousFunction.dist_le (by have := M₁.hL; positivity)]
    intro v
    set u := M₁.baseInv h₂ v
    have hv : M₁.baseMap h₂ u = v := M₁.baseMap_baseInv h₂ v
    rw [← hv, M₁.graphTransform_apply_baseMap h₂ u, Real.dist_eq]
    have hsplit : M₁.S u (h₂.1 u) - h₂.1 (M₁.baseMap h₂ u) =
        (M₁.S u (h₂.1 u) - M₂.S u (h₂.1 u)) +
        (h₂.1 (M₂.X u (h₂.1 u)) - h₂.1 (M₁.X u (h₂.1 u))) := by
      change M₁.S u (M₂.fixedGraph.1 u) - M₂.fixedGraph.1 (M₁.X u (M₂.fixedGraph.1 u)) =
        (M₁.S u (M₂.fixedGraph.1 u) - M₂.S u (M₂.fixedGraph.1 u)) +
        (M₂.fixedGraph.1 (M₂.X u (M₂.fixedGraph.1 u)) - M₂.fixedGraph.1 (M₁.X u (M₂.fixedGraph.1 u)))
      rw [M₂.fixedGraph_invariant u]; ring
    rw [hsplit]
    have hlip := h₂.2.2.2 (M₁.X u (h₂.1 u)) (M₂.X u (h₂.1 u))
    calc |M₁.S u (h₂.1 u) - M₂.S u (h₂.1 u) +
            (h₂.1 (M₂.X u (h₂.1 u)) - h₂.1 (M₁.X u (h₂.1 u)))|
        ≤ |M₁.S u (h₂.1 u) - M₂.S u (h₂.1 u)| +
          |h₂.1 (M₂.X u (h₂.1 u)) - h₂.1 (M₁.X u (h₂.1 u))| := abs_add_le _ _
      _ ≤ ΔS + M₁.L * |M₂.X u (h₂.1 u) - M₁.X u (h₂.1 u)| := add_le_add (hS_diff u) hlip
      _ ≤ ΔS + M₁.L * ΔX := by
          gcongr
          · exact M₁.hL
          · rw [abs_sub_comm]; exact hX_diff u
  have htri : dist M₁.fixedGraph.1 h₂.1 ≤
      (M₁.contrRate : ℝ) * dist M₁.fixedGraph.1 h₂.1 + (ΔS + M₁.L * ΔX) := by
    calc dist M₁.fixedGraph.1 h₂.1
        = dist (M₁.graphTransform M₁.fixedGraph).1 h₂.1 := by rw [M₁.graphTransform_fixedGraph]
      _ ≤ dist (M₁.graphTransform M₁.fixedGraph).1 (M₁.graphTransform h₂).1 +
          dist (M₁.graphTransform h₂).1 h₂.1 := dist_triangle _ _ _
      _ ≤ (M₁.contrRate : ℝ) * dist M₁.fixedGraph.1 h₂.1 + (ΔS + M₁.L * ΔX) := by
          gcongr
          exact M₁.graphTransform_contracting.dist_le_mul M₁.fixedGraph h₂
  rw [← div_eq_inv_mul, le_div_iff₀' h1q]
  linarith

end StripMap

end AttractingTori.Proofs.GraphTransform

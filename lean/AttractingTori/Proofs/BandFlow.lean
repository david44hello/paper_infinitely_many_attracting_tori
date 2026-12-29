-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Proofs.ReturnODE
public import AttractingTori.Proofs.GraphTransformUpgrade
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.BandFlow

open scoped ContDiff Topology
open Set Metric Filter
open AttractingTori.Proofs.ODEFlows
open AttractingTori.Proofs.ReturnODE
open AttractingTori.Proofs.GraphTransformUpgrade

/-!
# Unified Single-Band Assembly (`AveragingBridge` + `ReturnODE` + `ParameterTuning`)

Provides a single reusable pipeline `abstract_band_assembly` that turns any averaged band package
(System 1 `13/14`, System 1 `1/14` after time-and-angle reversal, or System 2 `13/14`) into:
1. A parameter interval `[c₀ - δ₁, c₀ + δ₁]` and threshold `N_band`,
2. Rotation numbers `α N c` and bi-Lipschitz approximations `β N c` meeting all hypotheses of
   `CircleKAM2.exists_good_param_ae` / `exists_good_param_pair` (`hα_cont`, `hβ_lip`, `hαβ`, `hα_lip`),
3. For every `N ≥ N_band` and `c ∈ [c₀ - δ₁, c₀ + δ₁]` with `IsDioph1D (N^2) (α N c)`,
   the complete `C^∞` invariant graph `h`, `C^∞` Diophantine circle conjugacy `H`, `2π`-return
   contraction `q < 1`, and jointly `C^∞` `|θ| ≤ 3π` ODE flow `(x_sol, s_sol)` ready for
   `CollarSuspension.SuspensionData`.
-/

/-! ### 1. Linear Bridges Between `Prod` and `EuclideanSpace` -/

/-- Continuous linear embedding `(s, c) ↦ ![s, c] : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def prod2ToEuc : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 ![p.1, p.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp }
    2 fun p => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 2, ‖(WithLp.toLp 2 ![p.1, p.2] : EuclideanSpace ℝ (Fin 2)).ofLp i‖ ^ 2 =
          |p.1| ^ 2 + |p.2| ^ 2 := by
        simp [Fin.sum_univ_two, Real.norm_eq_abs]
      rw [hsum]
      have h1 : |p.1| ≤ ‖p‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
      have h2 : |p.2| ≤ ‖p‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
      have hsq : |p.1| ^ 2 + |p.2| ^ 2 ≤ (2 * ‖p‖) ^ 2 := by
        have hp1 : |p.1| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hp2 : |p.2| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        nlinarith [sq_nonneg ‖p‖]
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])

lemma norm_prod2ToEuc_le : ‖prod2ToEuc‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Continuous linear embedding `(x, s, c) ↦ ![x, s, c] : EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def prod3ToEuc : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp }
    2 fun p => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 3,
          ‖(WithLp.toLp 2 ![p.1, p.2.1, p.2.2] : EuclideanSpace ℝ (Fin 3)).ofLp i‖ ^ 2 =
          |p.1| ^ 2 + |p.2.1| ^ 2 + |p.2.2| ^ 2 := by
        simp [Fin.sum_univ_three, Real.norm_eq_abs]
      rw [hsum]
      have h1 : |p.1| ≤ ‖p‖ := by
        rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
      have h2 : |p.2.1| ≤ ‖p‖ := by
        have : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        have : |p.2.1| ≤ ‖p.2‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
        linarith
      have h3 : |p.2.2| ≤ ‖p‖ := by
        have : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        have : |p.2.2| ≤ ‖p.2‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
        linarith
      have hsq : |p.1| ^ 2 + |p.2.1| ^ 2 + |p.2.2| ^ 2 ≤ (2 * ‖p‖) ^ 2 := by
        have hp1 : |p.1| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hp2 : |p.2.1| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        have hp3 : |p.2.2| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        nlinarith [sq_nonneg ‖p‖]
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])

lemma norm_prod3ToEuc_le : ‖prod3ToEuc‖ ≤ 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Continuous linear embedding `(θ, x, s, c) ↦ ![θ, x, s, c] : EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def prod4ToEuc : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.mkContinuous
    { toFun := fun p => WithLp.toLp 2 ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp }
    2 fun p => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 4,
          ‖(WithLp.toLp 2 ![p.1, p.2.1, p.2.2.1, p.2.2.2] : EuclideanSpace ℝ (Fin 4)).ofLp i‖ ^ 2 =
          |p.1| ^ 2 + |p.2.1| ^ 2 + |p.2.2.1| ^ 2 + |p.2.2.2| ^ 2 := by
        simp [Fin.sum_univ_four, Real.norm_eq_abs]
      rw [hsum]
      have h1 : |p.1| ≤ ‖p‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
      have hp2 : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      have h2 : |p.2.1| ≤ ‖p‖ :=
        le_trans (by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _) hp2
      have hp22 : ‖p.2.2‖ ≤ ‖p‖ := le_trans (by rw [Prod.norm_def]; exact le_max_right _ _) hp2
      have h3 : |p.2.2.1| ≤ ‖p‖ :=
        le_trans (by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _) hp22
      have h4 : |p.2.2.2| ≤ ‖p‖ :=
        le_trans (by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _) hp22
      have hsq : |p.1| ^ 2 + |p.2.1| ^ 2 + |p.2.2.1| ^ 2 + |p.2.2.2| ^ 2 ≤ (2 * ‖p‖) ^ 2 := by
        have q1 : |p.1| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        have q2 : |p.2.1| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        have q3 : |p.2.2.1| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
        have q4 : |p.2.2.2| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
        nlinarith [sq_nonneg ‖p‖]
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])

/-- General `iteratedFDeriv` norm bound for precomposition with any continuous linear map `L`. -/
lemma norm_iteratedFDeriv_comp_clm_mul {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E₁ →L[ℝ] E₂) {g : E₂ → F} {W : Set E₂} (hW : IsOpen W)
    (hg : ContDiffOn ℝ ∞ g W) {x : E₁} (hx : L x ∈ W) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (g ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ k g (L x)‖ * ‖L‖ ^ k := by
  have heq : ∀ j : ℕ, ∀ y : E₁, L y ∈ W →
      iteratedFDeriv ℝ j (g ∘ L) y = (iteratedFDeriv ℝ j g (L y)).compContinuousLinearMap (fun _ => L) := by
    intro j
    induction j with
    | zero => intro y _; ext v; simp [iteratedFDeriv_zero_apply]
    | succ j ihj =>
      intro y hy
      have hev : iteratedFDeriv ℝ j (g ∘ L) =ᶠ[𝓝 y]
          fun z => (iteratedFDeriv ℝ j g (L z)).compContinuousLinearMap (fun _ => L) := by
        filter_upwards [L.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hy)] with z hz
        exact ihj z hz
      have hfd_g : DifferentiableAt ℝ (iteratedFDeriv ℝ j g) (L y) :=
        ((contDiffOn_iteratedFDeriv_of_isOpen hW hg j).contDiffAt (hW.mem_nhds hy)).differentiableAt (by simp)
      let M_comp : (E₂ [×j]→L[ℝ] F) →L[ℝ] (E₁ [×j]→L[ℝ] F) :=
        LinearMap.mkContinuous
          { toFun := fun T => T.compContinuousLinearMap (fun _ => L)
            map_add' := fun T₁ T₂ => by ext v; simp
            map_smul' := fun r T => by ext v; simp }
          (‖L‖ ^ j) fun T => by
            refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
      have hfd_comp : HasFDerivAt (fun z => M_comp (iteratedFDeriv ℝ j g (L z)))
          (M_comp.comp ((fderiv ℝ (iteratedFDeriv ℝ j g) (L y)).comp L)) y :=
        M_comp.hasFDerivAt.comp y (hfd_g.hasFDerivAt.comp y L.hasFDerivAt)
      ext v
      rw [iteratedFDeriv_succ_apply_left, hev.fderiv_eq]
      have hfd_eq : fderiv ℝ (fun z => (iteratedFDeriv ℝ j g (L z)).compContinuousLinearMap (fun _ => L)) y =
          M_comp.comp ((fderiv ℝ (iteratedFDeriv ℝ j g) (L y)).comp L) := hfd_comp.fderiv
      rw [hfd_eq]
      simp only [M_comp, ContinuousLinearMap.comp_apply, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        iteratedFDeriv_succ_apply_left]
      rfl
  rw [heq k x hx]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Bound on `iteratedDeriv k` along a coordinate slice from `iteratedFDeriv ℝ k` on `ℝ × ℝ`. -/
lemma abs_iteratedDeriv_slice1_le {f : ℝ → ℝ → ℝ} {U_s U_c : Set ℝ}
    (hUs : IsOpen U_s) (hUc : IsOpen U_c)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U_s ×ˢ U_c))
    {s c : ℝ} (hs : s ∈ U_s) (hc : c ∈ U_c) (k : ℕ) :
    |iteratedDeriv k (fun t => f t c) s| ≤ ‖iteratedFDeriv ℝ k (Function.uncurry f) (s, c)‖ := by
  have h1 := abs_iterPDeriv_le_norm_iteratedFDeriv (hUs.prod hUc) hf k 0 (r := (s, c)) ⟨hs, hc⟩
  have heq : iterPDeriv k 0 (Function.uncurry f) (s, c) = iteratedDeriv k (fun t => f t c) s := by
    clear h1
    induction k generalizing s with
    | zero => simp [iterPDeriv_zero_zero, iteratedDeriv_zero]
    | succ k ih =>
      rw [iterPDeriv_succ_left, iteratedDeriv_succ]
      have hev : (fun t => iterPDeriv k 0 (Function.uncurry f) (t, c)) =ᶠ[𝓝 s]
          (fun t => iteratedDeriv k (fun τ => f τ c) t) := by
        filter_upwards [hUs.mem_nhds hs] with t ht
        exact ih ht
      exact hev.deriv_eq
  rw [← heq]
  exact h1

/-- Bound on `iteratedDeriv k` along the second coordinate slice from `iteratedFDeriv ℝ k` on `ℝ × ℝ`. -/
lemma abs_iteratedDeriv_slice2_le {f : ℝ → ℝ → ℝ} {U_s U_c : Set ℝ}
    (hUs : IsOpen U_s) (hUc : IsOpen U_c)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U_s ×ˢ U_c))
    {s c : ℝ} (hs : s ∈ U_s) (hc : c ∈ U_c) (k : ℕ) :
    |iteratedDeriv k (fun t => f s t) c| ≤ ‖iteratedFDeriv ℝ k (Function.uncurry f) (s, c)‖ := by
  have h1 := abs_iterPDeriv_le_norm_iteratedFDeriv (hUs.prod hUc) hf 0 k (r := (s, c)) ⟨hs, hc⟩
  have heq : iterPDeriv 0 k (Function.uncurry f) (s, c) = iteratedDeriv k (fun t => f s t) c := by
    clear h1
    induction k generalizing c with
    | zero => simp [iterPDeriv_zero_zero, iteratedDeriv_zero]
    | succ k ih =>
      rw [iterPDeriv_zero_succ, iteratedDeriv_succ]
      have hev : (fun t => iterPDeriv 0 k (Function.uncurry f) (s, t)) =ᶠ[𝓝 c]
          (fun t => iteratedDeriv k (fun τ => f s τ) t) := by
        filter_upwards [hUc.mem_nhds hc] with t ht
        exact ih ht
      exact hev.deriv_eq
  rw [← heq]
  rw [Nat.zero_add] at h1
  exact h1

/-! ### 2. Smooth `|θ| ≤ 3π` Flow Builder for `CollarSuspension.SuspensionData` -/

/-- Builds a jointly `C^∞` flow `(x_sol, s_sol)` on `Ioo (-3π) (3π) ×ˢ Set.univ ×ˢ Ioo s_lo s_hi`
for a `2π`-periodic-in-`x` ODE `(x', s') = (V_x θ x s, V_s θ x s)` defined on `ℝ × ℝ × Ioo s_outer_lo s_outer_hi`,
together with exact `|θ| ≤ 3π` derivative bounds for `hφ_graph_mono`. -/
theorem exists_band_flow_3pi
    {s_outer_lo s_lo s_hi s_outer_hi : ℝ}
    (hlo : s_outer_lo < s_lo) (hmid : s_lo < s_hi) (hhi : s_hi < s_outer_hi)
    {V_x V_s : ℝ → ℝ → ℝ → ℝ}
    (hVx_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => V_x p.1 p.2.1 p.2.2)
      {p | p.2.2 ∈ Ioo s_outer_lo s_outer_hi})
    (hVs_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => V_s p.1 p.2.1 p.2.2)
      {p | p.2.2 ∈ Ioo s_outer_lo s_outer_hi})
    (hV_per : ∀ θ x s, s ∈ Ioo s_outer_lo s_outer_hi →
      V_x θ (x + 2 * Real.pi) s = V_x θ x s ∧ V_s θ (x + 2 * Real.pi) s = V_s θ x s)
    {M_x M_s : ℝ} (hMx : 0 < M_x) (hMs : 0 < M_s)
    (hV_bd : ∀ θ ∈ Icc (-4 * Real.pi) (4 * Real.pi), ∀ x : ℝ, ∀ s ∈ Ioo s_outer_lo s_outer_hi,
      |V_x θ x s| ≤ M_x ∧ |V_s θ x s| ≤ M_s)
    (hgap_lo : 3 * Real.pi * M_s < (s_lo - s_outer_lo) / 2)
    (hgap_hi : 3 * Real.pi * M_s < (s_outer_hi - s_hi) / 2) :
    ∃ τ_ext > (0 : ℝ), ∃ x_sol s_sol : ℝ → ℝ → ℝ → ℝ,
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => x_sol p.1 p.2.1 p.2.2)
        {p | p.1 ∈ Ioo (-3 * Real.pi - τ_ext) (3 * Real.pi + τ_ext) ∧ p.2.2 ∈ Ioo s_lo s_hi} ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => s_sol p.1 p.2.1 p.2.2)
        {p | p.1 ∈ Ioo (-3 * Real.pi - τ_ext) (3 * Real.pi + τ_ext) ∧ p.2.2 ∈ Ioo s_lo s_hi} ∧
      (∀ x₀ s₀, s₀ ∈ Ioo s_lo s_hi → x_sol 0 x₀ s₀ = x₀ ∧ s_sol 0 x₀ s₀ = s₀) ∧
      (∀ θ x₀ s₀, |θ| ≤ 3 * Real.pi → s₀ ∈ Ioo s_lo s_hi →
        s_sol θ x₀ s₀ ∈ Ioo s_outer_lo s_outer_hi ∧
        |s_sol θ x₀ s₀ - s₀| ≤ |θ| * M_s ∧
        HasDerivAt (fun τ => x_sol τ x₀ s₀) (V_x θ (x_sol θ x₀ s₀) (s_sol θ x₀ s₀)) θ ∧
        HasDerivAt (fun τ => s_sol τ x₀ s₀) (V_s θ (x_sol θ x₀ s₀) (s_sol θ x₀ s₀)) θ) ∧
      (∀ θ x₀ s₀, |θ| ≤ 3 * Real.pi → s₀ ∈ Ioo s_lo s_hi →
        x_sol θ (x₀ + 2 * Real.pi) s₀ = x_sol θ x₀ s₀ + 2 * Real.pi ∧
        s_sol θ (x₀ + 2 * Real.pi) s₀ = s_sol θ x₀ s₀) := by
  let W : Set (ℝ × ℝ × ℝ) := Ioo (-4 * Real.pi) (4 * Real.pi) ×ˢ (Set.univ ×ˢ Ioo s_outer_lo s_outer_hi)
  have hW_open : IsOpen W := isOpen_Ioo.prod (isOpen_univ.prod isOpen_Ioo)
  let VF : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (1, V_x p.1 p.2.1 p.2.2, V_s p.1 p.2.1 p.2.2)
  let VB : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (-1, -V_x p.1 p.2.1 p.2.2, -V_s p.1 p.2.1 p.2.2)
  have hsubW : W ⊆ {p : ℝ × ℝ × ℝ | p.2.2 ∈ Ioo s_outer_lo s_outer_hi} := fun _ hp => hp.2.2
  have hVF_cd : ContDiffOn ℝ ∞ VF W :=
    contDiffOn_const.prodMk ((hVx_cd.mono hsubW).prodMk (hVs_cd.mono hsubW))
  have hVB_cd : ContDiffOn ℝ ∞ VB W :=
    contDiffOn_const.prodMk ((hVx_cd.mono hsubW).neg.prodMk (hVs_cd.mono hsubW).neg)
  let T : ℝ := 3 * Real.pi
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  let s_box_lo : ℝ := (s_lo + s_outer_lo) / 2
  let s_box_hi : ℝ := (s_hi + s_outer_hi) / 2
  let U_init : Set (ℝ × ℝ × ℝ) := Ioo (-Real.pi / 4) (Real.pi / 4) ×ˢ (Ioo (-Real.pi) (3 * Real.pi) ×ˢ Ioo s_lo s_hi)
  have hU_open : IsOpen U_init := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  let X_pad : ℝ := T * M_x + 1
  let K_box : Set (ℝ × ℝ × ℝ) :=
    Icc (-3.5 * Real.pi) (3.5 * Real.pi) ×ˢ (Icc (-Real.pi - X_pad) (3 * Real.pi + X_pad) ×ˢ Icc s_box_lo s_box_hi)
  have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hK_sub : K_box ⊆ W := fun p hp =>
    ⟨⟨by linarith [hp.1.1, Real.pi_pos], by linarith [hp.1.2, Real.pi_pos]⟩, trivial,
     ⟨by have := hp.2.2.1; dsimp only [s_box_lo] at this; linarith,
      by have := hp.2.2.2; dsimp only [s_box_hi] at this; linarith⟩⟩
  have hU_sub : U_init ⊆ K_box := fun p hp =>
    ⟨⟨by linarith [hp.1.1, Real.pi_pos], by linarith [hp.1.2, Real.pi_pos]⟩,
     ⟨⟨by dsimp only [X_pad]; linarith [hp.2.1.1, mul_pos hT_pos hMx],
       by dsimp only [X_pad]; linarith [hp.2.1.2, mul_pos hT_pos hMx]⟩,
      ⟨by dsimp only [s_box_lo]; linarith [hp.2.2.1], by dsimp only [s_box_hi]; linarith [hp.2.2.2]⟩⟩⟩
  have hstay_gen : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∀ q ∈ U_init, ∀ t₁ ∈ Icc 0 T, ∀ γ : ℝ → ℝ × ℝ × ℝ,
        γ 0 = q →
        (∀ t ∈ Icc 0 t₁, γ t ∈ W ∧
          HasDerivAt γ (σ, σ * V_x (γ t).1 (γ t).2.1 (γ t).2.2, σ * V_s (γ t).1 (γ t).2.1 (γ t).2.2) t) →
        γ t₁ ∈ K_box := by
    intro σ hσ q hq t₁ ht₁ γ hγ0 hγ
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hθ_eq : ∀ t ∈ Icc 0 t₁, (γ t).1 = q.1 + σ * t := by
      intro t ht
      have h0 := eq_zero_of_hasDerivAt_zero (f := fun τ => (γ τ).1 - (q.1 + σ * τ)) ht₁.1
        (fun τ hτ => by
          have hd1 := hasDerivAt_fst (hγ τ hτ).2
          have hd2 : HasDerivAt (fun a => q.1 + σ * a) σ τ := by
            simpa using ((hasDerivAt_id τ).const_mul σ).const_add q.1
          exact (hd1.sub hd2).congr_deriv (by ring)) t ht
      simp only [hγ0, mul_zero, add_zero, sub_self] at h0
      linarith
    have hx_bd : |(γ t₁).2.1 - q.2.1| ≤ M_x * t₁ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun τ => (γ τ).2.1) (s := Icc 0 t₁)
        (C := M_x)
        (fun τ hτ => (hasDerivAt_fst (hasDerivAt_snd (hγ τ hτ).2)).differentiableAt)
        (fun τ hτ => by
          rw [Real.norm_eq_abs, (hasDerivAt_fst (hasDerivAt_snd (hγ τ hτ).2)).deriv, abs_mul, hσ_abs, one_mul]
          have hmem := (hγ τ hτ).1
          exact (hV_bd (γ τ).1 ⟨hmem.1.1.le, hmem.1.2.le⟩ (γ τ).2.1 (γ τ).2.2 hmem.2.2).1)
        (convex_Icc 0 t₁) (left_mem_Icc.mpr ht₁.1) (right_mem_Icc.mpr ht₁.1)
      simpa [Real.norm_eq_abs, hγ0, sub_zero, abs_of_nonneg ht₁.1] using hmvt
    have hs_bd : |(γ t₁).2.2 - q.2.2| ≤ M_s * t₁ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun τ => (γ τ).2.2) (s := Icc 0 t₁)
        (C := M_s)
        (fun τ hτ => (hasDerivAt_snd (hasDerivAt_snd (hγ τ hτ).2)).differentiableAt)
        (fun τ hτ => by
          rw [Real.norm_eq_abs, (hasDerivAt_snd (hasDerivAt_snd (hγ τ hτ).2)).deriv, abs_mul, hσ_abs, one_mul]
          have hmem := (hγ τ hτ).1
          exact (hV_bd (γ τ).1 ⟨hmem.1.1.le, hmem.1.2.le⟩ (γ τ).2.1 (γ τ).2.2 hmem.2.2).2)
        (convex_Icc 0 t₁) (left_mem_Icc.mpr ht₁.1) (right_mem_Icc.mpr ht₁.1)
      simpa [Real.norm_eq_abs, hγ0, sub_zero, abs_of_nonneg ht₁.1] using hmvt
    have hθ1 : (γ t₁).1 ∈ Icc (-3.5 * Real.pi) (3.5 * Real.pi) := by
      rw [hθ_eq t₁ (right_mem_Icc.mpr ht₁.1)]
      rcases hσ with rfl | rfl <;>
        exact ⟨by dsimp only [T] at ht₁; linarith [hq.1.1, ht₁.1, ht₁.2, Real.pi_pos],
               by dsimp only [T] at ht₁; linarith [hq.1.2, ht₁.1, ht₁.2, Real.pi_pos]⟩
    have hx1 : (γ t₁).2.1 ∈ Icc (-Real.pi - X_pad) (3 * Real.pi + X_pad) := by
      have h1 : M_x * t₁ ≤ T * M_x := by nlinarith [ht₁.2, hMx]
      have h2 := abs_le.mp hx_bd
      exact ⟨by dsimp only [X_pad]; linarith [hq.2.1.1, h2.1, h1],
             by dsimp only [X_pad]; linarith [hq.2.1.2, h2.2, h1]⟩
    have hs1 : (γ t₁).2.2 ∈ Icc s_box_lo s_box_hi := by
      have h1 : M_s * t₁ ≤ 3 * Real.pi * M_s := by dsimp only [T] at ht₁; nlinarith [ht₁.2, hMs]
      have h2 := abs_le.mp hs_bd
      exact ⟨by dsimp only [s_box_lo]; linarith [hq.2.2.1, h2.1, h1, hgap_lo],
             by dsimp only [s_box_hi]; linarith [hq.2.2.2, h2.2, h1, hgap_hi]⟩
    exact ⟨hθ1, hx1, hs1⟩
  obtain ⟨τF, hτF, ΦF, hΦF0, hΦF_ode, hΦF_cd⟩ :=
    exists_forward_flow_smooth hW_open hVF_cd hK_comp hK_sub hU_open hU_sub hT_pos
      (fun q hq t₁ ht₁ γ hγ0 hγ => hstay_gen 1 (Or.inl rfl) q hq t₁ ht₁ γ hγ0 (by simpa [VF] using hγ))
  obtain ⟨τB, hτB, ΦB, hΦB0, hΦB_ode, hΦB_cd⟩ :=
    exists_forward_flow_smooth hW_open hVB_cd hK_comp hK_sub hU_open hU_sub hT_pos
      (fun q hq t₁ ht₁ γ hγ0 hγ => hstay_gen (-1) (Or.inr rfl) q hq t₁ ht₁ γ hγ0 (by
        intro t ht
        have ⟨h1, h2⟩ := hγ t ht
        exact ⟨h1, by simpa [VB] using h2⟩))
  -- Verify `ΦB (-t) q = ΦF t q` for `|t| < min τF τB` and `q ∈ U_init`, by ODE uniqueness!
  let τ₀ : ℝ := min τF τB
  have hτ₀_pos : 0 < τ₀ := lt_min hτF hτB
  have hagree : ∀ q ∈ U_init, ∀ t ∈ Icc (-τ₀) τ₀, ΦB (-t) q = ΦF t q := by
    intro q hq t ht
    have hV1 : ContDiffOn ℝ 1 VF W := hVF_cd.of_le (by simp)
    have huniq := ode_unique_Icc hW_open hV1 hτ₀_pos.le
      (γ₁ := fun σ => ΦB (-σ) q) (γ₂ := fun σ => ΦF σ q)
      (fun σ hσ => (hΦB_ode q hq (-σ) ⟨by linarith [hσ.2, min_le_right τF τB],
        by linarith [hσ.1, min_le_right τF τB, hT_pos]⟩).1)
      (fun σ hσ => (hΦF_ode q hq σ ⟨by linarith [hσ.1, min_le_left τF τB],
        by linarith [hσ.2, min_le_left τF τB, hT_pos]⟩).1)
      (fun σ hσ => by
        have hd := (hΦB_ode q hq (-σ) ⟨by linarith [hσ.2, min_le_right τF τB],
          by linarith [hσ.1, min_le_right τF τB, hT_pos]⟩).2.scomp σ (hasDerivAt_neg σ)
        refine hd.congr_deriv ?_
        dsimp only [VF, VB]; ext <;> simp)
      (fun σ hσ => (hΦF_ode q hq σ ⟨by linarith [hσ.1, min_le_left τF τB],
        by linarith [hσ.2, min_le_left τF τB, hT_pos]⟩).2)
      (by simp [hΦB0 q hq, hΦF0 q hq])
    exact huniq t ht
  -- Glued local flow on `Ioo (-3π - τ₀) (3π + τ₀) ×ˢ Ioo (-π) (3π) ×ˢ Ioo s_lo s_hi`:
  let Φ_loc : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ := fun θ x s =>
    if 0 ≤ θ then ΦF θ (0, x, s) else ΦB (-θ) (0, x, s)
  have hq0_mem : ∀ x s, x ∈ Ioo (-Real.pi) (3 * Real.pi) → s ∈ Ioo s_lo s_hi →
      ((0 : ℝ), x, s) ∈ U_init := fun x s hx hs =>
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hx, hs⟩
  have hΦ_loc_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => Φ_loc p.1 p.2.1 p.2.2)
      (Ioo (-T - τ₀) (T + τ₀) ×ˢ (Ioo (-Real.pi) (3 * Real.pi) ×ˢ Ioo s_lo s_hi)) := by
    intro p hp
    have hp_q : ((0 : ℝ), p.2.1, p.2.2) ∈ U_init := hq0_mem p.2.1 p.2.2 hp.2.1 hp.2.2
    have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.1, ((0 : ℝ), q.2.1, q.2.2))) :=
      contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd |>.prodMk (contDiff_snd.comp contDiff_snd)))
    have hmapB : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (-q.1, ((0 : ℝ), q.2.1, q.2.2))) :=
      contDiff_fst.neg.prodMk (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd |>.prodMk (contDiff_snd.comp contDiff_snd)))
    by_cases hθ : -τ₀ < p.1
    · -- On `(-τ₀, T + τ₀) ×ˢ ...`, `Φ_loc = ΦF`!
      have hopen : IsOpen (Ioo (-τ₀) (T + τ₀) ×ˢ (Ioo (-Real.pi) (3 * Real.pi) ×ˢ Ioo s_lo s_hi)) :=
        isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
      have hmem : p ∈ Ioo (-τ₀) (T + τ₀) ×ˢ (Ioo (-Real.pi) (3 * Real.pi) ×ˢ Ioo s_lo s_hi) :=
        ⟨⟨hθ, hp.1.2⟩, hp.2⟩
      have hcdF : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => ΦF q.1 (0, q.2.1, q.2.2)) p := by
        have hdom_open : IsOpen (Ioo (-τF) (T + τF) ×ˢ U_init) := isOpen_Ioo.prod hU_open
        have hmem_F : (p.1, ((0 : ℝ), p.2.1, p.2.2)) ∈ Ioo (-τF) (T + τF) ×ˢ U_init :=
          ⟨⟨by linarith [min_le_left τF τB], by linarith [hp.1.2, min_le_left τF τB]⟩, hp_q⟩
        exact (hΦF_cd.contDiffAt (hdom_open.mem_nhds hmem_F)).comp p hmap.contDiffAt
      refine (hcdF.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hopen.mem_nhds hmem] with q hq
      dsimp only [Φ_loc]
      split_ifs with hq0
      · rfl
      · exact hagree (0, q.2.1, q.2.2) (hq0_mem q.2.1 q.2.2 hq.2.1 hq.2.2) q.1
          ⟨hq.1.1.le, by linarith⟩
    · -- On `(-T - τ₀, 0) ×ˢ ...`, `Φ_loc = ΦB (-θ)`!
      have hθ_neg : p.1 < 0 := by linarith
      have hopen : IsOpen (Ioo (-T - τ₀) 0 ×ˢ (Ioo (-Real.pi) (3 * Real.pi) ×ˢ Ioo s_lo s_hi)) :=
        isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
      have hmem : p ∈ Ioo (-T - τ₀) 0 ×ˢ (Ioo (-Real.pi) (3 * Real.pi) ×ˢ Ioo s_lo s_hi) :=
        ⟨⟨hp.1.1, hθ_neg⟩, hp.2⟩
      have hcdB : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => ΦB (-q.1) (0, q.2.1, q.2.2)) p := by
        have hdom_open : IsOpen (Ioo (-τB) (T + τB) ×ˢ U_init) := isOpen_Ioo.prod hU_open
        have hmem_B : (-p.1, ((0 : ℝ), p.2.1, p.2.2)) ∈ Ioo (-τB) (T + τB) ×ˢ U_init :=
          ⟨⟨by linarith, by linarith [hp.1.1, min_le_right τF τB]⟩, hp_q⟩
        exact (hΦB_cd.contDiffAt (hdom_open.mem_nhds hmem_B)).comp p hmapB.contDiffAt
      refine (hcdB.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [hopen.mem_nhds hmem] with q hq
      dsimp only [Φ_loc]
      have hq_not : ¬(0 ≤ q.1) := not_le.mpr hq.1.2
      simp only [hq_not, ↓reduceIte]
  -- Properties of `Φ_loc` for `|θ| ≤ T`, `x ∈ Ioo (-π) (3π)`, `s ∈ Ioo s_lo s_hi`:
  have hΦ_loc_ode : ∀ x s, x ∈ Ioo (-Real.pi) (3 * Real.pi) → s ∈ Ioo s_lo s_hi →
      Φ_loc 0 x s = (0, x, s) ∧
      ∀ θ, |θ| ≤ T →
        Φ_loc θ x s ∈ W ∧ (Φ_loc θ x s).1 = θ ∧
        HasDerivAt (fun τ => Φ_loc τ x s) (VF (Φ_loc θ x s)) θ := by
    intro x s hx hs
    have hq := hq0_mem x s hx hs
    refine ⟨by simp [Φ_loc, hΦF0 _ hq], ?_⟩
    have hode_all : ∀ θ, |θ| ≤ T → Φ_loc θ x s ∈ W ∧
        HasDerivAt (fun τ => Φ_loc τ x s) (VF (Φ_loc θ x s)) θ := by
      intro θ hθ
      have hθ_b := abs_le.mp hθ
      by_cases hθ0 : -τ₀ < θ
      · have hF := hΦF_ode (0, x, s) hq θ ⟨by linarith [min_le_left τF τB], by linarith [hθ_b.2, min_le_left τF τB]⟩
        have hev : (fun τ => Φ_loc τ x s) =ᶠ[𝓝 θ] (fun τ => ΦF τ (0, x, s)) := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hθ0, show θ < T + τ₀ by linarith⟩] with τ hτ
          dsimp only [Φ_loc]
          split_ifs with hτ0
          · rfl
          · exact hagree (0, x, s) hq τ ⟨hτ.1.le, by linarith⟩
        have heq_θ : Φ_loc θ x s = ΦF θ (0, x, s) := hev.eq_of_nhds
        rw [heq_θ]
        exact ⟨hF.1, hF.2.congr_of_eventuallyEq hev⟩
      · have hθ_neg : θ < 0 := by linarith
        have hB := hΦB_ode (0, x, s) hq (-θ) ⟨by linarith [min_le_right τF τB], by linarith [hθ_b.1, min_le_right τF τB]⟩
        have hev : (fun τ => Φ_loc τ x s) =ᶠ[𝓝 θ] (fun τ => ΦB (-τ) (0, x, s)) := by
          filter_upwards [isOpen_Iio.mem_nhds hθ_neg] with τ hτ
          dsimp only [Φ_loc]
          have hτ_not : ¬(0 ≤ τ) := not_le.mpr hτ
          simp only [hτ_not, ↓reduceIte]
        have heq_θ : Φ_loc θ x s = ΦB (-θ) (0, x, s) := hev.eq_of_nhds
        rw [heq_θ]
        refine ⟨hB.1, (hB.2.scomp θ (hasDerivAt_neg θ)).congr_of_eventuallyEq hev |>.congr_deriv ?_⟩
        dsimp only [VF, VB]; ext <;> simp
    intro θ hθ
    have ⟨hWθ, hdθ⟩ := hode_all θ hθ
    have hθ_coord : (Φ_loc θ x s).1 = θ := by
      have h0 : (Φ_loc 0 x s).1 = 0 := by simp [Φ_loc, hΦF0 _ hq]
      have h0mem : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun τ => (Φ_loc τ x s).1 - τ)
        (s := Icc (-T) T) (C := 0)
        (fun τ hτ => ((hasDerivAt_fst (hode_all τ (abs_le.mpr hτ)).2).sub (hasDerivAt_id τ)).differentiableAt)
        (fun τ hτ => by
          have hd : HasDerivAt (fun a => (Φ_loc a x s).1 - a) 0 τ :=
            ((hasDerivAt_fst (hode_all τ (abs_le.mpr hτ)).2).sub (hasDerivAt_id τ)).congr_deriv
              (by dsimp only [VF]; ring)
          rw [Real.norm_eq_abs, hd.deriv, abs_zero])
        (convex_Icc (-T) T) h0mem (abs_le.mp hθ)
      rw [Real.norm_eq_abs, zero_mul] at hmvt
      rw [h0, sub_zero, sub_zero] at hmvt
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hmvt)
    exact ⟨hWθ, hθ_coord, hdθ⟩
  -- Local `2π`-equivariance on `|θ| ≤ T + τ₀ / 2`!
  have hΦ_loc_ode_ext : ∀ x s, x ∈ Ioo (-Real.pi) (3 * Real.pi) → s ∈ Ioo s_lo s_hi →
      ∀ θ, |θ| ≤ T + τ₀ / 2 →
        Φ_loc θ x s ∈ W ∧ HasDerivAt (fun τ => Φ_loc τ x s) (VF (Φ_loc θ x s)) θ := by
    intro x s hx hs θ hθ
    have hq := hq0_mem x s hx hs
    have hθ_b := abs_le.mp hθ
    by_cases hθ0 : -τ₀ < θ
    · have hF := hΦF_ode (0, x, s) hq θ ⟨by linarith [min_le_left τF τB], by linarith [hθ_b.2, min_le_left τF τB]⟩
      have hev : (fun τ => Φ_loc τ x s) =ᶠ[𝓝 θ] (fun τ => ΦF τ (0, x, s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hθ0, show θ < T + τ₀ by linarith⟩] with τ hτ
        dsimp only [Φ_loc]
        split_ifs with hτ0
        · rfl
        · exact hagree (0, x, s) hq τ ⟨hτ.1.le, by linarith⟩
      have heq_θ : Φ_loc θ x s = ΦF θ (0, x, s) := hev.eq_of_nhds
      rw [heq_θ]
      exact ⟨hF.1, hF.2.congr_of_eventuallyEq hev⟩
    · have hθ_neg : θ < 0 := by linarith
      have hB := hΦB_ode (0, x, s) hq (-θ) ⟨by linarith [min_le_right τF τB], by linarith [hθ_b.1, min_le_right τF τB]⟩
      have hev : (fun τ => Φ_loc τ x s) =ᶠ[𝓝 θ] (fun τ => ΦB (-τ) (0, x, s)) := by
        filter_upwards [isOpen_Iio.mem_nhds hθ_neg] with τ hτ
        dsimp only [Φ_loc]
        have hτ_not : ¬(0 ≤ τ) := not_le.mpr hτ
        simp only [hτ_not, ↓reduceIte]
      have heq_θ : Φ_loc θ x s = ΦB (-θ) (0, x, s) := hev.eq_of_nhds
      rw [heq_θ]
      refine ⟨hB.1, (hB.2.scomp θ (hasDerivAt_neg θ)).congr_of_eventuallyEq hev |>.congr_deriv ?_⟩
      dsimp only [VF, VB]; ext <;> simp
  have hΦ_loc_equiv : ∀ x s, x ∈ Ioo (-Real.pi) Real.pi → s ∈ Ioo s_lo s_hi →
      ∀ θ, |θ| ≤ T + τ₀ / 2 →
        Φ_loc θ (x + 2 * Real.pi) s =
          ((Φ_loc θ x s).1, (Φ_loc θ x s).2.1 + 2 * Real.pi, (Φ_loc θ x s).2.2) := by
    intro x s hx hs θ hθ
    have hx1 : x ∈ Ioo (-Real.pi) (3 * Real.pi) := ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
    have hx2 : x + 2 * Real.pi ∈ Ioo (-Real.pi) (3 * Real.pi) :=
      ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
    have hV1 : ContDiffOn ℝ 1 VF W := hVF_cd.of_le (by simp)
    have huniq := ode_unique_Icc hW_open hV1 (by linarith : 0 ≤ T + τ₀ / 2)
      (γ₁ := fun τ => Φ_loc τ (x + 2 * Real.pi) s)
      (γ₂ := fun τ => ((Φ_loc τ x s).1, (Φ_loc τ x s).2.1 + 2 * Real.pi, (Φ_loc τ x s).2.2))
      (fun τ hτ => (hΦ_loc_ode_ext (x + 2 * Real.pi) s hx2 hs τ (abs_le.mpr hτ)).1)
      (fun τ hτ => by
        have hmem := (hΦ_loc_ode_ext x s hx1 hs τ (abs_le.mpr hτ)).1
        exact ⟨hmem.1, trivial, hmem.2.2⟩)
      (fun τ hτ => (hΦ_loc_ode_ext (x + 2 * Real.pi) s hx2 hs τ (abs_le.mpr hτ)).2)
      (fun τ hτ => by
        have ⟨hmem, hd⟩ := hΦ_loc_ode_ext x s hx1 hs τ (abs_le.mpr hτ)
        have hd_shift : HasDerivAt
            (fun a => ((Φ_loc a x s).1, (Φ_loc a x s).2.1 + 2 * Real.pi, (Φ_loc a x s).2.2))
            (VF (Φ_loc τ x s)) τ :=
          (hasDerivAt_fst hd).prodMk
            (((hasDerivAt_fst (hasDerivAt_snd hd)).add_const (2 * Real.pi)).prodMk
              (hasDerivAt_snd (hasDerivAt_snd hd)))
        refine hd_shift.congr_deriv ?_
        have hper := hV_per (Φ_loc τ x s).1 (Φ_loc τ x s).2.1 (Φ_loc τ x s).2.2 hmem.2.2
        dsimp only [VF]; rw [hper.1, hper.2])
      (by rw [(hΦ_loc_ode (x + 2 * Real.pi) s hx2 hs).1, (hΦ_loc_ode x s hx1 hs).1])
    exact huniq θ (abs_le.mp hθ)
  -- Global `2π`-equivariant extension to ALL `x ∈ ℝ`!
  let x_sol : ℝ → ℝ → ℝ → ℝ := fun θ x s =>
    let k : ℤ := ⌊x / (2 * Real.pi)⌋
    (Φ_loc θ (x - 2 * Real.pi * (k : ℝ)) s).2.1 + 2 * Real.pi * (k : ℝ)
  let s_sol : ℝ → ℝ → ℝ → ℝ := fun θ x s =>
    let k : ℤ := ⌊x / (2 * Real.pi)⌋
    (Φ_loc θ (x - 2 * Real.pi * (k : ℝ)) s).2.2
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  -- Key shift lemma on `|θ| ≤ T + τ₀ / 2`!
  have hshift_eq : ∀ (m : ℤ) (θ x s : ℝ), |θ| ≤ T + τ₀ / 2 → s ∈ Ioo s_lo s_hi →
      x - 2 * Real.pi * (m : ℝ) ∈ Ioo (-Real.pi) (3 * Real.pi) →
      x_sol θ x s = (Φ_loc θ (x - 2 * Real.pi * (m : ℝ)) s).2.1 + 2 * Real.pi * (m : ℝ) ∧
      s_sol θ x s = (Φ_loc θ (x - 2 * Real.pi * (m : ℝ)) s).2.2 := by
    intro m θ x s hθ hs hm
    set k : ℤ := ⌊x / (2 * Real.pi)⌋
    have hk_lo : (0 : ℝ) ≤ x - 2 * Real.pi * (k : ℝ) := by
      have h1 : (k : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
      have h2 := (le_div_iff₀ h2pi_pos).mp h1
      linarith
    have hk_hi : x - 2 * Real.pi * (k : ℝ) < 2 * Real.pi := by
      have h1 : x / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 := (div_lt_iff₀ h2pi_pos).mp h1
      linarith
    -- Since `x - 2π k ∈ [0, 2π)` and `x - 2π m ∈ (-π, 3π)`, we must have `m ∈ {k - 1, k, k + 1}`!
    have hdiff_lt : |(m : ℝ) - (k : ℝ)| < 3 / 2 := by
      rw [abs_lt]
      constructor <;> nlinarith [hm.1, hm.2, hk_lo, hk_hi, Real.pi_pos]
    have hkm : m = k ∨ m = k + 1 ∨ m = k - 1 := by
      have h1 : -2 < m - k := by
        have : (-3 / 2 : ℝ) < ((m - k : ℤ) : ℝ) := by push_cast; linarith [(abs_lt.mp hdiff_lt).1]
        have : (-2 : ℝ) < ((m - k : ℤ) : ℝ) := by linarith
        exact_mod_cast this
      have h2 : m - k < 2 := by
        have : ((m - k : ℤ) : ℝ) < (3 / 2 : ℝ) := by push_cast; linarith [(abs_lt.mp hdiff_lt).2]
        have : ((m - k : ℤ) : ℝ) < (2 : ℝ) := by linarith
        exact_mod_cast this
      omega
    rcases hkm with rfl | rfl | rfl
    · exact ⟨rfl, rfl⟩
    · -- `m = k + 1`, so `y := x - 2π(k+1) ∈ (-π, π)` and `y + 2π = x - 2π k`!
      have hy : x - 2 * Real.pi * ((k + 1 : ℤ) : ℝ) ∈ Ioo (-Real.pi) Real.pi := by
        push_cast at hm ⊢; exact ⟨hm.1, by linarith [hk_hi]⟩
      have heq := hΦ_loc_equiv (x - 2 * Real.pi * ((k + 1 : ℤ) : ℝ)) s hy hs θ hθ
      have harg : x - 2 * Real.pi * ((k + 1 : ℤ) : ℝ) + 2 * Real.pi = x - 2 * Real.pi * (k : ℝ) := by
        push_cast; ring
      rw [harg] at heq
      dsimp only [x_sol, s_sol]
      rw [heq]; push_cast; constructor <;> ring
    · -- `m = k - 1`, so `y := x - 2π k ∈ [0, π) ⊂ (-π, π)` and `y + 2π = x - 2π(k - 1)`!
      have hy : x - 2 * Real.pi * (k : ℝ) ∈ Ioo (-Real.pi) Real.pi := by
        push_cast at hm; exact ⟨by linarith [Real.pi_pos], by linarith [hm.2]⟩
      have heq := hΦ_loc_equiv (x - 2 * Real.pi * (k : ℝ)) s hy hs θ hθ
      have harg : x - 2 * Real.pi * (k : ℝ) + 2 * Real.pi = x - 2 * Real.pi * ((k - 1 : ℤ) : ℝ) := by
        push_cast; ring
      rw [harg] at heq
      dsimp only [x_sol, s_sol]
      rw [heq]; push_cast; constructor <;> ring
  refine ⟨τ₀ / 2, by positivity, x_sol, s_sol, ?_, ?_, ?_, ?_, ?_⟩
  · -- Smoothness of `x_sol`
    intro p hp
    set m : ℤ := ⌊p.2.1 / (2 * Real.pi)⌋
    have hm_lo : (0 : ℝ) ≤ p.2.1 - 2 * Real.pi * (m : ℝ) := by
      have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (p.2.1 / (2 * Real.pi))); linarith
    have hm_hi : p.2.1 - 2 * Real.pi * (m : ℝ) < 2 * Real.pi := by
      have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (p.2.1 / (2 * Real.pi))); linarith
    let U_nb : Set (ℝ × ℝ × ℝ) :=
      Ioo (-T - τ₀ / 2) (T + τ₀ / 2) ×ˢ
        (Ioo (2 * Real.pi * (m : ℝ) - Real.pi / 2) (2 * Real.pi * (m : ℝ) + 5 * Real.pi / 2) ×ˢ
        Ioo s_lo s_hi)
    have hUnb_open : IsOpen U_nb := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hp_nb : p ∈ U_nb :=
      ⟨⟨by dsimp only [T]; linarith [hp.1.1], by dsimp only [T]; linarith [hp.1.2]⟩,
       ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hp.2⟩
    have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 - 2 * Real.pi * (m : ℝ), q.2.2)) :=
      contDiff_fst.prodMk
        (((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk (contDiff_snd.comp contDiff_snd))
    have hdom_open : IsOpen (Ioo (-T - τ₀) (T + τ₀) ×ˢ (Ioo (-Real.pi) (3 * Real.pi) ×ˢ Ioo s_lo s_hi)) :=
      isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hp_dom : (p.1, p.2.1 - 2 * Real.pi * (m : ℝ), p.2.2) ∈
        Ioo (-T - τ₀) (T + τ₀) ×ˢ (Ioo (-Real.pi) (3 * Real.pi) ×ˢ Ioo s_lo s_hi) :=
      ⟨⟨by dsimp only [T]; linarith [hp.1.1], by dsimp only [T]; linarith [hp.1.2]⟩,
       ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hp.2⟩
    have hcd_base : ContDiffAt ℝ ∞
        (fun q : ℝ × ℝ × ℝ => Φ_loc q.1 (q.2.1 - 2 * Real.pi * (m : ℝ)) q.2.2) p := by
      change ContDiffAt ℝ ∞ ((fun q : ℝ × ℝ × ℝ => Φ_loc q.1 q.2.1 q.2.2) ∘
        (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 - 2 * Real.pi * (m : ℝ), q.2.2))) p
      exact (hΦ_loc_cd.contDiffAt (hdom_open.mem_nhds hp_dom)).comp p hmap.contDiffAt
    have hcd_loc : ContDiffAt ℝ ∞
        (fun q : ℝ × ℝ × ℝ => (Φ_loc q.1 (q.2.1 - 2 * Real.pi * (m : ℝ)) q.2.2).2.1 + 2 * Real.pi * (m : ℝ)) p :=
      (contDiffAt_fst.comp p (contDiffAt_snd.comp p hcd_base)).add contDiffAt_const
    refine (hcd_loc.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hUnb_open.mem_nhds hp_nb] with q hq
    exact (hshift_eq m q.1 q.2.1 q.2.2 (abs_le.mpr ⟨by linarith [hq.1.1], hq.1.2.le⟩) hq.2.2
      ⟨by linarith [hq.2.1.1, Real.pi_pos], by linarith [hq.2.1.2, Real.pi_pos]⟩).1
  · -- Smoothness of `s_sol`
    intro p hp
    set m : ℤ := ⌊p.2.1 / (2 * Real.pi)⌋
    have hm_lo : (0 : ℝ) ≤ p.2.1 - 2 * Real.pi * (m : ℝ) := by
      have := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (p.2.1 / (2 * Real.pi))); linarith
    have hm_hi : p.2.1 - 2 * Real.pi * (m : ℝ) < 2 * Real.pi := by
      have := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (p.2.1 / (2 * Real.pi))); linarith
    let U_nb : Set (ℝ × ℝ × ℝ) :=
      Ioo (-T - τ₀ / 2) (T + τ₀ / 2) ×ˢ
        (Ioo (2 * Real.pi * (m : ℝ) - Real.pi / 2) (2 * Real.pi * (m : ℝ) + 5 * Real.pi / 2) ×ˢ
        Ioo s_lo s_hi)
    have hUnb_open : IsOpen U_nb := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hp_nb : p ∈ U_nb :=
      ⟨⟨by dsimp only [T]; linarith [hp.1.1], by dsimp only [T]; linarith [hp.1.2]⟩,
       ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hp.2⟩
    have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 - 2 * Real.pi * (m : ℝ), q.2.2)) :=
      contDiff_fst.prodMk
        (((contDiff_fst.comp contDiff_snd).sub contDiff_const).prodMk (contDiff_snd.comp contDiff_snd))
    have hdom_open : IsOpen (Ioo (-T - τ₀) (T + τ₀) ×ˢ (Ioo (-Real.pi) (3 * Real.pi) ×ˢ Ioo s_lo s_hi)) :=
      isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
    have hp_dom : (p.1, p.2.1 - 2 * Real.pi * (m : ℝ), p.2.2) ∈
        Ioo (-T - τ₀) (T + τ₀) ×ˢ (Ioo (-Real.pi) (3 * Real.pi) ×ˢ Ioo s_lo s_hi) :=
      ⟨⟨by dsimp only [T]; linarith [hp.1.1], by dsimp only [T]; linarith [hp.1.2]⟩,
       ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hp.2⟩
    have hcd_base : ContDiffAt ℝ ∞
        (fun q : ℝ × ℝ × ℝ => Φ_loc q.1 (q.2.1 - 2 * Real.pi * (m : ℝ)) q.2.2) p := by
      change ContDiffAt ℝ ∞ ((fun q : ℝ × ℝ × ℝ => Φ_loc q.1 q.2.1 q.2.2) ∘
        (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1 - 2 * Real.pi * (m : ℝ), q.2.2))) p
      exact (hΦ_loc_cd.contDiffAt (hdom_open.mem_nhds hp_dom)).comp p hmap.contDiffAt
    have hcd_loc : ContDiffAt ℝ ∞
        (fun q : ℝ × ℝ × ℝ => (Φ_loc q.1 (q.2.1 - 2 * Real.pi * (m : ℝ)) q.2.2).2.2) p :=
      contDiffAt_snd.comp p (contDiffAt_snd.comp p hcd_base)
    refine (hcd_loc.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hUnb_open.mem_nhds hp_nb] with q hq
    exact (hshift_eq m q.1 q.2.1 q.2.2 (abs_le.mpr ⟨by linarith [hq.1.1], hq.1.2.le⟩) hq.2.2
      ⟨by linarith [hq.2.1.1, Real.pi_pos], by linarith [hq.2.1.2, Real.pi_pos]⟩).2
  · -- Initial condition at `θ = 0`
    intro x₀ s₀ hs₀
    set k : ℤ := ⌊x₀ / (2 * Real.pi)⌋
    have hx_mem : x₀ - 2 * Real.pi * (k : ℝ) ∈ Ioo (-Real.pi) (3 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (x₀ / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (x₀ / (2 * Real.pi)))
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h0 := (hΦ_loc_ode (x₀ - 2 * Real.pi * (k : ℝ)) s₀ hx_mem hs₀).1
    dsimp only [x_sol, s_sol]
    rw [h0]; constructor <;> ring
  · -- ODE + `|s_sol - s₀| ≤ |θ| * M_s` on `|θ| ≤ 3π`
    intro θ x₀ s₀ hθ hs₀
    set k : ℤ := ⌊x₀ / (2 * Real.pi)⌋
    have hx_mem : x₀ - 2 * Real.pi * (k : ℝ) ∈ Ioo (-Real.pi) (3 * Real.pi) := by
      have h1 := (le_div_iff₀ h2pi_pos).mp (Int.floor_le (x₀ / (2 * Real.pi)))
      have h2 := (div_lt_iff₀ h2pi_pos).mp (Int.lt_floor_add_one (x₀ / (2 * Real.pi)))
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hper_int : ∀ (τ y s : ℝ) (n : ℤ), s ∈ Ioo s_outer_lo s_outer_hi →
        V_x τ (y + 2 * Real.pi * (n : ℝ)) s = V_x τ y s ∧
        V_s τ (y + 2 * Real.pi * (n : ℝ)) s = V_s τ y s := by
      intro τ y s n hs
      induction n using Int.induction_on with
      | zero => simp
      | succ m ih =>
        have harg : y + 2 * Real.pi * (((m + 1 : ℤ) : ℝ)) =
            (y + 2 * Real.pi * ((m : ℤ) : ℝ)) + 2 * Real.pi := by push_cast; ring
        rw [harg, (hV_per τ _ s hs).1, (hV_per τ _ s hs).2]
        exact ih
      | pred m ih =>
        have harg : (y + 2 * Real.pi * (((-(m : ℤ) - 1 : ℤ) : ℝ))) + 2 * Real.pi =
            y + 2 * Real.pi * (((-(m : ℤ) : ℤ) : ℝ)) := by push_cast; ring
        have h1 := hV_per τ (y + 2 * Real.pi * (((-(m : ℤ) - 1 : ℤ) : ℝ))) s hs
        rw [harg] at h1
        exact ⟨h1.1.symm.trans ih.1, h1.2.symm.trans ih.2⟩
    have ⟨hWθ, hθ_eq, hdθ⟩ := (hΦ_loc_ode (x₀ - 2 * Real.pi * (k : ℝ)) s₀ hx_mem hs₀).2 θ hθ
    have hs_mem : s_sol θ x₀ s₀ ∈ Ioo s_outer_lo s_outer_hi := hWθ.2.2
    have hs_diff : |s_sol θ x₀ s₀ - s₀| ≤ |θ| * M_s := by
      have hmvt : ∀ a b : ℝ, a ∈ Icc (-T) T → b ∈ Icc (-T) T →
          |s_sol b x₀ s₀ - s_sol a x₀ s₀| ≤ M_s * |b - a| := by
        intro a b ha hb
        have h1 := Convex.norm_image_sub_le_of_norm_deriv_le
          (f := fun τ => (Φ_loc τ (x₀ - 2 * Real.pi * (k : ℝ)) s₀).2.2) (s := Icc (-T) T) (C := M_s)
          (fun τ hτ => (hasDerivAt_snd (hasDerivAt_snd
            ((hΦ_loc_ode _ s₀ hx_mem hs₀).2 τ (abs_le.mpr hτ)).2.2)).differentiableAt)
          (fun τ hτ => by
            have ⟨hWτ, _, hdτ⟩ := (hΦ_loc_ode _ s₀ hx_mem hs₀).2 τ (abs_le.mpr hτ)
            rw [Real.norm_eq_abs, (hasDerivAt_snd (hasDerivAt_snd hdτ)).deriv]
            dsimp only [VF]
            exact (hV_bd _ ⟨hWτ.1.1.le, hWτ.1.2.le⟩ _ _ hWτ.2.2).2)
          (convex_Icc (-T) T) ha hb
        simpa [Real.norm_eq_abs, s_sol] using h1
      have h0 : s_sol 0 x₀ s₀ = s₀ := by
        dsimp only [s_sol]; rw [(hΦ_loc_ode _ s₀ hx_mem hs₀).1]
      have h := hmvt 0 θ ⟨by linarith, by linarith⟩ (abs_le.mp hθ)
      rw [h0, sub_zero, mul_comm] at h
      exact h
    have hper_k := hper_int θ (Φ_loc θ (x₀ - 2 * Real.pi * (k : ℝ)) s₀).2.1
      (Φ_loc θ (x₀ - 2 * Real.pi * (k : ℝ)) s₀).2.2 k hs_mem
    have hdx : HasDerivAt (fun τ => x_sol τ x₀ s₀) (V_x θ (x_sol θ x₀ s₀) (s_sol θ x₀ s₀)) θ := by
      have h1 := (hasDerivAt_fst (hasDerivAt_snd hdθ)).add_const (2 * Real.pi * (k : ℝ))
      refine h1.congr_deriv ?_
      dsimp only [VF, x_sol, s_sol]; rw [hθ_eq, hper_k.1]
    have hds : HasDerivAt (fun τ => s_sol τ x₀ s₀) (V_s θ (x_sol θ x₀ s₀) (s_sol θ x₀ s₀)) θ := by
      have h1 := hasDerivAt_snd (hasDerivAt_snd hdθ)
      refine h1.congr_deriv ?_
      dsimp only [VF, x_sol, s_sol]; rw [hθ_eq, hper_k.2]
    exact ⟨hs_mem, hs_diff, hdx, hds⟩
  · -- Global `2π`-equivariance
    intro θ x₀ s₀ hθ hs₀
    set k : ℤ := ⌊x₀ / (2 * Real.pi)⌋
    have hfloor : ⌊(x₀ + 2 * Real.pi) / (2 * Real.pi)⌋ = k + 1 := by
      rw [show (x₀ + 2 * Real.pi) / (2 * Real.pi) = x₀ / (2 * Real.pi) + 1 by
        field_simp [h2pi_pos.ne']]
      exact Int.floor_add_one _
    dsimp only [x_sol, s_sol]
    rw [hfloor]
    have harg : x₀ + 2 * Real.pi - 2 * Real.pi * ((k + 1 : ℤ) : ℝ) = x₀ - 2 * Real.pi * (k : ℝ) := by
      push_cast; ring
    rw [harg]; push_cast; constructor <;> ring

/-- First-derivative perturbation bound on `|θ| ≤ 3π` for `(x_sol, s_sol)` compared against
the linear shear flow `(x + (ω₀ + s) θ, s)`, with constant completely independent of `ω₀`! -/
theorem flow_3pi_fderiv_bound :
    ∃ C_fl > (0 : ℝ),
      ∀ {s_outer_lo s_lo s_hi s_outer_hi ω₀ ε τ_ext : ℝ},
        s_outer_lo < s_lo → s_lo < s_hi → s_hi < s_outer_hi →
        0 ≤ ε → ε ≤ 1 → 0 < τ_ext →
        ∀ {P_x P_s : ℝ → ℝ → ℝ → ℝ},
          (∀ θ ∈ Icc (-3 * Real.pi) (3 * Real.pi),
            ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (P_x θ q.1 q.2, P_s θ q.1 q.2))
              (Set.univ ×ˢ Ioo s_outer_lo s_outer_hi)) →
          (∀ θ ∈ Icc (-3 * Real.pi) (3 * Real.pi),
            ∀ q ∈ (Set.univ : Set ℝ) ×ˢ Ioo s_outer_lo s_outer_hi,
              ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (fun z : ℝ × ℝ => (P_x θ z.1 z.2, P_s θ z.1 z.2)) q‖ ≤ ε) →
          ∀ {x_sol s_sol : ℝ → ℝ → ℝ → ℝ},
            ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => (x_sol p.1 p.2.1 p.2.2, s_sol p.1 p.2.1 p.2.2))
              (Ioo (-3 * Real.pi - τ_ext) (3 * Real.pi + τ_ext) ×ˢ (Set.univ ×ˢ Ioo s_lo s_hi)) →
            (∀ x s, s ∈ Ioo s_lo s_hi → x_sol 0 x s = x ∧ s_sol 0 x s = s) →
            (∀ θ x s, |θ| ≤ 3 * Real.pi → s ∈ Ioo s_lo s_hi →
              s_sol θ x s ∈ Ioo s_outer_lo s_outer_hi ∧
              HasDerivAt (fun τ => x_sol τ x s) (ω₀ + s_sol θ x s + P_x θ (x_sol θ x s) (s_sol θ x s)) θ ∧
              HasDerivAt (fun τ => s_sol τ x s) (P_s θ (x_sol θ x s) (s_sol θ x s)) θ) →
            ∀ θ x s, |θ| ≤ 3 * Real.pi → s ∈ Ioo s_lo s_hi →
              ‖fderiv ℝ (fun q : ℝ × ℝ => (x_sol θ q.1 q.2 - (q.1 + (ω₀ + q.2) * θ), s_sol θ q.1 q.2 - q.2))
                (x, s)‖ ≤ C_fl * ε := by
  have h3pi_pos : 0 ≤ 3 * Real.pi := by positivity
  obtain ⟨C_d, hCd_nn, hCd⟩ := flow_iteratedFDeriv_diff_bound.{0} 1 h3pi_pos
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨C_d 1 + 1, by linarith [hCd_nn 1], ?_⟩
  intro s_outer_lo s_lo s_hi s_outer_hi ω₀ ε τ_ext hlo hmid hhi hε0 hε1 hτ
    P_x P_s hP_cd hP_bd x_sol s_sol hsol_cd hsol0 hsol_ode θ x s hθ hs
  let W_dom : Set (ℝ × ℝ) := Set.univ ×ˢ Ioo s_outer_lo s_outer_hi
  have hW_open : IsOpen W_dom := isOpen_univ.prod isOpen_Ioo
  have hW_conv : Convex ℝ W_dom := convex_univ.prod (convex_Ioo _ _)
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Ioo s_lo s_hi
  have hU_open : IsOpen U := isOpen_univ.prod isOpen_Ioo
  -- Work on shifted coordinate `x̃ = x - ω₀ θ` (doesn't change fderiv in `(x, s)`!)
  -- Apply `hCd` for `σ = 1` (if `0 ≤ θ`) or `σ = -1` (if `θ < 0`)!
  have hdir : ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ t ∈ Icc 0 (3 * Real.pi),
      ‖fderiv ℝ (fun q : ℝ × ℝ =>
        (x_sol (σ * t) q.1 q.2 - (q.1 + (ω₀ + q.2) * (σ * t)), s_sol (σ * t) q.1 q.2 - q.2))
        (x, s)‖ ≤ C_d 1 * ε := by
    intro σ hσ t ht
    have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let W₀ : ℝ → ℝ × ℝ → ℝ × ℝ := fun _ q => (σ * q.2, 0)
    let W₁ : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ q =>
      (σ * (q.2 + P_x (σ * τ) (q.1 + ω₀ * (σ * τ)) q.2), σ * P_s (σ * τ) (q.1 + ω₀ * (σ * τ)) q.2)
    let Ψ₀ : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ q => (q.1 + σ * q.2 * τ, q.2)
    let Ψ₁ : ℝ → ℝ × ℝ → ℝ × ℝ := fun τ q => (x_sol (σ * τ) q.1 q.2 - ω₀ * (σ * τ), s_sol (σ * τ) q.1 q.2)
    -- Constant affine linear map `L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)`, `q ↦ (σ * q.2, 0)`, has `‖L₀‖ ≤ 1`.
    let L₀ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      LinearMap.mkContinuous
        { toFun := fun q => (σ * q.2, 0)
          map_add' := fun a b => by ext <;> simp [mul_add]
          map_smul' := fun r a => by ext <;> simp; ring }
        1 fun q => by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [one_mul, Prod.norm_def, Real.norm_eq_abs, norm_zero, max_eq_left (abs_nonneg _),
            abs_mul, hσ_abs, one_mul, Prod.norm_def, Real.norm_eq_abs]
          exact le_max_right _ _
    have hL₀_norm : ‖L₀‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hW₀_eq : ∀ τ, W₀ τ = L₀ := fun _ => rfl
    have hW₀_cd : ∀ τ ∈ Icc 0 (3 * Real.pi), ContDiffOn ℝ ∞ (W₀ τ) W_dom := fun _ _ =>
      L₀.contDiff.contDiffOn
    have hW₀_bd : ∀ τ ∈ Icc 0 (3 * Real.pi), ∀ y ∈ W_dom, ∀ j, 1 ≤ j → j ≤ 1 + 1 →
        ‖iteratedFDeriv ℝ j (W₀ τ) y‖ ≤ 2 := by
      intro τ _ y _ j hj1 hj2
      rw [hW₀_eq τ]
      rcases eq_or_lt_of_le hj1 with rfl | hj2'
      · rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]; linarith
      · rw [iteratedFDeriv_ge_two_clm L₀ hj2' y, norm_zero]; norm_num
    have hdiff_W : ∀ τ ∈ Icc 0 (3 * Real.pi), ∀ y ∈ W_dom, ∀ j ≤ 1,
        ‖iteratedFDeriv ℝ j (fun z => W₁ τ z - W₀ τ z) y‖ ≤ ε := by
      intro τ hτ y hy j hj
      have hστ : σ * τ ∈ Icc (-3 * Real.pi) (3 * Real.pi) := by
        rcases hσ with rfl | rfl <;> exact ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩
      let gτ : ℝ × ℝ → ℝ × ℝ := fun z => (P_x (σ * τ) z.1 z.2, P_s (σ * τ) z.1 z.2)
      have hdiff_eq : (fun z => W₁ τ z - W₀ τ z) =
          σ • fun z => gτ (z + (ω₀ * (σ * τ), 0)) := by
        funext z; ext <;> simp only [W₁, W₀, gτ, Pi.smul_apply, Prod.smul_mk, smul_eq_mul, Prod.fst_sub, Prod.snd_sub,
          Prod.fst_add, Prod.snd_add, add_zero] <;> ring
      rw [hdiff_eq]
      have hy_sh : y + (ω₀ * (σ * τ), 0) ∈ W_dom := ⟨trivial, by simpa using hy.2⟩
      have hg_cd : ContDiffAt ℝ j (fun z => gτ (z + (ω₀ * (σ * τ), 0))) y := by
        change ContDiffAt ℝ j (gτ ∘ fun z : ℝ × ℝ => z + (ω₀ * (σ * τ), 0)) y
        exact (((hP_cd (σ * τ) hστ).contDiffAt (hW_open.mem_nhds hy_sh)).comp y
          (contDiffAt_id.add contDiffAt_const)).of_le (WithTop.coe_le_coe.mpr le_top)
      have hshift : iteratedFDeriv ℝ j (σ • fun z => gτ (z + (ω₀ * (σ * τ), 0))) y =
          σ • iteratedFDeriv ℝ j gτ (y + (ω₀ * (σ * τ), 0)) := by
        rw [iteratedFDeriv_const_smul_apply hg_cd, iteratedFDeriv_comp_add_right]
      rw [hshift, norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
      exact hP_bd (σ * τ) hστ (y + (ω₀ * (σ * τ), 0)) hy_sh j hj
    have hW₁_cd : ∀ τ ∈ Icc 0 (3 * Real.pi), ContDiffOn ℝ ∞ (W₁ τ) W_dom := by
      intro τ hτ
      have hστ : σ * τ ∈ Icc (-3 * Real.pi) (3 * Real.pi) := by
        rcases hσ with rfl | rfl <;> exact ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩
      have heq : W₁ τ = fun z => W₀ τ z + σ • (fun w : ℝ × ℝ => (P_x (σ * τ) w.1 w.2, P_s (σ * τ) w.1 w.2))
          (z + (ω₀ * (σ * τ), 0)) := by
        funext z; ext <;> simp only [W₁, W₀, Prod.smul_mk, smul_eq_mul, Prod.fst_add, Prod.snd_add, add_zero] <;> ring
      rw [heq]
      refine (hW₀_cd τ hτ).add (ContDiffOn.const_smul (c := σ) ?_)
      exact (hP_cd (σ * τ) hστ).comp ((contDiff_id.add contDiff_const).contDiffOn)
        fun z hz => ⟨trivial, by simpa using hz.2⟩
    have hW₁_bd : ∀ τ ∈ Icc 0 (3 * Real.pi), ∀ y ∈ W_dom, ∀ j, 1 ≤ j → j ≤ 1 →
        ‖iteratedFDeriv ℝ j (W₁ τ) y‖ ≤ 3 := by
      intro τ hτ y hy j hj1 hj2
      have hsum : W₁ τ = W₀ τ + fun z => W₁ τ z - W₀ τ z := by funext z; simp
      rw [hsum]
      have h1_cd : ContDiffAt ℝ j (W₀ τ) y :=
        ((hW₀_cd τ hτ).contDiffAt (hW_open.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
      have h2_cd : ContDiffAt ℝ j (fun z => W₁ τ z - W₀ τ z) y :=
        (((hW₁_cd τ hτ).sub (hW₀_cd τ hτ)).contDiffAt (hW_open.mem_nhds hy)).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [iteratedFDeriv_add_apply h1_cd h2_cd]
      have htri := norm_add_le (iteratedFDeriv ℝ j (W₀ τ) y) (iteratedFDeriv ℝ j (fun z => W₁ τ z - W₀ τ z) y)
      have hb0 := hW₀_bd τ hτ y hy j hj1 (by omega)
      have hbd := hdiff_W τ hτ y hy j hj2
      linarith
    have hΨ₀_cd : ContDiffOn ℝ ∞ (Function.uncurry Ψ₀) (Ioo (-τ_ext) (3 * Real.pi + τ_ext) ×ˢ U) := by
      have : Function.uncurry Ψ₀ = fun p : ℝ × ℝ × ℝ => (p.2.1 + σ * p.2.2 * p.1, p.2.2) := rfl
      rw [this]
      exact (((contDiff_fst.comp contDiff_snd).add
        ((contDiff_const.mul (contDiff_snd.comp contDiff_snd)).mul contDiff_fst)).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn
    have hΨ₁_cd : ContDiffOn ℝ ∞ (Function.uncurry Ψ₁) (Ioo (-τ_ext) (3 * Real.pi + τ_ext) ×ˢ U) := by
      have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (σ * p.1, p.2)) :=
        (contDiff_const.mul contDiff_fst).prodMk contDiff_snd
      have hcomp : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ => (x_sol (σ * p.1) p.2.1 p.2.2, s_sol (σ * p.1) p.2.1 p.2.2))
          (Ioo (-τ_ext) (3 * Real.pi + τ_ext) ×ˢ U) :=
        hsol_cd.comp hmap.contDiffOn fun p hp =>
          ⟨by rcases hσ with rfl | rfl <;>
              exact ⟨by linarith [hp.1.1, hp.1.2, h3pi_pos], by linarith [hp.1.1, hp.1.2, h3pi_pos]⟩,
           hp.2⟩
      have hsub_map : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => (ω₀ * (σ * p.1), (0 : ℝ))) :=
        (contDiff_const.mul (contDiff_const.mul contDiff_fst)).prodMk contDiff_const
      exact (hcomp.sub hsub_map.contDiffOn).congr fun p _ => by ext <;> simp [Function.uncurry, Ψ₁]
    have hres := hCd hW_open hW_conv hU_open hτ (by linarith : 3 * Real.pi < 3 * Real.pi + τ_ext) hε0
      hW₀_cd hW₁_cd hW₀_bd hW₁_bd hdiff_W hΨ₀_cd hΨ₁_cd
      (fun q _ => by ext <;> simp [Ψ₀])
      (fun q hq => by ext <;> simp [Ψ₁, (hsol0 q.1 q.2 hq.2).1, (hsol0 q.1 q.2 hq.2).2])
      (fun q hq τ hτ => ⟨⟨trivial, hlo.trans hq.2.1, hq.2.2.trans hhi⟩, by
        have h1 : HasDerivAt (fun a => q.1 + σ * q.2 * a) (σ * q.2) τ := by
          simpa using ((hasDerivAt_id τ).const_mul (σ * q.2)).const_add q.1
        exact h1.prodMk (hasDerivAt_const τ q.2)⟩)
      (fun q hq τ hτ => by
        have hστ : |σ * τ| ≤ 3 * Real.pi := by rw [abs_mul, hσ_abs, one_mul, abs_of_nonneg hτ.1]; exact hτ.2
        have ⟨hmem, hdx, hds⟩ := hsol_ode (σ * τ) q.1 q.2 hστ hq.2
        refine ⟨⟨trivial, hmem⟩, ?_⟩
        have hlin : HasDerivAt (fun a => σ * a) σ τ := by simpa using (hasDerivAt_id τ).const_mul σ
        have hdx' : HasDerivAt (fun a => x_sol (σ * a) q.1 q.2 - ω₀ * (σ * a))
            (σ * (s_sol (σ * τ) q.1 q.2 + P_x (σ * τ) (x_sol (σ * τ) q.1 q.2) (s_sol (σ * τ) q.1 q.2))) τ :=
          ((hdx.comp τ hlin).sub (hlin.const_mul ω₀)).congr_deriv (by ring)
        have hds' : HasDerivAt (fun a => s_sol (σ * a) q.1 q.2)
            (σ * P_s (σ * τ) (x_sol (σ * τ) q.1 q.2) (s_sol (σ * τ) q.1 q.2)) τ :=
          (hds.comp τ hlin).congr_deriv (by ring)
        have hpair : HasDerivAt (fun a => (x_sol (σ * a) q.1 q.2 - ω₀ * (σ * a), s_sol (σ * a) q.1 q.2))
            (σ * (s_sol (σ * τ) q.1 q.2 + P_x (σ * τ) (x_sol (σ * τ) q.1 q.2) (s_sol (σ * τ) q.1 q.2)),
             σ * P_s (σ * τ) (x_sol (σ * τ) q.1 q.2) (s_sol (σ * τ) q.1 q.2)) τ :=
          hdx'.prodMk hds'
        exact hpair.congr_deriv (by dsimp only [W₁, Ψ₁]; rw [sub_add_cancel]))
      1 le_rfl t ht (x, s) ⟨trivial, hs⟩
    rw [norm_iteratedFDeriv_one] at hres
    have hfun_eq : (fun q : ℝ × ℝ =>
        (x_sol (σ * t) q.1 q.2 - (q.1 + (ω₀ + q.2) * (σ * t)), s_sol (σ * t) q.1 q.2 - q.2)) =
        (fun y => Ψ₁ t y - Ψ₀ t y) := by
      funext q; ext
      · simp only [Ψ₁, Ψ₀, Prod.fst_sub]; ring
      · simp only [Ψ₁, Ψ₀, Prod.snd_sub]
    rw [hfun_eq]
    exact hres
  by_cases hθ0 : 0 ≤ θ
  · have ht : θ ∈ Icc 0 (3 * Real.pi) := ⟨hθ0, (abs_le.mp hθ).2⟩
    have h1 := hdir 1 (Or.inl rfl) θ ht
    simp only [one_mul] at h1
    exact h1.trans (by nlinarith [hε0])
  · have ht : -θ ∈ Icc 0 (3 * Real.pi) := ⟨by linarith, by linarith [(abs_le.mp hθ).1]⟩
    have h1 := hdir (-1) (Or.inr rfl) (-θ) ht
    simp only [neg_one_mul, neg_neg] at h1
    exact h1.trans (by nlinarith [hε0])

end AttractingTori.Proofs.BandFlow

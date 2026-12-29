-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AttractingTori.Defs.Basic
public import AttractingTori.Proofs.ODEFlows
public import AttractingTori.Proofs.FlowTransfer
public import AttractingTori.Proofs.GraphTransform
public import AttractingTori.Proofs.CircleKAM
public import AttractingTori.Proofs.CircleKAM2
public import AttractingTori.Proofs.StereoTransfer
public import AttractingTori.Proofs.HopfPoly
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Tactic

@[expose] public section

namespace AttractingTori.Proofs.SuspensionCore

open scoped Real ContDiff Topology BigOperators RealInnerProductSpace
open Set Metric Filter AttractingTori
open AttractingTori.Proofs.ODEFlows AttractingTori.Proofs.FlowTransfer
open AttractingTori.Proofs.CircleKAM AttractingTori.Proofs.CircleKAM2
open AttractingTori.Proofs.StereoTransfer AttractingTori.Proofs.HopfPoly

/-!
# Suspension Core and Stereographic Reduction

Part 1: Stereographic reduction from `S³` to `ℝ³` (`theorem_1_1_c_R3_of_S3`):
- `timeReparam_smoothlyConjToDiophantineFlow`: positive `C^∞` time-reparametrization `m • V`
  preserves `SmoothlyConjToDiophantineFlow` via the 2D smooth cohomological equation
  (`CircleKAM2.exists_smooth_cohomological_2D`).
- `stereoTorus_hausdorff_tendsto`: Hausdorff convergence transfers under `stereo` on
  `unitSphere 4 ∩ {x₀ ≤ 7/8}`.
- `theorem_1_1_c_R3_of_S3`: complete reduction of the `ℝ³` half of `Theorem 1.1(c)` to the `S³` half.

Part 2: Generic `2π`-suspension to Diophantine conjugacy and absolute `j`-normal hyperbolicity:
- `smoothlyConjToDiophantineFlow_of_return_conj`: builds `SmoothlyConjToDiophantineFlow V T` from a
  `C^∞` return suspension `E(t, u)` with `E(t + τ u, u) = E(t, u + α)` and `IsDioph1D M₀ α`.
- `isAbsJNormallyAttracting_all_of_diophantine_and_return`: combines `SmoothlyConjToDiophantineFlow`
  (giving uniform tangent derivative bounds `O(1)`) with a normal contraction bound `C_n e^{-ν t}`
  to yield `∀ j ≥ 1, IsAbsJNormallyAttracting V T j`.
- `localFlowAlong_neg`, `isAbsJNormallyAttracting_neg_of_backward_contraction`, and
  `isAbsJNormallyHyperbolic_of_neg`: reversed-time normal hyperbolicity for repelling tori.
-/

/-! ### Part 1: Stereographic reduction `theorem_1_1_c_R3_of_S3` -/

lemma isDiophantine_const_mul {d : ℕ} {freq : Fin d → ℝ} (hdioph : IsDiophantine freq)
    {c : ℝ} (hc : 0 < c) :
    IsDiophantine (fun i => c * freq i) := by
  rcases hdioph with ⟨γ, τ, hγ, hτ, hbd⟩
  refine ⟨c * γ, τ, mul_pos hc hγ, hτ, fun k hk => ?_⟩
  have hsum : (∑ i : Fin d, (k i : ℝ) * (c * freq i)) =
      c * ∑ i : Fin d, (k i : ℝ) * freq i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, abs_mul, abs_of_pos hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd k hk) hc.le

/-- Positive `C^∞` time-reparametrization preserves `SmoothlyConjToDiophantineFlow`. -/
theorem timeReparam_smoothlyConjToDiophantineFlow {r : WithTop ℕ∞} {n : ℕ} {M : Set (Euc n)}
    {V : Euc n → Euc n} {m : Euc n → ℝ}
    (hm : ContDiff ℝ ∞ m) (T : EmbeddedTorus r 2 n M)
    (hm_pos : ∀ x ∈ T.carrier, 0 < m x)
    (hconj : SmoothlyConjToDiophantineFlow V T) :
    SmoothlyConjToDiophantineFlow (fun x => m x • V x) T := by
  obtain ⟨freq, hdioph, e, he_carr, he_traj⟩ := hconj
  let w_vec : Euc 2 := WithLp.toLp 2 freq
  have hm_e_pos : ∀ θ : Euc 2, 0 < m (e.param θ) := fun θ =>
    hm_pos (e.param θ) (he_carr ▸ ⟨θ, rfl⟩)
  -- Define f(θ) = (m (e.param θ))⁻¹ > 0 (C^∞, ℤ²-periodic)
  let f : Euc 2 → ℝ := fun θ => (m (e.param θ))⁻¹
  have hf_smooth : ContDiff ℝ ∞ f :=
    (hm.comp e.smooth).inv fun θ => (hm_e_pos θ).ne'
  have hf_per : ∀ (θ : Euc 2) (k : Fin 2 → ℤ),
      f (θ + WithLp.toLp 2 (fun i => (k i : ℝ))) = f θ := fun θ k => by
    dsimp only [f]; rw [e.periodic θ k]
  -- Positive lower bound f_min > 0 on all of ℝ² via compactness of [0, 1]²
  have hf_min_ex : ∃ f_min > (0 : ℝ), ∀ θ : Euc 2, f_min ≤ f θ := by
    let F : ℝ × ℝ → ℝ := fun p => f (WithLp.toLp 2 ![p.1, p.2])
    have hF_cont : Continuous F := hf_smooth.continuous.comp contDiff_pairToEuc2.continuous
    have hK_ne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty :=
      ⟨(0, 0), left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩
    obtain ⟨p₀, _, hp₀_min⟩ :=
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_isMinOn
        hK_ne hF_cont.continuousOn
    refine ⟨F p₀, inv_pos.mpr (hm_e_pos _), fun θ => ?_⟩
    let k : Fin 2 → ℤ := fun i => ⌊θ.ofLp i⌋
    let θ' : Euc 2 := θ - WithLp.toLp 2 (fun i => (k i : ℝ))
    have hshift : f θ = f θ' := by
      have h1 : θ = θ' + WithLp.toLp 2 (fun i => (k i : ℝ)) := by simp [θ']
      rw [h1, hf_per]
    have hp_mem : (θ'.ofLp 0, θ'.ofLp 1) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      have h0 : θ'.ofLp 0 = θ.ofLp 0 - (⌊θ.ofLp 0⌋ : ℝ) := rfl
      have h1 : θ'.ofLp 1 = θ.ofLp 1 - (⌊θ.ofLp 1⌋ : ℝ) := rfl
      refine ⟨⟨by rw [h0]; exact sub_nonneg.mpr (Int.floor_le _),
               by rw [h0]; linarith [Int.lt_floor_add_one (θ.ofLp 0)]⟩,
              ⟨by rw [h1]; exact sub_nonneg.mpr (Int.floor_le _),
               by rw [h1]; linarith [Int.lt_floor_add_one (θ.ofLp 1)]⟩⟩
    have hle : F p₀ ≤ F (θ'.ofLp 0, θ'.ofLp 1) := hp₀_min hp_mem
    have heq' : WithLp.toLp 2 ![θ'.ofLp 0, θ'.ofLp 1] = θ' := by
      ext i; fin_cases i <;> rfl
    rw [hshift]
    simpa [F, heq'] using hle
  obtain ⟨f_min, hf_min_pos, hf_ge_min⟩ := hf_min_ex
  -- Mean fbar > 0
  set fbar : ℝ := ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, f (WithLp.toLp 2 ![x, y])
  have hfbar_pos : 0 < fbar := by
    have hinner : ∀ x : ℝ, f_min ≤ ∫ y in (0 : ℝ)..1, f (WithLp.toLp 2 ![x, y]) := fun x => by
      have hcont : Continuous (fun y : ℝ => f (WithLp.toLp 2 ![x, y])) :=
        hf_smooth.continuous.comp (contDiff_pairToEuc2.continuous.comp (continuous_const.prodMk continuous_id))
      have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
        intervalIntegrable_const (hcont.intervalIntegrable 0 1) (fun y _ => hf_ge_min _)
      simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hle
      exact hle
    have houter_cont : Continuous (fun x : ℝ => ∫ y in (0 : ℝ)..1, f (WithLp.toLp 2 ![x, y])) := by
      have hF_cd : ContDiff ℝ (0 : ℕ) (fun p : ℝ × ℝ => (f (pairToEuc2 p) : ℂ)) :=
        (Complex.ofRealCLM.contDiff.comp (hf_smooth.comp contDiff_pairToEuc2)).of_le (by simp)
      have hc := (contDiff_and_iteratedDeriv_integral_param hF_cd).1.continuous
      have hre : (fun x : ℝ => ∫ y in (0 : ℝ)..1, f (WithLp.toLp 2 ![x, y])) =
          fun x => (∫ y in (0 : ℝ)..1, (f (pairToEuc2 (x, y)) : ℂ)).re := by
        ext x; rw [intervalIntegral.integral_ofReal]; rfl
      rw [hre]; exact Complex.reCLM.continuous.comp hc
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      intervalIntegrable_const (houter_cont.intervalIntegrable 0 1) (fun x _ => hinner x)
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hle
    exact lt_of_lt_of_le hf_min_pos hle
  set c_avg : ℝ := fbar⁻¹
  have hc_avg_pos : 0 < c_avg := inv_pos.mpr hfbar_pos
  -- Solve 2D smooth cohomological equation for c_avg * f (mean = 1)
  obtain ⟨v, hv_per, hv_smooth, hv_cohom⟩ := exists_smooth_cohomological_2D hdioph
    (f := fun θ => c_avg * f θ) (fun θ k => by rw [hf_per])
    (contDiff_const.mul hf_smooth)
  have hmean_one : (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, c_avg * f (WithLp.toLp 2 ![x, y])) = 1 := by
    have h1 : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, c_avg * f (WithLp.toLp 2 ![x, y])) =
        c_avg * ∫ y in (0 : ℝ)..1, f (WithLp.toLp 2 ![x, y]) := fun x =>
      intervalIntegral.integral_const_mul c_avg _
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hfbar_pos.ne'
  rw [hmean_one] at hv_cohom
  -- Define ψ(φ) = φ + v(φ) • w_vec
  let ψ : Euc 2 → Euc 2 := fun φ => φ + v φ • w_vec
  have hψ_smooth : ContDiff ℝ ∞ ψ := contDiff_id.add (hv_smooth.smul contDiff_const)
  have hψ_equiv : ∀ (φ : Euc 2) (k : Fin 2 → ℤ),
      ψ (φ + WithLp.toLp 2 (fun i => (k i : ℝ))) = ψ φ + WithLp.toLp 2 (fun i => (k i : ℝ)) := by
    intro φ k; simp only [ψ, hv_per]; abel
  -- Along every line φ₀ + t • w_vec, g(t) = t + v (φ₀ + t • w_vec) has deriv ≥ c_avg * f_min > 0
  have hline_bij : ∀ φ₀ : Euc 2,
      StrictMono (fun t : ℝ => t + v (φ₀ + t • w_vec)) ∧
      Function.Surjective (fun t : ℝ => t + v (φ₀ + t • w_vec)) := by
    intro φ₀
    let g : ℝ → ℝ := fun t => t + v (φ₀ + t • w_vec)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (c_avg * f (φ₀ + t • w_vec)) t := by
      intro t
      have hl : HasDerivAt (fun s : ℝ => φ₀ + s • w_vec) w_vec t := by
        simpa using ((hasDerivAt_id t).smul_const w_vec).const_add φ₀
      have hvd : HasDerivAt (fun s : ℝ => v (φ₀ + s • w_vec)) (fderiv ℝ v (φ₀ + t • w_vec) w_vec) t :=
        (hv_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl
      have hsum := (hasDerivAt_id t).fun_add hvd
      exact hsum.congr_deriv (by have hc := hv_cohom (φ₀ + t • w_vec); dsimp only [w_vec]; linarith)
    have hg_lb : ∀ t : ℝ, c_avg * f_min ≤ deriv g t := fun t => by
      rw [(hg_deriv t).deriv]
      exact mul_le_mul_of_nonneg_left (hf_ge_min _) hc_avg_pos.le
    have hg_mono : StrictMono g := strictMono_of_deriv_pos fun t =>
      lt_of_lt_of_le (mul_pos hc_avg_pos hf_min_pos) (hg_lb t)
    have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt
    have hg_diff : Differentiable ℝ g := fun t => (hg_deriv t).differentiableAt
    have hg_grow : ∀ a b : ℝ, a ≤ b → c_avg * f_min * (b - a) ≤ g b - g a := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · obtain ⟨ξ, _, hξ⟩ := exists_deriv_eq_slope g hlt hg_cont.continuousOn hg_diff.differentiableOn
        have h1 := hg_lb ξ
        rw [hξ, le_div_iff₀ (sub_pos.mpr hlt)] at h1
        linarith
    have hg_surj : Function.Surjective g := by
      intro y
      set μ : ℝ := c_avg * f_min
      have hμ : 0 < μ := mul_pos hc_avg_pos hf_min_pos
      set R : ℝ := (|y - g 0| + 1) / μ
      have hR : 0 ≤ R := by positivity
      have hlo : g (-R) ≤ y := by
        have h1 := hg_grow (-R) 0 (by linarith)
        have h2 : μ * (0 - -R) = |y - g 0| + 1 := by
          dsimp only [R]; field_simp [hμ.ne']; ring
        rw [h2] at h1
        linarith [neg_abs_le (y - g 0)]
      have hhi : y ≤ g R := by
        have h1 := hg_grow 0 R hR
        have h2 : μ * (R - 0) = |y - g 0| + 1 := by
          dsimp only [R]; field_simp [hμ.ne']; ring
        rw [h2] at h1
        linarith [le_abs_self (y - g 0)]
      obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hg_cont.continuousOn (Icc_subset_uIcc ⟨hlo, hhi⟩)
      exact ⟨t, ht⟩
    exact ⟨hg_mono, hg_surj⟩
  -- Global bijectivity of ψ : Euc 2 → Euc 2
  have hψ_inj : Function.Injective ψ := by
    intro φ₁ φ₂ hEq
    have hrel : φ₂ = φ₁ + (v φ₁ - v φ₂) • w_vec := by
      have h1 : φ₁ + v φ₁ • w_vec = φ₂ + v φ₂ • w_vec := hEq
      rw [sub_smul]
      calc φ₂ = (φ₂ + v φ₂ • w_vec) - v φ₂ • w_vec := by abel
        _ = (φ₁ + v φ₁ • w_vec) - v φ₂ • w_vec := by rw [h1]
        _ = φ₁ + (v φ₁ • w_vec - v φ₂ • w_vec) := by abel
    set t : ℝ := v φ₁ - v φ₂
    have hgt : t + v (φ₁ + t • w_vec) = 0 + v (φ₁ + (0 : ℝ) • w_vec) := by
      rw [← hrel]; simp [t]
    have ht0 : t = 0 := (hline_bij φ₁).1.injective hgt
    rw [hrel, ht0, zero_smul, add_zero]
  have hψ_surj : Function.Surjective ψ := by
    intro θ
    obtain ⟨t, ht⟩ := (hline_bij θ).2 0
    refine ⟨θ + t • w_vec, ?_⟩
    simp only [ψ, add_assoc, ← add_smul, ht, zero_smul, add_zero]
  let eψ : Euc 2 ≃ Euc 2 := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  let ψ_inv : Euc 2 → Euc 2 := eψ.symm
  have hψ_left : ∀ φ, ψ_inv (ψ φ) = φ := eψ.symm_apply_apply
  have hψ_right : ∀ θ, ψ (ψ_inv θ) = θ := eψ.apply_symm_apply
  -- Derivative of ψ at φ is invertible (Sherman-Morrison formula)
  have hψ_fd : ∀ φ : Euc 2,
      HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Euc 2) + (fderiv ℝ v φ).smulRight w_vec) φ := by
    intro φ
    have h1 : HasFDerivAt (fun x : Euc 2 => v x • w_vec) ((fderiv ℝ v φ).smulRight w_vec) φ :=
      (hv_smooth.differentiable (by simp) φ).hasFDerivAt.smul_const w_vec
    exact (hasFDerivAt_id φ).add h1
  have hψ_cle : ∀ φ : Euc 2, ∃ L : Euc 2 ≃L[ℝ] Euc 2,
      HasFDerivAt ψ (L : Euc 2 →L[ℝ] Euc 2) φ := by
    intro φ
    set lam : ℝ := c_avg * f φ
    have hlam_pos : 0 < lam := mul_pos hc_avg_pos (inv_pos.mpr (hm_e_pos φ))
    have hlam_eq : 1 + fderiv ℝ v φ w_vec = lam := by linarith [hv_cohom φ]
    let A : Euc 2 →L[ℝ] Euc 2 := ContinuousLinearMap.id ℝ (Euc 2) + (fderiv ℝ v φ).smulRight w_vec
    let B : Euc 2 →L[ℝ] Euc 2 := ContinuousLinearMap.id ℝ (Euc 2) - lam⁻¹ • (fderiv ℝ v φ).smulRight w_vec
    have hBA : ∀ u : Euc 2, B (A u) = u := by
      intro u
      have hAu : A u = u + (fderiv ℝ v φ u) • w_vec := rfl
      have hBu : ∀ z, B z = z - (lam⁻¹ * fderiv ℝ v φ z) • w_vec := fun z => by
        simp [B, smul_smul]
      rw [hBu, hAu, map_add, map_smul, smul_eq_mul]
      have hcoef : lam⁻¹ * (fderiv ℝ v φ u + fderiv ℝ v φ u * fderiv ℝ v φ w_vec) = fderiv ℝ v φ u := by
        have hfac : fderiv ℝ v φ u + fderiv ℝ v φ u * fderiv ℝ v φ w_vec =
            fderiv ℝ v φ u * (1 + fderiv ℝ v φ w_vec) := by ring
        rw [hfac, hlam_eq]
        field_simp [hlam_pos.ne']
      rw [hcoef]; abel
    have hAB : ∀ u : Euc 2, A (B u) = u := by
      intro u
      have hBu : B u = u - (lam⁻¹ * fderiv ℝ v φ u) • w_vec := by simp [B, smul_smul]
      have hAz : ∀ z, A z = z + (fderiv ℝ v φ z) • w_vec := fun _ => rfl
      rw [hAz, hBu, map_sub, map_smul, smul_eq_mul]
      have hcoef : fderiv ℝ v φ u - lam⁻¹ * fderiv ℝ v φ u * fderiv ℝ v φ w_vec =
          lam⁻¹ * fderiv ℝ v φ u := by
        have h1 : fderiv ℝ v φ w_vec = lam - 1 := by linarith
        rw [h1]; field_simp [hlam_pos.ne']; ring
      rw [hcoef]; abel
    let L : Euc 2 ≃L[ℝ] Euc 2 :=
      { toLinearEquiv := LinearEquiv.ofLinearMap A.toLinearMap B.toLinearMap
          (LinearMap.ext hAB) (LinearMap.ext hBA)
        continuous_toFun := A.continuous
        continuous_invFun := B.continuous }
    exact ⟨L, hψ_fd φ⟩
  -- Smoothness of global inverse ψ_inv via ContDiffAt.to_localInverse
  have hψinv_smooth : ContDiff ℝ ∞ ψ_inv := by
    rw [contDiff_iff_contDiffAt]
    intro θ
    set φ := ψ_inv θ
    obtain ⟨L, hL⟩ := hψ_cle φ
    have hcd_φ : ContDiffAt ℝ ∞ ψ φ := hψ_smooth.contDiffAt
    have hloc := hcd_φ.to_localInverse hL (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hright_ev : ∀ᶠ y in 𝓝 (ψ φ), ψ (hcd_φ.localInverse hL (by simp) y) = y := by
      have hmem : ψ φ ∈ (hcd_φ.toOpenPartialHomeomorph ψ hL (by simp)).target :=
        hcd_φ.image_mem_toOpenPartialHomeomorph_target hL (by simp)
      filter_upwards [(hcd_φ.toOpenPartialHomeomorph ψ hL (by simp)).open_target.mem_nhds hmem] with y hy
      exact (hcd_φ.toOpenPartialHomeomorph ψ hL (by simp)).right_inv hy
    have hev_eq : ψ_inv =ᶠ[𝓝 θ] hcd_φ.localInverse hL (by simp) := by
      have hθ_eq : ψ φ = θ := hψ_right θ
      rw [hθ_eq] at hright_ev
      filter_upwards [hright_ev] with y hy
      exact hψ_inj ((hψ_right y).trans hy.symm)
    rw [hψ_right θ] at hloc
    exact hloc.congr_of_eventuallyEq hev_eq
  have hψinv_equiv : ∀ (θ : Euc 2) (k : Fin 2 → ℤ),
      ψ_inv (θ + WithLp.toLp 2 (fun i => (k i : ℝ))) = ψ_inv θ + WithLp.toLp 2 (fun i => (k i : ℝ)) := by
    intro θ k
    apply hψ_inj
    rw [hψ_right, hψ_equiv, hψ_right]
  -- Build reparametrized EmbeddedTorus e'
  let freq' : Fin 2 → ℝ := fun i => c_avg * freq i
  let e' : EmbeddedTorus ∞ 2 n M :=
    { param := fun θ => e.param (ψ_inv θ)
      smooth := e.smooth.comp hψinv_smooth
      periodic := fun θ k => by dsimp only; rw [hψinv_equiv, e.periodic]
      injModZ := fun θ₁ θ₂ hEq => by
        obtain ⟨k, hk⟩ := e.injModZ (ψ_inv θ₁) (ψ_inv θ₂) hEq
        have hsub : ψ_inv θ₁ = ψ_inv θ₂ + WithLp.toLp 2 (fun i => (k i : ℝ)) := by
          ext i; have hi := hk i
          simp only [WithLp.ofLp_add, Pi.add_apply]; linarith
        have hθ : θ₁ = θ₂ + WithLp.toLp 2 (fun i => (k i : ℝ)) := by
          have := congrArg ψ hsub
          rwa [hψ_right, hψ_equiv, hψ_right] at this
        refine ⟨k, fun i => ?_⟩
        rw [hθ]; simp
      immersion := fun θ => by
        have hcomp : fderiv ℝ (fun x => e.param (ψ_inv x)) θ =
            (fderiv ℝ e.param (ψ_inv θ)).comp (fderiv ℝ ψ_inv θ) :=
          fderiv_comp θ (e.smooth.differentiable (by simp) _) (hψinv_smooth.differentiable (by simp) θ)
        rw [hcomp]
        have hψinv_inj : Function.Injective (fderiv ℝ ψ_inv θ) := by
          have h1 : (fderiv ℝ ψ (ψ_inv θ)).comp (fderiv ℝ ψ_inv θ) = ContinuousLinearMap.id ℝ (Euc 2) := by
            have hc := fderiv_comp θ (hψ_smooth.differentiable (by simp) _)
              (hψinv_smooth.differentiable (by simp) θ)
            have hid : ψ ∘ ψ_inv = id := funext hψ_right
            rw [hid, fderiv_id] at hc
            exact hc.symm
          intro u₁ u₂ hEq
          have h2 := congrArg (fderiv ℝ ψ (ψ_inv θ)) hEq
          change ((fderiv ℝ ψ (ψ_inv θ)).comp (fderiv ℝ ψ_inv θ)) u₁ =
            ((fderiv ℝ ψ (ψ_inv θ)).comp (fderiv ℝ ψ_inv θ)) u₂ at h2
          rw [h1] at h2; exact h2
        exact (e.immersion (ψ_inv θ)).comp hψinv_inj
      subset_ambient := fun θ => e.subset_ambient (ψ_inv θ) }
  refine ⟨freq', isDiophantine_const_mul hdioph hc_avg_pos, e', ?_, ?_⟩
  · -- e'.carrier = T.carrier
    rw [← he_carr]
    ext x
    simp only [EmbeddedTorus.carrier, Set.mem_range, e']
    constructor
    · rintro ⟨θ, rfl⟩; exact ⟨ψ_inv θ, rfl⟩
    · rintro ⟨φ, rfl⟩; exact ⟨ψ φ, by rw [hψ_left]⟩
  · -- Exact ODE along freq' = c_avg • freq
    intro θ t
    set w' : Euc 2 := WithLp.toLp 2 freq'
    have hw'_eq : w' = c_avg • w_vec := by ext i; rfl
    set θ_t : Euc 2 := θ + t • w'
    set φ_t : Euc 2 := ψ_inv θ_t
    -- fderiv e.param φ_t w_vec = V (e.param φ_t)
    have hDe_w : fderiv ℝ e.param φ_t w_vec = V (e.param φ_t) := by
      have h1 := he_traj φ_t 0
      simp only [zero_smul, add_zero] at h1
      have h2 : HasDerivAt (fun s : ℝ => e.param (φ_t + s • w_vec)) (fderiv ℝ e.param φ_t w_vec) 0 := by
        have hl : HasDerivAt (fun s : ℝ => φ_t + s • w_vec) w_vec 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w_vec).const_add φ_t
        have hd := (e.smooth.differentiable (by simp) φ_t).hasFDerivAt
        have hc := (show HasFDerivAt e.param (fderiv ℝ e.param φ_t) (φ_t + (0 : ℝ) • w_vec) by
          simpa using hd).comp_hasDerivAt 0 hl
        simpa [Function.comp_def] using hc
      exact h2.unique h1
    -- fderiv ψ_inv θ_t w' = m (e.param φ_t) • w_vec
    have hDψinv_w' : fderiv ℝ ψ_inv θ_t w' = m (e.param φ_t) • w_vec := by
      have hDψ_w : fderiv ℝ ψ φ_t w_vec = (c_avg * f φ_t) • w_vec := by
        rw [(hψ_fd φ_t).fderiv]
        change w_vec + (fderiv ℝ v φ_t w_vec) • w_vec = _
        have hc := hv_cohom φ_t
        calc w_vec + (fderiv ℝ v φ_t w_vec) • w_vec
            = (1 + fderiv ℝ v φ_t w_vec) • w_vec := by rw [add_smul, one_smul]
          _ = (c_avg * f φ_t) • w_vec := by congr 1; linarith
      have hcomp_id : (fderiv ℝ ψ_inv θ_t).comp (fderiv ℝ ψ φ_t) = ContinuousLinearMap.id ℝ (Euc 2) := by
        have hc := fderiv_comp φ_t (hψinv_smooth.differentiable (by simp) (ψ φ_t))
          (hψ_smooth.differentiable (by simp) φ_t)
        have hid : ψ_inv ∘ ψ = id := funext hψ_left
        rw [hid, fderiv_id, hψ_right] at hc
        exact hc.symm
      have h1 : fderiv ℝ ψ_inv θ_t ((c_avg * f φ_t) • w_vec) = w_vec := by
        rw [← hDψ_w]
        exact congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L w_vec) hcomp_id
      rw [map_smul] at h1
      rw [hw'_eq, map_smul]
      have hme_ne : m (e.param φ_t) ≠ 0 := (hm_e_pos φ_t).ne'
      have h2 := congrArg (fun z : Euc 2 => m (e.param φ_t) • z) h1
      simp only [smul_smul, f] at h2
      have hcoef : m (e.param φ_t) * (c_avg * (m (e.param φ_t))⁻¹) = c_avg := by
        field_simp [hme_ne]
      rwa [hcoef] at h2
    -- Differentiate s ↦ e'.param (θ + s • w') at t
    have hl : HasDerivAt (fun s : ℝ => θ + s • w') w' t := by
      simpa using ((hasDerivAt_id t).smul_const w').const_add θ
    have hcomp1 := (hψinv_smooth.differentiable (by simp) θ_t).hasFDerivAt.comp_hasDerivAt t hl
    have hcomp2 := (e.smooth.differentiable (by simp) φ_t).hasFDerivAt.comp_hasDerivAt t hcomp1
    change HasDerivAt (e.param ∘ ψ_inv ∘ fun s => θ + s • w')
      (m (e.param φ_t) • V (e.param φ_t)) t
    exact hcomp2.congr_deriv (by rw [hDψinv_w', map_smul, hDe_w])

/-- Explicit Lipschitz bound for `stereo` on `unitSphere 4 ∩ {x₀ ≤ 7/8}`. -/
lemma stereo_lipschitzOn_sphere_cap :
    ∀ x ∈ {x : Euc 4 | x ∈ unitSphere 4 ∧ x.ofLp 0 ≤ 7 / 8},
    ∀ y ∈ {x : Euc 4 | x ∈ unitSphere 4 ∧ x.ofLp 0 ≤ 7 / 8},
      dist (stereo x) (stereo y) ≤ 400 * dist x y := by
  rintro x ⟨hx_sph, hx0⟩ y ⟨hy_sph, hy0⟩
  have h1mx : (1 : ℝ) / 8 ≤ 1 - x.ofLp 0 := by linarith
  have h1my : (1 : ℝ) / 8 ≤ 1 - y.ofLp 0 := by linarith
  have hx_le : ∀ i : Fin 4, |x.ofLp i| ≤ 1 := fun i => by
    have h1 : ‖x.ofLp i‖ ≤ ‖x‖ := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs, show ‖x‖ = 1 from hx_sph] at h1; exact h1
  have hy_le : ∀ i : Fin 4, |y.ofLp i| ≤ 1 := fun i => by
    have h1 : ‖y.ofLp i‖ ≤ ‖y‖ := PiLp.norm_apply_le y i
    rw [Real.norm_eq_abs, show ‖y‖ = 1 from hy_sph] at h1; exact h1
  have hcoord : ∀ k : Fin 3, |(stereo x - stereo y).ofLp k| ≤ 192 * ‖x - y‖ := by
    intro k
    have hkx : (stereo x).ofLp k = x.ofLp k.succ / (1 - x.ofLp 0) := by fin_cases k <;> rfl
    have hky : (stereo y).ofLp k = y.ofLp k.succ / (1 - y.ofLp 0) := by fin_cases k <;> rfl
    change |(stereo x).ofLp k - (stereo y).ofLp k| ≤ 192 * ‖x - y‖
    rw [hkx, hky]
    have h1mx_pos : 0 < 1 - x.ofLp 0 := by linarith
    have h1my_pos : 0 < 1 - y.ofLp 0 := by linarith
    have hsub : x.ofLp k.succ / (1 - x.ofLp 0) - y.ofLp k.succ / (1 - y.ofLp 0) =
        ((x.ofLp k.succ - y.ofLp k.succ) * (1 - y.ofLp 0) +
          y.ofLp k.succ * (x.ofLp 0 - y.ofLp 0)) / ((1 - x.ofLp 0) * (1 - y.ofLp 0)) := by
      field_simp [h1mx_pos.ne', h1my_pos.ne']; ring
    rw [hsub, abs_div, abs_of_pos (a := (1 - x.ofLp 0) * (1 - y.ofLp 0)) (mul_pos h1mx_pos h1my_pos)]
    have hden : (1 : ℝ) / 64 ≤ (1 - x.ofLp 0) * (1 - y.ofLp 0) := by nlinarith
    have h1my_le : |1 - y.ofLp 0| ≤ 2 := by
      have := abs_le.mp (hy_le 0); rw [abs_le]; constructor <;> linarith
    have hdiff_k : |x.ofLp k.succ - y.ofLp k.succ| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) k.succ
    have hdiff_0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    have hnum : |(x.ofLp k.succ - y.ofLp k.succ) * (1 - y.ofLp 0) +
        y.ofLp k.succ * (x.ofLp 0 - y.ofLp 0)| ≤ 3 * ‖x - y‖ := by
      calc _ ≤ |(x.ofLp k.succ - y.ofLp k.succ) * (1 - y.ofLp 0)| +
              |y.ofLp k.succ * (x.ofLp 0 - y.ofLp 0)| := abs_add_le _ _
        _ = |x.ofLp k.succ - y.ofLp k.succ| * |1 - y.ofLp 0| +
              |y.ofLp k.succ| * |x.ofLp 0 - y.ofLp 0| := by rw [abs_mul, abs_mul]
        _ ≤ ‖x - y‖ * 2 + 1 * ‖x - y‖ := by gcongr; exact hy_le k.succ
        _ = 3 * ‖x - y‖ := by ring
    rw [div_le_iff₀ (mul_pos h1mx_pos h1my_pos)]
    calc _ ≤ 3 * ‖x - y‖ := hnum
      _ = 192 * ‖x - y‖ * (1 / 64) := by ring
      _ ≤ 192 * ‖x - y‖ * ((1 - x.ofLp 0) * (1 - y.ofLp 0)) := by gcongr
  rw [dist_eq_norm, dist_eq_norm]
  have hsq : ‖stereo x - stereo y‖ ^ 2 ≤ (400 * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have h0sq : (stereo x - stereo y).ofLp 0 ^ 2 ≤ (192 * ‖x - y‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
    have h1sq : (stereo x - stereo y).ofLp 1 ^ 2 ≤ (192 * ‖x - y‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
    have h2sq : (stereo x - stereo y).ofLp 2 ^ 2 ≤ (192 * ‖x - y‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcoord 2) 2
    nlinarith [norm_nonneg (x - y)]
  nlinarith [norm_nonneg (stereo x - stereo y), norm_nonneg (x - y)]

/-- Lipschitz image bound for `Metric.hausdorffDist` on nonempty compact sets. -/
lemma hausdorffDist_image_le_of_lipschitzOn {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {f : α → β} {K A B : Set α} {L : ℝ} (hL : 0 ≤ L)
    (hA_ne : A.Nonempty) (hB_ne : B.Nonempty)
    (hA_sub : A ⊆ K) (hB_sub : B ⊆ K) (hA_comp : IsCompact A) (hB_comp : IsCompact B)
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) ≤ L * dist x y) :
    Metric.hausdorffDist (f '' A) (f '' B) ≤ L * Metric.hausdorffDist A B := by
  have hhd_nn : 0 ≤ Metric.hausdorffDist A B := Metric.hausdorffDist_nonneg
  have hA_bdd : Bornology.IsBounded A := hA_comp.isBounded
  have hB_bdd : Bornology.IsBounded B := hB_comp.isBounded
  -- Prove ≤ L * (hausdorffDist A B + ε) for every ε > 0, then let ε → 0
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ : ℝ := ε / (L + 1)
  have hδ : 0 < δ := by positivity
  have hmem_le : Metric.hausdorffDist (f '' A) (f '' B) ≤ L * (Metric.hausdorffDist A B + δ) := by
    refine Metric.hausdorffDist_le_of_mem_dist (by positivity) ?_ ?_
    · rintro _ ⟨x, hxA, rfl⟩
      have hinf : Metric.infDist x B < Metric.hausdorffDist A B + δ := by
        have h1 : Metric.infDist x B ≤ Metric.hausdorffDist A B :=
          Metric.infDist_le_hausdorffDist_of_mem hxA
            (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hB_ne hA_bdd hB_bdd)
        linarith
      obtain ⟨y, hyB, hxy⟩ := (Metric.infDist_lt_iff hB_ne).mp hinf
      exact ⟨f y, ⟨y, hyB, rfl⟩, (hf x (hA_sub hxA) y (hB_sub hyB)).trans
        (mul_le_mul_of_nonneg_left hxy.le hL)⟩
    · rintro _ ⟨y, hyB, rfl⟩
      have hinf : Metric.infDist y A < Metric.hausdorffDist A B + δ := by
        have h1 : Metric.infDist y A ≤ Metric.hausdorffDist B A :=
          Metric.infDist_le_hausdorffDist_of_mem hyB
            (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hB_ne hA_ne hB_bdd hA_bdd)
        rw [Metric.hausdorffDist_comm] at h1
        linarith
      obtain ⟨x, hxA, hyx⟩ := (Metric.infDist_lt_iff hA_ne).mp hinf
      exact ⟨f x, ⟨x, hxA, rfl⟩, (hf y (hB_sub hyB) x (hA_sub hxA)).trans
        (mul_le_mul_of_nonneg_left hyx.le hL)⟩
  have hLδ : L * δ ≤ ε := by
    dsimp only [δ]
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Hausdorff convergence transfers under `stereoTorus` for tori in `S³ ∩ {x₀ ≤ 7/8}`. -/
theorem stereoTorus_hausdorff_tendsto
    {T_seq : ℕ → EmbeddedTorus ∞ 2 4 (unitSphere 4)}
    {T_inf : EmbeddedTorus ∞ 2 4 (unitSphere 4)}
    (hseq_cap : ∀ n θ, ((T_seq n).param θ).ofLp 0 ≤ 7 / 8)
    (hinf_cap : ∀ θ, (T_inf.param θ).ofLp 0 ≤ 7 / 8)
    (hdom_seq : ∀ n θ, (T_seq n).param θ ∈ stereoDomain)
    (hdom_inf : ∀ θ, T_inf.param θ ∈ stereoDomain)
    (htend : Tendsto (fun n => Metric.hausdorffDist (T_seq n).carrier T_inf.carrier) atTop (nhds 0)) :
    Tendsto (fun n => Metric.hausdorffDist
      (stereoTorus (T_seq n) (hdom_seq n)).carrier (stereoTorus T_inf hdom_inf).carrier)
      atTop (nhds 0) := by
  let K_cap : Set (Euc 4) := {x | x ∈ unitSphere 4 ∧ x.ofLp 0 ≤ 7 / 8}
  refine squeeze_zero (fun _ => Metric.hausdorffDist_nonneg) (fun n => ?_)
    (by simpa using htend.const_mul (400 : ℝ))
  rw [stereoTorus_carrier, stereoTorus_carrier]
  exact hausdorffDist_image_le_of_lipschitzOn (K := K_cap) (by norm_num)
    ⟨(T_seq n).param 0, 0, rfl⟩ ⟨T_inf.param 0, 0, rfl⟩
    (by rintro _ ⟨θ, rfl⟩; exact ⟨(T_seq n).subset_ambient θ, hseq_cap n θ⟩)
    (by rintro _ ⟨θ, rfl⟩; exact ⟨T_inf.subset_ambient θ, hinf_cap θ⟩)
    (T_seq n).isCompact_carrier T_inf.isCompact_carrier stereo_lipschitzOn_sphere_cap

/-- Complete stereographic reduction of the `ℝ³` half of `Theorem 1.1(c)` to the `S³` half
for `hopfPolyField c` (with all tori staying inside the sphere cap `{x₀ ≤ 7/8}`). -/
theorem theorem_1_1_c_R3_of_S3 (c : ℝ)
    (T_seq : ℕ → EmbeddedTorus ∞ 2 4 (unitSphere 4))
    (T_inf : EmbeddedTorus ∞ 2 4 (unitSphere 4))
    (hseq_cap : ∀ n θ, ((T_seq n).param θ).ofLp 0 ≤ 7 / 8)
    (hinf_cap : ∀ θ, (T_inf.param θ).ofLp 0 ≤ 7 / 8)
    (hTinf_inv : IsInvariantSet (hopfPolyField c).eval (unitSphere 4) T_inf.carrier)
    (hdisj : ∀ m n : ℕ, m ≠ n → Disjoint (T_seq m).carrier (T_seq n).carrier)
    (hdist : Tendsto (fun n => Metric.hausdorffDist (T_seq n).carrier T_inf.carrier) atTop (nhds 0))
    (hconj : ∀ n : ℕ, SmoothlyConjToDiophantineFlow (hopfPolyField c).eval (T_seq n))
    (hnhi : ∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting (hopfPolyField c).eval (T_seq n) j) :
    ∃ (P : PolyVectorField 3), NowhereZeroOn P.eval Set.univ ∧
      ∃ (T : ℕ → EmbeddedTorus ∞ 2 3 Set.univ)
        (T_inf' : EmbeddedTorus ∞ 2 3 Set.univ)
        (K : Set (Euc 3)),
        IsCompact K ∧
        T_inf'.carrier ⊆ K ∧
        (∀ n : ℕ, (T n).carrier ⊆ K) ∧
        IsInvariantSet P.eval Set.univ T_inf'.carrier ∧
        (∀ m n : ℕ, m ≠ n → Disjoint (T m).carrier (T n).carrier) ∧
        Tendsto (fun n => Metric.hausdorffDist (T n).carrier T_inf'.carrier) atTop (nhds 0) ∧
        (∀ n : ℕ, SmoothlyConjToDiophantineFlow P.eval (T n)) ∧
        (∀ n : ℕ, ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting P.eval (T n) j) := by
  let Q := hopfPolyField c
  have hdom_seq : ∀ n θ, (T_seq n).param θ ∈ stereoDomain := fun n θ =>
    lt_of_le_of_lt (hseq_cap n θ) (by norm_num)
  have hdom_inf : ∀ θ, T_inf.param θ ∈ stereoDomain := fun θ =>
    lt_of_le_of_lt (hinf_cap θ) (by norm_num)
  let K_sph : Set (Euc 4) := {x | x ∈ unitSphere 4 ∧ x.ofLp 0 ≤ 7 / 8}
  have hK_sph_eq : K_sph = Metric.sphere (0 : Euc 4) 1 ∩
      {x : Euc 4 | (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ) x ≤ (7 / 8 : ℝ)} := by
    ext x; simp [K_sph, unitSphere]
  have hK_sph_comp : IsCompact K_sph := by
    rw [hK_sph_eq]
    exact (isCompact_sphere (0 : Euc 4) 1).inter_right
      (isClosed_le (EuclideanSpace.proj (0 : Fin 4) : Euc 4 →L[ℝ] ℝ).continuous continuous_const)
  have hK_sph_dom : K_sph ⊆ stereoDomain := fun x hx => lt_of_le_of_lt hx.2 (by norm_num)
  let K : Set (Euc 3) := stereo '' K_sph
  have hK_comp : IsCompact K :=
    hK_sph_comp.image_of_continuousOn (contDiffOn_stereo.continuousOn.mono hK_sph_dom)
  refine ⟨stereoPolyField Q, stereoHopfPolyField_nowhereZero c,
    fun n => stereoTorus (T_seq n) (hdom_seq n), stereoTorus T_inf hdom_inf, K,
    hK_comp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- T_inf'.carrier ⊆ K
    rw [stereoTorus_carrier]
    exact Set.image_mono (by rintro _ ⟨θ, rfl⟩; exact ⟨T_inf.subset_ambient θ, hinf_cap θ⟩)
  · -- (T n).carrier ⊆ K
    intro n
    rw [stereoTorus_carrier]
    exact Set.image_mono (by rintro _ ⟨θ, rfl⟩; exact ⟨(T_seq n).subset_ambient θ, hseq_cap n θ⟩)
  · -- IsInvariantSet (stereoPolyField Q).eval Set.univ T_inf'.carrier
    rw [stereoTorus_carrier]
    exact stereoPolyField_isInvariantSet T_inf.isCompact_carrier
      (by rintro _ ⟨θ, rfl⟩; exact hdom_inf θ) hTinf_inv
  · -- Pairwise disjointness
    intro m n hmn
    exact stereoTorus_disjoint (T_seq m) (T_seq n) (hdom_seq m) (hdom_seq n) (hdisj m n hmn)
  · -- Hausdorff convergence
    exact stereoTorus_hausdorff_tendsto hseq_cap hinf_cap hdom_seq hdom_inf hdist
  · -- SmoothlyConjToDiophantineFlow for stereoPolyField Q
    intro n
    have hpull := stereoPullback_smoothlyConjToDiophantineFlow (T_seq n) (hdom_seq n) (hconj n)
    have hrew : (stereoPolyField Q).eval = fun u => stereoMult Q u • stereoPullback Q u :=
      funext (stereoPolyField_eq_mul_pullback Q)
    rw [hrew]
    exact timeReparam_smoothlyConjToDiophantineFlow (stereoMult_contDiff Q)
      (stereoTorus (T_seq n) (hdom_seq n)) (fun u _ => stereoMult_pos Q u) hpull
  · -- ∀ j ≥ 1, IsAbsJNormallyAttracting for stereoPolyField Q
    intro n j hj
    exact stereoPolyField_isAbsJNormallyAttracting_all (hopfPolyField_tangent c)
      (T_seq n) (hdom_seq n) (hnhi n) j hj

/-! ### Part 2: Generic `2π`-suspension to Diophantine conjugacy and normal hyperbolicity -/

/-- Return-time Birkhoff cocycle `retCocycle τ α k u` over `ℤ`:
`retCocycle τ α 0 u = 0`, `retCocycle τ α (k + 1) u = retCocycle τ α k u + τ (u + k * α)`. -/
def retCocycle (τ : ℝ → ℝ) (α : ℝ) (k : ℤ) (u : ℝ) : ℝ :=
  match k with
  | Int.ofNat n => ∑ i ∈ Finset.range n, τ (u + (i : ℝ) * α)
  | Int.negSucc n => -∑ i ∈ Finset.range (n + 1), τ (u - ((i + 1 : ℕ) : ℝ) * α)

lemma retCocycle_zero (τ : ℝ → ℝ) (α u : ℝ) : retCocycle τ α 0 u = 0 := by
  simp [retCocycle]

lemma retCocycle_succ (τ : ℝ → ℝ) (α : ℝ) (k : ℤ) (u : ℝ) :
    retCocycle τ α (k + 1) u = retCocycle τ α k u + τ (u + (k : ℝ) * α) := by
  cases k with
  | ofNat n =>
    change retCocycle τ α (Int.ofNat (n + 1)) u = retCocycle τ α (Int.ofNat n) u + τ (u + (n : ℝ) * α)
    simp only [retCocycle, Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change retCocycle τ α (Int.ofNat 0) u = retCocycle τ α (Int.negSucc 0) u + τ (u + ((-1 : ℤ) : ℝ) * α)
      simp only [retCocycle, Finset.range_zero, Finset.sum_empty, Finset.range_one,
        Finset.sum_singleton, zero_add, Nat.cast_one, one_mul, Int.cast_neg, Int.cast_one, neg_mul]
      ring_nf
    | succ m =>
      have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [h1]
      simp only [retCocycle, Finset.sum_range_succ]
      have hcast : u + ((Int.negSucc (m + 1) : ℤ) : ℝ) * α = u - ((m + 1 + 1 : ℕ) : ℝ) * α := by
        rw [Int.cast_negSucc]; push_cast; ring
      rw [hcast]; ring

lemma retCocycle_cohom {τ v : ℝ → ℝ} {α τbar : ℝ}
    (hcohom : ∀ u : ℝ, v (u + α) - v u = τ u - τbar) (k : ℤ) (u : ℝ) :
    v (u + (k : ℝ) * α) - v u = retCocycle τ α k u - (k : ℝ) * τbar := by
  induction k using Int.induction_on with
  | zero => simp [retCocycle_zero]
  | succ n ih =>
    have hstep := hcohom (u + (n : ℝ) * α)
    rw [show u + ((n + 1 : ℤ) : ℝ) * α = (u + (n : ℝ) * α) + α by push_cast; ring]
    rw [retCocycle_succ]
    push_cast at ih ⊢
    linarith
  | pred n ih =>
    have hstep := hcohom (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * α)
    have h1 : (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * α) + α = u + ((-(n : ℤ) : ℤ) : ℝ) * α := by
      push_cast; ring
    rw [h1] at hstep
    have hsucc := retCocycle_succ τ α (-(n : ℤ) - 1) u
    rw [show (-(n : ℤ) - 1 : ℤ) + 1 = -(n : ℤ) by omega] at hsucc
    push_cast at hstep hsucc ih ⊢
    linarith

lemma suspension_retCocycle {n : ℕ} {E : ℝ × ℝ → Euc n} {τ : ℝ → ℝ} {α : ℝ}
    (hE_ret : ∀ t u, E (t + τ u, u) = E (t, u + α)) (k : ℤ) (t u : ℝ) :
    E (t + retCocycle τ α k u, u) = E (t, u + (k : ℝ) * α) := by
  induction k using Int.induction_on generalizing t with
  | zero => simp [retCocycle_zero]
  | succ n ih =>
    rw [retCocycle_succ,
      show t + (retCocycle τ α (n : ℤ) u + τ (u + ((n : ℤ) : ℝ) * α)) =
        (t + τ (u + ((n : ℤ) : ℝ) * α)) + retCocycle τ α (n : ℤ) u by ring,
      ih (t + τ (u + ((n : ℤ) : ℝ) * α))]
    have h1 : E (t + τ (u + ((n : ℤ) : ℝ) * α), u + ((n : ℤ) : ℝ) * α) =
        E (t, (u + ((n : ℤ) : ℝ) * α) + α) := hE_ret t (u + ((n : ℤ) : ℝ) * α)
    have h2 : u + ((n + 1 : ℤ) : ℝ) * α = (u + ((n : ℤ) : ℝ) * α) + α := by push_cast; ring
    rw [h2]; exact h1
  | pred n ih =>
    have hsucc := retCocycle_succ τ α (-(n : ℤ) - 1) u
    rw [show (-(n : ℤ) - 1 : ℤ) + 1 = -(n : ℤ) by omega] at hsucc
    set s : ℝ := t - τ (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * α)
    have ht_eq : t + retCocycle τ α (-(n : ℤ) - 1) u = s + retCocycle τ α (-(n : ℤ)) u := by
      dsimp only [s]; linarith
    rw [ht_eq, ih s]
    have h1 : (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * α) + α = u + ((-(n : ℤ) : ℤ) : ℝ) * α := by
      push_cast; ring
    have hret := hE_ret s (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * α)
    rw [h1] at hret
    have hs_eq : s + τ (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * α) = t := by dsimp only [s]; ring
    rw [hs_eq] at hret
    exact hret.symm

/-- Generic suspension theorem: if `E : ℝ × ℝ → Euc n` is a `C^∞` immersion parametrizing
`T.carrier` along trajectories of `V` (`∂_t E(t, u) = V(E(t, u))`), `1`-periodic in `u`,
with `C^∞` positive `1`-periodic return time `τ`, exact return conjugacy
`E(t + τ u, u) = E(t, u + α)` for Diophantine `α`, and injectivity on the fundamental domain
`0 ≤ t < τ u`, then `SmoothlyConjToDiophantineFlow V T` holds! -/
theorem smoothlyConjToDiophantineFlow_of_return_conj
    {r : WithTop ℕ∞} {n : ℕ} {M : Set (Euc n)}
    {V : Euc n → Euc n} (T : EmbeddedTorus r 2 n M)
    {α M₀ : ℝ} (hM₀ : 1 ≤ M₀) (hdioph : IsDioph1D M₀ α)
    {τ : ℝ → ℝ} (hτ_cd : ContDiff ℝ ∞ τ) (hτ_per : ∀ u, τ (u + 1) = τ u) (hτ_pos : ∀ u, 0 < τ u)
    {E : ℝ × ℝ → Euc n} (hE_cd : ContDiff ℝ ∞ E)
    (hE_ode : ∀ t u, HasDerivAt (fun s => E (s, u)) (V (E (t, u))) t)
    (hE_per : ∀ t u, E (t, u + 1) = E (t, u))
    (hE_ret : ∀ t u, E (t + τ u, u) = E (t, u + α))
    (hE_range : Set.range E = T.carrier)
    (hE_imm : ∀ p : ℝ × ℝ, Function.Injective (fderiv ℝ E p))
    (hE_inj : ∀ t₁ u₁ t₂ u₂ : ℝ,
      0 ≤ t₁ → t₁ < τ u₁ → 0 ≤ t₂ → t₂ < τ u₂ →
      E (t₁, u₁) = E (t₂, u₂) → t₁ = t₂ ∧ ∃ m : ℤ, u₁ - u₂ = (m : ℝ)) :
    SmoothlyConjToDiophantineFlow V T := by
  -- Positive lower bound τ_min > 0 on τ
  have hτ_min_ex : ∃ τ_min > (0 : ℝ), ∀ u : ℝ, τ_min ≤ τ u := by
    obtain ⟨u₀, _, hu₀_min⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ hτ_cd.continuous.continuousOn
    refine ⟨τ u₀, hτ_pos u₀, fun u => ?_⟩
    let k : ℤ := ⌊u⌋
    have hu_mem : u - (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le u), le_of_lt (by linarith [Int.lt_floor_add_one u])⟩
    have hshift : τ u = τ (u - (k : ℝ)) := by
      have := periodic_add_int hτ_per (u - (k : ℝ)) k
      simpa [sub_add_cancel] using this
    rw [hshift]; exact hu₀_min hu_mem
  obtain ⟨τ_min, hτ_min_pos, hτ_ge⟩ := hτ_min_ex
  set τbar : ℝ := ∫ u in (0 : ℝ)..1, τ u
  have hτbar_pos : 0 < τbar := by
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      intervalIntegrable_const (hτ_cd.continuous.intervalIntegrable 0 1) (fun u _ => hτ_ge u)
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hle
    exact lt_of_lt_of_le hτ_min_pos hle
  -- Solve 1D smooth cohomological equation v(u + α) - v(u) = τ(u) - τbar
  obtain ⟨v, hv_per, hv_smooth, hv_cohom⟩ :=
    exists_smooth_cohomological_1D hM₀ hdioph hτ_per hτ_cd
  have hv_cohom' : ∀ u : ℝ, v (u + α) - v u = τ u - τbar := hv_cohom
  -- Define A : Euc 2 → ℝ × ℝ by A(θ₀, θ₁) = (τbar * θ₀ - v(θ₁ - α θ₀), θ₁ - α θ₀)
  let A : Euc 2 → ℝ × ℝ := fun θ =>
    (τbar * θ.ofLp 0 - v (θ.ofLp 1 - α * θ.ofLp 0), θ.ofLp 1 - α * θ.ofLp 0)
  have hA_smooth : ContDiff ℝ ∞ A := by
    have hp0 : ContDiff ℝ ∞ (fun θ : Euc 2 => θ.ofLp 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
    have hp1 : ContDiff ℝ ∞ (fun θ : Euc 2 => θ.ofLp 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff
    have hu : ContDiff ℝ ∞ (fun θ : Euc 2 => θ.ofLp 1 - α * θ.ofLp 0) :=
      hp1.sub (contDiff_const.mul hp0)
    exact ((contDiff_const.mul hp0).sub (hv_smooth.comp hu)).prodMk hu
  have hA_surj : Function.Surjective A := by
    rintro ⟨t, u⟩
    refine ⟨WithLp.toLp 2 ![(t + v u) / τbar, u + α * ((t + v u) / τbar)], ?_⟩
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_right]
    ext
    · dsimp only; field_simp [hτbar_pos.ne']; ring
    · rfl
  have hA_imm : ∀ θ : Euc 2, Function.Injective (fderiv ℝ A θ) := by
    intro θ
    let p0 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hp0 : HasFDerivAt (fun x : Euc 2 => x.ofLp 0) p0 θ := p0.hasFDerivAt
    have hp1 : HasFDerivAt (fun x : Euc 2 => x.ofLp 1) p1 θ := p1.hasFDerivAt
    let Lu : Euc 2 →L[ℝ] ℝ := p1 - α • p0
    have hu_fd : HasFDerivAt (fun x : Euc 2 => x.ofLp 1 - α * x.ofLp 0) Lu θ :=
      hp1.sub (hp0.const_mul α)
    have hv_fd : HasFDerivAt (fun x : Euc 2 => v (x.ofLp 1 - α * x.ofLp 0))
        (deriv v (θ.ofLp 1 - α * θ.ofLp 0) • Lu) θ := by
      have h1 := ((hv_smooth.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt θ hu_fd
      change HasFDerivAt (v ∘ fun x : Euc 2 => x.ofLp 1 - α * x.ofLp 0) _ θ
      simpa using h1
    have hA_fd : HasFDerivAt A
        ((τbar • p0 - deriv v (θ.ofLp 1 - α * θ.ofLp 0) • Lu).prod Lu) θ :=
      ((hp0.const_mul τbar).sub hv_fd).prodMk hu_fd
    rw [hA_fd.fderiv]
    intro w₁ w₂ hEq
    have h2 : Lu w₁ = Lu w₂ := congrArg Prod.snd hEq
    have h1 : τbar * w₁.ofLp 0 - deriv v (θ.ofLp 1 - α * θ.ofLp 0) * Lu w₁ =
        τbar * w₂.ofLp 0 - deriv v (θ.ofLp 1 - α * θ.ofLp 0) * Lu w₂ := congrArg Prod.fst hEq
    have hw0 : w₁.ofLp 0 = w₂.ofLp 0 := by
      rw [h2] at h1
      have hmul : τbar * w₁.ofLp 0 = τbar * w₂.ofLp 0 := by linarith
      exact mul_left_cancel₀ hτbar_pos.ne' hmul
    have hw1 : w₁.ofLp 1 = w₂.ofLp 1 := by
      have hLu1 : Lu w₁ = w₁.ofLp 1 - α * w₁.ofLp 0 := rfl
      have hLu2 : Lu w₂ = w₂.ofLp 1 - α * w₂.ofLp 0 := rfl
      rw [hLu1, hLu2, hw0] at h2
      linarith
    ext i; fin_cases i <;> assumption
  -- Helper: every (t, u) shifts to fundamental domain 0 ≤ t' < τ u'
  have hfund_shift : ∀ t u : ℝ, ∃ k : ℤ,
      0 ≤ t - retCocycle τ α k u ∧ t - retCocycle τ α k u < τ (u + (k : ℝ) * α) := by
    intro t u
    -- Show retCocycle τ α k u ≥ k * τ_min for k ≥ 0 and ≤ k * τ_min for k ≤ 0
    have hgrow_pos : ∀ n : ℕ, (n : ℝ) * τ_min ≤ retCocycle τ α (n : ℤ) u := by
      intro n
      induction n with
      | zero => simp [retCocycle_zero]
      | succ n ih =>
        have h1 := retCocycle_succ τ α (n : ℤ) u
        have h2 := hτ_ge (u + (n : ℝ) * α)
        push_cast at h1 ⊢; linarith
    have hgrow_neg : ∀ n : ℕ, retCocycle τ α (-(n : ℤ)) u ≤ -((n : ℝ) * τ_min) := by
      intro n
      induction n with
      | zero => simp [retCocycle_zero]
      | succ n ih =>
        have h1 := retCocycle_succ τ α (-(n : ℤ) - 1) u
        rw [show (-(n : ℤ) - 1 : ℤ) + 1 = -(n : ℤ) by omega] at h1
        have h2 := hτ_ge (u + ((-(n : ℤ) - 1 : ℤ) : ℝ) * α)
        have h3 : (-((n + 1 : ℕ) : ℤ)) = -(n : ℤ) - 1 := by omega
        rw [h3]; push_cast; linarith
    -- Find integer k₀ with retCocycle τ α k₀ u ≤ t, and k₁ with t < retCocycle τ α k₁ u
    set N : ℕ := Nat.ceil (|t| / τ_min) + 1
    have hN_gt : |t| < (N : ℝ) * τ_min := by
      have h1 : |t| / τ_min ≤ (Nat.ceil (|t| / τ_min) : ℝ) := Nat.le_ceil _
      have h2 : |t| / τ_min < (N : ℝ) := by simp only [N, Nat.cast_add, Nat.cast_one]; linarith
      exact (div_lt_iff₀ hτ_min_pos).mp h2
    have hlo : retCocycle τ α (-(N : ℤ)) u ≤ t := by
      have := hgrow_neg N; linarith [neg_abs_le t]
    have hhi : t < retCocycle τ α (N : ℤ) u := by
      have := hgrow_pos N; linarith [le_abs_self t]
    -- Let m be the least ℕ such that t < retCocycle τ α (-(N : ℤ) + m) u
    have hex_m : ∃ m : ℕ, t < retCocycle τ α (-(N : ℤ) + (m : ℤ)) u := by
      refine ⟨2 * N, ?_⟩
      have h2N : -(N : ℤ) + ((2 * N : ℕ) : ℤ) = (N : ℤ) := by omega
      rw [h2N]; exact hhi
    let m : ℕ := Nat.find hex_m
    have hm_gt : t < retCocycle τ α (-(N : ℤ) + (m : ℤ)) u := Nat.find_spec hex_m
    have hm_pos : 1 ≤ m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := by omega
      rw [hm0] at hm_gt; simp at hm_gt; linarith
    let k : ℤ := -(N : ℤ) + ((m - 1 : ℕ) : ℤ)
    have hk_le : retCocycle τ α k u ≤ t := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex_m (by omega : m - 1 < m) hlt
    have hk1_eq : k + 1 = -(N : ℤ) + (m : ℤ) := by dsimp only [k]; omega
    have hk1_gt : t < retCocycle τ α (k + 1) u := by rwa [hk1_eq]
    rw [retCocycle_succ] at hk1_gt
    exact ⟨k, by linarith, by linarith⟩
  -- Build EmbeddedTorus e with e.param = E ∘ A
  let e : EmbeddedTorus ∞ 2 n M :=
    { param := fun θ => E (A θ)
      smooth := hE_cd.comp hA_smooth
      periodic := fun θ k => by
        dsimp only
        -- First shift by k 1 (in second coordinate), then by k 0 (in first coordinate)
        have hstep1 : E (A (θ + WithLp.toLp 2 (fun i => (k i : ℝ)))) =
            E (τbar * (θ.ofLp 0 + (k 0 : ℝ)) - v (θ.ofLp 1 - α * (θ.ofLp 0 + (k 0 : ℝ))),
              θ.ofLp 1 - α * (θ.ofLp 0 + (k 0 : ℝ))) := by
          simp only [A, WithLp.ofLp_add, Pi.add_apply]
          have harg : θ.ofLp 1 + (k 1 : ℝ) - α * (θ.ofLp 0 + (k 0 : ℝ)) =
              (θ.ofLp 1 - α * (θ.ofLp 0 + (k 0 : ℝ))) + (k 1 : ℝ) := by ring
          rw [harg, periodic_add_int hv_per]
          exact periodic_add_int (f := fun u => E (τbar * (θ.ofLp 0 + (k 0 : ℝ)) -
            v (θ.ofLp 1 - α * (θ.ofLp 0 + (k 0 : ℝ))), u)) (fun u => hE_per _ u) _ (k 1)
        rw [hstep1]
        set u' : ℝ := θ.ofLp 1 - α * (θ.ofLp 0 + (k 0 : ℝ))
        have hcoc := retCocycle_cohom hv_cohom' (k 0) u'
        have hu'_shift : u' + (k 0 : ℝ) * α = θ.ofLp 1 - α * θ.ofLp 0 := by dsimp only [u']; ring
        rw [hu'_shift] at hcoc
        have ht_eq : τbar * (θ.ofLp 0 + (k 0 : ℝ)) - v u' =
            (τbar * θ.ofLp 0 - v (θ.ofLp 1 - α * θ.ofLp 0)) + retCocycle τ α (k 0) u' := by
          linarith
        rw [ht_eq, suspension_retCocycle hE_ret (k 0), hu'_shift]
      injModZ := fun θ₁ θ₂ hEq => by
        set t₁ : ℝ := (A θ₁).1; set u₁ : ℝ := (A θ₁).2
        set t₂ : ℝ := (A θ₂).1; set u₂ : ℝ := (A θ₂).2
        obtain ⟨k₁, hk1_lo, hk1_hi⟩ := hfund_shift t₁ u₁
        obtain ⟨k₂, hk2_lo, hk2_hi⟩ := hfund_shift t₂ u₂
        have hE1 : E (t₁ - retCocycle τ α k₁ u₁, u₁ + (k₁ : ℝ) * α) = E (t₁, u₁) := by
          have := suspension_retCocycle hE_ret k₁ (t₁ - retCocycle τ α k₁ u₁) u₁
          simpa [sub_add_cancel] using this.symm
        have hE2 : E (t₂ - retCocycle τ α k₂ u₂, u₂ + (k₂ : ℝ) * α) = E (t₂, u₂) := by
          have := suspension_retCocycle hE_ret k₂ (t₂ - retCocycle τ α k₂ u₂) u₂
          simpa [sub_add_cancel] using this.symm
        have hEq' : E (t₁ - retCocycle τ α k₁ u₁, u₁ + (k₁ : ℝ) * α) =
            E (t₂ - retCocycle τ α k₂ u₂, u₂ + (k₂ : ℝ) * α) := by
          rw [hE1, hE2]; exact hEq
        obtain ⟨ht_eq, m, hm_eq⟩ := hE_inj _ _ _ _ hk1_lo hk1_hi hk2_lo hk2_hi hEq'
        have hv1 := retCocycle_cohom hv_cohom' k₁ u₁
        have hv2 := retCocycle_cohom hv_cohom' k₂ u₂
        have hv_eq : v (u₁ + (k₁ : ℝ) * α) = v (u₂ + (k₂ : ℝ) * α) := by
          have h1 : u₁ + (k₁ : ℝ) * α = (u₂ + (k₂ : ℝ) * α) + (m : ℝ) := by linarith
          rw [h1, periodic_add_int hv_per]
        have hθ0 : θ₁.ofLp 0 - θ₂.ofLp 0 = ((k₁ - k₂ : ℤ) : ℝ) := by
          have h1 : t₁ - retCocycle τ α k₁ u₁ = τbar * (θ₁.ofLp 0 - (k₁ : ℝ)) - v (u₁ + (k₁ : ℝ) * α) := by
            have ht1 : t₁ = τbar * θ₁.ofLp 0 - v u₁ := rfl
            linarith
          have h2 : t₂ - retCocycle τ α k₂ u₂ = τbar * (θ₂.ofLp 0 - (k₂ : ℝ)) - v (u₂ + (k₂ : ℝ) * α) := by
            have ht2 : t₂ = τbar * θ₂.ofLp 0 - v u₂ := rfl
            linarith
          rw [h1, h2, hv_eq] at ht_eq
          have hmul : τbar * (θ₁.ofLp 0 - (k₁ : ℝ)) = τbar * (θ₂.ofLp 0 - (k₂ : ℝ)) := by linarith
          have heq0 := mul_left_cancel₀ hτbar_pos.ne' hmul
          push_cast; linarith
        have hθ1 : θ₁.ofLp 1 - θ₂.ofLp 1 = (m : ℝ) := by
          dsimp only [u₁, u₂, A] at hm_eq
          push_cast at hθ0
          have hα : α * (θ₁.ofLp 0 - θ₂.ofLp 0) = α * ((k₁ : ℝ) - (k₂ : ℝ)) := by rw [hθ0]
          linarith
        refine ⟨![k₁ - k₂, m], fun i => ?_⟩
        fin_cases i
        · exact hθ0
        · exact hθ1
      immersion := fun θ => by
        have hcomp : fderiv ℝ (fun x => E (A x)) θ = (fderiv ℝ E (A θ)).comp (fderiv ℝ A θ) :=
          fderiv_comp θ (hE_cd.differentiable (by simp) _) (hA_smooth.differentiable (by simp) θ)
        rw [hcomp]
        exact (hE_imm (A θ)).comp (hA_imm θ)
      subset_ambient := fun θ => by
        have hmem : E (A θ) ∈ T.carrier := hE_range ▸ ⟨A θ, rfl⟩
        rcases hmem with ⟨θ', hθ'⟩
        rw [← hθ']; exact T.subset_ambient θ' }
  -- Verify frequency vector freq = ![1 / τbar, α / τbar] and ODE
  let freq : Fin 2 → ℝ := ![1 / τbar, α / τbar]
  refine ⟨freq, isDiophantine_of_diophantine1D hM₀ hτbar_pos hdioph, e, ?_, ?_⟩
  · rw [← hE_range]
    ext x
    simp only [EmbeddedTorus.carrier, Set.mem_range, e]
    constructor
    · rintro ⟨θ, rfl⟩; exact ⟨A θ, rfl⟩
    · rintro ⟨p, rfl⟩; obtain ⟨θ, rfl⟩ := hA_surj p; exact ⟨θ, rfl⟩
  · intro θ t
    set u0 : ℝ := θ.ofLp 1 - α * θ.ofLp 0
    set t0 : ℝ := τbar * θ.ofLp 0 - v u0
    have hA_ray : ∀ s : ℝ, A (θ + s • WithLp.toLp 2 freq) = (t0 + s, u0) := by
      intro s
      have h0 : (θ + s • WithLp.toLp 2 freq).ofLp 0 = θ.ofLp 0 + s * (1 / τbar) := rfl
      have h1 : (θ + s • WithLp.toLp 2 freq).ofLp 1 = θ.ofLp 1 + s * (α / τbar) := rfl
      have hu_const : (θ + s • WithLp.toLp 2 freq).ofLp 1 - α * (θ + s • WithLp.toLp 2 freq).ofLp 0 = u0 := by
        rw [h0, h1]; dsimp only [u0]; ring
      ext
      · change τbar * (θ + s • WithLp.toLp 2 freq).ofLp 0 -
          v ((θ + s • WithLp.toLp 2 freq).ofLp 1 - α * (θ + s • WithLp.toLp 2 freq).ofLp 0) = t0 + s
        rw [hu_const, h0]; dsimp only [t0]
        field_simp [hτbar_pos.ne']; ring
      · exact hu_const
    have hfun : (fun s : ℝ => e.param (θ + s • WithLp.toLp 2 freq)) = fun s => E (t0 + s, u0) :=
      funext fun s => by simp only [e, hA_ray]
    rw [hfun]
    change HasDerivAt (fun s => E (t0 + s, u0)) (V (E (A (θ + t • WithLp.toLp 2 freq)))) t
    rw [hA_ray t]
    have hshift : HasDerivAt (fun s : ℝ => t0 + s) 1 t := by
      simpa using (hasDerivAt_const t t0).fun_add (hasDerivAt_id t)
    have hcomp := (hE_ode (t0 + t) u0).scomp t hshift
    simpa [Function.comp_def] using hcomp

/-- Generic `∀ j ≥ 1, IsAbsJNormallyAttracting` from `SmoothlyConjToDiophantineFlow` plus a
single exponential normal contraction bound `C_n e^{-ν t}` along `Φ`. -/
theorem isAbsJNormallyAttracting_all_of_diophantine_and_return
    {r : WithTop ℕ∞} (hr : 1 ≤ r) {n : ℕ} {M : Set (Euc n)}
    {V : Euc n → Euc n} (hV : ContDiff ℝ ∞ V)
    (T : EmbeddedTorus r 2 n M)
    (hconj : SmoothlyConjToDiophantineFlow V T)
    (Φ : LocalFlowAlong V M T.carrier)
    {C_n nu : ℝ} (hCn : 0 < C_n) (hnu : 0 < nu)
    (hnorm : ∀ (t : ℝ), 0 ≤ t → ∀ (θ : Euc 2) (v : Euc n),
      v ∈ ambientTangent M (T.param θ) →
      quotNorm (T.tangentSpace (Φ.flow t (T.param θ))) (fderiv ℝ (Φ.flow t) (T.param θ) v) ≤
        C_n * Real.exp (-nu * t) * quotNorm (T.tangentAt θ) v) :
    ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting V T j := by
  obtain ⟨freq, _, e, he_carr, he_traj⟩ := hconj
  let w_vec : Euc 2 := WithLp.toLp 2 freq
  -- Step 1: Φ.flow t (e.param φ) = e.param (φ + t • w_vec) for all t ∈ ℝ, φ ∈ Euc 2
  have hflow_e : ∀ (t : ℝ) (φ : Euc 2), Φ.flow t (e.param φ) = e.param (φ + t • w_vec) := by
    intro t φ
    have hmem : e.param φ ∈ T.carrier := he_carr ▸ ⟨φ, rfl⟩
    exact ode_unique_Icc isOpen_univ (hV.of_le (by simp)).contDiffOn (abs_nonneg t)
      (fun _ _ => trivial) (fun _ _ => trivial)
      (fun s _ => Φ.is_traj (e.param φ) hmem s)
      (fun s _ => he_traj φ s)
      (by rw [Φ.flow_zero _ hmem]; simp)
      t ⟨neg_abs_le t, le_abs_self t⟩
  -- Step 2: Differentiate in φ: fderiv (Φ.flow t) (e.param φ) (fderiv e.param φ w) = fderiv e.param (φ + t • w_vec) w
  have hDflow_e : ∀ (t : ℝ) (φ w : Euc 2),
      fderiv ℝ (Φ.flow t) (e.param φ) (fderiv ℝ e.param φ w) =
        fderiv ℝ e.param (φ + t • w_vec) w := by
    intro t φ w
    obtain ⟨U, hU_open, hKU, _, _, hΦ_diff⟩ := Φ.local_ode (|t| + 1) (by positivity)
    have hmem : e.param φ ∈ U := hKU (he_carr ▸ ⟨φ, rfl⟩)
    have hΦ_at : DifferentiableAt ℝ (Φ.flow t) (e.param φ) :=
      (hΦ_diff t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩ _ hmem).differentiableAt
        (hU_open.mem_nhds hmem)
    have hcomp := fderiv_comp φ hΦ_at (e.smooth.differentiable (by simp) φ)
    have hfun : Φ.flow t ∘ e.param = fun x => e.param (x + t • w_vec) := funext (hflow_e t)
    rw [hfun, fderiv_comp_add_right] at hcomp
    exact congrArg (fun L : Euc 2 →L[ℝ] Euc n => L w) hcomp.symm
  -- Step 3: Uniform upper and lower bounds c₁ ‖w‖ ≤ ‖fderiv ℝ e.param φ w‖ ≤ c₂ ‖w‖
  let cube : Set (Euc 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm '' Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)
  have hcube_comp : IsCompact cube :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous
  have hfderiv_per : ∀ (φ : Euc 2) (k : Fin 2 → ℤ),
      fderiv ℝ e.param (φ + WithLp.toLp 2 (fun i => (k i : ℝ))) = fderiv ℝ e.param φ := by
    intro φ k
    have hfun : (fun x => e.param (x + WithLp.toLp 2 (fun i => (k i : ℝ)))) = e.param :=
      funext fun x => e.periodic x k
    have hc := fderiv_comp_add_right (𝕜 := ℝ) (f := e.param) (x := φ) (WithLp.toLp 2 (fun i => (k i : ℝ)))
    rw [hfun] at hc; exact hc.symm
  have hshift_cube : ∀ φ : Euc 2, ∃ φ' ∈ cube, fderiv ℝ e.param φ = fderiv ℝ e.param φ' := by
    intro φ
    let k : Fin 2 → ℤ := fun i => ⌊φ.ofLp i⌋
    let φ' : Euc 2 := φ - WithLp.toLp 2 (fun i => (k i : ℝ))
    refine ⟨φ', ?_, ?_⟩
    · refine ⟨fun i => φ'.ofLp i, fun i _ => ?_, by ext i; rfl⟩
      change φ.ofLp i - (⌊φ.ofLp i⌋ : ℝ) ∈ Icc 0 1
      exact ⟨sub_nonneg.mpr (Int.floor_le _), le_of_lt (by linarith [Int.lt_floor_add_one (φ.ofLp i)])⟩
    · have h1 : φ = φ' + WithLp.toLp 2 (fun i => (k i : ℝ)) := by simp [φ']
      conv_lhs => rw [h1]
      exact hfderiv_per φ' k
  -- Upper bound c₂ > 0
  obtain ⟨c₂_val, hc₂_val⟩ := hcube_comp.exists_bound_of_continuousOn
    ((e.smooth.of_le (by simp)).continuous_fderiv one_ne_zero).continuousOn
  let c₂ : ℝ := max c₂_val 0 + 1
  have hc₂_pos : 0 < c₂ := by positivity
  have hc₂_bd : ∀ φ w : Euc 2, ‖fderiv ℝ e.param φ w‖ ≤ c₂ * ‖w‖ := fun φ w => by
    obtain ⟨φ', hφ'_cube, heq⟩ := hshift_cube φ
    rw [heq]
    have h1 : ‖fderiv ℝ e.param φ'‖ ≤ c₂ := by linarith [hc₂_val φ' hφ'_cube, le_max_left c₂_val 0]
    exact (ContinuousLinearMap.le_opNorm _ w).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg w))
  -- Lower bound c₁ > 0
  have hcube_ne : cube.Nonempty :=
    ⟨0, fun _ => 0, fun _ _ => left_mem_Icc.mpr zero_le_one, by ext i; rfl⟩
  have hsph_ne : (Metric.sphere (0 : Euc 2) 1).Nonempty := by
    refine ⟨WithLp.toLp 2 ![1, 0], ?_⟩
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two]
  let evalNorm : Euc 2 × Euc 2 → ℝ := fun p => ‖fderiv ℝ e.param p.1 p.2‖
  have hcont_eval : Continuous evalNorm :=
    (isBoundedBilinearMap_apply.continuous.comp
      ((((e.smooth.of_le (by simp)).continuous_fderiv one_ne_zero).comp continuous_fst).prodMk continuous_snd)).norm
  obtain ⟨⟨φ₀, w₀⟩, ⟨_, hw₀_sph⟩, hmin⟩ :=
    (hcube_comp.prod (isCompact_sphere (0 : Euc 2) 1)).exists_isMinOn
      (hcube_ne.prod hsph_ne) hcont_eval.continuousOn
  let c₁ : ℝ := evalNorm (φ₀, w₀)
  have hc₁_pos : 0 < c₁ := by
    change 0 < ‖fderiv ℝ e.param φ₀ w₀‖
    rw [norm_pos_iff]
    intro h0
    have hw0 : w₀ = 0 := e.immersion φ₀ (by rwa [map_zero])
    have hnorm1 : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀_sph
    rw [hw0, norm_zero] at hnorm1; norm_num at hnorm1
  have hc₁_bd : ∀ φ w : Euc 2, c₁ * ‖w‖ ≤ ‖fderiv ℝ e.param φ w‖ := by
    intro φ w
    obtain ⟨φ', hφ'_cube, heq⟩ := hshift_cube φ
    rw [heq]
    by_cases hw : w = 0
    · simp [hw]
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hw_sph : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : Euc 2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwn,
          inv_mul_cancel₀ hwn.ne']
      have hmem_prod : (φ', ‖w‖⁻¹ • w) ∈ cube ×ˢ Metric.sphere (0 : Euc 2) 1 :=
        Set.mk_mem_prod hφ'_cube hw_sph
      have h1 : c₁ ≤ evalNorm (φ', ‖w‖⁻¹ • w) := isMinOn_iff.mp hmin (φ', ‖w‖⁻¹ • w) hmem_prod
      have h2 : evalNorm (φ', ‖w‖⁻¹ • w) = ‖fderiv ℝ e.param φ' w‖ / ‖w‖ := by
        change ‖fderiv ℝ e.param φ' (‖w‖⁻¹ • w)‖ = _
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwn, inv_mul_eq_div]
      rw [h2, le_div_iff₀ hwn] at h1
      exact h1
  -- Step 4: Uniform O(1) tangential derivative bound for ALL t ∈ ℝ and v ∈ T.tangentAt θ
  have htang_unif : ∀ (t : ℝ) (θ : Euc 2) (v : Euc n), v ∈ T.tangentAt θ →
      ‖fderiv ℝ (Φ.flow t) (T.param θ) v‖ ≤ (c₂ / c₁) * ‖v‖ := by
    rintro t θ v ⟨u, rfl⟩
    have hmem : T.param θ ∈ e.carrier := he_carr.symm ▸ ⟨θ, rfl⟩
    rcases hmem with ⟨φ, hφ⟩
    -- Prove fderiv ℝ T.param θ u ∈ e.tangentAt φ using deriv_mem_tangentAt_of_mem_carrier
    have hv_e : fderiv ℝ T.param θ u ∈ e.tangentAt φ := by
      let γ : ℝ → Euc n := fun s => T.param (θ + s • u)
      have hγ0 : γ 0 = e.param φ := by simp [γ, hφ]
      have hγ_mem : ∀ s, γ s ∈ e.carrier := fun s => he_carr.symm ▸ ⟨θ + s • u, rfl⟩
      have hγ_d : HasDerivAt γ (fderiv ℝ T.param θ u) 0 := by
        have hl : HasDerivAt (fun s : ℝ => θ + s • u) u 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add θ
        have hd := ((T.smooth.of_le hr).differentiable one_ne_zero θ).hasFDerivAt
        have hc := (show HasFDerivAt T.param (fderiv ℝ T.param θ) (θ + (0 : ℝ) • u) by
          simpa using hd).comp_hasDerivAt 0 hl
        simpa [Function.comp_def, γ] using hc
      exact deriv_mem_tangentAt_of_mem_carrier (by simp) e hγ0 hγ_mem hγ_d
    rcases hv_e with ⟨w, hw⟩
    have hw' : (fderiv ℝ e.param φ) w = (fderiv ℝ T.param θ) u := hw
    change ‖(fderiv ℝ (Φ.flow t) (T.param θ)) ((fderiv ℝ T.param θ) u)‖ ≤
      (c₂ / c₁) * ‖(fderiv ℝ T.param θ) u‖
    rw [← hφ, ← hw', hDflow_e t φ w]
    have h1 := hc₂_bd (φ + t • w_vec) w
    have h2 := hc₁_bd φ w
    calc ‖fderiv ℝ e.param (φ + t • w_vec) w‖
        ≤ c₂ * ‖w‖ := h1
      _ = (c₂ / c₁) * (c₁ * ‖w‖) := by field_simp [hc₁_pos.ne']
      _ ≤ (c₂ / c₁) * ‖fderiv ℝ e.param φ w‖ := mul_le_mul_of_nonneg_left h2 (by positivity)
  -- Step 5: Assemble IsAbsJNormallyAttracting V T j for every j ≥ 1
  intro j hj
  set lam : ℝ := nu / ((j : ℝ) + 1)
  set C : ℝ := max (c₂ / c₁) C_n
  have hlam_pos : 0 < lam := by positivity
  have hC_pos : 0 < C := lt_of_lt_of_le hCn (le_max_right _ _)
  have hjl : (j : ℝ) * lam < nu := by
    dsimp only [lam]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨Φ, C, lam, nu, hC_pos, hlam_pos, hnu, hjl, ?_, ?_⟩
  · intro t θ v hv
    have hexp : (1 : ℝ) ≤ Real.exp (lam * |t|) := Real.one_le_exp (by positivity)
    have hle : c₂ / c₁ ≤ C := le_max_left _ _
    calc ‖fderiv ℝ (Φ.flow t) (T.param θ) v‖
        ≤ (c₂ / c₁) * ‖v‖ := htang_unif t θ v hv
      _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg v)
      _ = C * 1 * ‖v‖ := by ring
      _ ≤ C * Real.exp (lam * |t|) * ‖v‖ := by gcongr
  · intro t ht θ v hv
    exact (hnorm t ht θ v hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
        (quotNorm_nonneg _ _))

/-- Time-reversed local flow `Φ_rev.flow t = Φ.flow (-t)` for the negated vector field `-V`. -/
noncomputable def localFlowAlong_neg {n : ℕ} {V : Euc n → Euc n} {M K : Set (Euc n)}
    (Φ : LocalFlowAlong V M K) : LocalFlowAlong (fun x => -V x) M K where
  flow := fun t x => Φ.flow (-t) x
  mem_inv := fun t p hp => Φ.mem_inv (-t) p hp
  flow_zero := fun p hp => by simp [Φ.flow_zero p hp]
  flow_add := fun s t p hp => by
    simp only [neg_add_rev, add_comm (-t) (-s)]
    exact Φ.flow_add (-s) (-t) p hp
  is_traj := fun p hp t => by
    have h1 := (Φ.is_traj p hp (-t)).scomp t (hasDerivAt_neg t)
    simpa [Function.comp_def] using h1
  local_ode := fun T hT => by
    obtain ⟨U, hU_open, hKU, h0, hode, hdiff⟩ := Φ.local_ode T hT
    refine ⟨U, hU_open, hKU, fun x hx => by simp [h0 x hx], fun x hx t ht => ?_, fun t ht => ?_⟩
    · have ht' : -t ∈ Icc (-T) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 := (hode x hx (-t) ht').scomp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using h1
    · exact hdiff (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- `SmoothlyConjToDiophantineFlow V T` implies `SmoothlyConjToDiophantineFlow (-V) T`
(negate the frequency vector). -/
lemma smoothlyConjToDiophantineFlow_neg {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    {V : Euc n → Euc n} {T : EmbeddedTorus r d n M}
    (hconj : SmoothlyConjToDiophantineFlow V T) :
    SmoothlyConjToDiophantineFlow (fun x => -V x) T := by
  obtain ⟨freq, hdioph, e, he_carr, he_traj⟩ := hconj
  have hdioph_neg : IsDiophantine (fun i => -freq i) := by
    rcases hdioph with ⟨γ, τ, hγ, hτ, hbd⟩
    refine ⟨γ, τ, hγ, hτ, fun k hk => ?_⟩
    have hsum : (∑ i : Fin d, (k i : ℝ) * (-freq i)) = -(∑ i : Fin d, (k i : ℝ) * freq i) := by
      simp [mul_neg, Finset.sum_neg_distrib]
    rw [hsum, abs_neg]
    exact hbd k hk
  refine ⟨fun i => -freq i, hdioph_neg, e, he_carr, fun θ t => ?_⟩
  have hneg_vec : WithLp.toLp 2 (fun i => -freq i) = -(WithLp.toLp 2 freq) := by ext i; rfl
  have hfun : (fun s : ℝ => e.param (θ + s • WithLp.toLp 2 (fun i => -freq i))) =
      fun s => e.param (θ + (-s) • WithLp.toLp 2 freq) := by
    ext s; rw [hneg_vec, smul_neg, neg_smul]
  rw [hfun, hneg_vec, smul_neg, ← neg_smul]
  have h1 := (he_traj θ (-t)).scomp t (hasDerivAt_neg t)
  simpa [Function.comp_def] using h1

/-- Reversed-time version of `isAbsJNormallyAttracting_all_of_diophantine_and_return` for
repelling tori: backward normal contraction of `Φ` (`t ≤ 0`) + Diophantine conjugacy gives
`∀ j ≥ 1, IsAbsJNormallyAttracting (fun x => -V x) T j` (and hence `IsAbsJNormallyHyperbolic V T j`
and `IsNormallyRepelling V T`). -/
theorem isAbsJNormallyAttracting_neg_of_backward_contraction
    {r : WithTop ℕ∞} (hr : 1 ≤ r) {n : ℕ} {M : Set (Euc n)}
    {V : Euc n → Euc n} (hV : ContDiff ℝ ∞ V)
    (T : EmbeddedTorus r 2 n M)
    (hconj : SmoothlyConjToDiophantineFlow V T)
    (Φ : LocalFlowAlong V M T.carrier)
    {C_n nu : ℝ} (hCn : 0 < C_n) (hnu : 0 < nu)
    (hnorm_back : ∀ (t : ℝ), 0 ≤ t → ∀ (θ : Euc 2) (v : Euc n),
      v ∈ ambientTangent M (T.param θ) →
      quotNorm (T.tangentSpace (Φ.flow (-t) (T.param θ))) (fderiv ℝ (Φ.flow (-t)) (T.param θ) v) ≤
        C_n * Real.exp (-nu * t) * quotNorm (T.tangentAt θ) v) :
    ∀ j : ℕ, 1 ≤ j → IsAbsJNormallyAttracting (fun x => -V x) T j :=
  isAbsJNormallyAttracting_all_of_diophantine_and_return hr hV.neg T
    (smoothlyConjToDiophantineFlow_neg hconj) (localFlowAlong_neg Φ) hCn hnu hnorm_back

/-- `IsAbsJNormallyAttracting (-V) T j` implies `IsAbsJNormallyHyperbolic V T j`. -/
lemma isAbsJNormallyHyperbolic_of_neg {r : WithTop ℕ∞} {d n : ℕ} {M : Set (Euc n)}
    {V : Euc n → Euc n} {T : EmbeddedTorus r d n M} {j : ℕ}
    (h : IsAbsJNormallyAttracting (fun x => -V x) T j) :
    IsAbsJNormallyHyperbolic V T j :=
  Or.inr h

end AttractingTori.Proofs.SuspensionCore
